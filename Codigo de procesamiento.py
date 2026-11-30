import tkinter as tk
from tkinter import ttk, filedialog, messagebox
import serial
import serial.tools.list_ports
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg
import json
import os
import csv
import time
from itertools import combinations
from datetime import datetime

# ============================================================
# SISTEMA ULTRASÓNICO MULTISENSOR V2.8 — presentación experimental + adquisición V2.6 + ToF
# 4 pares directos: E1-R1, E2-R2, E3-R3, E4-R4
# Referencia: 5 bloques de 12 C por par. Inspección: 5 bloques de 12 C por par.
# 5 T por par al terminar el último bloque; no intervienen en clasificación.
# ============================================================

# -----------------------------
# PARÁMETROS DE ADQUISICIÓN
# -----------------------------
BAUDRATE = 115200
ADC_BUFFER_SIZE = 1024
FRECUENCIA_MUESTREO = 200000.0
FRECUENCIA_OBJETIVO = 40000.0
BANDA_MIN = 38000.0
BANDA_MAX = 42000.0
BANDA2_MIN = 70000.0
BANDA2_MAX = 73000.0

CAPTURAS_CALIBRACION = 12
CAPTURAS_INSPECCION = 12
CAPTURAS_TEMPORALES = 5
BLOQUES_REFERENCIA = 5
BLOQUES_INSPECCION = 5
MIN_BLOQUES_REF_CONSENSO = 4
MIN_VOTOS_COMPATIBLE = 3
MIN_VOTOS_ANOMALIA = 4
# Criterios operativos provisionales, no probabilidades de daño.
PISO_RMS_REL = 0.10
PISO_ENERGIA_REL = 0.25
PISO_ENERGIA_ABS = 1.0
PISO_DISTANCIA_FFT = 0.05
MAX_RELACION_RMS_BLOQUES = 1.50
MIN_SIMILITUD_BLOQUES = 0.90
MIN_RMS_ADC = 5.0
MIN_CONCENTRACION_FFT = 0.25
MAX_CV_RMS_BLOQUE = 0.20
TIMEOUT_CAPTURA_S = 8.0
# V2.6: calidad de adquisición, independiente de la referencia y condición.
SONDEOS_POR_INTENTO = 3
MAX_REINTENTOS_BLOQUE = 3  # 1 selección inicial + 3 adicionales
ESPERA_RESELECCION_MS = 2000
PROTOCOLO_ADQUISICION = "V2.6_control_adquisicion"
PROTOCOLO_DIAGNOSTICO = "V2.7_revision_1_30"
PROTOCOLO_PRESENTACION = "V2.8_prueba_moderado_compatible"

PARES = (1, 2, 3, 4)
TOTAL_CAPTURAS_PROCESO = len(PARES) * CAPTURAS_INSPECCION
TOTAL_CAPTURAS_TEMPORALES = len(PARES) * CAPTURAS_TEMPORALES

# Parámetros del modo temporal T del STM32
T0_RAFAGA_US = 200.0
DURACION_RAFAGA_US = 500.0
PERIODO_MUESTRA_US = 1e6 / FRECUENCIA_MUESTREO
MUESTRAS_LINEA_BASE_TOF = 30      # 150 us de línea base antes de t0
MUESTRAS_SUAVIZADO_TOF = 5        # 25 us a 200 kS/s
UMBRAL_TOF_SIGMA = 5.0
MUESTRAS_SOSTENIDAS_TOF = 3

# Esperas del proceso automático
# - al seleccionar un nuevo par se espera a que MUX + transductores se estabilicen
# - entre pares se apaga la transmisión y se esperan 2 segundos
ESPERA_ESTABILIZACION_PAR_MS = 1200
ESPERA_ENTRE_CAPTURAS_MS = 350
ESPERA_ENTRE_PARES_MS = 2000
ESPERA_TRAS_STOP_MS = 180

# -----------------------------
# ÍNDICE EXPERIMENTAL V1
# -----------------------------
PESO_RMS = 0.50
PESO_E40 = 0.25
PESO_E70 = 0.25
UMBRAL_REVISION = 1.30  # ajuste exploratorio; no cambia el umbral de anomalía
UMBRAL_ANOMALIA = 2.0
UMBRAL_Z_PARAMETRO = 2.0

# -----------------------------
# REFERENCIA PERSISTENTE V2
# -----------------------------
DIRECTORIO_APLICACION = os.path.dirname(os.path.abspath(__file__))
ARCHIVO_REFERENCIA_JSON = os.path.join(
    DIRECTORIO_APLICACION,
    "referencia_sana_multisensor_v5_consenso.json"
)
ARCHIVO_REFERENCIA_NPZ = os.path.join(
    DIRECTORIO_APLICACION,
    "referencia_sana_multisensor_v5_consenso_datos.npz"
)
VERSION_REFERENCIA = 5
MARCADOR_REFERENCIA_INVALIDA = os.path.join(DIRECTORIO_APLICACION, "referencia_v5_no_validada.flag")

# ============================================================
# VARIABLES GLOBALES
# ============================================================
puertoSerie = None

# Bandera de cierre: evita que callbacks de Tkinter/serial se reprogramen al salir
cerrandoPrograma = False

# Parser serial / captura
esperandoCaptura = False
capturando = False
dentroBloque = False
datosCaptura = []
bufferSerial = b""
tipoCapturaEsperada = None       # None, "normal" o "temporal"
tipoBloqueActual = None          # encabezado recibido: CAPTURA o TEMPORAL

# Proceso automático actual: None, "referencia" o "inspeccion"
modoProceso = None
parActual = 0
etapaProceso = "normal"          # sondeo, normal (C), reintento o temporal (T)
bloqueActual = 1
limiteCaptura = 0.0
capturasProceso = {p: [] for p in PARES}
capturasTemporalesProceso = {p: [] for p in PARES}
referenciaSana = None
resultadoInspeccion = {}
# Estado del control de adquisición (cada bloque lógico tiene hasta 4 intentos).
intentoActual = 1
capturasSondeo = []
capturasIntento = []
registroAdquisicion = []
generacionProceso = 0
idProceso = None
metadatosProceso = {}
referenciaOrigen = {}

# Guardamos espectros de referencia para poder superponerlos en inspección
fftReferencia = {}
frecuenciasReferencia = {}
ondaTemporalReferencia = {}

# Estado de recepción por par
ultimoDatoPar = {p: None for p in PARES}
parSeleccionadoManual = 0

# Widgets que se crean más abajo
focos = {}
labelsFoco = {}
labelsResultado = {}

# Objetos de gráficas
figuraTiempo = None
canvasTiempo = None
ejesTiempo = {}
lineasTiempo = {}

figuraFFT = None
canvasFFT = None
ejesFFT = {}
lineasFFTActual = {}
lineasFFTReferencia = {}

figuraToF = None
canvasToF = None
ejesToF = {}
lineasToFActual = {}
lineasToFReferencia = {}
lineasToFMarca = {}

# ============================================================
# UTILIDADES
# ============================================================

def escribir_serial(datos: bytes):
    """Envía bytes al ESP32/STM32 si el puerto está disponible."""
    global puertoSerie
    if puertoSerie is None or not puertoSerie.is_open:
        raise RuntimeError("Puerto serie no conectado")
    puertoSerie.write(datos)


def actualizar_estado(texto, color="#374151"):
    labelEstadoGeneral.config(text=texto, fg=color)


def resetear_focos():
    for p in PARES:
        canvasFocos.itemconfig(
            focos[p],
            fill="#d1d5db",
            outline="#6b7280",
            width=2
        )
        labelsFoco[p].config(text=f"R{p}: esperando", fg="#6b7280")
        ultimoDatoPar[p] = None


def marcar_foco_seleccionado(par):
    """El par activo se marca ámbar hasta que llegue una captura válida."""
    for p in PARES:
        if p == par:
            canvasFocos.itemconfig(
                focos[p], fill="#f59e0b", outline="#b45309", width=3
            )
            labelsFoco[p].config(text=f"R{p}: seleccionado", fg="#b45309")
        elif modoProceso is not None and capturasProceso.get(p):
            # Durante un proceso automático, los pares ya completados quedan verdes.
            if len(capturasProceso[p]) >= capturas_requeridas_actuales():
                canvasFocos.itemconfig(
                    focos[p], fill="#22c55e", outline="#166534", width=3
                )
                labelsFoco[p].config(text=f"R{p}: C recibidas", fg="#15803d")
            else:
                canvasFocos.itemconfig(
                    focos[p], fill="#d1d5db", outline="#6b7280", width=2
                )
                labelsFoco[p].config(text=f"R{p}: esperando", fg="#6b7280")
        else:
            canvasFocos.itemconfig(
                focos[p], fill="#d1d5db", outline="#6b7280", width=2
            )
            labelsFoco[p].config(text=f"R{p}: esperando", fg="#6b7280")


def marcar_foco_recepcion(par):
    ultimoDatoPar[par] = time.monotonic()
    canvasFocos.itemconfig(
        focos[par], fill="#22c55e", outline="#166534", width=4
    )
    labelsFoco[par].config(text=f"R{par}: RECIBIENDO", fg="#15803d")


def marcar_foco_completo(par):
    canvasFocos.itemconfig(
        focos[par], fill="#22c55e", outline="#166534", width=4
    )
    labelsFoco[par].config(
        text=(f"R{par}: C {len(capturasProceso[par])}/{12*bloques_requeridos()} | "
              f"T {len(capturasTemporalesProceso[par])}/{CAPTURAS_TEMPORALES} recibidas"),
        fg="#15803d"
    )


def capturas_requeridas_actuales():
    return CAPTURAS_CALIBRACION * BLOQUES_REFERENCIA if modoProceso == "referencia" else CAPTURAS_INSPECCION * BLOQUES_INSPECCION


def refrescar_puertos():
    puertos = [p.device for p in serial.tools.list_ports.comports()]
    comboCOM["values"] = puertos
    if puertos and comboCOM.get() not in puertos:
        comboCOM.set(puertos[0])


# ============================================================
# CONEXIÓN SERIAL
# ============================================================

def conectar():
    global puertoSerie, bufferSerial
    if puertoSerie is not None and puertoSerie.is_open:
        actualizar_estado("El puerto ya está conectado", "#15803d")
        return
    try:

        puerto = comboCOM.get().strip()
        if not puerto:
            messagebox.showwarning("Puerto COM", "Selecciona un puerto COM")
            return

        puertoSerie = serial.Serial(
            port=puerto,
            baudrate=BAUDRATE,
            timeout=0,
            write_timeout=1
        )

        bufferSerial = b""
        actualizar_estado(f"Estado: conectado a {puerto}", "#15803d")
        labelConexion.config(text="CONECTADO", fg="#15803d")

        # Estado seguro al conectar: detener transmisión continua y apagar emisores.
        try:
            puertoSerie.write(b'S')
            puertoSerie.write(b'0')
        except Exception:
            pass

        conexion = puertoSerie
        ventana.after(10, lambda: leer_puerto(conexion))
        print(f"Conectado a {puerto} @ {BAUDRATE} baudios")

    except Exception as e:
        actualizar_estado(f"Error de conexión: {e}", "red")
        labelConexion.config(text="DESCONECTADO", fg="red")
        print("Error de conexión:", e)


def desconectar():
    global puertoSerie, modoProceso, esperandoCaptura, capturando, dentroBloque, tipoBloqueActual, tipoCapturaEsperada
    if modoProceso is not None:
        cancelar_proceso("Puerto desconectado por el usuario")
    esperandoCaptura = capturando = dentroBloque = False
    tipoBloqueActual = tipoCapturaEsperada = None
    datosCaptura.clear()
    try:
        if puertoSerie is not None and puertoSerie.is_open:
            try:
                puertoSerie.write(b'S')
                puertoSerie.write(b'0')
            except Exception:
                pass
            puertoSerie.close()
    except Exception:
        pass

    modoProceso = None
    puertoSerie = None
    labelConexion.config(text="DESCONECTADO", fg="red")
    actualizar_estado("Estado: desconectado", "#6b7280")


# ============================================================
# CÁLCULO DE CARACTERÍSTICAS
# ============================================================

def calcular_caracteristicas(muestras):
    if muestras is None or len(muestras) == 0:
        return None

    datos_np = np.asarray(muestras, dtype=float)
    cantidad = len(datos_np)

    maximo = float(np.max(datos_np))
    minimo = float(np.min(datos_np))
    promedio = float(np.mean(datos_np))
    pico_pico = maximo - minimo
    desviacion = float(np.std(datos_np, ddof=0))
    rms = float(np.sqrt(np.mean(datos_np ** 2)))

    datos_ac = datos_np - promedio
    rms_ac = float(np.sqrt(np.mean(datos_ac ** 2)))

    ventana_hann = np.hanning(cantidad)
    datos_ventana = datos_ac * ventana_hann
    fft_valores = np.fft.rfft(datos_ventana)
    suma_ventana = float(np.sum(ventana_hann))

    if suma_ventana > 0:
        magnitud_fft = 2.0 * np.abs(fft_valores) / suma_ventana
    else:
        magnitud_fft = np.zeros_like(fft_valores, dtype=float)

    frecuencias = np.fft.rfftfreq(cantidad, d=1.0 / FRECUENCIA_MUESTREO)
    frecuencias_khz = frecuencias / 1000.0

    indice_40k = int(np.argmin(np.abs(frecuencias - FRECUENCIA_OBJETIVO)))
    amplitud_40k = float(magnitud_fft[indice_40k])

    if len(magnitud_fft) > 1:
        indice_dominante = int(np.argmax(magnitud_fft[1:]) + 1)
        frecuencia_dominante = float(frecuencias[indice_dominante])
        amplitud_dominante = float(magnitud_fft[indice_dominante])
    else:
        frecuencia_dominante = 0.0
        amplitud_dominante = 0.0

    def analizar_banda(f_min, f_max):
        mascara = (frecuencias >= f_min) & (frecuencias <= f_max)
        frec_banda = frecuencias[mascara]
        mag_banda = magnitud_fft[mascara]
        if len(mag_banda) == 0:
            return 0.0, 0.0, 0.0
        idx = int(np.argmax(mag_banda))
        pico = float(mag_banda[idx])
        frecuencia_pico = float(frec_banda[idx])
        energia = float(np.sum(mag_banda ** 2))
        return pico, frecuencia_pico, energia

    pico_40, frec_pico_40, energia_40 = analizar_banda(BANDA_MIN, BANDA_MAX)
    pico_70, frec_pico_70, energia_70 = analizar_banda(BANDA2_MIN, BANDA2_MAX)

    return {
        "cantidad": cantidad,
        "maximo": maximo,
        "minimo": minimo,
        "promedio": promedio,
        "pico_pico": pico_pico,
        "desviacion": desviacion,
        "rms": rms,
        "rms_ac": rms_ac,
        "energia_40": energia_40,
        "pico_40": pico_40,
        "frecuencia_pico_40": frec_pico_40,
        "energia_70": energia_70,
        "pico_70": pico_70,
        "frecuencia_pico_70": frec_pico_70,
        "frecuencia_dominante": frecuencia_dominante,
        "amplitud_dominante": amplitud_dominante,
        "amplitud_40k": amplitud_40k,
        "muestras": np.asarray(muestras, dtype=int).copy(),
        "magnitud_fft": np.asarray(magnitud_fft, dtype=float).copy(),
        "frecuencias_khz": np.asarray(frecuencias_khz, dtype=float).copy(),
    }



def calcular_caracteristicas_temporales(muestras):
    """Extrae una llegada temporal preliminar de una captura T.

    El STM32 inicia el ADC, espera 200 us y después genera la ráfaga. La
    detección se basa en la envolvente absoluta suavizada respecto de la línea
    base previa a t0. El resultado es un ToF experimental, no una distancia.
    """
    if muestras is None or len(muestras) != ADC_BUFFER_SIZE:
        return None

    datos = np.asarray(muestras, dtype=float)
    n_base = min(MUESTRAS_LINEA_BASE_TOF, len(datos))
    baseline = float(np.mean(datos[:n_base]))
    ac = datos - baseline

    envolvente = np.abs(ac)
    if MUESTRAS_SUAVIZADO_TOF > 1:
        kernel = np.ones(MUESTRAS_SUAVIZADO_TOF, dtype=float) / MUESTRAS_SUAVIZADO_TOF
        envolvente_suave = np.convolve(envolvente, kernel, mode="same")
    else:
        envolvente_suave = envolvente.copy()

    base_env = envolvente_suave[:n_base]
    media_ruido = float(np.mean(base_env))
    std_ruido = float(np.std(base_env, ddof=0))
    # Evita un umbral prácticamente nulo si la línea base es muy plana.
    umbral = max(media_ruido + UMBRAL_TOF_SIGMA * std_ruido, media_ruido + 3.0)

    idx_t0 = int(round(T0_RAFAGA_US / PERIODO_MUESTRA_US))
    idx_t0 = max(0, min(idx_t0, len(datos) - 1))

    idx_llegada = None
    limite = len(datos) - MUESTRAS_SOSTENIDAS_TOF + 1
    for i in range(idx_t0, max(idx_t0, limite)):
        segmento = envolvente_suave[i:i + MUESTRAS_SOSTENIDAS_TOF]
        if len(segmento) == MUESTRAS_SOSTENIDAS_TOF and np.all(segmento >= umbral):
            idx_llegada = i
            break

    idx_pico = int(np.argmax(envolvente_suave[idx_t0:]) + idx_t0)
    tiempo_pico_us = idx_pico * PERIODO_MUESTRA_US
    pico_envolvente = float(envolvente_suave[idx_pico])

    if idx_llegada is None:
        tiempo_llegada_us = None
        tof_us = None
    else:
        tiempo_llegada_us = idx_llegada * PERIODO_MUESTRA_US
        tof_us = tiempo_llegada_us - T0_RAFAGA_US

    return {
        "cantidad": len(datos),
        "baseline_adc": baseline,
        "ruido_env_media": media_ruido,
        "ruido_env_std": std_ruido,
        "umbral_env": float(umbral),
        "indice_t0": idx_t0,
        "indice_llegada": idx_llegada,
        "tiempo_llegada_us": tiempo_llegada_us,
        "tof_us": tof_us,
        "indice_pico": idx_pico,
        "tiempo_pico_us": float(tiempo_pico_us),
        "pico_envolvente": pico_envolvente,
        "muestras": np.asarray(muestras, dtype=int).copy(),
        "envolvente": np.asarray(envolvente_suave, dtype=float).copy(),
    }


def bloques_requeridos():
    return BLOQUES_REFERENCIA if modoProceso == "referencia" else BLOQUES_INSPECCION


def progreso_actual():
    total_c = sum(map(len, capturasProceso.values()))
    total_t = sum(map(len, capturasTemporalesProceso.values()))
    if etapaProceso == "sondeo":
        detalle = f"Sondeo {len(capturasSondeo)}/{SONDEOS_POR_INTENTO}"
    elif etapaProceso == "temporal":
        detalle = f"T {len(capturasTemporalesProceso[parActual])}/{CAPTURAS_TEMPORALES}"
    else:
        n = len(capturasIntento) or max(0,min(12,len(capturasProceso[parActual])-(bloqueActual-1)*12))
        detalle = f"C {n}/12"
    labelProgreso.config(text=(f"Bloque {bloqueActual}/{bloques_requeridos()} | P{parActual}: "
        f"intento {intentoActual}/{1+MAX_REINTENTOS_BLOQUE} | {detalle} | "
        f"C finales {total_c}/{4*12*bloques_requeridos()} | T {total_t}/20"))


def espectro_normalizado(mag):
    v = np.asarray(mag, dtype=float).copy()
    v[0] = 0.0
    norma = np.linalg.norm(v)
    return v / norma if norma > 0 else np.zeros_like(v)


def distancia_fft(a, b):
    # 1 - similitud coseno; ignora la escala de amplitud, no reemplaza RMS.
    return float(np.clip(1.0 - np.dot(espectro_normalizado(a), espectro_normalizado(b)), 0, 1))


def resumen_grupo(capturas, bloque=1):
    """Mismas métricas para 3 sondeos y 12 capturas de un bloque."""
    if not capturas:
        raise ValueError("Grupo de capturas vacío")
    rms = np.array([c['rms_ac'] for c in capturas])
    fft = np.mean([c['magnitud_fft'] for c in capturas], axis=0)
    potencia = fft**2
    potencia[0] = 0
    k = int(np.argmax(potencia))
    concentracion = float(potencia[max(1,k-2):k+3].sum()/max(potencia.sum(),1e-12))
    return dict(bloque=bloque,
        rms_ac=float(np.median(rms)), energia_40=float(np.median([c['energia_40'] for c in capturas])),
        energia_70=float(np.median([c['energia_70'] for c in capturas])),
        rms_cv=float(np.std(rms,ddof=1)/max(np.mean(rms),1e-12)) if len(rms)>1 else 0.0,
        concentracion=concentracion, promedio_adc=float(np.median([c['promedio'] for c in capturas])),
        saturacion=float(np.mean([(c['muestras'] <= 0).mean() + (c['muestras'] >= 4095).mean() for c in capturas])),
        fft=fft)


def resumen_bloques(capturas):
    if not capturas or len(capturas) % CAPTURAS_INSPECCION:
        raise ValueError("Se requieren bloques completos de 12 capturas C")
    return [resumen_grupo(capturas[i:i+CAPTURAS_INSPECCION], i//CAPTURAS_INSPECCION+1)
            for i in range(0,len(capturas),CAPTURAS_INSPECCION)]


def evaluar_calidad(bloques):
    razones = []
    if any(b['rms_ac'] < MIN_RMS_ADC or b['concentracion'] < MIN_CONCENTRACION_FFT for b in bloques):
        razones.append('señal útil débil o poco concentrada')
    if any(b['saturacion'] > 0.001 for b in bloques):
        razones.append('saturación ADC')
    if any(b['rms_cv'] > MAX_CV_RMS_BLOQUE for b in bloques):
        razones.append('variación dentro de bloque')
    rms = [b['rms_ac'] for b in bloques]
    if max(rms)/max(min(rms),1e-12) > MAX_RELACION_RMS_BLOQUES:
        razones.append('RMS inestable entre bloques')
    if any(1-distancia_fft(a['fft'],b['fft']) < MIN_SIMILITUD_BLOQUES
           for i,a in enumerate(bloques) for b in bloques[i+1:]):
        razones.append('forma espectral inestable entre bloques')
    return razones


def estadistica_robusta(bloques, clave, piso_rel, piso_abs):
    v = np.array([b[clave] for b in bloques], dtype=float)
    centro = float(np.median(v))
    mad = float(1.4826*np.median(np.abs(v-centro)))
    std = float(np.std(v,ddof=1)) if len(v)>1 else 0.0
    return centro, std, max(mad, std, abs(centro)*piso_rel, piso_abs)


def calidad_individual(b):
    razones = []
    if b['rms_ac'] < MIN_RMS_ADC or b['concentracion'] < MIN_CONCENTRACION_FFT:
        razones.append('señal útil débil o poco concentrada')
    if b['saturacion'] > 0.001:
        razones.append('saturación ADC')
    if b['rms_cv'] > MAX_CV_RMS_BLOQUE:
        razones.append('variación dentro de bloque')
    return razones


def conjunto_consistente(bloques):
    # Busca el conjunto más numeroso que cumple TODOS los criterios V2.4.
    # No se selecciona por amplitud máxima ni por similitud con un resultado deseado.
    elegibles = [b for b in bloques if not calidad_individual(b)]
    for n in range(len(elegibles), 0, -1):
        candidatos = [c for c in combinations(elegibles, n) if not evaluar_calidad(c)]
        if candidatos:
            def dispersion(c):
                rms = [b['rms_ac'] for b in c]
                return (max(rms)/max(min(rms),1e-12),
                        sum(distancia_fft(a['fft'],b['fft'])
                            for i,a in enumerate(c) for b in c[i+1:]))
            return list(min(candidatos, key=dispersion))
    return []


def modelo_referencia(bloques):
    consenso = conjunto_consistente(bloques)
    ids = [b['bloque'] for b in consenso]
    excluidos = [b['bloque'] for b in bloques if b['bloque'] not in ids]
    calidad = []
    if len(consenso) < MIN_BLOQUES_REF_CONSENSO:
        calidad.append(f'consenso insuficiente: {len(consenso)}/{len(bloques)} bloques')
    # El modelo rechazado también se exporta para diagnóstico, nunca se activa.
    usados = consenso or bloques
    r = {'bloques': len(bloques), 'calidad': calidad,
         'bloques_consenso': ids, 'bloques_excluidos': excluidos,
         'n_bloques_consenso': len(consenso),
         'calidad_conjunto_completo': evaluar_calidad(bloques)}
    for k,rel,abs_ in [('rms_ac',PISO_RMS_REL,0.5),('energia_40',PISO_ENERGIA_REL,PISO_ENERGIA_ABS),('energia_70',PISO_ENERGIA_REL,PISO_ENERGIA_ABS)]:
        centro,std,escala = estadistica_robusta(usados,k,rel,abs_)
        r.update({k+'_media':centro,k+'_std':std,k+'_escala':escala})
    plantilla = np.median([espectro_normalizado(b['fft']) for b in usados],axis=0)
    d = np.array([distancia_fft(b['fft'],plantilla) for b in usados])
    r['fft_plantilla_normalizada'] = plantilla.tolist()
    r['fft_distancia_ref_max'] = float(max(d))
    r['fft_distancia_tolerancia'] = max(PISO_DISTANCIA_FFT,float(max(d))+PISO_DISTANCIA_FFT)
    r['detalle_bloques'] = [
        dict({k:v for k,v in b.items() if k!='fft'},
             incluido=b['bloque'] in ids,
             motivo_exclusion='' if b['bloque'] in ids else
             ('; '.join(calidad_individual(b)) or 'fuera del conjunto consistente'))
        for b in bloques]
    return r


def clasificar_bloques(bloques, ref):
    claves = ('rms_ac','energia_40','energia_70')
    pesos = (PESO_RMS,PESO_E40,PESO_E70)
    z_b = [[abs(b[k]-ref[k+'_media'])/ref[k+'_escala'] for k in claves] for b in bloques]
    indices = np.asarray(z_b) @ np.asarray(pesos)
    distancias = [distancia_fft(b['fft'],ref['fft_plantilla_normalizada']) for b in bloques]
    estados = []
    for b,i,d in zip(bloques,indices,distancias):
        if calidad_individual(b):
            estados.append('NO_VALIDA')
        elif i >= UMBRAL_ANOMALIA or d > ref['fft_distancia_tolerancia']:
            estados.append('ANOMALIA_CANDIDATA')
        elif i >= UMBRAL_REVISION:
            estados.append('REVISION')
        else:
            estados.append('COMPATIBLE')
    compatibles = estados.count('COMPATIBLE')
    votos = estados.count('ANOMALIA_CANDIDATA')
    no_validos = estados.count('NO_VALIDA')
    votos_fft = sum(e!='NO_VALIDA' and d>ref['fft_distancia_tolerancia']
                    for e,d in zip(estados,distancias))
    anormales = [b for b,e in zip(bloques,estados) if e=='ANOMALIA_CANDIDATA']
    consenso_anormal = conjunto_consistente(anormales)
    calidad = []
    if no_validos:
        calidad.append(f'{no_validos}/{len(bloques)} bloques con señal no válida')
    if compatibles == len(bloques):
        estado = 'COMPATIBLE CON REFERENCIA SANA'
    elif compatibles >= MIN_VOTOS_COMPATIBLE and votos < 2:
        estado = 'COMPATIBLE CON REFERENCIA SANA - INTERMITENCIA'
        calidad.append('resultado por mayoría; no equivale a estabilidad completa')
    elif len(consenso_anormal) >= MIN_VOTOS_ANOMALIA and compatibles == 0:
        estado = 'POSIBLE ANOMALÍA PERSISTENTE'
        calidad.append('cambio repetido en bloques con señal útil; confirmar estructuralmente')
    elif no_validos >= MIN_VOTOS_COMPATIBLE or compatibles+votos+estados.count('REVISION') < MIN_VOTOS_COMPATIBLE:
        estado = 'MEDICIÓN NO CONCLUYENTE - REVISAR SEÑAL'
    else:
        estado = 'CAMBIO MODERADO - REVISAR'
        calidad.append('bloques discrepantes o cambio sin consenso persistente')
    return dict(resultado=estado, calidad=calidad, indices=indices.tolist(),
        distancias_fft=distancias, votos_anomalia=votos, votos_fft=votos_fft,
        votos_compatibles=compatibles, votos_no_validos=no_validos, estados_bloques=estados,
        z=np.median(z_b,axis=0).tolist(), indice=float(np.median(indices)))


def tof_consistente(capturas):
    # Solo candidatos temporales; no se emplean para clasificar o localizar.
    v = np.array([c['tof_us'] for c in capturas if c.get('tof_us') is not None],dtype=float)
    if len(v)<3 or np.ptp(v)>100.0:
        return None,None,len(v)
    return float(np.median(v)),float(np.std(v,ddof=1)),len(v)


def guardar_bloques(base, datos, resultados=None):
    with open(os.path.join(base,'resumen_bloques.csv'),'w',newline='',encoding='utf-8-sig') as f:
        w=csv.writer(f)
        w.writerow(['Par','Bloque','RMS_mediana','E40_mediana','E70_mediana','CV_RMS','Concentracion_FFT','ADC_promedio','Saturacion','Indice_operativo','Distancia_FFT','Estado_bloque','Motivo'])
        for p in PARES:
            bloques = resumen_bloques(datos[p])
            for i,b in enumerate(bloques):
                r= (resultados or {}).get(p,{})
                w.writerow([p,b['bloque'],b['rms_ac'],b['energia_40'],b['energia_70'],b['rms_cv'],b['concentracion'],b['promedio_adc'],b['saturacion'],(r.get('indices') or ['']*len(bloques))[i],(r.get('distancias_fft') or ['']*len(bloques))[i],
                    (r.get('estados_bloques') or ['']*len(bloques))[i] if resultados else
                    ('CONSENSO' if b['bloque'] in referenciaSana[p]['bloques_consenso'] else 'EXCLUIDO_DEL_MODELO'),
                    '; '.join(calidad_individual(b)) if resultados else referenciaSana[p]['detalle_bloques'][i]['motivo_exclusion']])


# ============================================================
# V2.6: control de adquisición independiente de la clasificación
# ============================================================
def programar_proceso(ms, funcion):
    """Ignora callbacks de procesos cancelados o sustituidos."""
    generacion = generacionProceso
    def ejecutar():
        if not cerrandoPrograma and modoProceso is not None and generacion == generacionProceso:
            try:
                funcion()
            except Exception as e:
                cancelar_proceso(f"Error en proceso automático: {e}")
    ventana.after(ms, ejecutar)


def registrar_grupo(etapa, capturas, decision, razones):
    if not capturas:
        return
    b = resumen_grupo(capturas, bloqueActual)
    registroAdquisicion.append({
        'id': len(registroAdquisicion)+1, 'par': parActual, 'bloque': bloqueActual,
        'intento': intentoActual, 'etapa': etapa, 'decision': decision,
        'motivos': list(razones), 'fecha': datetime.now().isoformat(timespec='milliseconds'),
        'resumen': {k:v for k,v in b.items() if k != 'fft'},
        'capturas': list(capturas)})


def resumen_control_par(par):
    eventos = [e for e in registroAdquisicion if e['par'] == par]
    reintentos = sum(e['decision'] == 'REINTENTAR' for e in eventos)
    agotados = sum(e['decision'] == 'FINAL_NO_VALIDO' for e in eventos)
    sondeos_agotados = sum(e['decision'] == 'SONDEO_AGOTADO' for e in eventos)
    bloques_reintentados = len({e['bloque'] for e in eventos if e['decision']=='REINTENTAR'})
    return dict(reintentos=reintentos, bloques_reintentados=bloques_reintentados,
                bloques_agotados=agotados, sondeos_agotados=sondeos_agotados,
                capturas_sondeo=sum(len(e['capturas']) for e in eventos if e['etapa']=='sondeo'),
                capturas_bloques_rechazados=sum(len(e['capturas']) for e in eventos if e['etapa']=='bloque' and e['decision']=='REINTENTAR'))


def guardar_control_adquisicion(base, estado="COMPLETO"):
    """Conserva también sondeos, intentos fallidos y bloques reemplazados."""
    os.makedirs(base, exist_ok=True)
    meta = dict(metadatosProceso)
    meta.update(estado=estado, protocolo=PROTOCOLO_ADQUISICION,
                protocolo_diagnostico=PROTOCOLO_DIAGNOSTICO,
                protocolo_presentacion=PROTOCOLO_PRESENTACION,
                criterio_presentacion="Cambio moderado se muestra como compatible provisional; resultado técnico y votos sin cambios.",
                criterios_diagnostico=dict(umbral_revision=UMBRAL_REVISION, umbral_anomalia=UMBRAL_ANOMALIA,
                    min_votos_compatible=MIN_VOTOS_COMPATIBLE, min_votos_anomalia=MIN_VOTOS_ANOMALIA,
                    max_votos_anomalia_compatible=1),
                sondeos_por_intento=SONDEOS_POR_INTENTO,
                max_reintentos_por_bloque=MAX_REINTENTOS_BLOQUE,
                criterios_calidad=dict(rms_min=MIN_RMS_ADC, concentracion_min=MIN_CONCENTRACION_FFT,
                    cv_rms_max=MAX_CV_RMS_BLOQUE, saturacion_max=0.001),
                pares={str(p):resumen_control_par(p) for p in PARES},
                advertencia="No se comparan los sondeos con la referencia sana. Una pérdida de señal persistente no distingue daño de adquisición deficiente.",
                frecuencia_muestreo_nominal=FRECUENCIA_MUESTREO)
    with open(os.path.join(base,'control_adquisicion.json'),'w',encoding='utf-8') as f:
        json.dump(meta,f,ensure_ascii=False,indent=2)
    arrays = {}
    with open(os.path.join(base,'control_intentos.csv'),'w',newline='',encoding='utf-8-sig') as f, \
         open(os.path.join(base,'control_capturas.csv'),'w',newline='',encoding='utf-8-sig') as fc:
        w, wc = csv.writer(f), csv.writer(fc)
        w.writerow(['ID','Fecha','Par','Bloque','Intento','Etapa','Decision','Motivo','N','RMS_mediana','E40_mediana','E70_mediana','CV_RMS','Concentracion_FFT','ADC_promedio','Saturacion','Clave_NPZ'])
        wc.writerow(['ID','Par','Bloque','Intento','Etapa','Decision','Captura','RMS_AC','E38_42','E70_73','ADC_promedio','PicoPico','Frecuencia_dominante_Hz','Clave_NPZ','Fila_NPZ'])
        for e in registroAdquisicion:
            k = f"grupo_{e['id']:04d}"
            b = e['resumen']; caps = e['capturas']
            arrays[k] = np.vstack([c['muestras'] for c in caps]).astype(np.int16)
            w.writerow([e['id'],e['fecha'],e['par'],e['bloque'],e['intento'],e['etapa'],e['decision'], '; '.join(e['motivos']),len(caps),b['rms_ac'],b['energia_40'],b['energia_70'],b['rms_cv'],b['concentracion'],b['promedio_adc'],b['saturacion'],k])
            for i,c in enumerate(caps):
                wc.writerow([e['id'],e['par'],e['bloque'],e['intento'],e['etapa'],e['decision'],i+1,c['rms_ac'],c['energia_40'],c['energia_70'],c['promedio'],c['pico_pico'],c['frecuencia_dominante'],k,i])
    # También conserva las T completas disponibles al finalizar/cancelar.
    for p in PARES:
        if capturasTemporalesProceso[p]:
            arrays[f'P{p}_T'] = np.vstack([c['muestras'] for c in capturasTemporalesProceso[p]]).astype(np.int16)
    np.savez_compressed(os.path.join(base,'control_muestras_adc.npz'), **arrays)
    return base


def archivar_control_automatico(estado):
    if idProceso is None or not registroAdquisicion:
        return None
    base = os.path.join(DIRECTORIO_APLICACION,'diagnosticos_adquisicion',idProceso)
    try:
        guardar_control_adquisicion(base, estado)
        print('Auditoría V2.6:',base)
        return base
    except Exception as e:
        print('No se pudo guardar auditoría:',e)
        messagebox.showwarning('Auditoría de adquisición',f'No se pudo guardar el registro automático:\n{e}')
        return None


def registrar_parcial():
    # Solo grupos en curso; los grupos cerrados se registran al tomar su decisión.
    if etapaProceso == 'sondeo' and capturasSondeo:
        registrar_grupo('sondeo',capturasSondeo,'INTERRUMPIDO',['Proceso interrumpido'])
        capturasSondeo.clear()
    if etapaProceso == 'normal' and capturasIntento:
        registrar_grupo('bloque',capturasIntento,'INTERRUMPIDO',['Proceso interrumpido'])
        capturasIntento.clear()


def reintentar_bloque():
    global intentoActual, etapaProceso, capturasSondeo, capturasIntento
    if intentoActual >= 1+MAX_REINTENTOS_BLOQUE:
        raise RuntimeError('Se excedió el límite de reintentos')
    try:
        escribir_serial(b'S')
        escribir_serial(b'0')
    except Exception as e:
        cancelar_proceso(str(e)); return
    intentoActual += 1
    capturasSondeo = []
    capturasIntento = []
    etapaProceso = 'reintento'
    labelProceso.config(text=f"P{parActual}, bloque {bloqueActual}: reintentando selección ({intentoActual}/{1+MAX_REINTENTOS_BLOQUE})", fg="#b45309")
    actualizar_estado('Señal de calidad insuficiente; se conservó el intento anterior.', '#b45309')
    progreso_actual()
    p = parActual
    programar_proceso(ESPERA_RESELECCION_MS, lambda: seleccionar_par_automatico(p,reintento=True))


def z_seguro(valor, media_ref, std_ref):
    if std_ref is None or std_ref <= 1e-12:
        std_ref = max(abs(media_ref) * 1e-6, 1e-9)
    return abs(valor - media_ref) / std_ref


# ============================================================
# GRÁFICAS
# ============================================================

def actualizar_graficas_par(par, capturas, modo):
    if not capturas:
        return

    ultima = capturas[-1]
    muestras = np.asarray(ultima["muestras"], dtype=float)
    tiempo_ms = np.arange(len(muestras)) / FRECUENCIA_MUESTREO * 1000.0

    linea_t = lineasTiempo[par]
    linea_t.set_data(tiempo_ms, muestras)
    eje_t = ejesTiempo[par]
    eje_t.set_xlim(0, max(5.12, tiempo_ms[-1] if len(tiempo_ms) else 5.12))
    ymin = float(np.min(muestras))
    ymax = float(np.max(muestras))
    margen = max(20.0, (ymax - ymin) * 0.10)
    eje_t.set_ylim(ymin - margen, ymax + margen)
    eje_t.set_title(f"P{par} E{par}→R{par} - última captura ({modo})")

    espectros = np.vstack([c["magnitud_fft"] for c in capturas])
    espectro_prom = np.mean(espectros, axis=0)
    frecuencias = capturas[0]["frecuencias_khz"]

    lineasFFTActual[par].set_data(frecuencias, espectro_prom)
    eje_f = ejesFFT[par]
    eje_f.set_xlim(0, FRECUENCIA_MUESTREO / 2000.0)

    # Si existe referencia sana, se superpone en la inspección.
    if modo == "inspección" and par in fftReferencia:
        lineasFFTReferencia[par].set_data(
            frecuenciasReferencia[par],
            fftReferencia[par]
        )
        lineasFFTReferencia[par].set_visible(True)
    else:
        lineasFFTReferencia[par].set_visible(False)

    maximo = float(np.max(espectro_prom)) if len(espectro_prom) else 1.0
    if par in fftReferencia and modo == "inspección":
        maximo = max(maximo, float(np.max(fftReferencia[par])))
    if maximo <= 0:
        maximo = 1.0
    eje_f.set_ylim(0, maximo * 1.12)
    eje_f.set_title(f"P{par} - FFT promedio ({len(capturas)} C)")
    eje_f.legend(loc="upper right", fontsize=8)

    canvasTiempo.draw_idle()
    canvasFFT.draw_idle()



def actualizar_grafica_tof(par, capturas, modo):
    if not capturas:
        return

    matriz = np.vstack([np.asarray(c["muestras"], dtype=float) for c in capturas])
    promedio = np.mean(matriz, axis=0)
    tiempo_ms = np.arange(ADC_BUFFER_SIZE) / FRECUENCIA_MUESTREO * 1000.0

    lineasToFActual[par].set_data(tiempo_ms, promedio)
    eje = ejesToF[par]
    eje.set_xlim(0, tiempo_ms[-1] if len(tiempo_ms) else 5.12)

    maximos = [float(np.max(promedio))]
    minimos = [float(np.min(promedio))]

    if modo == "inspección" and par in ondaTemporalReferencia:
        ref = np.asarray(ondaTemporalReferencia[par], dtype=float)
        lineasToFReferencia[par].set_data(tiempo_ms[:len(ref)], ref)
        lineasToFReferencia[par].set_visible(True)
        maximos.append(float(np.max(ref)))
        minimos.append(float(np.min(ref)))
    else:
        lineasToFReferencia[par].set_visible(False)

    validos = [c["tof_us"] for c in capturas if c.get("tof_us") is not None]
    tof_media, _, _ = tof_consistente(capturas)
    if tof_media is not None:
        x_marca = (T0_RAFAGA_US + tof_media) / 1000.0
        lineasToFMarca[par].set_xdata([x_marca, x_marca])
        lineasToFMarca[par].set_visible(True)
        titulo = f"P{par} - retardo candidato {tof_media:.1f} us ({len(validos)}/{len(capturas)})"
    else:
        lineasToFMarca[par].set_visible(False)
        titulo = f"P{par} - retardo no confirmado ({len(validos)}/{len(capturas)} candidatos)"

    ymin, ymax = min(minimos), max(maximos)
    margen = max(20.0, (ymax - ymin) * 0.12)
    eje.set_ylim(ymin - margen, ymax + margen)
    eje.set_title(titulo)
    eje.legend(loc="upper right", fontsize=8)
    canvasToF.draw_idle()


def limpiar_graficas_actuales():
    for p in PARES:
        lineasTiempo[p].set_data([], [])
        lineasFFTActual[p].set_data([], [])
        if p in fftReferencia:
            lineasFFTReferencia[p].set_data(
                frecuenciasReferencia[p], fftReferencia[p]
            )
        else:
            lineasFFTReferencia[p].set_data([], [])
        lineasFFTReferencia[p].set_visible(False)
        ejesTiempo[p].set_xlim(0, 5.12)
        ejesTiempo[p].set_ylim(0, 4095)
        ejesFFT[p].set_xlim(0, 100)
        ejesFFT[p].set_ylim(0, 1)
    for p in PARES:
        lineasToFActual[p].set_data([], [])
        if p in ondaTemporalReferencia:
            ref = np.asarray(ondaTemporalReferencia[p], dtype=float)
            t = np.arange(len(ref)) / FRECUENCIA_MUESTREO * 1000.0
            lineasToFReferencia[p].set_data(t, ref)
        else:
            lineasToFReferencia[p].set_data([], [])
        lineasToFReferencia[p].set_visible(False)
        lineasToFMarca[p].set_visible(False)
        ejesToF[p].set_xlim(0, 5.12)
        ejesToF[p].set_ylim(0, 4095)
    canvasTiempo.draw_idle()
    canvasFFT.draw_idle()
    canvasToF.draw_idle()


# ============================================================
# REFERENCIA PERSISTENTE
# ============================================================

def guardar_referencia_persistente():
    if referenciaSana is None or any(p not in referenciaSana for p in PARES):
        raise RuntimeError("La referencia no contiene los cuatro pares")

    contenido = {
        "version": VERSION_REFERENCIA,
        "protocolo_adquisicion": PROTOCOLO_ADQUISICION,
        "protocolo_diagnostico": PROTOCOLO_DIAGNOSTICO,
        "id_adquisicion": idProceso,
        "fecha": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
        "frecuencia_muestreo": FRECUENCIA_MUESTREO,
        "capturas_por_par": CAPTURAS_CALIBRACION * BLOQUES_REFERENCIA,
        "bloques_referencia": BLOQUES_REFERENCIA,
        "criterios_operativos": {"piso_rms_rel": PISO_RMS_REL,"piso_energia_rel":PISO_ENERGIA_REL,
            "piso_energia_abs":PISO_ENERGIA_ABS,"piso_distancia_fft":PISO_DISTANCIA_FFT,
            "max_relacion_rms_bloques":MAX_RELACION_RMS_BLOQUES,"min_similitud_bloques":MIN_SIMILITUD_BLOQUES,
            "min_rms_adc":MIN_RMS_ADC,"min_concentracion_fft":MIN_CONCENTRACION_FFT,
            "max_cv_rms_bloque":MAX_CV_RMS_BLOQUE,"min_bloques_ref_consenso":MIN_BLOQUES_REF_CONSENSO,"min_votos_compatible":MIN_VOTOS_COMPATIBLE,"min_votos_anomalia":MIN_VOTOS_ANOMALIA,"umbrales_indice":[UMBRAL_REVISION,UMBRAL_ANOMALIA]},
        "capturas_temporales_por_par": CAPTURAS_TEMPORALES,
        "t0_rafaga_us": T0_RAFAGA_US,
        "duracion_rafaga_us": DURACION_RAFAGA_US,
        "pares": {}
    }

    for p in PARES:
        contenido["pares"][str(p)] = referenciaSana[p]

    with open(ARCHIVO_REFERENCIA_JSON, "w", encoding="utf-8") as f:
        json.dump(contenido, f, indent=2, ensure_ascii=False)

    arrays = {}
    for p in PARES:
        arrays[f"P{p}_fft_promedio"] = np.asarray(fftReferencia[p], dtype=float)
        arrays[f"P{p}_frecuencias_khz"] = np.asarray(frecuenciasReferencia[p], dtype=float)
        arrays[f"P{p}_muestras"] = np.vstack(
            [c["muestras"] for c in capturasProceso[p]]
        ).astype(np.int16)
        arrays[f"P{p}_temporal_muestras"] = np.vstack(
            [c["muestras"] for c in capturasTemporalesProceso[p]]
        ).astype(np.int16)
        arrays[f"P{p}_temporal_promedio"] = np.mean(
            np.vstack([c["muestras"] for c in capturasTemporalesProceso[p]]), axis=0
        ).astype(np.float32)
    np.savez_compressed(ARCHIVO_REFERENCIA_NPZ, **arrays)
    if os.path.exists(MARCADOR_REFERENCIA_INVALIDA):
        os.remove(MARCADOR_REFERENCIA_INVALIDA)


def guardar_referencia_legible(aceptada=True):
    """
    Crea un archivo documental completo de la referencia sana recién adquirida.

    Se conserva el JSON/NPZ persistente usado internamente por la interfaz y,
    adicionalmente, se genera una carpeta con:
      - resumen_referencia.csv
      - 4 CSV (uno por par) con métricas + 1024 muestras de las 12 capturas
      - 4_capturas_temporales.png
      - 4_espectros_fft.png
      - copias del JSON y NPZ persistentes

    La carpeta se crea automáticamente junto al programa, dentro de
    "referencias_sanas", para no interrumpir el proceso de 48 capturas.
    """
    if referenciaSana is None or any(p not in referenciaSana for p in PARES):
        raise RuntimeError("No existe una referencia sana completa para exportar")

    for p in PARES:
        if len(capturasProceso.get(p, [])) != CAPTURAS_CALIBRACION * BLOQUES_REFERENCIA:
            raise RuntimeError(f"P{p} no contiene las 60 capturas continuas de referencia")
        if len(capturasTemporalesProceso.get(p, [])) != CAPTURAS_TEMPORALES:
            raise RuntimeError(f"P{p} no contiene las {CAPTURAS_TEMPORALES} capturas temporales de referencia")

    sello = datetime.now().strftime("%Y%m%d_%H%M%S")
    raiz = os.path.join(DIRECTORIO_APLICACION, "referencias_sanas")
    base = os.path.join(raiz, f"referencia_robusta_{'aceptada' if aceptada else 'rechazada'}_{sello}")
    os.makedirs(base, exist_ok=True)

    # --------------------------------------------------------
    # Resumen estadístico por par
    # --------------------------------------------------------
    archivo_resumen = os.path.join(base, "resumen_referencia.csv")
    with open(archivo_resumen, "w", newline="", encoding="utf-8-sig") as f:
        w = csv.writer(f)
        w.writerow([
            "Par", "Emisor", "Receptor", "N_capturas",
            "RMS_AC_mediana_bloques", "RMS_AC_std_entre_bloques",
            "E38_42_mediana_bloques", "E38_42_std_entre_bloques",
            "E70_73_mediana_bloques", "E70_73_std_entre_bloques",
            "ToF_us_mediana_consistente", "ToF_us_std", "ToF_candidatas",
            "Fecha_referencia", "Bloques", "Escala_RMS", "Escala_E40", "Escala_E70", "Calidad", "Bloques_consenso", "Bloques_excluidos", "Calidad_todos_bloques"
        ])
        for p in PARES:
            r = referenciaSana[p]
            w.writerow([
                p, f"E{p}", f"R{p}", r["n"],
                r["rms_ac_media"], r["rms_ac_std"],
                r["energia_40_media"], r["energia_40_std"],
                r["energia_70_media"], r["energia_70_std"],
                r.get("tof_us_media"), r.get("tof_us_std"), r.get("tof_validas", 0),
                r.get("fecha", ""), r["bloques"], r["rms_ac_escala"], r["energia_40_escala"], r["energia_70_escala"], "; ".join(r["calidad"]), r["bloques_consenso"], r["bloques_excluidos"], "; ".join(r["calidad_conjunto_completo"])
            ])

    # --------------------------------------------------------
    # Un CSV por par: métricas de cada captura + muestras ADC
    # --------------------------------------------------------
    for p in PARES:
        archivo = os.path.join(base, f"P{p}_E{p}_R{p}_{len(capturasProceso[p])}_capturas.csv")
        capturas = capturasProceso[p]

        with open(archivo, "w", newline="", encoding="utf-8-sig") as f:
            w = csv.writer(f)
            w.writerow(["Tipo", "REFERENCIA SANA ACEPTADA" if aceptada else "REFERENCIA SANA RECHAZADA"])
            w.writerow(["Par", p, "Emisor", f"E{p}", "Receptor", f"R{p}"])
            w.writerow(["Frecuencia_muestreo_Hz", FRECUENCIA_MUESTREO])
            w.writerow(["Muestras_por_captura", ADC_BUFFER_SIZE])
            w.writerow([])

            w.writerow([
                "Captura", "Bloque",
                "Minimo_ADC", "Maximo_ADC", "Promedio_ADC",
                "PicoPico_ADC", "Desviacion_ADC",
                "RMS_Total", "RMS_AC",
                "Amplitud_40k",
                "Pico_38_42", "Frecuencia_pico_38_42_Hz", "E38_42",
                "Pico_70_73", "Frecuencia_pico_70_73_Hz", "E70_73",
                "Frecuencia_dominante_Hz", "Amplitud_dominante"
            ])

            for i, c in enumerate(capturas, 1):
                w.writerow([
                    i, (i-1)//12+1,
                    c["minimo"], c["maximo"], c["promedio"],
                    c["pico_pico"], c["desviacion"],
                    c["rms"], c["rms_ac"],
                    c["amplitud_40k"],
                    c["pico_40"], c["frecuencia_pico_40"], c["energia_40"],
                    c["pico_70"], c["frecuencia_pico_70"], c["energia_70"],
                    c["frecuencia_dominante"], c["amplitud_dominante"]
                ])

            w.writerow([])
            w.writerow(["MUESTRAS ADC CRUDAS - TODOS LOS BLOQUES"])
            cabecera = ["Muestra"] + [f"C{i}" for i in range(1, len(capturas) + 1)]
            w.writerow(cabecera)

            matriz = np.vstack([c["muestras"] for c in capturas])
            for idx in range(ADC_BUFFER_SIZE):
                w.writerow([idx] + [int(matriz[c, idx]) for c in range(len(capturas))])

            # Capturas temporales T del mismo par
            temporales = capturasTemporalesProceso[p]
            w.writerow([])
            w.writerow(["CAPTURAS TEMPORALES T / ToF"])
            w.writerow(["Captura_T", "ToF_us", "Tiempo_llegada_us", "Pico_envolvente", "Tiempo_pico_us", "Umbral_envolvente"])
            for i, c in enumerate(temporales, 1):
                w.writerow([i, c.get("tof_us"), c.get("tiempo_llegada_us"), c.get("pico_envolvente"), c.get("tiempo_pico_us"), c.get("umbral_env")])
            w.writerow([])
            cab_t = ["Muestra_T"] + [f"T{i}" for i in range(1, CAPTURAS_TEMPORALES + 1)]
            w.writerow(cab_t)
            matriz_t = np.vstack([c["muestras"] for c in temporales])
            for idx in range(ADC_BUFFER_SIZE):
                w.writerow([idx] + [int(matriz_t[c, idx]) for c in range(CAPTURAS_TEMPORALES)])

    # --------------------------------------------------------
    # Gráficas de la referencia sana recién adquirida
    # --------------------------------------------------------
    figuraTiempo.savefig(
        os.path.join(base, "4_capturas_temporales.png"),
        dpi=220, bbox_inches="tight"
    )
    figuraFFT.savefig(
        os.path.join(base, "4_espectros_fft.png"),
        dpi=220, bbox_inches="tight"
    )
    figuraToF.savefig(
        os.path.join(base, "4_respuestas_temporales_tof.png"),
        dpi=220, bbox_inches="tight"
    )

    # --------------------------------------------------------
    # Copias autocontenidas de los archivos usados por la app
    # --------------------------------------------------------
    import shutil
    guardar_bloques(base,capturasProceso)
    guardar_control_adquisicion(base, "REFERENCIA_ACEPTADA" if aceptada else "REFERENCIA_RECHAZADA")
    with open(os.path.join(base,"modelo_candidato.json"),"w",encoding="utf-8") as f:
        json.dump({"aceptada":aceptada,"pares":referenciaSana},f,ensure_ascii=False,indent=2)
    if aceptada and os.path.exists(ARCHIVO_REFERENCIA_JSON):
        shutil.copy2(ARCHIVO_REFERENCIA_JSON, os.path.join(base, os.path.basename(ARCHIVO_REFERENCIA_JSON)))
    if aceptada and os.path.exists(ARCHIVO_REFERENCIA_NPZ):
        shutil.copy2(ARCHIVO_REFERENCIA_NPZ, os.path.join(base, os.path.basename(ARCHIVO_REFERENCIA_NPZ)))

    return base


def cargar_referencia_persistente():
    global referenciaSana, fftReferencia, frecuenciasReferencia, ondaTemporalReferencia, referenciaOrigen

    if os.path.exists(MARCADOR_REFERENCIA_INVALIDA) or not os.path.exists(ARCHIVO_REFERENCIA_JSON):
        labelReferencia.config(
            text="Referencia: no calibrada o no validada",
            fg="#b91c1c"
        )
        botonInspeccionar.config(state="disabled")
        return False

    try:
        with open(ARCHIVO_REFERENCIA_JSON, "r", encoding="utf-8") as f:
            contenido = json.load(f)

        if contenido.get("version") != VERSION_REFERENCIA:
            raise ValueError("La referencia guardada pertenece a otra versión")
        if int(contenido.get("capturas_por_par", 0)) != CAPTURAS_CALIBRACION * BLOQUES_REFERENCIA:
            raise ValueError("Número de capturas continuas incompatible")
        if int(contenido.get("capturas_temporales_por_par", 0)) != CAPTURAS_TEMPORALES:
            raise ValueError("Número de capturas temporales incompatible")

        ref = {}
        for p in PARES:
            datos = contenido.get("pares", {}).get(str(p))
            if not datos or datos.get("calidad") or datos.get("bloques") != BLOQUES_REFERENCIA or datos.get("n_bloques_consenso",0) < MIN_BLOQUES_REF_CONSENSO:
                raise ValueError(f"Falta la referencia del par P{p}")
            ref[p] = datos

        referenciaSana = ref
        fftReferencia = {}
        frecuenciasReferencia = {}
        ondaTemporalReferencia = {}

        if os.path.exists(ARCHIVO_REFERENCIA_NPZ):
            with np.load(ARCHIVO_REFERENCIA_NPZ) as npz:
                for p in PARES:
                    k_fft = f"P{p}_fft_promedio"
                    k_f = f"P{p}_frecuencias_khz"
                    if k_fft in npz and k_f in npz:
                        fftReferencia[p] = np.asarray(npz[k_fft], dtype=float)
                        frecuenciasReferencia[p] = np.asarray(npz[k_f], dtype=float)
                    k_t = f"P{p}_temporal_promedio"
                    if k_t in npz:
                        ondaTemporalReferencia[p] = np.asarray(npz[k_t], dtype=float)

        fecha = contenido.get("fecha", "desconocida")
        referenciaOrigen = {"fecha":fecha,"protocolo":contenido.get("protocolo_adquisicion","V2.5_sin_sondeos"),"id":contenido.get("id_adquisicion"),"origen":contenido.get("origen")}
        labelReferencia.config(
            text=f"Referencia cargada: {fecha} | {referenciaOrigen['protocolo']}",
            fg="#15803d"
        )
        botonInspeccionar.config(state="normal")
        actualizar_tabla_referencia()
        return True

    except Exception as e:
        referenciaSana = None
        fftReferencia = {}
        frecuenciasReferencia = {}
        ondaTemporalReferencia = {}
        labelReferencia.config(
            text=f"Referencia no utilizable: {e}",
            fg="red"
        )
        botonInspeccionar.config(state="disabled")
        return False


def actualizar_tabla_referencia():
    if referenciaSana is None:
        return
    for p in PARES:
        r = referenciaSana[p]
        labelsResultado[p]["rms"].config(
            text=f"Ref RMS {r['rms_ac_media']:.3f} | escala {r['rms_ac_escala']:.3f}"
        )
        labelsResultado[p]["e40"].config(
            text=f"Ref E40 {r['energia_40_media']:.3f}"
        )
        tof_ref = r.get("tof_us_media")
        labelsResultado[p]["tof"].config(
            text=(f"Ref ToF {tof_ref:.1f} us" if tof_ref is not None else "Ref ToF: ----")
        )
        labelsResultado[p]["posicion"].config(text="Posición: pendiente calib.")
        labelsResultado[p]["indice"].config(text="Índice: ----")
        labelsResultado[p]["resultado"].config(
            text=f"Referencia: {r['n_bloques_consenso']}/{BLOQUES_REFERENCIA} bloques en consenso", fg="#15803d"
        )


# ============================================================
# CONTROL MANUAL DE PARES
# ============================================================

def seleccionar_par_manual(par):
    global parSeleccionadoManual, parActual
    if modoProceso is not None or esperandoCaptura or capturando:
        return
    try:
        escribir_serial(str(par).encode("ascii"))
        botonGuardarInspeccion.config(state="disabled")
        parSeleccionadoManual = par
        parActual = par
        resetear_focos()
        marcar_foco_seleccionado(par)
        actualizar_estado(f"Par manual seleccionado: P{par} E{par}→R{par}", "#b45309")
    except Exception as e:
        actualizar_estado(f"Error al seleccionar P{par}: {e}", "red")


def apagar_pares_manual():
    global parSeleccionadoManual, parActual
    if modoProceso is not None or esperandoCaptura or capturando:
        return
    try:
        escribir_serial(b'0')
        parSeleccionadoManual = 0
        parActual = 0
        resetear_focos()
        actualizar_estado("Emisores apagados", "#6b7280")
    except Exception as e:
        actualizar_estado(f"Error: {e}", "red")


# ============================================================
# MÁQUINA DE ESTADOS: REFERENCIA / INSPECCIÓN
# ============================================================

def iniciar_referencia_sana():
    iniciar_proceso("referencia")


def iniciar_inspeccion():
    if referenciaSana is None or any(p not in referenciaSana for p in PARES):
        messagebox.showwarning(
            "Referencia sana",
            "Primero realiza la referencia sana de los cuatro pares."
        )
        return
    iniciar_proceso("inspeccion")


def iniciar_proceso(modo):
    global modoProceso, parActual, etapaProceso, capturasProceso, referenciaSana
    global capturasTemporalesProceso, resultadoInspeccion
    global esperandoCaptura, capturando, dentroBloque, bufferSerial
    global tipoCapturaEsperada, tipoBloqueActual, bloqueActual
    global intentoActual, capturasSondeo, capturasIntento, registroAdquisicion
    global generacionProceso, idProceso, metadatosProceso

    if puertoSerie is None or not puertoSerie.is_open:
        messagebox.showwarning("Conexión", "Primero conecta el puerto COM")
        return
    if modoProceso is not None:
        messagebox.showinfo("Proceso en curso", "Ya existe un proceso automático en ejecución")
        return

    if esperandoCaptura or capturando:
        messagebox.showwarning("Captura", "Espera a que termine la captura manual.")
        return
    modoProceso = modo
    generacionProceso += 1
    idProceso = f"{modo}_{datetime.now().strftime('%Y%m%d_%H%M%S_%f')}"
    metadatosProceso = dict(id=idProceso, modo=modo, inicio=datetime.now().isoformat(),
        condicion="Cobre Sano" if modo == "referencia" else comboCondicion.get(),
        repeticion=comboRepeticion.get(), referencia_utilizada=dict(referenciaOrigen) if modo=="inspeccion" else None)
    intentoActual = 1
    capturasSondeo = []
    capturasIntento = []
    registroAdquisicion = []
    bloqueActual = 1
    botonGuardarInspeccion.config(state="disabled")
    parActual = 1
    etapaProceso = "normal"
    capturasProceso = {p: [] for p in PARES}
    capturasTemporalesProceso = {p: [] for p in PARES}
    resultadoInspeccion = {}
    esperandoCaptura = False
    capturando = False
    dentroBloque = False
    tipoCapturaEsperada = None
    tipoBloqueActual = None
    datosCaptura.clear()

    resetear_focos()
    limpiar_graficas_actuales()
    limpiar_resultados_inspeccion()

    botonCalibrar.config(state="disabled")
    botonInspeccionar.config(state="disabled")
    botonCancelarProceso.config(state="normal")
    deshabilitar_controles_manuales(True)

    texto_modo = "REFERENCIA SANA" if modo == "referencia" else "INSPECCIÓN"
    if modo == "referencia":
        try:
            with open(MARCADOR_REFERENCIA_INVALIDA,"w",encoding="utf-8") as f:
                f.write("Calibración nueva aún no validada")
        except OSError as e:
            cancelar_proceso(f"No se pudo registrar la calibración: {e}")
            return
        referenciaSana = None
        labelReferencia.config(text="Referencia: calibración en curso",fg="#b45309")
        comboCondicion.set("Cobre Sano")
    labelProceso.config(text=f"{texto_modo}: iniciando P1 E1→R1", fg="#b45309")
    progreso_actual()
    actualizar_estado("Preparando secuencia automática", "#b45309")

    try:
        escribir_serial(b'S')
        escribir_serial(b'0')
        puertoSerie.reset_input_buffer()
        bufferSerial = b""
    except Exception as e:
        cancelar_proceso(f"No se pudo iniciar: {e}")
        return

    programar_proceso(500, lambda: seleccionar_par_automatico(1))


def seleccionar_par_automatico(par, reintento=False):
    global parActual, etapaProceso, intentoActual, capturasSondeo, capturasIntento
    if modoProceso is None:
        return
    parActual = par
    if not reintento:
        intentoActual = 1
    capturasSondeo = []
    capturasIntento = []
    etapaProceso = "sondeo"
    try:
        escribir_serial(str(par).encode("ascii"))
        marcar_foco_seleccionado(par)
        texto_modo = "REFERENCIA" if modoProceso == "referencia" else "INSPECCIÓN"
        labelProceso.config(text=f"{texto_modo}: P{par} - estabilizando (intento {intentoActual}/{1+MAX_REINTENTOS_BLOQUE})",fg="#b45309")
        actualizar_estado(f"P{par} seleccionado. Esperando estabilización antes del sondeo", "#b45309")
        progreso_actual()
        programar_proceso(ESPERA_ESTABILIZACION_PAR_MS, preparar_siguiente_captura)
    except Exception as e:
        cancelar_proceso(str(e))


def preparar_siguiente_captura():
    if modoProceso is None or etapaProceso not in ("sondeo", "normal"):
        return
    if esperandoCaptura or capturando:
        programar_proceso(100, preparar_siguiente_captura)
        return
    try:
        escribir_serial(b'S')
        programar_proceso(ESPERA_TRAS_STOP_MS, enviar_comando_captura)
    except Exception as e:
        cancelar_proceso(str(e))


def enviar_comando_captura():
    global esperandoCaptura, dentroBloque, bufferSerial, tipoCapturaEsperada, limiteCaptura
    if modoProceso is None or etapaProceso not in ("sondeo", "normal"):
        return
    if esperandoCaptura or capturando:
        programar_proceso(100, enviar_comando_captura)
        return
    try:
        puertoSerie.reset_input_buffer()
        bufferSerial = b""
        datosCaptura.clear()
        esperandoCaptura = True
        limiteCaptura = time.monotonic() + TIMEOUT_CAPTURA_S
        dentroBloque = False
        tipoCapturaEsperada = "normal"
        detalle = (f"sondeo {len(capturasSondeo)+1}/{SONDEOS_POR_INTENTO}" if etapaProceso=='sondeo'
                   else f"captura C {len(capturasIntento)+1}/{CAPTURAS_INSPECCION}")
        labelProceso.config(text=f"P{parActual} | bloque {bloqueActual} | intento {intentoActual} | {detalle}",fg="#b45309")
        progreso_actual()
        escribir_serial(b'C')
        print(f">>> P{parActual} B{bloqueActual} intento {intentoActual}: {detalle}")
    except Exception as e:
        cancelar_proceso(str(e))


def procesar_captura_automatica(caracteristicas):
    global etapaProceso, capturasSondeo, capturasIntento
    if modoProceso is None:
        return
    if caracteristicas is None or caracteristicas["cantidad"] != ADC_BUFFER_SIZE:
        cancelar_proceso(f"P{parActual}: captura C incompleta")
        return
    marcar_foco_recepcion(parActual)
    modo_grafica = "referencia" if modoProceso == "referencia" else "inspección"
    if etapaProceso == 'sondeo':
        capturasSondeo.append(caracteristicas)
        progreso_actual()
        if len(capturasSondeo) < SONDEOS_POR_INTENTO:
            programar_proceso(ESPERA_ENTRE_CAPTURAS_MS, preparar_siguiente_captura)
            return
        razones = calidad_individual(resumen_grupo(capturasSondeo,bloqueActual))
        if razones and intentoActual < 1+MAX_REINTENTOS_BLOQUE:
            registrar_grupo('sondeo',capturasSondeo,'REINTENTAR',razones)
            capturasSondeo = []
            reintentar_bloque()
            return
        # Si agotó intentos, capturar el bloque de todos modos para documentar
        # el estado observado. Nunca se elige el de mayor amplitud ni el más sano.
        registrar_grupo('sondeo',capturasSondeo,'SONDEO_AGOTADO' if razones else 'SONDEO_OK',razones)
        capturasSondeo = []
        etapaProceso = 'normal'
        actualizar_estado('Sondeos agotados; se documentará el bloque final.' if razones else 'Sondeo válido; iniciando 12 capturas C.', '#b45309' if razones else '#15803d')
        programar_proceso(ESPERA_ENTRE_CAPTURAS_MS, preparar_siguiente_captura)
        return
    if etapaProceso != 'normal':
        cancelar_proceso('Captura normal fuera de la etapa esperada')
        return
    capturasIntento.append(caracteristicas)
    # Gráficas muestran provisionalmente el intento en curso; al terminar se
    # sustituyen por los bloques finales (incluidos los finales no válidos).
    actualizar_graficas_par(parActual, capturasProceso[parActual]+capturasIntento, modo_grafica)
    progreso_actual()
    if len(capturasIntento) < CAPTURAS_INSPECCION:
        programar_proceso(ESPERA_ENTRE_CAPTURAS_MS, preparar_siguiente_captura)
        return
    razones = calidad_individual(resumen_grupo(capturasIntento,bloqueActual))
    if razones and intentoActual < 1+MAX_REINTENTOS_BLOQUE:
        registrar_grupo('bloque',capturasIntento,'REINTENTAR',razones)
        capturasIntento = []
        reintentar_bloque()
        return
    registrar_grupo('bloque',capturasIntento,'FINAL_NO_VALIDO' if razones else 'FINAL_VALIDO',razones)
    capturasProceso[parActual].extend(capturasIntento)
    capturasIntento = []
    actualizar_graficas_par(parActual,capturasProceso[parActual],modo_grafica)
    progreso_actual()
    if razones:
        actualizar_estado('Bloque final no válido; no se interpretará automáticamente como daño.', '#b45309')
    if bloqueActual < bloques_requeridos():
        marcar_foco_completo(parActual)
        finalizar_par_actual()
        return
    etapaProceso = 'temporal'
    labelProceso.config(text=f"P{parActual}: bloque C cerrado. Iniciando {CAPTURAS_TEMPORALES} capturas T...",fg="#2563eb")
    programar_proceso(ESPERA_ENTRE_CAPTURAS_MS, preparar_siguiente_temporal)


def preparar_siguiente_temporal():
    if modoProceso is None or etapaProceso != "temporal":
        return
    if esperandoCaptura or capturando:
        programar_proceso(100, preparar_siguiente_temporal)
        return
    programar_proceso(100, enviar_comando_temporal)


def enviar_comando_temporal():
    global esperandoCaptura, dentroBloque, bufferSerial, tipoCapturaEsperada, limiteCaptura
    if modoProceso is None or etapaProceso != "temporal":
        return
    if esperandoCaptura or capturando:
        programar_proceso(100, enviar_comando_temporal)
        return

    try:
        puertoSerie.reset_input_buffer()
        bufferSerial = b""
        datosCaptura.clear()
        esperandoCaptura = True
        limiteCaptura = time.monotonic() + TIMEOUT_CAPTURA_S
        dentroBloque = False
        tipoCapturaEsperada = "temporal"

        n = len(capturasTemporalesProceso[parActual]) + 1
        total_c = sum(len(v) for v in capturasProceso.values())
        total_t = sum(len(v) for v in capturasTemporalesProceso.values())
        texto_modo = "REFERENCIA" if modoProceso == "referencia" else "INSPECCIÓN"
        labelProceso.config(text=f"{texto_modo}: P{parActual} - captura T {n}/{CAPTURAS_TEMPORALES}", fg="#2563eb")
        progreso_actual()
        escribir_serial(b'T')
        print(f">>> {texto_modo} P{parActual}: solicitando T {n}/{CAPTURAS_TEMPORALES}")
    except Exception as e:
        cancelar_proceso(str(e))


def procesar_captura_temporal_automatica(caracteristicas):
    if modoProceso is None:
        return
    if caracteristicas is None or caracteristicas["cantidad"] != ADC_BUFFER_SIZE:
        labelProceso.config(text=f"P{parActual}: T incompleta; repitiendo", fg="red")
        programar_proceso(700, preparar_siguiente_temporal)
        return

    capturasTemporalesProceso[parActual].append(caracteristicas)
    actualizar_grafica_tof(
        parActual,
        capturasTemporalesProceso[parActual],
        "referencia" if modoProceso == "referencia" else "inspección"
    )

    n = len(capturasTemporalesProceso[parActual])
    total_c = sum(len(v) for v in capturasProceso.values())
    total_t = sum(len(v) for v in capturasTemporalesProceso.values())
    tof_txt = "----" if caracteristicas.get("tof_us") is None else f"{caracteristicas['tof_us']:.1f} us"
    progreso_actual()
    print(f">>> P{parActual} T {n}/{CAPTURAS_TEMPORALES} aceptada | ToF={tof_txt}")

    if n < CAPTURAS_TEMPORALES:
        programar_proceso(ESPERA_ENTRE_CAPTURAS_MS, preparar_siguiente_temporal)
        return

    marcar_foco_completo(parActual)
    finalizar_par_actual()


def finalizar_par_actual():
    global parActual, bloqueActual
    if modoProceso is None:
        return

    texto_modo = "REFERENCIA" if modoProceso == "referencia" else "INSPECCIÓN"
    labelProceso.config(
        text=f"{texto_modo}: bloque {bloqueActual}, P{parActual} completado",
        fg="#15803d"
    )
    try:
        escribir_serial(b'S')
        escribir_serial(b'0')
    except Exception as e:
        cancelar_proceso(str(e))
        return

    if parActual < 4:
        siguiente = parActual + 1
        actualizar_estado(
            f"P{parActual} completado. Esperando {ESPERA_ENTRE_PARES_MS/1000:.0f} s antes de P{siguiente}",
            "#2563eb"
        )
        programar_proceso(ESPERA_ENTRE_PARES_MS, lambda p=siguiente: seleccionar_par_automatico(p))
    elif bloqueActual < bloques_requeridos():
        bloqueActual += 1
        resetear_focos()
        actualizar_estado(f"Preparando bloque independiente {bloqueActual}", "#2563eb")
        programar_proceso(ESPERA_ENTRE_PARES_MS, lambda: seleccionar_par_automatico(1))
    else:
        programar_proceso(300, finalizar_proceso)


def finalizar_proceso():
    global modoProceso, referenciaSana, fftReferencia, frecuenciasReferencia, ondaTemporalReferencia, parActual, referenciaOrigen
    modo_terminado = modoProceso
    if modo_terminado is None:
        return

    try:
        escribir_serial(b'S')
        escribir_serial(b'0')
    except Exception:
        pass

    if modo_terminado == "referencia":
        nueva_ref = {}
        nuevo_fft = {}
        nuevas_freq = {}
        nuevas_ondas_t = {}

        for p in PARES:
            capt = capturasProceso[p]
            capt_t = capturasTemporalesProceso[p]
            if len(capt) != CAPTURAS_CALIBRACION * BLOQUES_REFERENCIA:
                cancelar_proceso(f"P{p} no contiene 60 capturas C")
                return
            if len(capt_t) != CAPTURAS_TEMPORALES:
                cancelar_proceso(f"P{p} no contiene {CAPTURAS_TEMPORALES} capturas T")
                return

            modelo = modelo_referencia(resumen_bloques(capt))
            modelo["control_adquisicion"] = resumen_control_par(p)
            tof, tof_std, n_tof = tof_consistente(capt_t)
            modelo.update(par=p,n=len(capt),n_temporal=len(capt_t),
                fecha=datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                tof_us_media=tof,tof_us_std=tof_std,tof_validas=n_tof)
            nueva_ref[p] = modelo
            ids = set(modelo['bloques_consenso'])
            usadas = [c for i,c in enumerate(capt) if i//CAPTURAS_CALIBRACION+1 in ids] or capt
            nuevo_fft[p] = np.mean(np.vstack([c["magnitud_fft"] for c in usadas]), axis=0)
            nuevas_freq[p] = np.asarray(capt[0]["frecuencias_khz"], dtype=float)
            nuevas_ondas_t[p] = np.mean(np.vstack([c["muestras"] for c in capt_t]), axis=0)

        referenciaSana = nueva_ref
        fftReferencia = nuevo_fft
        frecuenciasReferencia = nuevas_freq
        ondaTemporalReferencia = nuevas_ondas_t

        rechazados = [p for p in PARES if nueva_ref[p]['calidad']]
        if rechazados:
            razones = " | ".join(f"P{p}: "+", ".join(nueva_ref[p]['calidad']) for p in rechazados)
            try:
                carpeta_referencia = guardar_referencia_legible(aceptada=False)
                razones += f"\nDatos guardados en {carpeta_referencia}"
            except Exception as e:
                razones += f"\nError exportando: {e}"
            referenciaSana = None
            fftReferencia.clear(); frecuenciasReferencia.clear(); ondaTemporalReferencia.clear()
            labelReferencia.config(text="Referencia rechazada; repetir tras revisar señal",fg="red")
            cancelar_proceso(razones)
            messagebox.showwarning("Referencia inestable",razones)
            return
        try:
            guardar_referencia_persistente()
            referenciaOrigen = {"fecha":nueva_ref[1]["fecha"],"protocolo":PROTOCOLO_ADQUISICION,"id":idProceso}
            carpeta_referencia = guardar_referencia_legible()
            labelReferencia.config(
                text="Referencia por consenso (4/5 o 5/5) GUARDADA",
                fg="#15803d"
            )
            messagebox.showinfo(
                "Referencia sana guardada",
                "Referencia continua y temporal guardada correctamente en:\n\n"
                f"{carpeta_referencia}"
            )
        except Exception as e:
            messagebox.showwarning("Referencia", f"La referencia se calculó, pero no pudo guardarse completamente:\n{e}")
            labelReferencia.config(text="Referencia calculada en memoria; error al guardar", fg="#b45309")

        actualizar_tabla_referencia()
        labelProceso.config(text="REFERENCIA SANA COMPLETADA: C + ToF en P1-P4", fg="#15803d")
        actualizar_estado("Referencia sana completada: 240 C finales + 20 T", "#15803d")

    elif modo_terminado == "inspeccion":
        calcular_resultados_inspeccion_por_par()
        labelProceso.config(text="INSPECCIÓN COMPLETADA: C + ToF en P1-P4", fg="#15803d")
        actualizar_estado(f"Inspección completada: 240 C finales + 20 T | reintentos: {sum(resumen_control_par(p)['reintentos'] for p in PARES)}", "#15803d")

    archivar_control_automatico("COMPLETO")
    modoProceso = None
    parActual = 0
    botonCalibrar.config(state="normal")
    botonInspeccionar.config(state="normal" if referenciaSana is not None else "disabled")
    botonCancelarProceso.config(state="disabled")
    deshabilitar_controles_manuales(False)


def cancelar_proceso(mensaje):
    global modoProceso, esperandoCaptura, capturando, dentroBloque, tipoCapturaEsperada, tipoBloqueActual, parActual
    print("PROCESO CANCELADO:", mensaje)
    activo = modoProceso is not None
    modoProceso = None
    try:
        if puertoSerie is not None and puertoSerie.is_open:
            puertoSerie.write(b'S')
            puertoSerie.write(b'0')
    except Exception:
        pass
    if activo:
        registrar_parcial()
        archivar_control_automatico("CANCELADO: " + mensaje)
    parActual = 0
    esperandoCaptura = False
    capturando = False
    dentroBloque = False
    tipoCapturaEsperada = None
    tipoBloqueActual = None
    datosCaptura.clear()
    labelProceso.config(text=f"Proceso cancelado: {mensaje}", fg="red")
    actualizar_estado("Proceso cancelado", "red")
    botonCalibrar.config(state="normal")
    botonInspeccionar.config(state="normal" if referenciaSana is not None else "disabled")
    botonCancelarProceso.config(state="disabled")
    deshabilitar_controles_manuales(False)


# ============================================================
# RESULTADOS DE INSPECCIÓN POR PAR
# ============================================================

def limpiar_resultados_inspeccion():
    labelResumenInspeccion.config(text="Resumen: ----", fg="#374151")
    for p in PARES:
        labelsResultado[p]["rms"].config(text="RMS: ----")
        labelsResultado[p]["e40"].config(text="E40: ----")
        labelsResultado[p]["tof"].config(text="ToF: ----")
        labelsResultado[p]["posicion"].config(text="Posición: ----")
        labelsResultado[p]["indice"].config(text="Índice: ----")
        labelsResultado[p]["resultado"].config(text="Resultado: ----", fg="#6b7280")


def presentar_resultado_prueba(resultado_tecnico):
    """Semáforo experimental; no modifica el clasificador ni los votos."""
    if resultado_tecnico == 'CAMBIO MODERADO - REVISAR':
        return 'COMPATIBLE CON REFERENCIA SANA (PROVISIONAL)', '#15803d', 'moderado'
    if resultado_tecnico == 'COMPATIBLE CON REFERENCIA SANA - INTERMITENCIA':
        return resultado_tecnico, '#15803d', 'intermitencia'
    if resultado_tecnico == 'COMPATIBLE CON REFERENCIA SANA':
        return resultado_tecnico, '#15803d', 'compatible'
    if resultado_tecnico == 'POSIBLE ANOMALÍA PERSISTENTE':
        return resultado_tecnico, '#dc2626', 'anomalia'
    return resultado_tecnico, '#d97706', 'revision'


def calcular_resultados_inspeccion_por_par():
    global resultadoInspeccion
    resultadoInspeccion = {}
    pares_anomalia = []
    pares_revision = []
    pares_intermitencia = []
    pares_moderados = []

    for p in PARES:
        capt = capturasProceso[p]
        ref = referenciaSana[p]

        rms = np.asarray([c["rms_ac"] for c in capt], dtype=float)
        e40 = np.asarray([c["energia_40"] for c in capt], dtype=float)
        e70 = np.asarray([c["energia_70"] for c in capt], dtype=float)

        bloques = resumen_bloques(capt)
        if len(bloques) != BLOQUES_INSPECCION:
            raise ValueError(f"P{p}: faltan bloques de inspección")
        evaluacion = clasificar_bloques(bloques, ref)
        rms_media = float(np.median([b['rms_ac'] for b in bloques]))
        e40_media = float(np.median([b['energia_40'] for b in bloques]))
        e70_media = float(np.median([b['energia_70'] for b in bloques]))
        rms_std = float(np.std([b['rms_ac'] for b in bloques],ddof=1))
        e40_std = float(np.std([b['energia_40'] for b in bloques],ddof=1))
        e70_std = float(np.std([b['energia_70'] for b in bloques],ddof=1))
        tof_media,tof_std,n_tof = tof_consistente(capturasTemporalesProceso[p])
        tof_ref = ref.get('tof_us_media')
        delta_tof = (tof_media-tof_ref) if tof_media is not None and tof_ref is not None else None
        z_rms,z_e40,z_e70 = evaluacion['z']
        indice = evaluacion['indice']
        parametros_alterados = sum(z>=UMBRAL_Z_PARAMETRO for z in evaluacion['z'])

        def cambio_pct(valor, ref_valor):
            if abs(ref_valor) <= 1e-12:
                return 0.0
            return 100.0 * (valor / ref_valor - 1.0)

        cambio_rms = cambio_pct(rms_media, ref["rms_ac_media"])
        cambio_e40 = cambio_pct(e40_media, ref["energia_40_media"])
        cambio_e70 = cambio_pct(e70_media, ref["energia_70_media"])

        control = resumen_control_par(p)
        if control['reintentos'] or control['sondeos_agotados']:
            evaluacion['calidad'].append(f"Reintentos: {control['reintentos']} | sondeos agotados: {control['sondeos_agotados']}")
            # No ocultar intermitencia recuperada aunque los 5 bloques finales sean compatibles.
            if evaluacion['resultado'] == 'COMPATIBLE CON REFERENCIA SANA':
                evaluacion['resultado'] = 'COMPATIBLE CON REFERENCIA SANA - INTERMITENCIA'
        resultado_tecnico = evaluacion['resultado']
        resultado_texto, color, categoria = presentar_resultado_prueba(resultado_tecnico)
        if categoria == 'anomalia':
            pares_anomalia.append(p)
        elif categoria == 'revision':
            pares_revision.append(p)
        elif categoria == 'intermitencia':
            pares_intermitencia.append(p)
        elif categoria == 'moderado':
            pares_moderados.append(p)
            evaluacion['calidad'].append('Resultado técnico: CAMBIO MODERADO - REVISAR; verde provisional solo para esta prueba')

        espectro_prom = np.mean(
            np.vstack([c["magnitud_fft"] for c in capt]), axis=0
        )
        espectro_std = np.std(
            np.vstack([c["magnitud_fft"] for c in capt]), axis=0, ddof=1
        )

        resultadoInspeccion[p] = {
            "par": p,
            "fecha": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
            "condicion": metadatosProceso.get("condicion"),
            "repeticion": metadatosProceso.get("repeticion"),
            "n": len(capt),
            "rms_media": rms_media,
            "rms_std": rms_std,
            "e40_media": e40_media,
            "e40_std": e40_std,
            "e70_media": e70_media,
            "e70_std": e70_std,
            "z_rms": float(z_rms),
            "z_e40": float(z_e40),
            "z_e70": float(z_e70),
            "indice": float(indice),
            "parametros_alterados": parametros_alterados,
            "cambio_rms_pct": float(cambio_rms),
            "cambio_e40_pct": float(cambio_e40),
            "cambio_e70_pct": float(cambio_e70),
            "resultado": resultado_tecnico,
            "resultado_presentacion": resultado_texto,
            "tof_us_media": tof_media,
            "tof_us_std": tof_std,
            "tof_validas": n_tof,
            "bloques": len(bloques),
            "indices": evaluacion["indices"],
            "distancias_fft": evaluacion["distancias_fft"],
            "calidad": evaluacion["calidad"],
            "votos_anomalia": evaluacion["votos_anomalia"],
            "votos_fft": evaluacion["votos_fft"],
            "votos_compatibles": evaluacion["votos_compatibles"],
            "votos_no_validos": evaluacion["votos_no_validos"],
            "estados_bloques": evaluacion["estados_bloques"],
            "control_adquisicion": control,
            "similitud_fft": 1-float(np.median(evaluacion["distancias_fft"])),
            "delta_tof_us": delta_tof,
            "posicion_estimada_cm": None,
            "fft_promedio": espectro_prom,
            "fft_std": espectro_std,
            "frecuencias_khz": np.asarray(capt[0]["frecuencias_khz"], dtype=float)
        }

        labelsResultado[p]["rms"].config(
            text=f"RMS {rms_media:.3f} ({cambio_rms:+.1f}%)"
        )
        labelsResultado[p]["e40"].config(
            text=f"E40 {e40_media:.3f} ({cambio_e40:+.1f}%)"
        )
        labelsResultado[p]["indice"].config(
            text=f"Índice {indice:.2f} | Compat. {evaluacion['votos_compatibles']}/{BLOQUES_INSPECCION} | Anom. {evaluacion['votos_anomalia']}/{BLOQUES_INSPECCION}"
        )
        if tof_media is not None:
            delta_txt = "" if delta_tof is None else f" | Δ {delta_tof:+.1f} us"
            labelsResultado[p]["tof"].config(text=f"Retardo cand. {tof_media:.1f} us{delta_txt}")
        else:
            labelsResultado[p]["tof"].config(text="Retardo: no confirmado")
        labelsResultado[p]["posicion"].config(text="Posición: pendiente calibración")
        labelsResultado[p]["resultado"].config(
            text=f"P{p}: {resultado_texto}" + ("\n"+"; ".join(evaluacion["calidad"]) if evaluacion["calidad"] else ""), fg=color
        )

        print("=" * 60)
        print(f"RESULTADO P{p} E{p}->R{p}")
        print(f"RMS AC: {rms_media:.4f} ({cambio_rms:+.2f}%) | Z={z_rms:.3f}")
        print(f"E38-42: {e40_media:.4f} ({cambio_e40:+.2f}%) | Z={z_e40:.3f}")
        print(f"E70-73: {e70_media:.4f} ({cambio_e70:+.2f}%) | Z={z_e70:.3f}")
        print(f"Índice: {indice:.3f} | Resultado técnico: {resultado_tecnico} | Presentación: {resultado_texto}")
        print("Calidad:", evaluacion["calidad"], "Índices por bloque:", evaluacion["indices"])
        print(f"ToF: {tof_media if tof_media is not None else 'NO DETECTADO'} us | ΔToF={delta_tof}")

    if pares_anomalia:
        texto = "Posible anomalía detectada por: " + ", ".join(f"P{p} (R{p})" for p in pares_anomalia)
        color = "#dc2626"
    elif pares_revision:
        texto = "Medición no concluyente o en revisión en: " + ", ".join(f"P{p} (R{p})" for p in pares_revision)
        color = "#d97706"
    else:
        texto = "Los cuatro pares son compatibles según el criterio de prueba"
        color = "#15803d"
    if pares_anomalia and pares_revision:
        texto += " | En revisión: " + ", ".join(f"P{p}" for p in pares_revision)
    if pares_intermitencia:
        texto += " | Compatibles con intermitencia: " + ", ".join(f"P{p}" for p in pares_intermitencia)

    if pares_moderados:
        texto += " | Compatibilidad provisional (cambio moderado): " + ", ".join(f"P{p}" for p in pares_moderados)
    labelResumenInspeccion.config(text=f"Resumen: {texto}", fg=color)
    botonGuardarInspeccion.config(state="normal")


# ============================================================
# GUARDAR INSPECCIÓN
# ============================================================

def guardar_inspeccion():
    if not resultadoInspeccion or len(resultadoInspeccion) != 4:
        messagebox.showwarning("Guardar", "Primero completa una inspección")
        return

    carpeta = filedialog.askdirectory(title="Selecciona carpeta para guardar la inspección")
    if not carpeta:
        return

    sello = datetime.now().strftime("%Y%m%d_%H%M%S")
    base = os.path.join(carpeta, f"inspeccion_multisensor_{sello}")
    os.makedirs(base, exist_ok=True)

    # Resumen general por par
    archivo_resumen = os.path.join(base, "resumen_por_par.csv")
    with open(archivo_resumen, "w", newline="", encoding="utf-8-sig") as f:
        w = csv.writer(f)
        w.writerow([
            "Par", "Emisor", "Receptor", "RMS_mediana_bloques", "RMS_std_entre_bloques",
            "E40_mediana_bloques", "E40_std_entre_bloques", "E70_mediana_bloques", "E70_std_entre_bloques",
            "D_RMS", "D_E40", "D_E70", "Indice_operativo",
            "Parametros_mayor_2_escalas", "Cambio_RMS_pct", "Cambio_E40_pct",
            "Cambio_E70_pct", "ToF_us_mediana_consistente", "ToF_us_std",
            "Delta_ToF_us", "ToF_candidatas", "Posicion_estimada_cm", "Resultado", "Bloques", "Votos_anomalia", "Votos_FFT", "Similitud_FFT", "Calidad", "Votos_compatibles", "Votos_no_validos", "Estados_bloques", "Reintentos", "Bloques_reintentados", "Bloques_agotados", "Sondeos_agotados", "Resultado_presentacion", "Protocolo_presentacion"
        ])
        for p in PARES:
            r = resultadoInspeccion[p]
            w.writerow([
                p, f"E{p}", f"R{p}", r["rms_media"], r["rms_std"],
                r["e40_media"], r["e40_std"], r["e70_media"], r["e70_std"],
                r["z_rms"], r["z_e40"], r["z_e70"], r["indice"],
                r["parametros_alterados"], r["cambio_rms_pct"],
                r["cambio_e40_pct"], r["cambio_e70_pct"],
                r["tof_us_media"], r["tof_us_std"], r["delta_tof_us"],
                r["tof_validas"], r["posicion_estimada_cm"], r["resultado"], r["bloques"],r["votos_anomalia"],r["votos_fft"],r["similitud_fft"],"; ".join(r["calidad"]), r["votos_compatibles"], r["votos_no_validos"], "; ".join(r["estados_bloques"]), r["control_adquisicion"]["reintentos"], r["control_adquisicion"]["bloques_reintentados"], r["control_adquisicion"]["bloques_agotados"], r["control_adquisicion"]["sondeos_agotados"], r["resultado_presentacion"], PROTOCOLO_PRESENTACION
            ])

    # Un CSV por par con las 12 métricas y las 1024 muestras de cada captura.
    for p in PARES:
        archivo = os.path.join(base, f"P{p}_E{p}_R{p}_{len(capturasProceso[p])}_capturas.csv")
        with open(archivo, "w", newline="", encoding="utf-8-sig") as f:
            w = csv.writer(f)
            w.writerow(["Par", p, "Emisor", f"E{p}", "Receptor", f"R{p}"])
            w.writerow([])
            w.writerow([
                "Captura", "Bloque", "RMS_AC", "E38_42", "E70_73",
                "PicoPico", "Promedio_ADC"
            ])
            for i, c in enumerate(capturasProceso[p], 1):
                w.writerow([
                    i, (i-1)//12+1, c["rms_ac"], c["energia_40"], c["energia_70"],
                    c["pico_pico"], c["promedio"]
                ])
            w.writerow([])
            cab = ["Muestra"] + [f"C{i}" for i in range(1, len(capturasProceso[p])+1)]
            w.writerow(cab)
            matriz = np.vstack([c["muestras"] for c in capturasProceso[p]])
            for idx in range(ADC_BUFFER_SIZE):
                w.writerow([idx] + [int(matriz[c, idx]) for c in range(len(capturasProceso[p]))])

            w.writerow([])
            w.writerow(["CAPTURAS TEMPORALES T / ToF"])
            w.writerow(["Captura_T", "ToF_us", "Tiempo_llegada_us", "Pico_envolvente", "Tiempo_pico_us", "Umbral_envolvente"])
            for i, c in enumerate(capturasTemporalesProceso[p], 1):
                w.writerow([i, c.get("tof_us"), c.get("tiempo_llegada_us"), c.get("pico_envolvente"), c.get("tiempo_pico_us"), c.get("umbral_env")])
            w.writerow([])
            cab_t = ["Muestra_T"] + [f"T{i}" for i in range(1, CAPTURAS_TEMPORALES + 1)]
            w.writerow(cab_t)
            matriz_t = np.vstack([c["muestras"] for c in capturasTemporalesProceso[p]])
            for idx in range(ADC_BUFFER_SIZE):
                w.writerow([idx] + [int(matriz_t[c, idx]) for c in range(CAPTURAS_TEMPORALES)])

    guardar_bloques(base,capturasProceso,resultadoInspeccion)
    guardar_control_adquisicion(base)
    with open(os.path.join(base,"referencia_utilizada.json"),"w",encoding="utf-8") as f:
        json.dump(referenciaSana,f,ensure_ascii=False,indent=2)
    # Guardar las gráficas visibles.
    figuraTiempo.savefig(os.path.join(base, "4_capturas_temporales.png"), dpi=220, bbox_inches="tight")
    figuraFFT.savefig(os.path.join(base, "4_espectros_fft.png"), dpi=220, bbox_inches="tight")
    figuraToF.savefig(os.path.join(base, "4_respuestas_temporales_tof.png"), dpi=220, bbox_inches="tight")

    messagebox.showinfo("Guardado", f"Inspección guardada en:\n{base}")


# ============================================================
# LECTURA SERIAL Y PARSER DE CAPTURAS
# ============================================================

def leer_puerto(conexion=None):
    global esperandoCaptura, capturando, dentroBloque, bufferSerial
    global tipoBloqueActual, tipoCapturaEsperada

    if cerrandoPrograma:
        return
    if puertoSerie is None or not puertoSerie.is_open or (conexion is not None and conexion is not puertoSerie):
        return
    conexion = puertoSerie

    try:
        if esperandoCaptura and time.monotonic() > limiteCaptura:
            if modoProceso is not None:
                cancelar_proceso("Tiempo de espera agotado; revisar comunicación")
            else:
                esperandoCaptura = capturando = dentroBloque = False
                tipoBloqueActual = tipoCapturaEsperada = None
                datosCaptura.clear()
                actualizar_estado("Captura manual sin respuesta", "red")
        disponibles = puertoSerie.in_waiting
        if disponibles > 0:
            bufferSerial += puertoSerie.read(disponibles)

        lineas_procesadas = 0
        while b"\n" in bufferSerial and lineas_procesadas < 1500:
            raw, bufferSerial = bufferSerial.split(b"\n", 1)
            lineas_procesadas += 1
            dato = raw.decode("utf-8", errors="ignore").strip("\r \t")
            if not dato:
                continue

            if dato == "CAPTURA":
                if esperandoCaptura:
                    tipoBloqueActual = "normal"
                    capturando = True
                    dentroBloque = False
                    datosCaptura.clear()
                continue

            if dato == "TEMPORAL":
                if esperandoCaptura:
                    tipoBloqueActual = "temporal"
                    capturando = True
                    dentroBloque = False
                    datosCaptura.clear()
                continue

            if dato == "INICIO":
                if esperandoCaptura and tipoBloqueActual == tipoCapturaEsperada and tipoBloqueActual is not None:
                    capturando = True
                    dentroBloque = True
                    datosCaptura.clear()
                continue

            if dato == "FIN":
                if capturando:
                    capturando = False
                    esperandoCaptura = False
                    dentroBloque = False
                    try:
                        puertoSerie.write(b'S')
                    except Exception:
                        pass

                    muestras = list(datosCaptura)
                    datosCaptura.clear()
                    tipo = tipoBloqueActual
                    esperado = tipoCapturaEsperada
                    tipoBloqueActual = None
                    tipoCapturaEsperada = None

                    if tipo != esperado or len(muestras) != ADC_BUFFER_SIZE:
                        if modoProceso is not None:
                            cancelar_proceso("Bloque serial incorrecto o incompleto")
                        else:
                            actualizar_estado("Bloque manual incorrecto o incompleto", "red")
                        continue
                    if tipo == "temporal":
                        caracteristicas_t = calcular_caracteristicas_temporales(muestras)
                        if modoProceso is not None:
                            procesar_captura_temporal_automatica(caracteristicas_t)
                        elif caracteristicas_t is not None:
                            p = parActual if parActual in PARES else 1
                            actualizar_grafica_tof(p, [caracteristicas_t], "manual")
                            tof = caracteristicas_t.get("tof_us")
                            actualizar_estado(
                                f"P{p} captura T: ToF " + (f"{tof:.1f} us" if tof is not None else "no detectado"),
                                "#2563eb"
                            )
                    else:
                        caracteristicas = calcular_caracteristicas(muestras)
                        if modoProceso is not None:
                            procesar_captura_automatica(caracteristicas)
                        elif caracteristicas is not None:
                            p = parActual if parActual in PARES else 1
                            actualizar_graficas_par(p, [caracteristicas], "manual")
                continue

            if dentroBloque and capturando:
                try:
                    valor = int(dato)
                    if 0 <= valor <= 4095:
                        datosCaptura.append(valor)
                        if parActual in PARES:
                            marcar_foco_recepcion(parActual)
                except ValueError:
                    pass

        if not cerrandoPrograma:
            ventana.after(10, lambda: leer_puerto(conexion))

    except Exception as e:
        actualizar_estado(f"Error serial: {e}", "red")
        if modoProceso is not None:
            cancelar_proceso(f"Error serial: {e}")
        if not cerrandoPrograma:
            ventana.after(250, lambda: leer_puerto(conexion))


# ============================================================
# CONTROLES MANUALES
# ============================================================

def captura_manual():
    global esperandoCaptura, dentroBloque, bufferSerial, tipoCapturaEsperada, limiteCaptura
    if modoProceso is not None:
        return
    if puertoSerie is None or not puertoSerie.is_open:
        messagebox.showwarning("Conexión", "Primero conecta el puerto COM")
        return
    if parActual not in PARES:
        messagebox.showwarning("Par", "Selecciona P1, P2, P3 o P4")
        return
    if esperandoCaptura or capturando:
        return
    try:
        puertoSerie.write(b'S')
        puertoSerie.reset_input_buffer()
        bufferSerial = b""
        datosCaptura.clear()
        esperandoCaptura = True
        limiteCaptura = time.monotonic() + TIMEOUT_CAPTURA_S
        dentroBloque = False
        tipoCapturaEsperada = "normal"
        ventana.after(150, lambda: escribir_serial(b'C'))
    except Exception as e:
        actualizar_estado(f"Error captura manual: {e}", "red")


def captura_temporal_manual():
    global esperandoCaptura, dentroBloque, bufferSerial, tipoCapturaEsperada, limiteCaptura
    if modoProceso is not None:
        return
    if puertoSerie is None or not puertoSerie.is_open:
        messagebox.showwarning("Conexión", "Primero conecta el puerto COM")
        return
    if parActual not in PARES:
        messagebox.showwarning("Par", "Selecciona P1, P2, P3 o P4")
        return
    if esperandoCaptura or capturando:
        return
    try:
        puertoSerie.reset_input_buffer()
        bufferSerial = b""
        datosCaptura.clear()
        esperandoCaptura = True
        limiteCaptura = time.monotonic() + TIMEOUT_CAPTURA_S
        dentroBloque = False
        tipoCapturaEsperada = "temporal"
        actualizar_estado(f"P{parActual}: solicitando captura temporal T", "#2563eb")
        ventana.after(150, lambda: escribir_serial(b'T'))
    except Exception as e:
        actualizar_estado(f"Error captura T: {e}", "red")


def deshabilitar_controles_manuales(deshabilitar):
    estado = "disabled" if deshabilitar else "normal"
    for b in botonesPares:
        b.config(state=estado)
    botonApagar.config(state=estado)
    botonCapturaManual.config(state=estado)
    botonCapturaTemporal.config(state=estado)


# ============================================================
# CIERRE SEGURO
# ============================================================

def cerrar_programa():
    global puertoSerie, modoProceso, esperandoCaptura, capturando
    global dentroBloque, cerrandoPrograma

    activo = modoProceso is not None
    # Evita que leer_puerto() y otros callbacks sigan reprogramándose.
    cerrandoPrograma = True
    modoProceso = None
    esperandoCaptura = False
    capturando = False
    dentroBloque = False

    # Dejar el hardware en un estado seguro y liberar el puerto COM.
    try:
        if puertoSerie is not None and puertoSerie.is_open:
            try:
                puertoSerie.write(b'S')
                puertoSerie.write(b'0')
                puertoSerie.flush()
            except Exception:
                pass
            puertoSerie.close()
    except Exception:
        pass
    finally:
        puertoSerie = None

    if activo:
        registrar_parcial()
        archivar_control_automatico("CERRADO POR USUARIO")

    # Liberar explícitamente las figuras/gestores de Matplotlib.
    try:
        if figuraTiempo is not None:
            plt.close(figuraTiempo)
        if figuraFFT is not None:
            plt.close(figuraFFT)
        if figuraToF is not None:
            plt.close(figuraToF)
        plt.close('all')
    except Exception:
        pass

    # Terminar el mainloop y destruir la ventana raíz.
    try:
        ventana.quit()
    except Exception:
        pass
    try:
        ventana.destroy()
    except Exception:
        pass


# ============================================================
# INTERFAZ GRÁFICA
# ============================================================
ventana = tk.Tk()
ventana.title("Sistema Ultrasónico Multisensor V2.8 - modo de prueba experimental")
ventana.geometry("1450x950")
try:
    ventana.state("zoomed")
except Exception:
    pass
ventana.protocol("WM_DELETE_WINDOW", cerrar_programa)

# Área desplazable
canvasPrincipal = tk.Canvas(ventana, highlightthickness=0)
scrollVertical = ttk.Scrollbar(ventana, orient="vertical", command=canvasPrincipal.yview)
frameContenido = ttk.Frame(canvasPrincipal)
frame_id = canvasPrincipal.create_window((0, 0), window=frameContenido, anchor="nw")


def _actualizar_scroll(_=None):
    canvasPrincipal.configure(scrollregion=canvasPrincipal.bbox("all"))


def _ajustar_ancho(event):
    canvasPrincipal.itemconfigure(frame_id, width=event.width)

frameContenido.bind("<Configure>", _actualizar_scroll)
canvasPrincipal.bind("<Configure>", _ajustar_ancho)
canvasPrincipal.configure(yscrollcommand=scrollVertical.set)
canvasPrincipal.pack(side="left", fill="both", expand=True)
scrollVertical.pack(side="right", fill="y")
canvasPrincipal.bind_all(
    "<MouseWheel>",
    lambda event: canvasPrincipal.yview_scroll(int(-1 * (event.delta / 120)), "units")
)

# Título
ttk.Label(
    frameContenido,
    text="Sistema de Diagnóstico Ultrasónico Multisensor",
    font=("Arial", 22, "bold")
).pack(pady=(15, 4))

ttk.Label(
    frameContenido,
    text="4 trayectorias directas: P1 E1→R1 | P2 E2→R2 | P3 E3→R3 | P4 E4→R4",
    font=("Arial", 11)
).pack(pady=(0, 12))

# ------------------------------------------------------------
# CONEXIÓN
# ------------------------------------------------------------
frameConexion = ttk.LabelFrame(frameContenido, text="Conexión")
frameConexion.pack(fill="x", padx=15, pady=6)

ttk.Label(frameConexion, text="Puerto COM:").grid(row=0, column=0, padx=6, pady=8)
comboCOM = ttk.Combobox(frameConexion, width=12, state="readonly")
comboCOM.grid(row=0, column=1, padx=6, pady=8)

ttk.Button(frameConexion, text="Actualizar", command=refrescar_puertos).grid(row=0, column=2, padx=6)
ttk.Button(frameConexion, text="Conectar", command=conectar).grid(row=0, column=3, padx=6)
ttk.Button(frameConexion, text="Desconectar", command=desconectar).grid(row=0, column=4, padx=6)
labelConexion = tk.Label(frameConexion, text="DESCONECTADO", fg="red", font=("Arial", 10, "bold"))
labelConexion.grid(row=0, column=5, padx=15)

# ------------------------------------------------------------
# FOCOS DE RECEPCIÓN + CONTROL MANUAL
# ------------------------------------------------------------
frameSensores = ttk.LabelFrame(frameContenido, text="Sensores de recepción / selección de par")
frameSensores.pack(fill="x", padx=15, pady=6)

canvasFocos = tk.Canvas(frameSensores, height=105, width=620, highlightthickness=0)
canvasFocos.grid(row=0, column=0, rowspan=2, padx=10, pady=8, sticky="w")

for i, p in enumerate(PARES):
    x = 70 + i * 145
    focos[p] = canvasFocos.create_oval(
        x-18, 18, x+18, 54,
        fill="#d1d5db", outline="#6b7280", width=2
    )
    canvasFocos.create_text(x, 69, text=f"R{p}", font=("Arial", 10, "bold"))
    labelsFoco[p] = tk.Label(frameSensores, text=f"R{p}: esperando", fg="#6b7280")
    labelsFoco[p].grid(row=2, column=p-1, padx=10, pady=(0, 6))

frameManual = ttk.Frame(frameSensores)
frameManual.grid(row=0, column=1, rowspan=2, padx=10, pady=8, sticky="w")

ttk.Label(frameManual, text="Prueba manual:", font=("Arial", 10, "bold")).grid(row=0, column=0, columnspan=5, pady=(0, 5))
botonesPares = []
for i, p in enumerate(PARES):
    b = ttk.Button(frameManual, text=f"P{p}", width=7, command=lambda p=p: seleccionar_par_manual(p))
    b.grid(row=1, column=i, padx=3)
    botonesPares.append(b)

botonApagar = ttk.Button(frameManual, text="0 / OFF", width=8, command=apagar_pares_manual)
botonApagar.grid(row=1, column=4, padx=3)
botonCapturaManual = ttk.Button(frameManual, text="Captura C", width=10, command=captura_manual)
botonCapturaManual.grid(row=2, column=0, columnspan=2, pady=7)
botonCapturaTemporal = ttk.Button(frameManual, text="Captura T", width=10, command=captura_temporal_manual)
botonCapturaTemporal.grid(row=2, column=2, columnspan=3, pady=7)

# ------------------------------------------------------------
# DATOS DE PRUEBA
# ------------------------------------------------------------
frameDatos = ttk.LabelFrame(frameContenido, text="Datos de la prueba")
frameDatos.pack(fill="x", padx=15, pady=6)

ttk.Label(frameDatos, text="Condición:").grid(row=0, column=0, padx=6, pady=7)
comboCondicion = ttk.Combobox(
    frameDatos,
    values=["Cobre Sano", "Cobre Dañado", "Aire"],
    state="readonly",
    width=18
)
comboCondicion.grid(row=0, column=1, padx=6, pady=7)
comboCondicion.set("Cobre Sano")

ttk.Label(frameDatos, text="Repetición:").grid(row=0, column=2, padx=6, pady=7)
comboRepeticion = ttk.Combobox(
    frameDatos,
    values=[str(i) for i in range(1, 21)],
    state="readonly",
    width=8
)
comboRepeticion.grid(row=0, column=3, padx=6, pady=7)
comboRepeticion.set("1")

# ------------------------------------------------------------
# REFERENCIA E INSPECCIÓN
# ------------------------------------------------------------
frameProceso = ttk.LabelFrame(frameContenido, text="Proceso automático multisensor")
frameProceso.pack(fill="x", padx=15, pady=6)

botonCalibrar = ttk.Button(
    frameProceso,
    text="Crear referencia V2.8 (5 bloques)",
    command=iniciar_referencia_sana
)
botonCalibrar.grid(row=0, column=0, padx=8, pady=8, sticky="w")

botonInspeccionar = ttk.Button(
    frameProceso,
    text="INSPECCIONAR (5 bloques)",
    command=iniciar_inspeccion,
    state="disabled"
)
botonInspeccionar.grid(row=0, column=1, padx=8, pady=8, sticky="w")

botonGuardarInspeccion = ttk.Button(
    frameProceso,
    text="Guardar inspección",
    command=guardar_inspeccion,
    state="disabled"
)
botonGuardarInspeccion.grid(row=0, column=2, padx=8, pady=8, sticky="w")

botonCancelarProceso = ttk.Button(frameProceso, text="Cancelar proceso",
    command=lambda: cancelar_proceso("Cancelado por el usuario"), state="disabled")
botonCancelarProceso.grid(row=0, column=3, padx=8, pady=8, sticky="w")

labelReferencia = tk.Label(frameProceso, text="Referencia: no calibrada", fg="#b91c1c")
labelReferencia.grid(row=1, column=0, columnspan=3, padx=8, pady=3, sticky="w")

labelProceso = tk.Label(frameProceso, text="Proceso: en espera", fg="#374151", font=("Arial", 11, "bold"))
labelProceso.grid(row=2, column=0, columnspan=3, padx=8, pady=3, sticky="w")

labelProgreso = tk.Label(frameProceso, text="En espera de adquisición por bloques", fg="#374151")
labelProgreso.grid(row=3, column=0, columnspan=3, padx=8, pady=3, sticky="w")

labelEstadoGeneral = tk.Label(frameProceso, text="Estado: listo", fg="#374151")
labelEstadoGeneral.grid(row=4, column=0, columnspan=3, padx=8, pady=(3, 8), sticky="w")

# ------------------------------------------------------------
# RESULTADOS POR PAR
# ------------------------------------------------------------
frameResultados = ttk.LabelFrame(frameContenido, text="Resultado de inspección por par")
frameResultados.pack(fill="x", padx=15, pady=6)

headers = ["Par", "RMS AC", "E38-42", "Índice", "ToF", "Posición", "Resultado"]
for c, h in enumerate(headers):
    ttk.Label(frameResultados, text=h, font=("Arial", 10, "bold")).grid(row=0, column=c, padx=8, pady=5, sticky="w")

for p in PARES:
    row = p
    ttk.Label(frameResultados, text=f"P{p}  E{p}→R{p}", font=("Arial", 10, "bold")).grid(row=row, column=0, padx=8, pady=5, sticky="w")
    labelsResultado[p] = {
        "rms": tk.Label(frameResultados, text="RMS: ----"),
        "e40": tk.Label(frameResultados, text="E40: ----"),
        "indice": tk.Label(frameResultados, text="Índice: ----"),
        "tof": tk.Label(frameResultados, text="ToF: ----"),
        "posicion": tk.Label(frameResultados, text="Posición: ----"),
        "resultado": tk.Label(frameResultados, text="Resultado: ----", fg="#6b7280", font=("Arial", 10, "bold"), wraplength=350, justify="left"),
    }
    labelsResultado[p]["rms"].grid(row=row, column=1, padx=8, pady=5, sticky="w")
    labelsResultado[p]["e40"].grid(row=row, column=2, padx=8, pady=5, sticky="w")
    labelsResultado[p]["indice"].grid(row=row, column=3, padx=8, pady=5, sticky="w")
    labelsResultado[p]["tof"].grid(row=row, column=4, padx=8, pady=5, sticky="w")
    labelsResultado[p]["posicion"].grid(row=row, column=5, padx=8, pady=5, sticky="w")
    labelsResultado[p]["resultado"].grid(row=row, column=6, padx=8, pady=5, sticky="w")

labelResumenInspeccion = tk.Label(
    frameResultados,
    text="Resumen: ----",
    fg="#374151",
    font=("Arial", 11, "bold")
)
labelResumenInspeccion.grid(row=5, column=0, columnspan=7, padx=8, pady=8, sticky="w")
labelResumenInspeccion.config(wraplength=1100, justify="left")
ttk.Label(frameResultados, text="Modo de prueba: cambio moderado = verde provisional. No certifica ausencia de daño.",
          wraplength=1100).grid(row=6, column=0, columnspan=7, padx=8, pady=4, sticky="w")

# ------------------------------------------------------------
# 4 GRÁFICAS TEMPORALES
# ------------------------------------------------------------
frameGraficasTiempo = ttk.LabelFrame(frameContenido, text="4 gráficas de captura continua C")
frameGraficasTiempo.pack(fill="both", expand=True, padx=15, pady=8)

figuraTiempo, axs_t = plt.subplots(2, 2, figsize=(13, 7))
for idx, p in enumerate(PARES):
    ax = axs_t.flat[idx]
    ejesTiempo[p] = ax
    (linea,) = ax.plot([], [])
    lineasTiempo[p] = linea
    ax.set_title(f"P{p} E{p}→R{p}")
    ax.set_xlabel("Tiempo [ms]")
    ax.set_ylabel("ADC")
    ax.set_xlim(0, 5.12)
    ax.set_ylim(0, 4095)
    ax.grid(True, alpha=0.25)
figuraTiempo.tight_layout()
canvasTiempo = FigureCanvasTkAgg(figuraTiempo, master=frameGraficasTiempo)
canvasTiempo.get_tk_widget().pack(fill="both", expand=True)

# ------------------------------------------------------------
# 4 RESPUESTAS TEMPORALES / ToF
# ------------------------------------------------------------
frameGraficasToF = ttk.LabelFrame(frameContenido, text="4 respuestas temporales T / Tiempo de vuelo")
frameGraficasToF.pack(fill="both", expand=True, padx=15, pady=8)

figuraToF, axs_tof = plt.subplots(2, 2, figsize=(13, 7))
for idx, p in enumerate(PARES):
    ax = axs_tof.flat[idx]
    ejesToF[p] = ax
    (linea_actual_t,) = ax.plot([], [], label="Temporal actual")
    (linea_ref_t,) = ax.plot([], [], linestyle="--", alpha=0.75, label="Temporal referencia")
    linea_marca = ax.axvline(0, linestyle=":", alpha=0.8, label="Llegada detectada")
    linea_ref_t.set_visible(False)
    linea_marca.set_visible(False)
    lineasToFActual[p] = linea_actual_t
    lineasToFReferencia[p] = linea_ref_t
    lineasToFMarca[p] = linea_marca
    ax.set_title(f"P{p} E{p}→R{p} - ToF")
    ax.set_xlabel("Tiempo [ms]")
    ax.set_ylabel("ADC")
    ax.set_xlim(0, 5.12)
    ax.set_ylim(0, 4095)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper right", fontsize=8)
figuraToF.tight_layout()
canvasToF = FigureCanvasTkAgg(figuraToF, master=frameGraficasToF)
canvasToF.get_tk_widget().pack(fill="both", expand=True)

# ------------------------------------------------------------
# 4 GRÁFICAS FFT
# ------------------------------------------------------------
frameGraficasFFT = ttk.LabelFrame(frameContenido, text="4 espectros de frecuencia")
frameGraficasFFT.pack(fill="both", expand=True, padx=15, pady=8)

figuraFFT, axs_f = plt.subplots(2, 2, figsize=(13, 7))
for idx, p in enumerate(PARES):
    ax = axs_f.flat[idx]
    ejesFFT[p] = ax
    (linea_actual,) = ax.plot([], [], label="Actual / inspección")
    (linea_ref,) = ax.plot([], [], linestyle="--", alpha=0.75, label="Referencia sana")
    lineasFFTActual[p] = linea_actual
    lineasFFTReferencia[p] = linea_ref
    linea_ref.set_visible(False)
    ax.set_title(f"P{p} E{p}→R{p}")
    ax.set_xlabel("Frecuencia [kHz]")
    ax.set_ylabel("Magnitud")
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 1)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper right", fontsize=8)
figuraFFT.tight_layout()
canvasFFT = FigureCanvasTkAgg(figuraFFT, master=frameGraficasFFT)
canvasFFT.get_tk_widget().pack(fill="both", expand=True)

# Inicialización final
refrescar_puertos()
ventana.after(250, cargar_referencia_persistente)

ventana.mainloop()

# Limpieza final por si el cierre vino desde otra ruta.
try:
    plt.close('all')
except Exception:
    pass
