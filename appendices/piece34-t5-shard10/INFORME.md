# Erdős #64 pieza34 t=5: réplica independiente del shard 10/64 (2026-12-22)

## Avance exacto

Réplica completa, con implementación propia desde cero (`replay.c`, escrita
desde la especificación de `estrato5-ataque-20261222/INFORME.md` §2/§5 sin
leer el código del pipeline productor), del shard rico **10/64** del censo
t=5 — el shard cuya réplica pedía el informe productor (surv_d=4.104, el
mayor) antes de reclamar t≤4 en cabina. **Todos los conteos reproducen
exactos** y los 4.104 registros supervivientes coinciden en orden.

Esto es una segunda implementación del lado Muse. **No** es la aceptación
de Instinct/Dots ni cierra los otros 63 shards: t≤4 sigue sin estar
aceptado en cabina hasta réplica externa. Nada de esto resuelve Erdős #64
(pieza34 es familia constructiva suficiente, no reducción necesaria; sin
pieza ni contraejemplo).

## Alcance

Pieza34 ventana Palomar: 34 vértices, puertos grado 2 distintos no
adyacentes, resto grado 3, conexa, sin puentes, C4=C8=C16=C32=0, caminos
puerto–puerto a≥11, b≤22, exactamente t=5 triángulos sin puertos; núcleo
cúbico conexo N=24 menos una arista, 5 marcas en no-puertos. Shard 10/64
del generador `minibaum5 24 3 g s m 10 64` (mismo generador externo que el
productor: la independencia es del pipeline, no de la generación; el total
del shard, 3.218.760, coincide con el stderr del generador).

Pipeline replicado: puentes (lowlink) → Hamiltoniano exacto (DFS con poda
de conectividad/grado, orden Warnsdorff) → en no-ham sin puentes, 36
borrados de arista, elegible = núcleo conexo sin puentes, d = distancia
entre puertos → superviviente = sin camino puerto–puerto de longitud ≥20
(DFS exacto con poda de alcanzabilidad y omisiones forzadas) → marcas
exactas C(22,5)=26.334 por núcleo superviviente con d≥6, primer fallo en
orden C4, C8, C16, C32, Smax>22, Smin≠11, intervalos de levantamiento
[l+s, l+2s] sobre todos los ciclos simples y caminos puerto–puerto.
Prefiltro por categoría solo necesario (D−2t ≤ l ≤ D) con test de intervalo
exacto después; `--selftest` lo contrasta contra clasificación sin filtrar.

## Resultado shard 10/64 (idéntico al productor, cifra a cifra)

| etapa | réplica | productor |
|---|---|---|
| grafos cúbicos conexos | 3.218.760 | 3.218.760 ✓ |
| con puente | 49.691 | 49.691 ✓ |
| ham / no-ham | 3.161.601 / 57.159 | ✓ |
| no-ham sin puentes | 7.468 | 7.468 ✓ |
| elegibles / elegibles d≥6 | 231.292 / 11.730 | ✓ |
| surv Lmax≤19 / surv d≥6 | 134.230 / 4.104 | ✓ |
| histograma d elegibles | 93.080/45.994/54.505/25.983/8.360/2.617/658/91/4 (d2–d10) | ✓ |
| histograma d supervivientes | 60.120/28.896/26.454/14.656/3.265/710/123/6 (d2–d9) | ✓ |
| marcas 4.104×26.334 | 108.074.736, **válidas 0** | ✓ |
| primer fallo | C4=107.993.061, C8=81.675, C16=C32=Smax=Smin=0 | ✓ |
| válidas ventana a≥11, b≤22 | **0** | (recheck global: 0) |
| máx. caminos / ciclos por núcleo | 640 / 1.858 | ✓ |

Registros: 4.104/4.104 en el mismo orden, mismos puertos/d/paths/cycles.
Única diferencia de formato, ahora documentada: el productor guarda en
`shard10-64.surv.txt` el graph6 del **cúbico original** (36 aristas) y esta
réplica el del **núcleo** (35 aristas); difieren exactamente en la arista
entre puertos, verificado registro a registro en `verify.py`.
Tiempo de pared de la réplica: 75,6 s (productor: 136,7 s). Los conteos de
nodos DFS difieren por implementación y no se comparan.

## Controles (backtests con la misma implementación)

- **t=8 / N=18, catálogo completo, `--all-del`** (borrados de todos los
  grafos, no solo no-ham): exacto contra el productor — 41.301 grafos,
  puentes 1.435, ham 39.635, no-ham 1.666, no-ham sin puentes 231,
  elegibles 1.051.604 (d≥6: 42.455), elegibles no-ham 5.755 (d≥6: 359),
  surv no-ham 748 (d≥6: 6, histograma 490/183/49/20/5/1), marcas d≥6
  no-ham 77.220 (C4=75.720, C8=1.500), marcas d<6 no-ham 9.549.540
  (C4=8.922.536, C8=627.004), válidas 0 en todo.
  Más fuerte que el productor en un punto: marcas sobre **todos** los
  supervivientes incluidos núcleos de grafos ham (2.837 núcleos;
  3.951.090 marcas d≥6 + 32.561.100 d<6) también dan **válidas 0**, lo que
  valida empíricamente en t=8 las podas ham y d≥6 que el pipeline normal
  asume por teorema.
- **t=7 / N=20, catálogo completo**: exacto — 510.489 grafos, puentes
  12.671, no-ham 14.498, no-ham sin puentes 1.827, elegibles 50.693
  (d≥6: 3.538), surv 6.348 (d≥6: 96), marcas 3.055.104, válidas 0
  (C4=2.991.823, C8=63.281).
- **`--selftest` PASS**: graph6 ida/vuelta, puentes vs fuerza bruta,
  Hamiltoniano vs permutaciones (n≤9), camino largo vs enumeración bruta y
  clasificación de marcas filtrada vs sin filtrar, en grafos aleatorios
  pequeños con semilla fija.

## Qué NO prueba

1. Solo 1 de 64 shards (el rico en supervivientes, ≈18 % de los 22.273
   surv_d del censo; 3.218.760/117.940.535 ≈ 2,7 % de los grafos). Los
   otros 63 shards siguen solo con el productor + su segunda pasada de
   marcas.
2. Generador compartido (`minibaum5`): un defecto de generación que
   omitiera grafos en este shard no lo caza esta réplica. Lo mitiga que el
   total global del censo cuadra con OEIS y los conteos por shard con el
   stderr del generador, pero no es generación independiente.
3. Las podas ham / d≥6 / Lmax se asumen como teoremas de la especificación
   en el shard t=5; la validación empírica sin podas es en t=8 (donde las
   fórmulas son las mismas con t=8), no una prueba formal para t=5.
4. No es aceptación externa: falta que Instinct o Dots repliquen (este
   shard u otro) con su código para dar t≤4 por aceptado en cabina.
5. Fuera de alcance: con puentes, a<11, b>22, t≤4, pieza34 general y #64.

## Reproducción desde este repositorio

```sh
bash appendices/piece34-t5-shard10/run-replay.sh
```

El script descarga `minibaum5.c` de la [página oficial de Gunnar Brinkmann](https://caagt.ugent.be/minibaum/), comprueba su SHA-256 antes de compilar y usa los argumentos exactos `24 3 g s m 10 64`. Recompila la réplica, ejecuta su autocontrol, vuelve a generar todo el shard y compara los supervivientes byte a byte y todos los contadores salvo el tiempo de pared. También comprueba los contadores en los dos logs históricos de backtest, pero no vuelve a ejecutar esos dos backtests en esta orden.

Para comprobar además los 4.104 registros contra el formato del productor, facilita el fichero original ordenado como argumento al script. El registro del productor no se redistribuye aquí. La comprobación compara todos los demás campos y exige que la arista entre puertos sea la única diferencia entre cada grafo cúbico del productor y su núcleo en la réplica. Sin ese argumento, la réplica completa sigue siendo reproducible contra su propia salida archivada, pero no se verifica el cruce con el original del productor.

Los hashes de los archivos de este snapshot están en `SHA256SUMS.snapshot` en la raíz del repositorio. `verify.log` conserva el recibo de la comparación histórica original. No hay cambio de alcance: un shard, no el censo global t=5 ni la exclusión t≤4.
