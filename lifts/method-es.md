# Criba de 5-lifts A5 para Erdős–Gyárfás #64

Los dos snarks de Loupekine (HoG 1215 y 1217) no admiten una asignación A5 con las monodromías necesarias sobre todos los ciclos simples de longitud potencia de dos. Para los ficheros no bipartitos de Markström, la criba exhaustiva de las bases listadas produjo lo siguiente:

| Fuente | Bases | Asignaciones A5 tras criba simple | C4=C8=C16=0 | Menor C32 en ese subconjunto |
|:---|---:|---:|---:|---:|
| Markström n=26 | 23 | 7 | 1 | 734868 (línea 8, lift n=130) |
| Markström n=28 | 251 | 71 | 53 | 604778 (línea 95, lift n=140) |

Las asignaciones se cuentan módulo conjugación simultánea de las hojas, no como un censo de grafos lift no etiquetados. Se requiere que las permutaciones generen el grupo A5 completo, de orden 60. Ninguna asignación en los conjuntos estudiados evita todos los ciclos prohibidos. Ambos testigos guardados tienen C32, C64 y C128, con listas explícitas verificadas contra sus aristas. No concluimos nada sobre otros cocientes, tensiones impares, grupos propios, ni sobre la conjetura general.

## Motor y verificación

Una familia de permutaciones puede normalizarse por relabeling local de las cinco hojas para que el árbol de expansión use identidades. Cada ciclo simple de longitud potencia de dos de la base necesita que su monodromía sea un 5-ciclo: las demás clases pares dejan alguna órbita que produce un ciclo de longitud potencia de dos. La criba de dominios de una y dos variables únicamente elimina valores sin soporte. La simetría global se rompe con el estabilizador del prefijo elegido.

Un ciclo simple del lift puede proyectarse a un paseo con vértices repetidos. Para un paseo aprendido, el motor recorre las cinco etiquetas iniciales de hoja, aplica las permutaciones dirigidas y sólo bloquea una asignación cuando existe **cierre y distinción de todos los estados (vértice de base, hoja actual)**. Un paseo que cierra pero repite un estado no se bloquea por esa razón. El detector directo diferencia un testigo, ausencia exhaustiva y presupuesto agotado; entre las longitudes se incluye 128 cuando cabe. El verificador SAT independiente selecciona subgrafos 2-regulares de longitud prefijada y elimina subtours; devuelve un ciclo simple cuando la selección es una sola componente.

Desde `lifts5/`, con Python 3.10+, NetworkX y `python-sat`:

```sh
g++ -O3 -std=c++17 lift5.cpp -o lift5
g++ -O3 -std=c++17 lift5_ac.cpp -o lift5_ac
g++ -O3 -std=c++17 count_lift.cpp -o count_lift
./lift5 inputs/hog1215.in 15 results/replay_hog1215 cegar
./lift5 inputs/hog1217.in 15 results/replay_hog1217 cegar
./lift5 inputs/m26_08.in 15 results/replay_m26_08 cegar
./lift5 inputs/m28_095.in 15 results/replay_m28_095 cegar
./lift5_ac inputs/m28_074.in 180 results/replay_m28_074 cegar
./count_lift results/m26_08.first.edges results/m28_095.first.edges
python verify_lift.py m26_08 m28_095
python cycle_sat.py results/m26_08.first.edges 32 64 128
python cycle_sat.py results/m28_095.first.edges 32 64 128
```

`results/status.csv` apunta al registro exhaustivo de cada caso; para líneas 25/72/74 de n=28 prevalece el registro de reintento con propagación más fuerte, no la primera búsqueda truncada. `results/m26_all.counts` y `results/m28_all.counts` guardan los conteos sobre todos los representantes A5 que pasaron la condición simple. Las entradas normalizadas están en `inputs/` y se pueden regenerar con `python input.py` y `python input28.py`.

## Datos de origen

- House of Graphs: https://houseofgraphs.org/graphs/1215 y https://houseofgraphs.org/graphs/1217
- Markström, índice de bases cúbicas 3-conexas con longitudes evitadas: http://abel.math.umu.se/~klasm/Data/cubicavoidcycle/
- Definición de la pregunta: https://www.erdosproblems.com/64
