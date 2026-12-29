# A59. Ámbito par de P90

**VALID_WITH_SCOPE.** Revisión por el certificador independiente en H96. En el régimen par de P40, \(n=2m,\ m\ge14,\ g=1,\ h=k=0\), P90 excluye las cuatro raíces. Tomo como antecedentes P1–P2, P16, P23, P41–P42, P44, P75 y P87–89, estos últimos revisados en AUDIT57.md. La cadena completa hasta estos antecedentes y la cobertura global son objeto de A60.

## Raíz e inducción

P42 da centros adyacentes con dos o más padres comunes. Elija su número máximo \(s\) sobre todos los máximos E de \(m-2\) y todas las parejas. Hay a lo sumo cinco por la arista de los centros. Dos padres no se unen, pues añadirlos a E daría incremento siete en dos vértices. En \(J=V-E\) se tienen \(3|J|-2\) aristas. Al retirar los centros y los s padres se pierden \(12+5s-(1+2s)=11+3s\). Los restos de tamaños \(m-2,m-s\) tienen déficits 0 y 1. Los centros tienen contactos \((2,5-s)\), los padres \((3,3)\). El segundo resto es 3-degenerado también por un argumento directo. Añadir a E los centros y un padre común da \(3m-12+2+2+3+3=3m-2\) aristas sobre \(m+1\) vértices. Hay un core allí, así que el complemento y cada subconjunto suyo son 3-degenerados.

Todo estado descrito por un supuesto contraejemplo mantiene la partición en marcados C y dos restos \(L_z\) 3-degenerados. Se conservan el grafo marcado, sus contactos exactos en ambos restos, \(a_z=m-|L_z|\) y \(F_z=e(L_z)-3|L_z|+6\) igual a 0 o −1. Se tiene \(|C|=a_0+a_1\). Una demanda necesaria exige mostrar un vértice x de algún resto z. Se enumeran su vecindad marcada \(Q\) y su grado d dentro del resto. P1 al quitarlo implica \(d\ge3+F_z\). Las demandas de pelado exigen \(d\le3\). En las de soporte de grado 5, 6, 7 hay respectivamente al menos 2, 3, 4 contactos marcados dentro de la parte correspondiente, de modo que también \(d\le3\). El contacto con el resto opuesto t satisface \(0\le8-d-|Q|\le3-F_t\), luego \(1\le|Q|\le6\). Sólo se toman vecinos con contacto disponible. El nuevo valor \(F_z+3-d\) y las actualizaciones de incidencias corresponden exactamente a retirar x. Se puede ignorar información sobre las elecciones antiguas. Si un estado se realiza, cualquier demanda escogida proporciona al menos un hijo realizable.

Con \(B(j)=\max(0,2j)\), para todo \(S\subseteq C\) el exceso \(D_z(S)=F_z+e(S)+\sum_{v\in S}(d_{L_z}(v)-3)\) es a lo sumo \(B(|S|-a_z)\). Para la nueva fila las dos cotas de los lados se escriben
\[
d+|Q\cap S|\ge\max\{D_z(S)+3-B(|S|-a_z-1),\
D_t(C-S)+5-B(|C-S|+1-a_t)\}.
\]
En los marcados se exige \(e(S)\le3|S|-6+B(|S|-14)\) a partir de tres vértices y \(e(S)+|Q\cap S|\le3|S|-3+B(|S|+1-14)\) desde dos. Es la envolvente válida para todo \(m\ge14\). Las cotas se aplican con restos de tamaño al menos cuatro, tres después del tanteo. El core que queda al pelar C, si tiene a lo sumo once vértices y es no vacío, contradice P1 por \(3\cdot11<28+6\).

En joint90.cpp las tablas de mínimos sobre superconjuntos y máximos sobre subconjuntos evalúan estas condiciones recorriendo \(W\subseteq Q\). Para cada S el caso exacto ocurre con \(W=Q\cap S\). Los demás casos sólo debilitan la desigualdad correspondiente. Mi traducción audit90.cpp usa las dos cotas anteriores y calcula directamente el máximo de \(f(S)\pm|Q\cap S|\) por transformación por bits, reemplazando el par \(a,b\) por \(\max(a,b),\max(a,b\pm1)\). Con hasta 15 bits, \(e(S)\le105\), \(-46\le D_z(S)\le30\) en estados que pasan y los cambios de las envolventes son de a lo sumo 15, dentro del rango de los enteros con signo usados.

## Demandas y simetría

* En \(L_z+S\) de tamaño \(m-r,\ r\ge1\) y exceso cero se tiene saturación. El lado es 3-degenerado, como también cuando el exceso del opuesto es positivo. Se pueden pelar marcados de grado a lo sumo tres reservando intacto el resto. Si queda un bloqueo, algún x del resto tiene grado a lo sumo tres en ese subgrafo. El pelado en joint90.cpp es secuencial y en audit90.cpp por rondas.
* Si ambas partes marcadas son no vacías y están bloqueadas, la ausencia de tal x en ambos restos formaría dos cores. La demanda de lado 2 ramifica sobre la **unión** de los testigos admisibles de los dos lados. La versión independiente por defecto extiende esta regla a pares de residuos no vacíos tras el pelado. Al menos uno de los dos lados originales es 3-degenerado y conserva esa propiedad al retirar sus marcados pelables. El contraste sin simetrías usa la disyunción literal de P90.
* En un máximo expuesto las cotas de grado son tres en él y cinco en su complemento. Para \(r=1\) se pide soporte triangular bajo y cobertura de cada arista baja por cada grado tres, y se prohíbe la clique de cuatro bajos. Para \(r\ge2\) los padres son independientes. En \(r=2\) cada seis con dos padres pide un compañero seis común adyacente. Si dos centros adyacentes tienen padre común, P89 obliga a cada grado tres a ver un centro y P41 a omitir a lo sumo un padre común cuando ve sólo uno. El límite global s vale también para un máximo diferente del inicial. Añadir un nuevo padre común aumenta en uno la cuenta visible. Se comprueba antes del paso que ésta sea menor que s y que ningún grado tres visible omita ambos centros. Las comprobaciones posteriores pueden detectar infracciones adicionales.
* Para \(r\ge3\) un seis no puede tocar dos padres, pues ganaríamos diez aristas por tres vértices. En \(r=3\) P23 da el compañero siete de un siete con tres padres. Para \(r\ge4\) ya sería imposible por ganancia trece en cuatro vértices. Exigir sólo el compañero en el original es seguro. En \(r=3\) la ausencia de diamante en los seises deja a lo sumo un tercer vértice por arista del triángulo. P75, P88 y P89 dan un grado tres que lo omite y mínimo cinco en el complemento tras su retirada. La demanda de grado tres en el máximo unido al triángulo obliga a omitirlo porque ya se tiene grado al menos tres en el máximo. Para un candidato de grado j exterior hay a lo sumo \(j-5\) contactos con ese triángulo. Estos cálculos usan el grado total en el lado correspondiente, que puede diferir del grado d dentro del resto.
* Las filas con ambas cuentas iguales y vecindad idéntica fuera del par admiten la transposición. La relación es transitiva por conjugación. Las permutaciones internas de cada clase preservan todos los datos de estado y conducen a hijos isomorfos para opciones con igual resto, grado y número de contactos por clase. El límite s es universal, sin referencia posterior a los índices de la raíz. Basta permutar etiquetas del estado, sin suponer simetría del grafo desconocido. La clave reserva 15 bits de máscara y distingue d y lado. La implementación independiente agrupa sólo gemelos de las filas iniciales y en el último contraste suprime todas las identificaciones.
* La penalización por \(a_z\ge8\) sólo ordena las demandas. Una lista imposible refuta el estado. Una rama viva en tamaño 15 o con \(a_z>10\) da fallo. Cada hijo aumenta \(|C|\) en uno. El agotamiento sin esos fallos implica por inducción que ninguna raíz representa el contraejemplo.

## Tres contrastes

| s | joint90 con UBSan | audit90 con residuos | audit90 literal sin simetría |
|---:|---:|---:|---:|
| 5 | 604 | 666 | 33690 |
| 4 | 15275 | 19756 | 550168 |
| 3 | 103907 | 123693 | 1204622 |
| 2 | 136570 | 191908 | 653210 |

Todas las ejecuciones salieron con código cero y ninguna rama viva al límite. En las independientes el mayor \(a_z\) fue 8. El original compilado con sanitización reprodujo exactamente datos/joint90.txt, comparando sin retornos de carro. El segundo código comprueba además simetría y diagonal del marcado, regularidad, no negatividad y déficits por aserciones. Los dos últimos recorridos se detendrían con fallo al superar tres millones de entradas por raíz.

~~~sh
set -eo pipefail
ulimit -s 65536
g++ -std=c++20 -O3 -march=native -fsanitize=undefined -fno-sanitize-recover=all -Wall -Wextra -Wpedantic pruebas/joint90.cpp -o datos/audit90_ref.bin
{ for v in 5 4 3 2; do echo "$v"; datos/audit90_ref.bin "$v" || exit $?; done; } | diff --strip-trailing-cr - datos/joint90.txt
g++ -std=c++20 -O3 -march=native -Wall -Wextra -Wpedantic pruebas/audit90.cpp -o datos/audit90.bin
for v in 5 4 3 2; do datos/audit90.bin "$v" || exit $?; done > datos/audit90.txt
bash pruebas/audit90plain.sh
~~~

Prefijos SHA-256 de los ficheros revisados. joint90.cpp 39576F842B300626FF2B, joint90.txt 2B1F4ACE6513F401C610, audit90.cpp E85553653DDE45F85F71, audit90.txt 29A6A4769CF6164FEB1C, audit90plain.sh 8880B7AC5826E04A3D3C. Los registros audit90plain5, 4, 3 y 2 en datos, extensión txt, tienen respectivamente 8621C9D8D3B74A3A5D7C, 783913EF89674E9A0E51, 0F64CED345A573103880 y 66E16B82CFEE2C7336C1.
