## A50. Exclusión de cinco puntas independientes en la rama impar saturada

**VALID_WITH_SCOPE.** Auditoría independiente del certificador sobre P73 de ACTIVE_PROOF.md, versión 342546019c5fb703d9ac (prefijos SHA-256). Para un hipotético contraejemplo con \(n=2m+1,\ 13\le m\le30,\ g=h=0\), se tiene \(s\le4\) en P72. Se presuponen P1, P11, P15–16, P22–23, P41, P43 y P72, y la cota de masa de un core. De P70 se usa la inducción de cobertura de A48. No se usan sus reglas específicas para ausencia de \(K_4\).

### Cuentas y cobertura

Por P72 bastan cinco puntas, repartidas en \((3,1)\) o \((2,2)\) salvo permutar las alas. Los centros tienen tres contactos menos la cantidad de puntas retiradas en cada ala. Cada punta ve a ambos centros y mantiene tres contactos por ala. Estas incidencias fijan las dos raíces. En cada estado de tamaño \(k=|C|\), los restos \(L_z\) son máximos de tamaño \(m-a_z\), con \(a_0+a_1+1=k\). Si \(a_z\le9\), su orden es al menos cuatro. Su mínimo es tres por \(h=0\) y un grado tres existe por P1. Retirar tal vértice x conserva el máximo, incluso en orden tres. El otro resto recibe a lo sumo tres incidencias desde x, luego \(Q=N(x)\cap C\) tiene tamaño de dos a cinco. La actualización resta una plaza en el lado z a cada miembro de Q.

Para \(A\subseteq C,\ t=1-z,\ u=|A|-a_t\) y \(b(j)=\max(0,2j-1)\), las cotas independientes para x son
\[
 |Q\setminus A|\ge E_t(A)+2-b(u+1),\qquad
 |Q\cap A|\le 3|A|-3-e(A)+[|A|=13]\quad (|A|\ge2\text{ en la segunda}).
\]
En efecto x aporta \(5-|Q\setminus A|\) a \(L_t+A\). P1 cubre desde tres hasta \(n-3\) por \(h=0\) y simetría. Incluso en el caso extremo \(m=13,\ |A|=13\), se permite \(e(A+x)\le37\). Eliminar un estado si el pelado de C deja un core de hasta diez vértices es válido por \((n+6)/3\ge11\).

Se exige un grado tres de cada resto. Se pide uno que evite A si el máximo \(L_z+A\) no tiene grado tres visible. Se exige también evitar el residuo del pelado de A con \(L_z\) fijo cuando \(L_z+A\) es máximo de orden a lo sumo m, o la parte opuesta tiene exceso positivo. En el primer caso el complemento tiene mínimo cuatro o más. En el segundo, por P15 contiene un core. Así \(L_z+A\) es 3-degenerado. En el residuo no vacío sólo un grado tres del resto que lo evite puede iniciar otra eliminación.

### Reglas para \(Y=L_z+A\) máximo de \(m-r\), con \(r\ge1\)

* En \(r=1\) la triangulación de cada arista baja en J y la cobertura por \(Y_3\) se justifican como en A49. Para un bajo i, en \(J-i\) sus vecinos bajos tienen grado cuatro. Un ciclo de longitud l entre ellos perdería a lo sumo \(3l\) aristas al retirarse. Como \(e(J-i)=3m-2\), se excedería \(f(m+1-l)\) en una unidad, pues \(3\le l\le5\). Esto verifica P22 en cualquier corte usado. El filtro adicional de independencia del soporte de cada arista se sigue del mismo bosque.
* Para \(r\ge2\), dos padres adyacentes aportarían siete aristas en dos añadidos. Son independientes. En \(r=2\), si un seis ve dos padres, pasar uno a Y exige triangular la arista del seis con el otro. El tercero sólo puede ser otro seis vecino de los tres. Para dos seises adyacentes con padres comunes, la restricción de P41 se conserva al pasar de todos los padres a cualquier subconjunto visible. Quien ve sólo un centro omite a lo sumo un padre visible. Quien omite los dos ve a todos los padres visibles y hay a lo sumo dos por P43. Se comprueba también para un candidato que sea grado tres de Y.
* Para \(r\ge3\), un seis no puede ver dos padres porque los tres aportarían diez aristas. Con tres padres de un siete, en \(r=3\) se pasan dos a Y. Al triangular la arista baja con el padre restante, el tercero no puede ser padre por independencia ni seis por la regla anterior. Debe ser un siete que ve a los tres y al siete original. Para \(r\ge4\), los cuatro vértices iniciales ya aportarían trece aristas, imposible.

Cuando un tercero o compañero falta en \(C-A\), necesita dos, tres o cuatro contactos específicos allí para alcanzar, respectivamente, grado cinco, seis o siete en J. El mínimo tres del resto oculto obliga a que sea de grado tres en ese resto, sin más contactos en \(C-A\). Así cada demanda tiene al menos una opción en cualquier realización. Elegir una de ellas por el número de opciones y el tamaño de los restos no exige testigos distintos. Recorrer todas las filas compatibles con la demanda elegida conserva alguna rama de cada realización posible. Ningún algoritmo identifica estados por simetría.

### Verificación de los dos recorridos

Revisé [joint73.cpp](pruebas/joint73.cpp) a0fb0ef13e67835dc92d y reproduje [joint73.txt](datos/joint73.txt) edbda1cb7ee0eba85f7a sin diferencias con argumentos 3 1 y 2 2, en ese orden. Su filtro \(Q=\{u,v\}\) es correcto porque el testigo omite todos los extraídos de su lado y todas las puntas. Habría sido de grado tres en el resto original y añadiría una sexta punta independiente.

El segundo programa [audit73.cpp](pruebas/audit73.cpp) f69804aa7c156175f118 adapta el verificador de A48. Filtra directamente los dominios de las \(\sum_{j=2}^5\binom{13}j=2366\) filas mediante tablas de intersección. Detecta ciclos de enlace por unión de componentes. Conserva el lado de procedencia de cada vértice extraído. Si x omite los extraídos de su propio lado, era de grado tres en el resto inicial. Entonces se aplica P72 con el número inicial b de puntas de la otra ala. Si x omite ambos centros debe ver al menos \(b+3\) puntas, y si ve uno, al menos \(b+1\). Si ve ambos, ha de ver al menos una punta, incluso cuando haya tocado extraídos del lado opuesto. Estas condiciones adicionales pueden reducir el árbol. Además se rechaza directamente la terna imposible en \(r\ge4\).

~~~sh
ulimit -s 65536
g++ -std=c++20 -O3 -march=native -fsanitize=undefined -fno-sanitize-recover=all -Wall -Wextra -Wpedantic pruebas/audit73.cpp -o datos/audit73.bin
datos/audit73.bin > datos/audit73.txt
~~~

[Registro independiente](datos/audit73.txt) 45181b6a08c50188be7d. Se indican estados visitados y estados que admiten opciones en todas las demandas.

| Tamaño | (3,1) | (2,2) |
|---|---:|---:|
| 7 | 1 / 1 | 1 / 1 |
| 8 | 6 / 6 | 56 / 56 |
| 9 | 285 / 260 | 2016 / 1035 |
| 10 | 16830 / 3765 | 52415 / 3900 |
| 11 | 43960 / 1800 | 39150 / 140 |
| 12 | 14200 / 800 | 140 / 0 |
| 13 | 980 / 0 | 0 / 0 |

En total 76 262 y 93 778 estados, con \(\max a_z=7,6\) respectivamente. Ambos programas terminaron con código cero y sin diagnóstico de comportamiento indefinido. Una rama con \(a_z>9\) o superviviente a tamaño trece habría dado error, así como superar los dos millones de estados por raíz en el segundo programa. Por inducción quedan excluidas ambas raíces. Esta auditoría no descarta cinco puntas con \(h=1\), ni cuatro puntas con \(h=0\).
