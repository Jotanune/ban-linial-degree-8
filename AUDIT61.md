> [Frozen original](HISTORY/AUDIT61.md) · [P11 correction](FINAL_PROOF/P11_CORRECTION.md) · [Final Lean status](LEAN/STATUS.md)  
> Historical internal audit. Relative links below point into the preserved source extracts.

# A61. Control auxiliar H97 desde el triángulo de P6

**VALID_WITH_SCOPE.** El control es lógicamente independiente de las conclusiones de P41–P90. Cubre ambas paridades que deja P40. Utiliza resultados anteriores a P41 y un motor de búsqueda que comparte rutinas con el de la prueba final. Esta revisión independiente del certificador comprueba el código y los dos registros conservados, sin volver a generar los árboles. Se mantiene el dictamen de A60.

| Fichero | SHA-256 |
|---|---|
| [profile97.cpp](HISTORY/pruebas/profile97.cpp) | 2ef0479a560225c19fc7bf7273ab090e0e1b9cb2a4cee7e3ea06675b45d840fb |
| [profile97_0.txt](HISTORY/datos/profile97_0.txt) | e4a79b1a3dface064d2053384732746463cbc39376c3ff7b449721cf6a02c233 |
| [profile97_1.txt](HISTORY/datos/profile97_1.txt) | 61e9a1c29bd0bfbadaa1de6e0af32debbed85cbdee9e27209d4787feb47e4cba |

## Raíz y normalización

Sean \(n=2m+\epsilon\), \(h=h(m)\). Por P40, \(m\ge14-\epsilon\), \(k=0\), \(g=1-\epsilon\), \(0\le h\le\epsilon\) y \(s=g+h\). P6 da un triángulo K de grado cinco en el marco H, con tres vecinos por vértice en cada uno de \(L_0=X,\ L_1=H-K\). Ambos son 3-degenerados, el segundo por herencia al retirar una arista activa. Sus tamaños son \(m-1,m-2+\epsilon\). Como \(p(X)=q-1=m+5+h\), su déficit ordinario es h. De \(e(H)=3|H|-3-s\) se quitan doce aristas por K. El déficit de \(H-K\) es s.

En las líneas 27–30 y 221–230 la constante de código H es \(\epsilon\). La cantidad de la tabla ex es
\[
E(U)=e(U)-3|U|+6+h-\epsilon.
\]
En particular \(f_z=-E(L_z)\) empieza en \(\epsilon,1\), incluso para el caso impar \(h=0\). Con \(a_z=m-|L_z|\), \(C\) marcado y \(d_z(v)=|N(v)\cap L_z|\), las líneas 93–105 calculan
\[
E(L_z+S)=-f_z+e(S)+\sum_{v\in S}(d_z(v)-3).
\]
Para \(t=|U|-m\) y profundidad 2 el límite de surplus es
\[
B(t)=\max(0,2t-\epsilon)-\epsilon\,[-2\le t\le2+\epsilon].
\]
P1, \(h(m-2)=h\) de P16 y la simetría por complemento dan la resta completa en ese intervalo. Fuera basta \(h\le\epsilon\) y el déficit ordinario no negativo hasta m. Para S por sí solo se usa el límite ordinario con el menor m posible, \(3|S|-6+\max(0,2(|S|-14+\epsilon)-\epsilon)\), también al tantear una fila. Los restos tienen al menos cuatro vértices antes del tanteo, pues el programa falla si \(a_z>10-\epsilon\). Ambos lados de cada consulta tienen entonces al menos tres. El filtro de core marcado de orden a lo sumo \(11-\epsilon\) es válido por \(3(11-\epsilon)<n+6\).

## Pelado y disyunción

Con \(Y=L_z+S,\ \bar Y=V-Y,\ r=m-|Y|\), las tres condiciones de la línea 119 justifican por separado la 3-degeneración de Y.

1. Si \(r\ge1-\epsilon\) y \(E(Y)\ge-\epsilon\), entonces \(|\bar Y|>|Y|\) y \(|\bar Y|\ge m\). Un core en Y impondría \(p(Y)=p(\bar Y)\ge|\bar Y|+6+h\) por P15, contra \(p(Y)\le |Y|+6+h\).
2. Si \(r\ge-\epsilon\) y \(E(\bar Y)>-\epsilon\), entonces \(|\bar Y|\ge m\) y \(p(\bar Y)<|\bar Y|+6+h\). P15 fuerza un core en \(\bar Y\).
3. Si \(E(\bar Y)>0\), se tiene directamente \(e(\bar Y)>3|\bar Y|-6\).

Se pelan los marcados de grado a lo sumo tres, manteniendo el resto intacto. Si queda un bloqueo W de marcados, alguno del resto tiene grado a lo sumo tres en \(L_z+W\). Para \(W=\varnothing\) se añade siempre esa demanda por herencia. Las líneas 123–128 comprueban además los cortes con ambas partes marcadas no vacías y ya bloqueadas. Sin un testigo de grado bajo en alguno de los dos restos habría dos cores disjuntos. Las líneas 163–167 conservan la unión de las opciones, incluidos ambos lados cuando proceda. No es preciso que el lado que proporciona un testigo para un corte sea el mismo que para otro.

## Enumeración e inducción

Cada demanda se satisface por un vértice x de un resto z con grado propio \(d\le3\), máscara marcada Q y \(u=8-d-|Q|\) contactos con el resto opuesto. Al retirarlo \(f'_z=f_z+d-3\) y \(a'_z=a_z+1\). Como \(a_z\ge1\) y \(B(t)\le0\) para \(t\le0\), tanto la retirada como la inserción en el opuesto dan \(3-f_z\le d\le3\) y \(0\le u\le3+f_{1-z}\). Por inducción \(f_z\in\{0,1\}\) y \(Q\ne\varnothing\). Las líneas 152–159 recorren todos esos grados y subconjuntos de posiciones con capacidad. State::take actualiza los contactos exactos.

Para todo S de tamaño l, las tres condiciones anticipadas son
\[
\begin{aligned}
 e(S)+|Q\cap S|&\le3l-3+\mathrm{small}(l+1) &&(l\ge2),\\
 E(L_{1-z}+S)+u+|Q\cap S|-3&\le B(l+1-a_{1-z}),\\
 E(L_z+S)+3-d-|Q\cap S|&\le B(l-1-a_z).
\end{aligned}
\]
Las dos primeras se calculan por mínimos sobre superconjuntos de \(W\subseteq Q\), la última por máximos sobre subconjuntos de \(W\cup(C-Q)\). En cada caso \(W=S\cap Q\) verifica S exactamente y el resto de comparaciones aplicables a S debilitan su desigualdad. La constante 10 para \(l<2\) no impone restricciones.

El precio de las listas sólo ordena las demandas. La simetría agrupa filas de iguales contactos y adyacencias coincidentes fuera del par, que admiten transposición y por tanto todas las permutaciones internas a la clase. La clave reserva 15 bits para la máscara y separa resto y grado. Sólo se agrupan opciones admisibles para la demanda ya elegida. Los estados hijos son isomorfos incluso si se intercambia una fila de la raíz con otra posterior, pues ningún filtro conserva un papel distinguido para K. La inferencia no supone simetrías del grafo original. Toda realización obliga a un hijo realizable y cada hijo aumenta en uno el número de marcados.

## Registros

| Argumentos | Nodos | Con ampliación | Hojas refutadas | Nodos de tamaño 14 | Tamaño 15 |
|---|---:|---:|---:|---:|---:|
| 0 2 | 2 764 530 | 403 871 | 2 360 659 | 882 | 0 |
| 1 2 | 894 521 | 165 371 | 729 150 | 26 | 0 |

Reconté las columnas de cada fichero. Todas las filas de tamaño 14 tienen cero ampliaciones. El límite de tres millones, la salida del intervalo de los restos o una rama viva con quince marcados devolverían fallo propagado a la raíz. Ambos registros concluyen con tree exhausted. Por inducción finita las dos raíces quedan excluidas bajo P40. Así se obtiene el control auxiliar pedido de todo el tramo final, sin usar P42, P54 ni los filtros de máximos de P81–P90.
