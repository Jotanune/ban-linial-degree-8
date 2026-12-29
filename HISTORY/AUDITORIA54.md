## A54. Ruedas, cadenas de triángulos y exclusión del diamante

**VALID_WITH_SCOPE.** Revisión independiente del certificador de P81–P83, ACTIVE_PROOF.md 9a20038c196f38e2d3a3, prefijo SHA-256. Se presuponen P1, P15–16, P21, P23, P40, P43, P54 y para el corte par la observación general del cambio de máximo de P75. P81 trata la rueda en ambas paridades con la condición de no extensión en la capa seis. La afirmación restante sobre el padre y P82–P83 se limitan a \(n=2m+1,\ 13\le m\le30,\ g=0,\ h\in\{0,1\}\) en P40. Se trabaja siempre bajo la hipótesis de que no hay dos cores disjuntos.

### P81–P82

El triángulo C gana nueve aristas al añadirlo a T, dando un máximo de m. En orden impar su complemento tiene mínimo cuatro y obliga a pelar \(T+C\). En orden par, un grado tres en el otro lado obligaría a que fuera de grado seis en J y vecino de todo C, por la retirada de P75. En ambos casos los tres miembros de C son cuatros, luego un grado tres z pertenece a T y omite C. El máximo \(X=T-z+C\) tiene sus grados tres en \(T-z\) y ninguno de éstos toca C. Se usa P54 cuando \(h=1\), ya que hace falta \(\delta(T-z)\ge3\) en tamaño \(m-4\).

En la rueda los cuatro testigos en T se distinguen por su pareja de contactos con el ciclo. Son independientes porque eliminar dos vecinos de grado tres perdería cinco aristas, frente a las seis necesarias hasta \(m-5\). La primera versión de P81 (a3c9d77cc772962051c1) apelaba además a independencia dentro de \(T-z_0\), que en general requeriría controlar \(m-6\). La versión auditada repara el punto. Los únicos que podrían ver a \(v_2,v_3\) desde \(T-z_0\) son \(z_3,z_1\) respectivamente, y ya ven a \(v_1,v_0\) en \(C_0\). No pueden ser grados tres de X. La arista baja \(v_2v_3\) incumple la cobertura.

En el caso impar, \(J-C_i\) tiene orden \(m+1\), por lo que retirarle un cuatro da un máximo de m que es 3-degenerado. La punta j necesita un vecino b también de grado cuatro allí. El mínimo cuatro en \(J-C_j\) obliga a \(bi\) y da nuevamente grado cuatro a b. Los testigos correspondientes de T son distintos y lo ven a él. Si b fuese de grado seis, tocaría a i,j y exactamente a un centro. Aparece la rueda centrada en este último. Por tanto b es de grado cinco y omite los centros. P23 da unicidad y la tercera punta obligaría al mismo padre. P43 aplicado al grado tres b en \(T+b\) lo impide.

Para P82, un tercer triángulo en una componente debe prolongar una arista del diamante inicial, dando el camino del enunciado, pues ya no puede usar la arista central. Las cuerdas producirían clique o rueda. Los padres b,c son distintos, ven sólo sus dos hijos entre los cuatro del camino y omiten a u. Tras quitar \(u,v,j\), el cuatro c requiere un vecino d que también quede a cuatro. No sirve b por independencia, i por unicidad de su padre ni k porque sólo perdió a u. Al ser vecino de c, d tiene grado al menos seis en J y ha perdido al menos dos contactos. Los dos testigos difieren por su contacto con j. Los diez vértices son distintos y cada uno alcanza grado cuatro en el conjunto, imposible por masa. P83 no necesita P82.

### P83. Raíz y envolvente uniforme

En \(L_0=T-z_i-z_j\) se pierden seis aristas por independencia, y en \(L_1\) se pierden \(4\cdot6+5-7=22\) respecto de J. Así se obtienen máximos de \(m-5,m-1\). Los cinco vértices retirados de J reciben desde los testigos respectivamente \(0,0,1,1,2\) contactos. Esto da las columnas iniciales \(2,2,1,1,1,3,3\) y \(3,3,3,3,3,3,3\). En particular, los dos testigos tienen tres contactos cada uno en el segundo resto.

Para orden \(m+j\le m\), el máximo de \(D\) es \(h-h(m+j)\). Para \(j\ge1\), la simetría da \(2j-1+h-h(m+1-j)\). La diferencia de déficits es cero entre \(j=-5\) y \(j=6\), y a lo sumo uno fuera. La envolvente B de P83 es por tanto válida desde tres hasta \(n-3\). De \(p(U)=|U|+6+h-D(U)\) y P15 se deducen las dos pruebas de degeneración de P83. En el segundo criterio, \(|V-U|\ge m\) equivale a \(m-|U|\ge-1\).

Si el pelado con el resto fijo deja W, algún x del resto debe satisfacer \(d+|Q\cap W|\le3\). Para \(W=\varnothing\) basta que el resto sea 3-degenerado, propiedad heredada por retirada. Como \(a_z\le9\), cada resto tiene al menos cuatro vértices y la retirada deja al menos tres. El nuevo valor \(F_z+3-d\) es no negativo y a lo sumo uno. Esto permite \(d=2\) sólo cuando \(F_z=0\). Desde la otra parte \(8-d-|Q|\le4-F_{1-z}\), por lo que \(1\le|Q|\le6\). No se exige que el resto siga siendo máximo, ni se resta el grado de x hacia el otro resto en la actualización de \(F_z\).

### Segundo verificador y cobertura de cada rama

[audit83.cpp](pruebas/audit83.cpp), 03fbc439e750ea85718b, resuelve también A55–A56. Es una implementación independiente que reúne ambas familias de cotas en una tabla por lado, usando el valor real del estado \(F_z\), sin la codificación complementaria de los programas del coordinador. Para \(A\subseteq C,\ t=1-z,\ \bar A=C-A,\ D_z(A)=D(L_z+A)\), una retirada de grado d debe cumplir
\[
 d+|Q\cap A|\ \ge\ M_z(A)=
 \max\{D_z(A)+3-B(|A|-a_z-1),\
 D_t(\bar A)+5-B(|\bar A|+1-a_t)\}.
\]
El primer término comprueba \(L_z-x+A\) y el segundo \(L_t+x+\bar A\). El resto de cotas sobre los lados ya se comprobó en el padre. Para la parte marcada se comprueba \(e(A)+|Q\cap A|\le 3|A|-3+b(|A|+1-13)\) si \(|A|\ge2\), donde \(b(j)=\max(0,2j-1)\). La corrección es cero hasta orden trece. Para cada máscara Q se calcula el máximo sobre A de \(M_z(A)-|Q\cap A|\), y de la holgura invertida de la cota interna, con signo positivo en la intersección. En cada bit aún sin procesar con valores \(a,b\), la transformación de signo \(\sigma\) produce \(\max(a,b),\max(a,b+\sigma)\) para excluir o incluir el bit de Q. Por inducción abarca todos los subconjuntos. Los enteros de ocho bits con signo son suficientes. Con \(|C|\le15\), \(D_z\ge-45\) y \(D_z\le30\) en las tablas aceptadas, B se mantiene entre cero y 30 y la transformación añade o resta como máximo quince. Se usan máscaras sin signo de 32 bits.

Se ensayan todos los pares \((d,Q)\) compatibles con contactos positivos y grado ocho, y se filtran por las cotas y las demandas. La demanda elegida ha de tener al menos una fila real si hay realización, y se recorren todas sus opciones. Las tablas se reutilizan sólo una vez fijados los hijos. Si se alcanza un estado que pasa los filtros al tamaño límite, se supera \(a_z=9\) o se exceden tres millones de nodos, el verificador sale con error. No hay reducción por simetrías en P83 ni P84.

~~~sh
g++ -std=c++20 -O3 -march=native -Wall -Wextra -Wpedantic pruebas/audit83.cpp -o datos/audit83.bin
datos/audit83.bin 83 > datos/audit83.txt
~~~

Revisé y reproduje [diamond83.py](pruebas/diamond83.py) 7997d3db80cb42c36edc y [su salida](datos/diamond83.txt) 0c6812166b9bd73f16ce. En [el segundo recorrido](datos/audit83.txt) 19919127534a16c833d0 hay los mismos **46 estados**, con poblaciones \(1,7,20,16,2\) en tamaños siete a once, margen máximo ocho y trece ampliaciones de grado propio dos. Ninguna llega a doce. El árbol sólo parte de P81 y después utiliza el perfil y las demandas de degeneración de P83. No se ha usado aún P84 ni P85.
