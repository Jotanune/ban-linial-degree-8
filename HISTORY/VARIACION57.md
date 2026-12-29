# H57. La rueda bajo unicidad no admite déficit uno

## Alcance y notación

Se supone un contraejemplo en la rama \(g=0\), \(n=2m+1\ge27\), \(h\in\{0,1\}\), con la hipótesis **U** de P43 y la rueda de P45. En particular \(c=m+1\). Se usa la notación de ESTRUCTURA52.md salvo que miramos el complemento de B en vez del de A. Las alas \(A,B\) son máximos de orden \(m-2\). En \(J=A+W=V-B\) los padres de la rueda son \(v,w\), los centros \(G_0=\{i,j,u\}\) tienen grado seis, y el centro de la rueda es \(u\). Escribimos \(M=|J|=m+3\), \(P=J_5\), \(I=P-\{v,w\}\). Se escribe \(d_J\) para el grado en J y \(J_r\) para la capa correspondiente.

Por P2, P21 y P45, \(P\) es independiente y los vértices de I son precisamente los de grado cinco de A que no ven W. En particular ningún grado tres o cuatro de A es padre. Se llama hijo de un padre a un vecino suyo en \(J_6\), y un padre activa si al quitarlo de J aparece una arista entre vértices de grado cinco.

## V57.1. Barrera de los movimientos unitarios de coste cero

En una cadena de cortes doblemente 4-degenerados de valor q unidos por movimientos unitarios, entre dos lados core de orden mínimo c, los picos de orden mayor que \(c+1\) se pueden suprimir. En efecto, por P3 hay un único lado core. Éste sólo puede cambiar de orientación cuando al ceder un vértice el nuevo core del lado opuesto tenga al menos c vértices, lo que exige que el core anterior tenga orden c.

Un pico \(C,C+x,C+x-y\) con \(|C|>c\) y \(x\ne y\) exige que \(x,y\) tengan grado 4 en \(C+x\). No se ven, pues en otro caso \(y\) tendría grado 3 en C. El movimiento de \(y\) primero conserva q y la doble 4-degeneración. El lado opuesto al nuevo \(C-y\) tiene tamaño menor que c y \(C-y\) es por tanto el core. El pico se cambia por el valle \(C,C-y,C-y+x\). Los retornos inmediatos se suprimen. La suma de alturas sobre c disminuye en cada operación.

Los picos restantes de altura uno son P7 y los cambios de orientación en c son P3. Así los catorce óptimos mínimos de P45 permanecen cerrados entre los de su tamaño incluso permitiendo las ampliaciones de P35 y cadenas unitarias neutrales arbitrariamente largas.

## V57.2. Una excursión inmediata por q+1

Una excursión de dos pasos unitarios \(q,q+1,q\) desde un óptimo mínimo de P45, con cortes doblemente 4-degenerados, tampoco da una salida directa.

Si se mueve \(x\) del exterior D al core C, \(d_D(x)=5\). En \(C+x\) sólo x puede salir con ganancia uno. Si se trae otro \(y\) desde \(D-x\), debe ver a x para que \(C+x+y\) sea un core, pues el lado opuesto es 3-degenerado. Así \(d_D(y)=4\) y se pueden incorporar primero y, luego x, sin coste.

Si se mueve \(x\) de C a D, \(d_C(x)=5\). Traer otro vértice de \(C-x\) a \(D+x\) requiere que sea un ajustado de C vecino de x. Se puede mover primero ese ajustado, cambiando la orientación por P3, y luego x a coste cero. En cambio, si se devuelve desde \(D+x\) un \(y\ne x\), entonces \(d_D(y)=3\) y no ve a x. El marco \(C+y\) es uno de los cuatro de P45 por la tabla E52.6. Allí x tiene grado cinco. Si fuese aislado entre los bajos, \(C+y-x\) tendría mínimo cinco, imposible. Así x está en el diamante y el resultado es de la familia de P45.

Estos argumentos no suponen que toda excursión con meseta de valor q+1 sea de dos pasos. El paso decisivo usa en su lugar traslados colectivos entre las alas.

## V57.3. Sólo activan los dos padres de la rueda

Si \(x\in I\), todos sus hijos \(a\in J_6\) pertenecen a A y omiten \(v,w\). En efecto \(x\) no ve W. Si \(d_A(a)\) es tres o cuatro, E52.2 y E52.4 fuerzan todos sus contactos con W dentro de \(G_0\) porque \(d_J(a)=6\). Si \(d_A(a)=5\) y sólo toca a v en W, la arista \(xa\) sería una arista baja en \(J-v\) fuera del diamante, contra E52.5. Lo mismo vale para w. El caso \(d_A(a)=6\) es inmediato.

Supongamos que \(x\in I\) activa. Entonces, por P16, \(J-x\) tiene un triángulo bajo. Como P es independiente y los hijos de x omiten \(v,w\), el triángulo consiste en tres hijos o bien en dos hijos y otro padre \(x'\in I\). En ambos casos todo \(b\in B_3\) ve a x por U aplicada al exterior \(B+x\). Fijemos uno, que existe por P21. Ya ve a \(u,v,w\) por P45.

En los dos casos trasladaremos por P7 el triángulo al otro lado, obteniendo un marco mínimo \(H^*\) con exterior \(D^*\) de tamaño \(m-1\). Los cuatro vértices añadidos a B son x y el triángulo, todos de A y sin contactos con v ni w. Por ello \(u,v,w\) conservan en \(D^*\) grado al menos 4, pues u tiene sus cuatro vecinos de W y v,w conservan grado cinco. Aun quitando de \(D^*\) un vértice de A, los tres conservan grado al menos 4. En particular un vértice \(\xi\) de grado tres en \(D^*\) no es ninguno de \(u,v,w\). En las dos aplicaciones b emplea sus cinco contactos fuera de B en \(u,v,w\) y dos de los cuatro añadidos, de modo que \(\xi\) omite a b.

### Dos hijos y otro padre

Sean \(y,z\) los hijos adyacentes y \(x'\) el otro padre. En \(J-x'\) también hay triángulo bajo, por lo que b ve a \(x'\) por U. En \(H^*=B+x+x'+y+z\) los cuatro añadidos forman un diamante bajo. También b es bajo y ve a \(x,x'\), pero no a \(y,z\).

Por P16 las aristas \(bx,bx'\) requieren terceros bajos \(r,s\), respectivamente. Deben estar en B. Como \(B_3\) es independiente, tienen grado al menos cuatro en B, luego exactamente cuatro y cada uno toca sólo a su padre respectivo entre los cuatro añadidos. Son distintos. El grado tres \(\xi\) del exterior, que existe por P16, cubre todas las aristas bajas. Al omitir a b ve a \(x,x',r,s\), y debe ver además a uno de \(y,z\) por la arista \(yz\). Éstos son sus cinco vecinos en \(H^*\). Por tanto \(\xi\in J_6\) al tener dos vecinos en B. En J hay una rueda con padres \(x,x'\) y tres centros \(y,z,\xi\), con centro de rueda uno de \(y,z\). E52.2 obliga a b a ver ese centro, contradicción.

### Tres hijos

Sea \(K=\{t,y,z\}\) el triángulo de hijos. En \(H^*=B+x+K\), x tiene grado seis. Por el mínimo cinco de \(H^*\), b ve además de x exactamente un miembro de K, digamos t. La arista baja \(bt\) requiere un tercer bajo r. Como antes, necesariamente \(r\in B_4\), y de los cuatro añadidos sólo ve a t.

El triángulo bajo \(btr\) no tiene vecino común de grado seis, pues los cinco vecinos de t en el marco son \(x,y,z,b,r\) y x omite a r. Por P43 y U hace falta un cuarto bajo s vecino de dos vértices del triángulo. No puede ver a t, pues \(y,z\) omiten a b y r. Por tanto s ve a b y r. Así \(b,t,r,s\) forman un diamante bajo.

Un vértice \(\xi\) de grado tres en el exterior \(D^*\) omite a b y por cobertura de las aristas bajas ve a \(t,r,s\). No puede ser i o j. En efecto, si fuese i, sus tres contactos con A estarían en K porque omite a x y conserva sus tres vecinos en W. Entonces K contiene a todo \(A_3\), así que también j tiene contacto con K. El conjunto \(W\cup K\cup\{x,b\}\) es un core de diez vértices. Cada miembro de K tiene a sus dos compañeros, a x y a i. El vértice x ve a K y a b. El vértice b ve a x y a \(u,v,w\). Todas las puntas de W tienen el contacto adicional necesario, con K o con b. Esto contradice la cota de masa para \(n\ge27\). El caso j es simétrico.

Por tanto \(\xi\in A\). En \(H^*+\xi\) los dos padres \(b,\xi\) comparten los centros \(t,r,s\) de grado seis con aristas \(tr,rs\). El conjunto \(D^*-\xi\) es un máximo de orden \(m-2\), pues se quita un grado tres de un máximo de orden \(m-1\). Todo grado tres de \(D^*-\xi\) debe ver a b por U. Tal vértice existe por P21 y sólo caben \(u,v,w\), pero los tres tienen grado al menos 4 en él. Esta contradicción completa V57.3.

## V57.4. Recuento de hijos y exclusión de h=1

Los únicos hijos de más de un padre son los de \(G_0\), con padres v y w. En efecto, si un hijo tiene dos padres distintos, quitar uno produce una arista baja con el otro. Ambos habrían de ser activadores. Los padres v y w no tienen otro hijo común, pues en \(J-v\) aparecería una arista baja con w fuera del diamante de E52.5.

Sea \(L_p\) el conjunto de hijos de p fuera de \(G_0\). Son grupos disjuntos e independientes por V57.3 y E52.5. Sean \(L=\bigcup_{p\in P}L_p\) y \(R=J-(P\cup L\cup G_0)\). Los vértices de \(L_v,L_w\) omiten \(G_0\) por E52.5 en \(J-v,J-w\) respectivamente.

Toda arista entre \(L_v\) y \(L_w\) requiere testigo en \(J_7\). Si \(a\in L_v\) ve a \(d\in L_w\), en el marco \(J-v\) el vértice a es un bajo aislado por E52.5. Tras retirarlo, w y d son bajos adyacentes y por P19 requieren un tercer bajo. Los vecinos de w de grado seis en J son \(G_0\cup L_w\), ninguno de los cuales es vecino de d. Ningún padre es vecino de w. El tercer bajo ha de tener grado siete en J y haber perdido los dos vecinos v y a, por lo que ve a \(v,w,a,d\).

Para \(p,p'\) padres distintos con al menos uno en I podemos retirar ambos. En \(J-p\) el otro es bajo aislado por ausencia de hijo común y por independencia de P. Se aplica P19. Cada arista \(ad\) con \(a\in L_p\), \(d\in L_{p'}\) requiere un tercer bajo. Éste no puede ser padre por la unicidad, ni hijo de los padres retirados fuera de \(G_0\) por la independencia entre hermanos. Si se retiró uno de v y w no sirve un centro de \(G_0\), pues uno de los dos hijos pertenece a \(L_v\) o \(L_w\). Sólo queda un vértice de \(J_7\) que vea a \(p,p',a,d\).

Para \(z\in J_7\cup J_8\) sea \(r_z=d_P(z)\). En \(J_7\) es imposible \(r_z=7\). Retirando dos de sus padres de I, quedaría bajo junto con cualquiera de sus padres restantes. Esta arista no tendría triángulo pues los vecinos de z son independientes. En particular
\[
 e(L)\le\sum_{z\in J_7,\ r_z\ge2}\binom{7-r_z}{2}.
\]
Se cuentan posibles pares de hijos cubiertos por cada testigo, sin exigir que sean únicos.

Escribiendo \(p=|P|,\ \ell=|L|,\ b_7=|J_7|,\ b_8=|J_8|\), se tiene
\[
 p=2+2h+b_7+2b_8,\qquad \ell=5p-6-\sum r_z.
\]
La primera igualdad usa \(e(J)=3M-1-h\), y la segunda cuenta las aristas de P. Hay ocho aristas de \(G_0\) hacia \(L\cup R\) porque tiene tres vértices de grado seis, dos aristas internas y seis aristas hacia P. Por tanto
\[
 6|R|+b_7+2b_8=\sum r_z +5\ell-2e(L)+8-2e(L,G_0)+2e(R).
\]
Sustituyendo en \(M=p+3+\ell+|R|\) resulta
\[
 6M=61(2+2h)-40+\sum_{z\in J_7}(60-10r_z)
 +\sum_{z\in J_8}(120-10r_z)-2e(L)-2e(L,G_0)+2e(R).
\]
Para \(2\le r\le6\) se cumple \(60-10r\ge 2\binom{7-r}{2}\). Los demás sumandos de las dos sumas son no negativos, y \(e(L,G_0)\le8\). Así
\[
 6M\ge 61(2+2h)-56.
\]
Para \(h=1\) esto exige \(6M\ge188\), pero P28 da \(n\le57\) y \(M=m+3\le31\), es decir \(6M\le186\). No puede coexistir la rueda de P45 con U en la rama \(h=1\).

## V57.5. Restricción de los cruces en déficit cero

Sea \(h=0\) y \(a=m-2\). Fijemos órdenes de eliminación 3-degenerada de cada ala. Cada resto de orden al menos tres tiene exactamente tres veces su orden menos seis aristas por P1 y saturación de las alas. Por tanto cada vértice de las primeras \(a-3\) posiciones tiene tres vecinos posteriores en su ala.

Sean X e Y dos prefijos no vacíos de A y B con \(|X|+|Y|\le a-3\). Si en X todos tienen grado al menos seis en \(A+W\) y en Y todos lo tienen en \(B+W\), entonces **no hay aristas entre X e Y**. En efecto, cada vértice en esos prefijos ve a tres o más vértices entre W y sus anteriores de la misma ala. Si \(xy\) fuera una arista de cruce, conservemos en cada prefijo el extremo correspondiente y recursivamente todos los vecinos anteriores de cada vértice conservado. En la unión de W y los vértices conservados, cada uno de estos últimos tiene grado al menos cuatro, pues además de los tres vecinos indicados tiene un sucesor conservado o es un extremo de \(xy\). El primero conservado de cada ala tiene grado tres en ella. Por E52.2 dan entre ambos un contacto adicional a cada punta de la rueda. Así la unión es un core.

Cada vértice conservado aporta al menos tres aristas hacia W y los anteriores. Sumando la arista de cruce y las ocho de W resulta un core de orden \(t\le m\) con \(e\ge3t-6\). Por P1–P2 ha de ser máximo y su complemento tiene mínimo al menos cuatro, contradicción.

En particular, si \(I=\varnothing\) en \(A+W\), todos los contactos en A de cada \(b\in B_3\) pertenecen a los cuatro últimos vértices de **todo** orden de eliminación de A. Basta tomar \(|X|=a-4,\ Y=\{b\}\). Más aún, pertenecen al triángulo de grado cuatro del resto de orden cinco de cada eliminación. Dicho resto es \(K_5\) menos una arista por saturación, y podemos suprimir primero cualquiera de las dos puntas de grado tres. Si no hay padres ajenos a la rueda en ninguna orientación, las aristas de cruce sólo pueden unir posiciones cuya suma sea al menos \(a-2\). Además cada vértice de cada ala tiene exactamente dos contactos de cruce por V57.4, pues \(p=2\) fuerza \(b_7=b_8=0\).

## Alcance del contrato

El primer contraste tropieza con la supresión de los picos, el segundo con la conmutación de los dos movimientos o el retorno al diamante. El tercero da la exclusión condicional de la rueda cuando \(h=1\). El recuento en \(h=0\) sólo da \(6M\ge66\), compatible con P28, y V57.5 deja sin controlar los prefijos que atraviesan otros padres. No se afirma la imposibilidad de la rueda con \(h=0\) ni se deduce U. Los resultados se remiten a auditoría independiente.
