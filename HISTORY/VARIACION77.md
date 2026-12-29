# H77V. Interacción entre dos cortes equilibrados y el soporte de P31

## Alcance

Se trabaja en la rama impar de un hipotético contraejemplo, con \(n=2m+1\), \(g=0\), \(q=m+6+h\) y \(h=0,1\). Se usan P1, P15, P18 y P31. Para \(h=0\) se aplica el resultado a las dos alas saturadas de P11. En la otra rama se exigirá explícitamente la saturación de los subconjuntos que la requieran. Saturado significa 3-degenerado con \(3t-6\) aristas sobre \(t\ge3\) vértices.

## V77.1. Cuando hay tres grados tres en cada lado

Sean \(I,J\) saturados disjuntos, \(t=|I|+|J|\le m\), \(d=e(I,J)\). Llamemos sin contacto a un vértice de grado tres en su propio lado que no ve el otro. Sea \(\ell\) el tamaño de un conjunto independiente de tales vértices. Si \(I+J\) contiene un core, entonces
\[
 2\ell+d\le 2t-n+6-h. \tag{1}
\]
En efecto ninguno de esos \(\ell\) vértices pertenece al core. Al retirarlos baja el semicorte en \(\ell\), pues su grado en la unión era tres. El complemento restante es 3-degenerado, de tamaño \(n-t+\ell\ge m\). Por P15
\[
 t+12-d-\ell\ \ge\ n-t+\ell+6+h.
\]
Si (1) falla, se aplica la regla de soporte de P31. En uno de I o J todos los extremos del cruce pertenecen a un mismo triángulo final de ese lado.

En particular, si \(t=m\) y el valor del corte es \(q+s\), la presencia de un core en la unión exige \(2\ell\le s-1\). En \(s=1\) la unión U que contiene un core tiene que ser ella misma un core. En efecto, un v de grado a lo sumo tres en U no pertenecería a ese core y daría \(p(U-v)\le q\), pero su complemento 3-degenerado de tamaño \(m+2\) exige \(p\ge q+2\) por P15. Así se cubren también lados de orden tres. La desigualdad para \(\ell\) admite todos los valores de s.

Para \(t=m-1\), supóngase que hay al menos tres grados tres independientes en cada lado. Entonces vale la siguiente alternativa completa sobre el cruce.

* En uno de los lados, los extremos están contenidos en un triángulo final realizable según P31.
* Se tiene \(h=0\), cada lado tiene exactamente tres grados tres, y todo el cruce consiste en un emparejamiento perfecto de esas dos ternas.

En efecto, si falla el soporte, hay un core y (1) da \(2\ell+d\le3-h\). De cada terna quedan al menos \(3-d\) sin contacto. Si \(d<3\) se obtiene una contradicción. En \(d=3\) no puede quedar ningún vértice sin contacto y las tres aristas deben cubrir ambas ternas. Al haber un cuarto grado tres en cualquiera de los lados quedaría alguno sin contacto. El segundo caso da efectivamente un core en la unión, pues todos sus grados son al menos cuatro.

## V77.2. Dos ampliaciones de un mismo lado

Sean I y J como en V77.1 con \(t=m-1\), al menos tres grados tres independientes en cada lado y dos vértices distintos \(x,y\) fuera de la unión. Supóngase

1. \(d_I(x)=d_{I+x}(y)=3\), y x no pertenece a ningún triángulo terminal de \(I+x\). Basta que sus tres vecinos en I no formen una clique, pues en un grafo saturado de al menos cuatro vértices todo triángulo terminal está en una clique final de cuatro.
2. \(I+x+J\) e \(I+x+y+J\) son máximos de tamaños m y \(m+1\), respectivamente.

Entonces \(I+J\) es máximo de orden \(m-1\), x omite J, y **toda** extensión de dos pasos en la otra dirección, por \(z,w\) distintos fuera de \(I+J\) con \(d_J(z)=d_{J+z}(w)=3\), satisface
\[
 d_I(z)=d_I(w)=0,\qquad p(I+J+z+w)=q+1. \tag{2}
\]
En particular el desplazamiento de dos pasos no puede alcanzar q a la vez en ambas direcciones.

**Demostración.** En el máximo de tamaño \(m+1\) el grado de y es cuatro, por diferencia de las dos cantidades de aristas. Así y ve exactamente un miembro de J. Dicho máximo tiene grado mínimo cuatro por P1. En consecuencia al menos dos de los tres grados tres independientes de J ven \(I+x\). El máximo de tamaño m es 3-degenerado, pues su complemento de tamaño \(m+1\) tiene mínimo cuatro. P31 se aplica a \(I+x\) y J. Los dos contactos independientes excluyen que el soporte esté en J, luego está en un triángulo terminal de \(I+x\). Por hipótesis ese triángulo omite a x.

Por tanto x no ve a J, y al quitarlo del máximo de tamaño m sólo se pierden tres aristas. Queda \(I+J\) máximo de tamaño \(m-1\). Entre los tres grados tres independientes de I, a lo sumo uno ve a J, de nuevo por el soporte en el triángulo. Sean \(b,c\) dos que no lo ven.

Para cualquier z de la afirmación, P1 obliga a que \(d_I(z)=0\), pues ya tiene tres vecinos en J. Así \(I+J+z\) es máximo de tamaño m. Al añadir w se admite a lo sumo un vecino en I. Si hubiera uno, el resultado sería un máximo de tamaño \(m+1\) y tanto b como c necesitarían ver a w para alcanzar el grado cuatro. Es imposible. Se obtiene (2).

## V77.3. Criterio observable en las dos alas

Sean \(A,B,K\) las dos alas y el triángulo de P11, \(a=|A|=|B|=m-1=2k\), \(h=0\). Escribimos \(b_F(U)=e(U,F-U)\). Tomemos restos de órdenes \(k,k+1,k+2\) en sendas eliminaciones de las alas,
\[
 I,\ I+x,\ I+x+y\subseteq A,\qquad J,\ J+z,\ J+z+w\subseteq B .
\]
Supóngase que cada uno de I y J tiene tres grados tres independientes, que x no está en ningún triángulo terminal de \(I+x\), y que y tiene a lo sumo dos vecinos en B. Son datos de las alas por separado, pues \(d_B(y)=8-d_{A+K}(y)\).

Definamos las dos holguras
\[
 s_A=b_{A+K}(I+x+y)+b_B(J)-(q+1),\qquad
 s_B=b_{B+K}(J+z+w)+b_A(I)-(q+1).
\]
Entonces
\[
 \boxed{s_A,s_B\ge0,\qquad s_A+s_B\ge1.} \tag{3}
\]
Más precisamente, \(s_A=0\) obliga a (2) para cualquier segunda ampliación de J, sin necesidad de fijar de antemano z y w.

En efecto, por la identidad de P18 con \(p(B)=q-1\), \(s_A\) es la suma de los excesos sobre q de \(I+x+y+J\) e \(I+x+y+(B-J)\), ambos de tamaño \(m+1\). Cada exceso es no negativo por P1. Si ambos son cero, los dos conjuntos tienen mínimo cuatro. Como y tiene grado tres en \(I+x+y\), necesita al menos un contacto con cada una de las mitades de B. Tiene a lo sumo dos contactos y por tanto exactamente uno en cada mitad. Al quitar y del primer máximo queda un máximo de tamaño m. Se aplica V77.2. En la expresión simétrica para \(s_B\), el primer sumando de exceso vale uno por (2) y el segundo es no negativo.

## V77.4. Coincidencia de los dos empates sin la condición de triángulo terminal

En V77.3 quitemos la hipótesis sobre x y supongamos ahora también que w tiene a lo sumo dos vecinos en A. Si \(s_A=s_B=0\) son necesarias todas las siguientes condiciones.

* Cada uno de x y z pertenece a un triángulo terminal de su respectivo resto \(I+x\) o \(J+z\). Se tiene \(d_B(x)=d_J(x)=d_A(z)=d_I(z)=3\), de modo que ambos son bajos en sus marcos.
* Hay dos vértices adyacentes \(p,q'\) de I vecinos de x y dos vértices adyacentes \(r,s\) de J vecinos de z tales que el cruce entre I y J es exactamente \(K_{2,2}\) menos una arista entre esas parejas.
* Los dos conjuntos \(I+(B-J)\) y \(J+(A-I)\) son máximos de tamaño \(m-1\). Cada vértice de K tiene tres vecinos en cada uno de ellos.

**Demostración.** Las dos igualdades proporcionan los cuatro máximos sobre \(I+x+J,\ I+x+y+J,\ I+J+z,\ I+J+z+w\) por el argumento de V77.3. La primera parte de la prueba de V77.2 proporciona soporte en un triángulo de \(I+x\) para el cruce entre \(I+x\) y J, pues en J se ven al menos dos grados tres independientes. Si x no viera a J, el resto del argumento de V77.2 daría una contradicción. El triángulo contiene por tanto a x. Lo mismo vale para z en la otra orientación. Sean los dos triángulos \(\{x,p,q'\}\) y \(\{z,r,s\}\).

En consecuencia sólo puede haber aristas de I a J entre las dos parejas especificadas. Escribamos \(d=e(I,J)\). Por saturación de los dos lados y de sus uniones de tamaño m,
\[
 d+d_J(x)=d+d_I(z)=6.
\]
Por P1 todo vértice de A ve a lo sumo tres de B y recíprocamente, luego \(3\le d\le4\).

Si \(d=4\), en el cruce de \(I+x\) con J tanto x como p y \(q'\) tienen exactamente dos contactos. Al eliminar en la unión de estos dos conjuntos saturados, el primer lado reducido a triángulo tiene que ser \(I+x\), ya que en J hay dos extremos independientes del cruce. Ese triángulo tiene que ser \(\{x,p,q'\}\), con mínimo cuatro en la unión restante. Mientras J conserve más de tres vértices, no puede perder ningún extremo de cruce porque tiene grado propio al menos tres. Se mantiene saturado por cada eliminación, y nunca puede llegar a triángulo con los dos extremos independientes. Se contradice la 3-degeneración del máximo de tamaño m.

Así \(d=3\). En particular x omite \(B-J\) y z omite \(A-I\). El conjunto \(I+x+(B-J)\) es máximo de orden m por la misma eliminación de y de V77.3, esta vez desde la otra mitad. Al quitar x sólo pierde tres aristas. Simétricamente queda un máximo del mismo orden \(m-1\) quitando z en la otra orientación. Los dos máximos particionan \(V-K\). Por P1 cada vértice de K tiene como máximo tres contactos en cada uno y en total son seis, como se quería.

## Testigo de falsación y verificación a mano

En la última fila de datos/scores.out se tiene \(n=27,\ h=0,\ q=19,\ K=\{0,1,2\}\). La numeración comienza en cero. Las dos alas no pueden ser copias de este mismo marco, cualquiera que sea la identificación de los triángulos. La conclusión es condicional a dos copias y deja abierta la posibilidad de ese marco con otra ala distinta.

En cada copia el orden de eliminación empieza por \(6,9,3,10,7,8\). Se toma \(I=\{4,5,11,12,13,14\},\ x=8,\ y=7\), y lo mismo para J en la otra copia. En I los grados son \(3,3,5,5,5,3\) en ese orden. Los vértices \(4,5,14\) son independientes y son exactamente los tres vecinos de 8 en I. El 7 tiene grado tres en \(I+8+7\) y grado seis en el marco, luego dos plazas para B. Se comprueba
\[
 b_{A+K}(I+8+7)=10,\qquad b_A(I)=10 .
\]
Así \(s_A=s_B=0\), contradiciendo (3). Se excluye esta pareja mediante la prueba anterior, sin confiar en una salida de solver.

## Tres contrastes y obstáculo

1. En pruebas/var77.py se proyectaron las condiciones locales de los cortes de exceso total cero y uno sobre un marco de datos/scores.out. El último marco admite proyecciones en los ocho repartos de K. El fichero datos/var77.txt guarda los recuentos truncados en dos.
2. En pruebas/var77pair.py se impuso una única matriz de incidencias entre dos copias, grados, las cotas de aristas y de grados internos de los cortes dobles con exceso de suma cero y uno. Persisten matrices para dos identificaciones de K en datos/var77pair.txt. La proyección intermedia sólo impone condiciones necesarias.
3. En pruebas/var77mix.py se añadió el perfil sobre las combinaciones de prefijos y restos de los dos órdenes con cualquier reparto de K. Para la identidad queda una matriz que pasa esas restricciones en datos/var77mix.txt. El primer obstáculo a aceptar esa matriz es el soporte terminal de V77.2, que la excluye. Las búsquedas sólo se usan para falsar la suficiencia de las restricciones parciales.

El resultado (3) detecta coincidencias imposibles incluso cuando se cumplen las cotas individuales de P18. No se ha deducido la existencia general de tal coincidencia. Si las dos holguras son positivas o los restos tienen pocos grados tres, permanece el control de V77.1, que admite el soporte por un triángulo y en un caso un emparejamiento. Los argumentos se remiten a la auditoría del coordinador.
