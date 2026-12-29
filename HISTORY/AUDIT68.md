## A47. Tres padres en el complemento de un máximo

**VALID_WITH_SCOPE.** Revisión independiente de P68 en ACTIVE_PROOF.md 1ad03c1bfd5d13b2262c y de E52.1 en ESTRUCTURA52.md 7137b1642cfd187b4846, con prefijos SHA-256. Se presupone la rama sin \(K_4\) de P58–P67 y la inexistencia de dos cores disjuntos. El máximo Y de tamaño \(m-2\) es arbitrario. Se usan P1–2, P7, P16, P22–23 y P58–P66. En particular \(m\ge13\) y \(f(t)=3t-7\) desde cuatro hasta m. No se requiere unicidad de los grados tres de las alas.

### 1. Enlaces y giros de rueda

En \(J-p\), el enlace bajo de q es exactamente \(C_{pq}\). Los padres no se ven entre sí y sólo un grado seis que perdió a p puede incorporarse al enlace. Cada arista baja requiere triangulación y P22 excluye ciclos en ese enlace. Tres vecinos de w en él darían tres triángulos bajos con la arista qw, contra P65. Asimismo, dos vecinos adyacentes de p de grado seis necesitan un segundo padre común. El tercer bajo en su triángulo no puede haber perdido a p, pues se formaría un \(K_4\).

Si un grado seis w tuviese al menos cuatro padres, a lo sumo dos vecinos suyos podrían ser compañeros para las parejas de padres. Si cada uno omitiese un padre, escogiendo los omitidos y completando a dos si hace falta quedaría una pareja sin compañero. Un compañero común a cuatro padres es imposible porque al quitar uno quedarían tres triángulos bajos sobre la misma arista. Por tanto se tienen a lo sumo tres padres.

Con tres padres p,q,r y sin compañero de los tres, las parejas agotan las plazas restantes de w en a,b,c. Dos de a,b,c no pueden ser adyacentes por el padre que comparten con w y la prohibición de \(K_4\). En \(J-p\) los demás vecinos de w fuera del triángulo wqa son r,b,c. Ni r ni b ven a q o a, y c conserva grado seis. Por P58 la oreja está sobre qa y es de grado seis original con contacto en p. Denotémosla por l. Las otras elecciones de par producen d,e de la misma manera.

**Verificación de E52.1 sin U.** Sean los dos padres i,j y tres vecinos comunes de grado seis con aristas entre el central y las dos puntas. Se quitan veinte aristas de J al retirar los cinco, dejando la otra ala también máxima de \(m-2\). En la orientación inversa las puntas son los dos padres y los tres vecinos intermedios son el central y los antiguos padres. En cualquiera de las orientaciones, P7 da dos marcos con la primera ala, i,j, el central y una punta. Supóngase que un grado tres de la primera ala ve a i,j y omite los otros tres. En cada marco necesita para sus aristas a i,j dos testigos bajos del ala. Tienen grado cuatro en ella por independencia de los grados tres y sólo una plaza para los añadidos, luego son distintos. La punta exterior cubre las dos aristas a esos testigos porque tiene grado tres en el exterior. Debe ver a ambos. En el otro marco los dos testigos pasan a ser altos y se requieren otros dos. El vértice inicial sólo tiene tres vecinos en el ala. Así la regla vale en ambas orientaciones sin conocer el número de grados tres.

Si l viese a r, la rueda tendría centro a y parejas p,q y w,l. En el ala que queda de J, r pierde exactamente a w,l y por ello queda de grado tres. En la orientación inversa ve a los dos padres w,l y omite p,q,a, contradicción. Lo mismo vale para las otras orejas. Por tanto son distintas y se conocen íntegramente las listas en J

\[
 N_J(p)=\{w,a,b,l,d\},\quad
 N_J(q)=\{w,a,c,l,e\},\quad
 N_J(r)=\{w,b,c,d,e\}.
\]

### 2. Intercambio cuando x omite a p

Para \(x\in Y_3\), \(Y-x\) es máximo de \(m-3\) y x pasa a padre en \(J+x\). Si w omite a x, conserva a lo sumo un padre por P23. Si lo ve, el nuevo padre x ya ocupa una de las dos plazas de P66. En ambos casos x ve al menos dos de p,q,r. Si omite p, se puede intercambiar x por p, pues p tiene tres vecinos en \(Y-x\).

* Si x ve a w, omite a a,b por las cliques prohibidas con q o r. En \(J-p+x\), w tiene grado seis y a,b son padres. Ningún otro vecino x,q,r,c de w ve a a y b a la vez. Falla la triangulación en el enlace correspondiente.
* Si x omite a w, la cobertura de wa y wb en \(J-p\) fuerza sus contactos con a,b. Si omite también a c, los grados de w,x en \(J-p+x\) son cinco y los de c,q,r son seis. El segundo padre común de c,q sólo puede ser l, pues x omite c, a pierde a p pero gana a x y e no pierde a p. Análogamente c,r requieren a d. Sin embargo, si c viera a l,d, sus seis plazas originales serían \(q,r,w,e,l,d\). La arista cl entre vecinos de q no tendría segundo padre común en J. Esta incompatibilidad no depende de la elección de x.
* Se sigue \(N_J(x)=\{q,r,a,b,c\}\). En el marco \(J-p\) el triángulo wqa tiene una punta interior l y una exterior x para la arista qa. Ambas son de grado tres en su ala, pues l ve a q,a y omite a w, y x ve a q,a y omite a w,p. Son las únicas por P65. Los restos de P58 son \(Y-x+p\) y \(M=J-\{p,q,w,a,l\}\). Un grado tres de M debe ver dos de w,l,x, y por tanto al menos uno de w,x. Sólo r,b,c en M pueden hacerlo y, entre ellos, sólo c ve a q o a. La condición \(d_M(c)=3\) fuerza cl, pues c ve q,w y omite p,a. El giro \(q\leftrightarrow r,\ a\leftrightarrow b,\ l\leftrightarrow d\) mantiene p,w,c,x y fuerza cd. Se contradice la incompatibilidad anterior.

### 3. Todos los grados tres ven p,q,r

E52.1 en la orientación inicial requiere que x vea a uno de cada grupo \(\{w,a,l\},\{w,b,d\},\{w,c,e\}\). Fuera de w son disjuntos. Como x sólo dispone de dos plazas tras p,q,r, ve a w. Las posibles cliques con w y un padre excluyen a a,b,c. Se puede elegir el par de letras de modo que x omita a l.

En \(J-p\) los triángulos \(q,w,a\) y \(q,l,a\) producen por P7 los dos marcos H y \(H'\) de P68. En \(H'\) los testigos de xp y xq son dos vértices distintos de \(Y_4\), cada uno con un solo vecino entre los cuatro añadidos. No se ven porque quitar los dos y x costaría ocho aristas en lugar de nueve. Tampoco ven a w por \(K_4\) con x y su padre respectivo.

En H el testigo \(z_p\) sigue siendo bajo y x pasa a alto. El único tercero disponible para \(p z_p\) es \(t_p\), el otro vecino de p en Y. La punta l, de grado tres en el exterior de H, omite a \(z_p\), luego ve a \(t_p\). Como cualquier grado tres de Y ve p,q,w, \(t_p\) tiene grado cuatro en Y para ser bajo en H. Se hace alto en \(H'\). Vale lo mismo para q. Ahora en \(H'\) la oreja del triángulo \(p,x,z_p\) no puede tocar a p, pues los candidatos a,l omiten x y \(z_p\), y \(t_p\) es alto. Ni q ni \(z_q\) ven a \(z_p\). Sólo cabe el tercer vecino de x en Y y por simetría debe ver a ambos testigos. Su grado en Y es como máximo cinco. Los cuatro vértices tienen al menos cinco aristas internas, así que retirarlos cuesta a lo sumo \(3+4+4+5-5=11\), contra las doce necesarias. Queda probada P68.

### Consecuencia adicional. Multiplicidad exacta de cada terna

**Para toda terna de padres, el número de vecinos comunes de grado seis es cero o dos. En el segundo caso son adyacentes.** En efecto, por P68 todo vecino común w tiene compañero v. Si tuviera otro z, v y z no se verían por la prohibición de \(K_4\) con w y p. En \(J-p\), trasladar el triángulo bajo \(q,w,v\) por P7 deja el ala máxima \(J-\{p,q,w,v\}\) de orden \(m-1\). En ella r ha perdido a w,v y z ha perdido a p,q,w. Son dos grados tres adyacentes. Retirarlos costaría cinco aristas, cuando \(f(m-1)-f(m-3)=6\). Por tanto el compañero es único. Si hubiese dos parejas distintas para la misma terna, ya serían disjuntas, y al unir las cuatro posiciones con los tres padres se obtendría mínimo cuatro en siete vértices, contra la masa. Esto da el resultado para cada máximo Y, sin hipótesis de unicidad añadida sobre las alas.
