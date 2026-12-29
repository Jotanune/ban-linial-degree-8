# H89E. El caso par con a lo sumo dos padres

Nota para auditoría. Supongo un contraejemplo par n=2m, 14≤m≤41, k=h=0, con la hipótesis adicional H de que para **todo** máximo T de m−3, J=V−T tiene a lo sumo dos vértices de grado cinco (padres). Escribo J₆ para su capa de grado seis. Uso P1, P2, P16, P44, P74 y P75. La tesis obtenida es que **cada arista de J₆ está en a lo sumo un triángulo de esa capa**. Queda abierta la exclusión completa de H.

## Primera reducción y cadenas de tres cliques

Por P1, f(t)=3t−6 para 3≤t≤m. Un máximo de tamaño inferior a m es 3-degenerado. Su complemento tiene mínimo cinco y más de 3s−6 aristas a orden s. Al pelar un grado tres si quedan al menos tres vértices obtenemos otro máximo.

H implica que todas las bases de m−1 tienen a lo sumo dos grados tres. De lo contrario se quitan tres, independientes, y se obtiene un máximo U de m−4 con al menos tres padres en V−U. Sólo pueden ser tres porque al añadir cualquiera a U quedan los demás padres. Ninguno ve un grado seis, que se convertiría en un tercer padre. Un grado siete ve a lo sumo dos padres, pues al quitar dos quedaría bajo junto al tercero en la capa correspondiente a m−2. Con b grados siete y z grados ocho hay b+2z=7 por P2, y los tres padres requieren 15 contactos, más que 2b+3z≤14.

Supongamos que en J₆ hay tres cliques de cuatro conectadas por triángulos compartidos. Las dos primeras ocupan cinco vértices, con exactamente nueve aristas por P1. La tercera aporta un sexto vértice, con tres aristas. La unión R tiene grados 5,5,5,3,3,3 si se repite el triángulo, y 5,5,4,4,3,3 en otro caso.

El resto U=J−R es máximo de m−3, pues e(J)=3|J| y se pierden 36−12=24 aristas. En su complemento T+R cada grado en R aumenta en dos. El primer tipo viola H. En el segundo, las dos puntas ya aportan dos padres y los dos centros de grado siete agotan la compensación del recuento en P2. **Todo vértice de T tiene grado seis en T+R.**

Construyamos T por una eliminación en orden inverso. Sus cinco primeros vértices forman dos cliques solapadas en un triángulo. Si su componente en la capa seis de T+R se acaba ahí, el sexto vértice de T tendría grado tres tras retirar los cinco, contra P75, pues era de grado seis. Existe una tercera clique adyacente y su nuevo vértice pertenece a T porque los de R ven sólo a dos de T. Obtenemos así una unión W de seis en T que incluye los cinco iniciales. Aplicando la misma transformación en T+R, el nuevo máximo es (T−W)+R y todo U tiene grado seis en U+W. Repetimos la construcción para obtener Z en U. Ahora (T−W)+R consta de grados seis en (T−W)+R+Z. Por comparación con T+R, para todo t en T−W tenemos

    d_W(t)=d_Z(t)≤d_U(t)=2.

Si W omite el sexto vértice de la construcción de T, éste tiene tres vecinos en W. Si lo incluye, el séptimo tiene tres. Ambas opciones contradicen la cota. Se excluyen así las componentes con más de dos cliques sin suponer unicidad.

## Componentes de dos cliques

Por P44 sólo queda tratar la pareja de P75. En su notación escribimos R={c,d,e,i,j} con puntas i,j, padre p y A=T, B=J−R−p. Los dos últimos son máximos de m−3. Cada vértice de R ve a dos de A y dos de B, y p a tres de cada ala. En ambos complementos R forma una componente de dos cliques por lo ya probado. Por P75 todo grado tres de A o B ve a p. Los primeros párrafos de P76 ya se aplican sin unicidad. Cada grado tres de un ala ve a dos o tres de R. No pueden verse tres desde un grado tres de cada ala, pues con R+p se tendrían 19 aristas en ocho vértices. Elijamos x de grado tres en B con dos contactos, necesariamente centros c,d porque debe tocar dos de cada clique por P44. En J tiene grado seis.

El triángulo c,d,x no admite una cuarta punta en J₆. Un cuarto vértice no vería a e,i,j por exclusión de componentes mayores y agotaría los vecindarios de c,d. Cualquier compañera exigida por P44 retendría c o d y debería usar uno de e,i,j que omite tanto x como al cuarto. Por P75 hay un y de grado tres en A que omite c,d,x y ve a e,i,j,p, ajustados en J−{c,d,x}.

La raíz pair de pruebas/est89e.py marca c,d,e,i,j,p,x,y en este orden. Los restos A−y y B−x tienen tamaño m−4 y son máximos. Los contactos hacia ellos son respectivamente (2,2,1,1,1,2,2,3) y (1,1,2,2,2,2,3,1). La eliminación certificada por perfiles descrita abajo descarta esta raíz. Por tanto **no hay K4 en J₆**.

## Diamantes

Ya no hay rueda en J₆ por el primer apartado de P81, válido en par. En efecto las cuatro caras exigen cuatro testigos distintos en T₃ que agotan los dos contactos de cada vértice del ciclo con T. Tras sustituir un testigo por su cara, ningún grado tres del máximo de m−1 cubre la arista opuesta porque pertenece al resto de T y los otros testigos son grados tres independientes allí.

Supongamos triángulos uvi y uvj en J₆. Por P75, J−{u,v,i} tiene mínimo cuatro y j tiene grado cuatro. Al retirar j el resto es 3-degenerado porque su complemento de tamaño m+1 tiene 3(m+1)−5 aristas. Luego j tiene vecino b ajustado antes de retirarlo. Como J−{u,v,j} también tiene mínimo cuatro, b ve a i y es ajustado en ambos. Los testigos z_i,z_j de P75, distintos e independientes en T₃, ven ambos a b, y respectivamente a j e i. Así d_J(b)≤6. Si es seis, b ve a uno de u,v junto con las puntas, lo que da una rueda. Queda b padre que ve a i,j y omite u,v.

La raíz diamond marca u,v,i,j,b,z_i,z_j. El primer resto T−z_i−z_j es máximo de m−5. El segundo J−{u,v,i,j,b} es 3-degenerado de m−2 con 3(m−2)−7 aristas, pues se pierden 24+5−7=22. Los contactos son (2,2,1,1,1,3,3) y (3,3,3,3,3,3,3). La exclusión de esta raíz termina la tesis.

## Inducción finita para las dos raíces

Para los marcados C conservamos su grafo, y para cada resto L_z su tamaño m−a_z, su exceso F_z=e(L_z)−3|L_z|+6 en {−1,0} y cada contacto d_z(i) desde C. Ambos restos son 3-degenerados. Por P1 y complementariedad todo exceso a tamaño m+r está acotado por B(r)=max(0,2r) para tamaños entre tres y n−3. En particular para cada S⊆C probamos

    W_z(S)=F_z+e(S)+∑_{i∈S}(d_z(i)−3) ≤ B(|S|−a_z).

Además e(S)≤3|S|−6 para |S|≥3. Si W_z(S)=0 y |S|<a_z, o si W_{1−z}(C−S)>0, L_z+S es 3-degenerado. Pelamos sólo vértices de S de grado a lo sumo tres hasta parar en un conjunto t. Entonces existe x en L_z con grado d dentro de L_z y vecindario q en C tales que d+|q∩t|≤3. Incluimos siempre la demanda t vacío por degeneración del propio resto.

Enumeramos todas las opciones. Por P1 al quitar x se tiene 3+F_z≤d≤3. Todo i de q debe tener d_z(i)>0. El grado hacia el otro resto es 8−d−|q| y está entre cero y 3−F_{1−z} por P1 al añadir x. Para cada S comprobamos las condiciones necesarias al quitar x de un lado o añadirlo al otro,

    W_z(S)+3−d−|S∩q| ≤ B(|S|−a_z−1),
    W_{1−z}(S)+8−d−|q−S|−3 ≤ B(|S|+1−a_{1−z}),
    e(S)+|S∩q| ≤ 3|S|−3   si |S|≥2.

Si alguna demanda carece de opción se descarta el estado. De lo contrario se escoge una con el mínimo de opciones y se exploran todas. Marcar x incrementa a_z en uno y F_z en 3−d. Los contactos se actualizan por resta de las aristas a q. Ninguna realización se pierde, pues debe satisfacer la demanda elegida mediante algún x. El programa declara incompleto al llegar a 14 marcados o a un a_z de 10, antes de usar las cotas, de modo que incluso las pruebas de candidato están en el intervalo válido para m≥14.

Ejecución con python -B pruebas/est89e.py, salida en datos/est89e.txt. Se visitan en pair 1,2,7,4 estados en tamaños 8 a 11 y en diamond 1,4,7,5,1 en tamaños 7 a 11, sin cortes en ninguno de los árboles. La comprobación independiente compete al auditor.

## Barrera al continuar

La raíz triad en el mismo programa intenta la extensión par de P84. Si J−C para un triángulo C de J₆ tiene algún ajustado, éste tiene vecino ajustado por el mismo argumento de retirada. Sin diamantes sólo hay padres y grados siete. Dos ajustados de siete no se ven por la cubierta de P16 en T−z+C, pues su único contacto con T es el testigo z. Se obtiene la misma raíz de seis marcados de P84 pero con segundo resto de tamaño m−2 y exceso −1. El primer camino no descartado alcanza a_0=10, registro datos/est89e_triad.txt. El mero límite de profundidad no excluye la raíz ni prueba realizabilidad. Para retomar, imponer dentro de los estados que cualquier complemento de un máximo de m−3 cumple H y carece de diamantes en su capa seis. La hipótesis H aún no ha sido contradicha.
