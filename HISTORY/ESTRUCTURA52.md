# H52. Dos alas alrededor de una rueda en orden impar

Nota auxiliar para ACTIVE_PROOF.md. Resultados parciales auditados en A32, con la corrección por P22 indicada allí. Se usa la notación de P1–P3, P6–P7, P16, P21, P40–P43. Ningún argumento supone que todos los máximos estén conectados por intercambios.

## Ámbito

Supóngase un contraejemplo en la rama g=0, con n=2m+1 entre 27 y 61, k=0, h≤1, c=m+1. Sea A un máximo de orden m−2. En su complemento J, dos vértices i,j de grado cinco tienen tres vecinos comunes u,v,w de grado seis con aristas uv,uw. Por P2 no hay ij. Tampoco vw, pues tras retirar i de J se obtendría un marco mínimo por P16 con una clique baja de cuatro vértices j,u,v,w, contra P22. Sea W el conjunto de esos cinco vértices. Es una rueda con centro u y ciclo i,v,j,w. Pongamos B=J−W.

Las incidencias con las alas son

| vértice | A | B |
|---|---:|---:|
| i,j | 3 | 2 |
| v,w | 2 | 3 |
| u | 2 | 2 |

Al quitar W de J se pierden 2·5+3·6−8=20 aristas, de modo que B también es un máximo de orden m−2 por P21. Las dos alas son 3-degeneradas, de mínimo tres y con los vértices de grado tres independientes. En efecto quitar dos adyacentes de grado tres costaría cinco aristas en vez de las seis exigidas por P21. Cada ala tiene al menos uno de grado tres.

En adelante se da la prueba para A. También vale cambiando A por B e intercambiando la pareja i,j con v,w. Para t∈{v,w} hay un marco

H_t=A+i+j+u+t

cuyo exterior es B más la otra punta. Los cuatro añadidos son bajos (grado cinco) e inducen un diamante de dos triángulos. Escribiremos H=H_w, con exterior B+v, y H'=H_v. Usamos P6 y P16 en cada marco con arista baja. Toda arista baja pertenece a un triángulo bajo y todo exterior de grado tres cubre todas las aristas bajas (ve al menos un extremo de cada una). Por P7 al pasar un triángulo bajo K al exterior se obtiene el marco opuesto con el mismo K bajo.

**Hipótesis adicional U.** Cada máximo de tamaño m−1 cuyo complemento tiene arista baja posee un único vértice de grado tres. Sólo se usa a partir de E52.2. Una consecuencia que se aplicará varias veces es la siguiente. Si Y es un máximo de orden m−2 y p,q son dos padres en su complemento con dos vecinos comunes adyacentes de grado seis, todos los vértices de Y de grado tres ven a p,q. En efecto Y+p y Y+q son máximos de tamaño m−1 con triángulo bajo enfrente. Sus grados tres están agotados por p y q respectivamente.

## E52.1. Primer contacto adicional sin U

Si a∈A de grado tres en A ve a i,j, debe ver además a uno de u,v,w.

En caso contrario a es bajo en H y en H'. En H, cada una de las aristas ai,aj necesita un tercer bajo. Son dos vértices distintos α,β de A de grado cuatro allí, pues a no ve a otros de grado tres en A y cada tercer bajo ve exactamente uno de i,j,u,w. El exterior v tiene que cubrir aα y aβ, por lo que ve a ambos. En H' ninguno de los dos sirve ya como bajo. Se necesitarían otros dos vecinos de a en A y sólo tiene tres.

## E52.2. Bajo U todos los grados tres ven al centro

**Conclusión.** Todo a de grado tres en A ve a i,j,u y como máximo a uno de v,w. En particular 1≤|A₃|≤2. Análogamente todo b de grado tres en B ve a v,w,u. Ningún a,b de estos dos grupos son adyacentes, pues W+a+b sería un core de orden siete. Por el mismo motivo en al menos una de las alas todos los de grado tres tienen exactamente tres contactos con W.

Por U se ven i,j. Si a ve también a v,w entonces W+a ya es un core. En vista de E52.1, para excluir que omita u basta suponer que ve exactamente i,j,v dentro de W. En H es bajo. Como en E52.1 hay triángulos bajos aiα,ajβ con α,β distintos de grado cuatro en A, que ven respectivamente sólo i y sólo j entre i,j,u,w.

Llamamos oreja de un triángulo bajo a otro bajo que vea dos de sus vértices. Por P43 y U hay a lo sumo una oreja por triángulo y por P22 ningún cuarto bajo ve los tres. Además dos triángulos sin oreja no pueden compartir vértice. Si un triángulo no tiene oreja hay un vértice de grado seis del marco que ve a los tres, por P43.

No hay arista entre los pares {i,α} y {j,β}. Tal arista daría un tercer triángulo con a y tendría dos orejas, los otros dos vértices de los pares.

Tampoco puede haber una oreja δ sobre iα. Pertenece a A pues α omite u,w. Omite w también δ, pues si fuera de grado cuatro en A sólo vería a i en el cuarteto, y si fuera de grado tres vería a i,j por U. El exterior v cubre αδ, y sólo le queda una plaza en A aparte de a. En H' exactamente uno de α,δ sigue siendo bajo. Su arista con i ya no puede triangularse en la capa baja. En efecto los tres vecinos de i en A son a,α,δ, de los que los otros dos han subido a grado seis, y el bajo que queda omite u,v. Lo mismo descarta una oreja sobre jβ.

Por tanto al menos uno de aiα,ajβ tiene una oreja y ésta tiene que ver a a. Debe ser el quinto vecino de a en H. De aquí que los cinco vecinos de a sean bajos, luego el otro triángulo también necesita oreja. Las dos orejas deben ser el mismo quinto vecino. Si lo llamamos γ y tomamos el vecino suyo en {i,α}, el triángulo formado por estos dos y a tiene dos orejas, el otro miembro de ese par y el vecino de γ en {j,β}. Imposible.

## E52.3. Un argumento de saturación para el caso de igualdad

Si h(t)=0 y h(t+1)=1, T es un máximo de orden t y K=V−T, no hay F⊆K de tamaño a lo sumo t+1 con e(F)≥3|F|−6 y K−F 3-degenerado. En efecto δ(K)≥6 porque cualquier vértice exterior de T tiene a lo sumo dos vecinos en T. Ampliando F cada vez con un vértice de grado a lo sumo tres del resto de K se ganan al menos tres aristas por paso. Al llegar a t+1 se contradice h(t+1)=1. Aquí t+1≤m.

En particular, si y,z de grado cuatro en A son adyacentes, ven ambos a i,v y tienen un vecino común a de grado tres en A, hay contradicción bajo U. Al quitar el triángulo a,y,z se pierden ocho aristas. Por P1 y P21 necesariamente h=1 y T=A−a−y−z es saturado de tamaño m−5. El conjunto F=W+a+y+z tiene ocho vértices y al menos 8+3+2+2+3=18 aristas. El resto de K es B y 8≤m−4. Se aplica el argumento anterior.

## E52.4. Grados cuatro y aislamiento de los diamantes bajo U

**Conclusión exacta.** Cada y de grado cuatro en A tiene al menos dos vecinos en cada uno de los cuartetos {i,j,u,v} y {i,j,u,w}. En particular tiene al menos dos contactos con W. Equivalentemente o ve al menos dos de i,j,u, o ve a v,w y al menos uno de i,j,u. No se ha excluido la posibilidad de que vea a v,w y sólo a uno de i,j,u.

Todo y como en el enunciado ve al menos uno de cada cuarteto por el mínimo cinco de los marcos.

1. **Un único contacto con W es imposible.** Si sólo ve a u, la arista baja yu de H no tiene tercer bajo. El otro vecino de u en A pertenece a A₃ y ya es alto por E52.2. Si sólo ve a i, para triangular yi en ambos marcos hace falta un mismo tercer bajo z en A, pues i tiene tres vecinos en A y al menos uno ya es alto por E52.2. Así z ve a i pero omite u,j,v,w y tiene grado cuatro en A. El exterior v no cubre yz en H. El caso de j es idéntico.

2. **Sólo v,w tampoco es posible.** El conjunto C=A+i+j+u es un core óptimo de tamaño c por P16, usando la arista baja ju del complemento de A+i. El vértice y está ajustado en C. Por P3 tiene un vecino ajustado z, necesariamente de A que también omite i,j,u, por E52.2. Por el mínimo cinco de los dos marcos z ve a v,w. Ya se han agotado los dos contactos de cada uno de v,w con A. En H, el triángulo bajo w,y,z requiere oreja puesto que los cinco vecinos de w son bajos. Sólo cabe una oreja γ sobre yz, pues y,z omiten los otros vecinos de w. El vértice γ está en A, no ve a v y por el paso 1 y E52.2 sólo puede ser de grado cinco en A sin contacto con W. En el complemento de B hay ahora tres padres v,w,γ con los vecinos comunes adyacentes y,z de grado seis. Contradice P43 bajo U.

3. **Un único contacto en un cuarteto.** Si y sólo ve a uno de i,j,u,w, por los pasos anteriores y por simetría sólo falta que vea a i,v o a u,v en W. Lo segundo vuelve a dejar sin triángulo la arista yu en H. En el primer caso, para triangular yi en H hace falta un bajo z en A que ve a i pero omite j,u,w. Tiene grado cuatro en A y ha de ver a v por el paso 1. Los contactos de i en A se han agotado con y,z y un a∈A₃.

   En H, el triángulo i,y,z requiere oreja. De no tenerla, el único posible vecino común de grado seis es a, caso excluido por E52.3. La oreja γ sólo puede estar sobre yz y debe ser de grado cinco en A sin contactos con W, como en el paso 2, porque v ya tiene sus dos contactos y,z. En el complemento de B los padres v,γ comparten los vecinos adyacentes y,z de grado seis. Todo b de grado tres en B ve a γ por U.

   Consideremos ahora el triángulo bajo K={y,z,γ} en H. En el marco opuesto B+v+K hay un diamante bajo. Su exterior H−K tiene a i de grado tres. Quitando también i queda un máximo Y de tamaño m−2. En el complemento de Y, i y γ son padres comunes de y,z, que son adyacentes de grado seis. Por U todos los grados tres de Y ven a i,γ. Los vecinos de i en Y son u,w,a y los dos primeros tienen grado cuatro en Y porque no ven a K. Como existe un grado tres en Y, tiene que ser a y en particular a ve a γ.

   Ahora W+a+b+y+z+γ es un core. En efecto a,b ven tres de la rueda más γ, cada uno de y,z ve a i,v, al otro y a γ, y γ ve a y,z,a,b. Cada punta de la rueda recibe el contacto adicional de a o b. Son diez vértices, contra la cota |core|≥(n+6)/3≥11 en este tamaño.

## E52.5. No hay otras aristas bajas en estos cuatro marcos bajo U

En H, todo vértice de A adyacente al diamante tiene grado al menos seis por E52.2 y E52.4, o por tener grado al menos cinco ya en A. Así el diamante está aislado dentro de la capa baja.

Si hay otra arista baja, está en un triángulo bajo K disjunto del diamante y sin aristas hacia él. El exterior v ve exactamente dos de K, que consumen sus dos plazas en A. En el opuesto H*=B+v+K la capa baja contiene un diamante, formado por v y K. Su exterior H−K tiene un único vértice δ de grado tres. Éste no ve a v, pues los tres vecinos de v en H−K son i,j,u y los tres han conservado grado cinco.

Al quitar δ queda un máximo Y de orden m−2. En su complemento los padres δ,v tienen como vecinos comunes a los dos de K que ve v, porque δ tiene que cubrir las dos aristas bajas de v en H*. Estos dos vecinos comunes son adyacentes y de grado seis. Todo grado tres de Y debe ver a v. Pero sus únicos vecinos en Y son i,j,u y los tres permanecen de grado al menos cuatro. Contradicción. Por simetría los cuatro marcos de la rueda tienen exactamente un diamante de bajos activos, más los bajos aislados.

**Otras restricciones.** Si y de grado cuatro en A ve a v,w y a uno solo de i,j,u, no ve a ningún a∈A₃, pues W+a+y sería un core. Tampoco puede ver a un z∈A₄ vecino de a, pues W+a+y+z sería un core. Si s=|A₃|, t=|A₄| y r cuenta esa excepción, el recuento correcto es 3s+2t≤8+r y 3s+2t+r≤12. En particular t≤4−s (usando s=1,2). No se deduce 3s+2t≤8 sin controlar r.

## E52.6. Familia cerrada para los intercambios unitarios bajo U

Quedan determinados catorce cores óptimos de tamaño c. Siete tienen la forma A+S, siendo S una terna de la rueda, y los otros siete se obtienen por simetría. Se detallan en la tabla. Pertenecen a la familia de P3 por P16 usando una arista baja del marco complementario a A+i o A+j.

| S | Ajustados de A+S | Grados tres del complemento |
|---|---|---|
| i,j,u | i,j,u | v,w |
| i,j,t con t en {v,w} | i,j,t | u |
| p,u,t con p en {i,j}, t en {v,w} | u,t | el otro de i,j |

En efecto un vértice de A₃ ve al menos dos de S. Uno de A₄ ve al menos uno, pues S resulta de un cuarteto quitando un vértice. Al otro lado todo B₃ ve al menos una de las dos puntas o centros incorporados a B.

Esta familia es cerrada bajo el paso de un ajustado al otro lado seguido del cambio de orientación, y bajo los intercambios de P3 y P7. Para P3 basta la tabla. Para P7, si d_D(b)=4 en el lado complementario D y b pertenece a B, entonces ve a todos los ajustados. En la primera fila b debe pertenecer a B₄ y omitir v,w, así E52.4 en ambos cuartetos de B lo obliga a ver a i,j,u. En la segunda debe pertenecer a B₄ y omitir a u y a la otra punta de {v,w}, por lo que ve a i,j,t. En la tercera, si b pertenece a B₃ ve a u,t por E52.2 y si pertenece a B₄ ve a u,t por E52.4 aplicado al cuarteto que contiene los dos añadidos a B y a u,t. El único intercambio adicional posible en las filas segunda y tercera consiste en sustituir t por la otra punta de {v,w}. Así, para salir de estos catorce cores hace falta algo distinto de los movimientos unitarios indicados. Esto no establece que todos los óptimos pertenezcan a esta familia.

## Verificación y alcance

Tres contrastes. Primero se cruzaron los dos marcos con puntas opuestas. Después se usaron las orejas de P43 con el giro de los bajos. Por último se combinaron las dos alas y la saturación en el caso límite. Como falsación barata se recorrieron los máximos de tamaño m−2 en los ejemplos 13 y 14 de la función examples de pruebas/split.py. El de 13 no dio ruedas de este tipo. En el de 14 aparecieron 450 elecciones de ala, pareja de padres y terna de centros, fuera del supuesto g=0. No se deduce una exclusión por cálculo.

Las pruebas son deductivas. Queda abierta la exclusión de una rueda cuyos cuatro marcos sólo tengan el diamante de bajos activos. También queda abierta la alternativa en que algún máximo con arista baja tiene varios grados tres exteriores. Los argumentos desde E52.2 dependen explícitamente de U, salvo la observación general del salto en E52.3. Estado local PROVED_WITH_SCOPE, auditoría en A32.
