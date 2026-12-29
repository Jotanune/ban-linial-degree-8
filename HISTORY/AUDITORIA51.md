## A51. Componentes de cliques y último padre

**VALID_WITH_SCOPE.** Auditoría independiente del certificador sobre P74 y P75 de ACTIVE_PROOF.md, versión 35716d4dccb364846a48 (prefijo SHA-256). Se presuponen P1–2, P16, P40 y P44, con \(n=2m,\ m\ge14,\ h=0,\ g=1\), en un hipotético contraejemplo. La hipótesis \(\mathcal U_0\) sólo se usa en el último corolario de P75 y en la observación separada de abajo.

### P74

En un recorrido conexo de cliques cada vértice nuevo tiene tres vecinos anteriores y no más por \(f(t)=3t-6\) hasta m. Un paso sin vértice nuevo no altera el inducido. Hasta el noveno vértice inclusive se puede también añadir \(y\in T_3\) sin rebasar m. Por ello \(2\le d=|N_R(y)|\le3\), usando P44 para la cota inferior sobre *cada* clique. Una nueva punta en D se une a un miembro anterior de D y una punta fuera de D tiene como máximo un predecesor fuera de D. La primera clique ya cumple conexión en D y ausencia de ciclos fuera. Con \(d\le3<r\),
\[
 6d\ge e(R)+e(D)-e(R-D)\ge 3r-6+(d-1)-(r-d-1).
\]
Para un par o un camino, todas las cliques contienen el mismo vértice, por tanto \(r\le7\). Para un triángulo la última cota mejora en uno, lo que da \(18\ge2r+1\). Esto impide incluso alcanzar nueve durante el recorrido. P44 da \(r\ge5\).

Si \(k=|Q|\), entonces \(e(Q)+e(Q,J)=5k\) y
\[
 e((J-R)+Q)=3(m+3-r)-6+5k-e(Q,R).
\]
La cota de P1 en ese orden añade a la fórmula lineal \(2(3-r+k)_+\) por la paridad. Se obtiene \(e(Q,R)\ge 2\min(k,r-3)\). Para dos saturados disjuntos, si \(k\le r-3,r'-3,m-r-r'\), suman al menos \(4k\) contactos con Q. En el orden \(r+r'+k\le m\) quedan \(6-k-e(Q)\) plazas para el cruce. Tomar \(k=1\) con \(y\in T_3\) es válido para dos cliques disjuntas, pues \(m\ge14\). La cota es cinco.

### P75. Comprobación de posibles coincidencias

Sean \(W_i=cdei,\ W_j=cdej\). La arista ij está prohibida por la densidad de cinco vértices. Como \(e(R)=9\), \(e(J-R)=3(m-2)-6\), y hay grado tres en ese máximo. Para un x de ese grado se tiene \(2\le d_R(x)\le3\) por mínimo cinco en J y \(f(6)=12\). Si son dos contactos en una misma W, entonces x es de grado tres en \(J-W\) y no cubre las seis aristas de W. Por tanto los contactos son i,j. Dos tales x darían dos padres al seis i, imposible por P1 al añadir los tres a T. Si son tres contactos y contienen triángulo, la nueva clique compartiría un triángulo con una de las dos de la componente. Luego sólo queda i,j,c tras permutar centros.

En esta última situación ningún miembro de \(R+x\) puede completar \(cix\). En efecto d,e omiten a x, y j omite a i. Un nuevo z de grado seis que completara ese triángulo ya ve tres vértices del máximo \(R+x\) de orden seis, luego omite a d,e,j. Los vecinos de c en J quedan agotados en d,e,i,j,x,z. Cualquier compañera de \(cixz\) que conserve c tendría que usar a d,e o j. Los dos primeros sólo ven a i entre i,x,z y j sólo ve a x. Si se pierde c, la compañera es \(ixzt\) y por el mismo examen t no puede coincidir con d,e o j, ni con c por ser otra clique. Así \(ixzt\) es disjunta de \(cdej\). El cruce contiene \(ic,id,ie,xc,xj,zc\), seis aristas distintas. Se contradice P74. Por intercambio de puntas tampoco se completa \(cjx\).

Para un triángulo C de seises, \(T+C\) gana nueve aristas y \(J-C\) pierde quince, ambos máximos de tamaño m. Si \(J-C\) tiene grado tres w, su retirada deja un máximo de \(m-1\). El mínimo cinco del complemento fuerza \(w\sim C\) entero, luego \(d_J(w)=6\). Si no hay tal extensión, \(J-C\) es un core y \(T+C\) se pela desde un grado tres de T que omite C. Tras quitar ese grado tres, éste ha de ver a todos los cuatros de \(J-C\). Para \(C=cix\) los tres d,e,j son cuatros, pues pierden respectivamente \(ci,ci,cx\). Esto da \(y_i\) y simétricamente \(y_j\). Son distintos por sus contactos con las puntas. Son independientes porque eliminar dos grados tres adyacentes perdería cinco aristas en vez de las seis exigidas.

### Cambio de máximo

La retirada de x en \(J-R\) deja a \(T'=J-R-x\) con \(3(m-3)-6\) aristas. En \(J'=T+R+x\), d y e tienen cuatro contactos en R y dos en T, j tiene tres en R, uno en x y dos en T. El vértice \(y_i\) tiene tres en T y exactamente d,e,j en \(R+x\). Los cuatro son seises. En cambio c pasa a siete por sus cuatro vecinos en R, x y los dos de T. Tanto d como e gastan sus dos contactos de T en \(y_i,y_j\). Por eso cualquier compañera necesitaría un nuevo vecino entre \(c,i,y_j\), ya que cualquier terna de la clique contiene d o e. El primero es alto y los otros dos omiten a j y \(y_i\). Contradicción con P44. Esto verifica la existencia y unicidad del padre de P75. Una componente de orden cinco tiene exactamente las dos cliques porque hay una única arista ausente, lo cual justifica también el corolario para J 6-regular.

### Observación adicional bajo \(\mathcal U_0\)

Hay una restricción más sobre el último padre p, sin llegar a excluirlo. Pónganse \(A=T,\ B=J-R-p\). Ambos son máximos de \(m-3\). En \(B+R+p\) y \(A+R+p\) la pareja original está formada por seises y p tiene grado cinco. En efecto cada miembro de R tiene dos contactos en cada uno de A y B, y p tres. Por P56 la pareja sigue siendo una componente de dos cliques en ambas orientaciones. P75 aplicado en las dos obliga a que **todo grado tres de A y de B vea a p**, pues es el único grado tres de \(A+p\) y de \(B+p\).

Cada uno ve dos o tres miembros de R por P74. No puede haber uno de cada lado con tres contactos en R, pues \(R+p\) tiene once aristas y se añadirían ocho en dos vértices, excediendo \(f(8)=18\). Supongamos pues \(x\in B_3\) con dos contactos en R. Son dos centros c,d porque debe tocar dos de cada clique. En \(B+R+p\) x es de grado seis.

El triángulo \(cdx\) no se extiende en los seises. De existir tal z, estaría fuera de \(R+p+x\) y omitiría e,i,j para no dar una tercera clique de la pareja. Los contactos de c y d quedarían agotados. Toda compañera de \(cdxz\) conservaría c o d y debería incluir e,i o j, que omiten a x y z. Imposible. El cambio de máximo de P75 da entonces \(y\in A_3\) que omite c,d,x y ve e,i,j,p, pues éstos son cuatros al retirar \(cdx\). Así y es el único siete de \(A+R+p\) por P56.

Por la misma densidad sobre ocho vértices todos los miembros de \(B_3\) deben ver sólo dos de R. Todos han de ver el mismo par c,d, pues cambiar el par cambiaría el testigo y de grado siete. Si hubiera dos, en \(B+R\) los seises c,d tendrían al menos cuatro padres comunes, i,j y esos dos. El grado tres p de \(A+p\) omite ambos centros, contra P41. Por tanto \(B_3=\{x\}\). Si algún miembro de \(A_3\) sólo viera dos de R, la construcción inversa obligaría a un grado tres de B con tres contactos en R. Así \(A_3=\{y\}\) por unicidad del siete.

Queda forzada, salvo invertir alas, una sola forma de contactos de los primeros grados tres, \(x\sim c,d,p\) e \(y\sim e,i,j,p\), con \(x\not\sim y\). No se deduce su imposibilidad ni se retira la hipótesis \(\mathcal U_0\) en esta observación.
