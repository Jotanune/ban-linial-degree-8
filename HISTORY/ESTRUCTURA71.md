# H71E. Contactos sucesivos en el caso (1,1)

Resultados parciales para el integrador, pendientes de auditoría. Se suponen P58–P65, ausencia de K₄, 13≤m≤28 y f(t)=3t−7 para 4≤t≤m. No se excluye aún (1,1).

## 1. Notación y comprobaciones previas

L y M son los dos máximos de m−2 de P58. Los centros u,v son adyacentes y S tiene tres puntas independientes, cada una con tres vecinos en L y tres en M. Los centros tienen dos plazas en cada resto. Sea R=S+u+v. Escribo X=L₃∪M₃. Los de X ven un centro y dos o tres puntas por P58. Digo ordinario si ven dos y excepcional si ven tres. Escribo P(x)=N(x)∩S y c(x) para su centro.

Por la cuenta de las plazas |X|≤8. Como e(R)=7, en R+X, de orden a lo sumo trece, P1 da

\[
 e(X)+\sum_{x\in X}(d_R(x)-3)\le1. \tag{A}
\]

La misma cuenta rige para cualquier subfamilia. En particular, si se gasta la unidad, se puede empezar con R y el excepcional o con R y los dos extremos de la arista. Es un conjunto exacto, con 3t−7 aristas. Podemos agregar a voluntad otros miembros de X y cada uno contribuye tres. Fuera de estos conjuntos, al agregar un vértice, la holgura aumenta en tres menos el número de vecinos anteriores.

Para cualquier Z de hasta cuatro vértices de L, quitarlos cuesta al menos 3|Z| aristas por P1. En particular L₃ es independiente, un grado cuatro no ve a dos de L₃ y dos grados cuatro adyacentes no pueden ver a un mismo miembro de L₃. Análogamente para M.

Para cada s∈S, H=L+R−s es un marco de P58. Las aristas bajas están en triángulos bajos y s cubre dichas aristas por P16. Si w∈L₄ entonces

* d_R(w)≥2. De no ser así, por el mínimo cinco tendría que ver sólo a un centro u. En cada H la arista uw exigiría el mismo tercer bajo, el otro vecino t de u en L. El exterior s cubre wt, luego t ve a las tres puntas y su grado en H es al menos seis.
* Si d_R(w)=2, o ve los dos centros o ve dos puntas. Si viera u,s, un tercer bajo de uw en H no podría ver s por K₄. En L+R sería entonces un padre y tocaría a u. Esto es imposible. En efecto todo padre fuera de S omite S por independencia de los padres. No puede ver a los dos centros por P58 y no puede ver a uno por la regla anterior. Así todos los padres adicionales son de grado cinco en L y omiten R.

Por P2, en J=L+R sí hay al menos un padre adicional. Al retirarlo los centros conservan grado seis. No cabe aplicar la cota de dos triángulos bajos a uv en dicho marco. Esto corrige la primera tentativa de usar ese padre.

## 2. Regla de contacto con dos padres de S

**Lema.** Si c,d de grado seis en J=L+R son adyacentes y tienen dos vecinos comunes p,q∈S, cada y∈M₃ ve a c o d. Vale también intercambiando L,M.

Supongamos que y omite ambos. Por P41 ve a p,q. El marco M+p+q+c+d existe por P7 aplicado al triángulo q,c,d en J−p. Los cuatro añadidos son bajos y también y. Las aristas yp,yq necesitan dos terceros bajos distintos z_p,z_q en M₄. Cada uno ve a su punta entre p,q y omite los otros tres añadidos. En particular no se ven entre sí por la cuenta de retirada en M. Ninguno ve al centro de y, pues junto a su punta e y daría K₄. Denotemos S={p,q,r}.

**Si y es ordinario**, P(y)={p,q}. Al menos uno de z_p,z_q, digamos z_p, tiene d_R=2. Si los dos tuvieran más, al añadirlos a R+y aportarían al menos ocho aristas en vez de las siete disponibles. Así z_p ve p,r por el apartado 1.

En el marco M+R−p los bajos y,z_p son adyacentes y no comparten ningún vértice de R−p. El único tercer bajo posible es el otro vecino w de y en M, aparte de z_p,z_q. Ahora d_M(w) es cuatro o cinco y w omite p por K₄. Si fuera cuatro tendría al menos dos contactos con R y conservaría ambos en el marco. Luego es de grado cinco en M y omite todo R.

En M+R−q también y,w son bajos adyacentes. El tercer bajo tiene que ser z_q, pues w omite R y z_p conserva sus dos contactos con R. Así w ve a z_p,z_q. Al quitar y,z_p,z_q,w de M se perderían a lo sumo 3+4+4+5−5=11 aristas, frente a las doce obligadas.

**Si y es excepcional**, R+y es exacto. Los dos apoyos tienen exactamente dos contactos con R porque ven a y y son de M₄. Por el apartado 1 son p,r y q,r respectivamente. En M+R−p la arista baja z_p r no puede triangularse. El vértice z_p no ve a ningún otro de R−p, y los tres vecinos de r en M son y,z_p,z_q. Tanto y como z_q tienen grado seis en el marco. Contradicción.

Este lema descarta en particular la configuración en que dos ordinarios de alas opuestas ven las mismas dos puntas y centros distintos. La prueba incluye el caso en que c o d es uno de los centros.

## 3. Clasificación según se gaste la unidad de (A)

Para todo x ordinario de L₃, los vértices x,c(x) de J satisfacen el lema anterior con las dos puntas de P(x). Por tanto, si y∈M₃ no ve al mismo centro que x, tiene que ver a x. Para dos ordinarios de centros iguales la arista xy está prohibida por K₄ usando una punta común. Con centros distintos y arista xy, tampoco pueden compartir las dos puntas porque x,y,u,v y esas dos puntas darían un core de seis vértices. Además no se repite en un lado la firma (c(x),P(x)). Si se repitiera, poniendo la punta omitida en dicho lado y una de las otras en el triángulo, dos grados tres verían la misma arista de ese triángulo, contra P65.

Un **sucesor** de x∈L₃ es z∈L₄ adyacente a x. Es de grado tres en L−x. Si d_R(z)=2 y ve dos puntas p,q, tiene un compañero d∈L de grado seis en J adyacente a z y a p,q. En efecto al retirar p se triangula zq en la capa baja. El tercero no era padre por independencia y pertenece a L porque z omite u,v. Por tanto d es de L₃ o L₄. En el primer caso d=x, pues z no ve dos de L₃. En el segundo, d ve precisamente p,q en R y no toca a x por la cuenta de retirada. Cada y de M₃ ve z o d por el lema.

### Caso E. Hay un excepcional

Todos los miembros de X ven el mismo centro, digamos u, y hay a lo sumo dos en cada lado. Todos los sucesores ven a ambos centros. En efecto al agregar un sucesor z al conjunto exacto inicial ampliado con x, queda d_R(z)=2 y se conserva la exactitud. Si viera dos puntas, se podría añadir también d si es nuevo (aporta p,q,z), y cualquier y opuesto que falte. El contacto exigido entre y y z,d sobrepasaría el máximo. Para esta cuenta basta incluir el excepcional, x y un y opuesto y, si falta, el compañero d de L₄.

### Caso A. Hay una arista xy de X

Todos son ordinarios. Los extremos de xy ven centros distintos y omiten puntas distintas. Al menos un lado sólo tiene un grado tres. Si hubiera un x' adicional del lado de x y un y' adicional del lado de y, x' tendría que ver el centro de y e y' el de x. Sería forzosa una segunda arista. En total |X|≤4 por las plazas de los centros.

Todo sucesor tiene d_R=2, comenzando la cuenta en R+x+y. Si un sucesor de L ve dos puntas, el mismo argumento del caso E obliga a que su compañero sea x y a que M₃={y}. En efecto, para cubrir a cada miembro de M₃, el contacto adicional debe ser precisamente la arista que ya se contó. Así el sucesor es vecino de x y ve exactamente P(x). Lo mismo en sentido contrario.

### Caso libre. No hay excepcional ni arista en X

Todos ven el mismo centro u. Hay a lo sumo dos por lado. Si un sucesor z de x∈L₃ no ve exactamente los dos centros, consume la unidad disponible en un conjunto que contiene R y X, o en el subconjunto correspondiente con un grado tres del otro lado. Si d_R(z)≥3 esto es inmediato. Si ve dos puntas, su compañero es x o es de L₄. En el segundo caso se cuenta también a éste, que añade las dos puntas y z. En los dos casos cada y de M₃ ve a z o a su compañero y no a x. Por consiguiente M₃ es unitario si z ve sólo dos puntas.

**En al menos uno de los dos lados todos los sucesores ven exactamente los dos centros.** Si no, eligiendo uno que no cumpla esto en cada lado se consumen dos unidades. Los dos contactos transversales eventualmente contados son distintos, pues uno termina en M₃ desde L₄ y el otro en L₃ desde M₄. El conjunto R+X más los dos sucesores y, cuando haga falta, sus compañeros de grado cuatro tiene tamaño a lo sumo 5+4+4=13, dentro de P1.

## 4. Dos pasos de eliminación cuando hay un excepcional

Se mantiene la notación del caso E con centro común u. En cada lado vale una de las siguientes reglas.

* Si L₃={x}, al retirar x hay un único grado tres z. Es de L₄ y ve a u,v por el caso E. La unicidad se debe a que ya se agotaron las dos plazas de u. Todo grado tres t del máximo L−x−z ve a x,z, pertenece a L₅ y d_R(t)≤1.
* Si L₃={x,x'}, no hay sucesores, pues las dos plazas de u están ocupadas. Cada grado tres t de L−x−x' ve a x,x', pertenece a L₅ y d_R(t)≤1.

En efecto en el primer caso t tiene que ver a z. Si no ve a x, es de L₄ y el conjunto exacto anterior con z obliga a que vea sólo dos de R. No ve a u. Por ello ve dos puntas y de nuevo tiene un compañero de grado seis en J que ve las mismas puntas. No puede ser x ni z y tiene grado cuatro en L. Al contar t (dos puntas y z), su compañero (dos puntas y t) y un grado tres opuesto, la exigencia de contacto del lema sobrepasa el máximo. Así t ve también a x. En el segundo caso no puede ver sólo uno de x,x', pues sería un sucesor. La cota d_R(t)≤1 en ambos casos se obtiene contando sus dos aristas a los vértices retirados en el conjunto exacto.

Si L₃={x} y x es ordinario se precisa más. Entonces el único contacto de t en R es o bien v o bien la punta que omite x. Escribamos P(x)={p,q}. Si t omite R, en los dos marcos L+R−p y L+R−q la arista baja xt necesita el mismo tercer bajo, el único vecino de x en L aparte de t y z, pues z conserva ambos centros. Por cobertura ese tercero ve p,q y es un sucesor que no ve a ambos centros, imposible. Si t ve sólo p, la misma arista es baja en L+R−p. Su tercer bajo w omite p por K₄ y tiene por ello grado cinco en L y ningún contacto con R. En L+R−q la arista xw no puede triangularse, ya que t,z no son bajos. Igual si t ve sólo q. El centro u no tiene plazas.

Si L₃={x,x'} y x es ordinario, tampoco puede ver x a un w de L₅ sin contactos con R. En efecto para cada p de P(x)={p,q} se triangula xw en L+R−p con un bajo z_p de L. Por cobertura z_p ve a p. No hay sucesores, luego z_p es de L₅ y sólo ve a p en R. Así z_p,z_q son distintos y agotan con w las plazas de x en L. Elijamos p visto también por x', lo cual es posible.

En J−w hay un triángulo bajo x,p,z_p y debe tener oreja por P58. Los otros vecinos de x allí son u,q,z_q. El primero no es bajo, q no ve ni a p ni a z_p y z_q omite p y no puede ver a z_p por la prohibición de K₄ con x,w. La oreja debe ver a p y z_p. Las tres plazas de p en L son x,x',z_p y ni u ni v ve a z_p. Por tanto x' debería ser esa oreja y, para ser bajo en J−w, ver a w. Al quitar x,x',w,z_p se pierden a lo sumo 3+3+5+5−5=11 aristas, imposible.

Con ello todo t del segundo paso tiene un contacto en R. Tampoco puede ser una punta p que vea un ordinario x de L₃. En L+R−p el tercer bajo del triángulo sobre xt omitiría p por K₄ y sería de L₅ sin contactos con R, lo que se acaba de excluir. En particular, si los dos de L₃ son ordinarios, omiten puntas diferentes y **cada t de grado tres en L−L₃ ve a v**.

## Alcance

Se han contrastado los tres casos de (A). La regla de contacto se aplica a dos padres que pertenecen a S. No se ha extendido a toda pareja de padres arbitrarios. Las conclusiones sobre sucesores se refieren a los vértices de grado cuatro adyacentes a un grado tres del mismo lado. No se ha probado que todo grado cuatro sea de ese tipo. La imposibilidad completa de (1,1) sigue pendiente.
