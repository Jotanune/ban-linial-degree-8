## A48. Dos ternas y descarte de la rama sin \(K_4\)

**VALID_WITH_SCOPE.** Auditoría independiente del certificador sobre P69 y P70 de ACTIVE_PROOF.md, versión SHA-256 2a315a7ca365b4243e60 (prefijos de veinte cifras en todo este informe). Se acepta el cierre de P70 bajo las reducciones anteriores del proyecto. Se asumen las hipótesis de P58 para un contraejemplo sin \(K_4\) y las exclusiones de P58–P65. En particular \(n=2m+1,\ 13\le m\le28,\ h=1,\ g=k=0\). Las ramas con \(K_4\) quedan fuera de este informe. No se repiten aquí las auditorías de las reducciones previas.

### P69

Las parejas son disjuntas por P68. En J hay \(3m+7\) aristas. Al retirar R se pierden \(3\cdot5+2\cdot6-7=20\), quedando un máximo de \(m-2\). Igual para \(R'\). Tras retirar una punta del lado J, cada pareja con otra de sus puntas forma un triángulo bajo. Las dos puntas restantes son una por ala y P65 impide añadir otras. Así se aplican P66 y P67 en ambas orientaciones.

Supuesto \(u\sim a\), dos contactos desde un centro a la otra pareja formarían una clique con i. Dos aristas cruzadas disjuntas harían de a,b dos grados tres adyacentes de M, cuya retirada perdería cinco aristas en vez de las seis requeridas. Por tanto a toca a u,i,j en R y simétricamente u toca a a,i,j en \(R'\). P67 sobre u,a en J obliga a cada \(x\in Y_3\) a tocar a uno de ellos. Tocar a ambos daría una clique pues P58 obliga a tocar i o j. Al nombrar los centros de modo que x vea u,b, los grados tres opuestos x,u de la segunda terna son adyacentes. Por (21) tienen tres contactos cada uno y por P66 omiten puntas diferentes. Así x ve u,b,k,l y exactamente uno de i,j.

La unión D tiene ocho vértices y \(7+7+1=15\) aristas. \(D+x\) satura la cota 20 y otro grado tres en Y aportaría al menos cuatro aristas. Un grado tres z en \(Y-x\) debe entonces ver a x y tener grado cuatro en Y. Sólo admite dos contactos en D, y por P66 necesita dos en cada una de R y \(R'\). Son i,j. Su compañero w en \(Y+R\) de P68 está en Y, distinto de x porque x omite uno de i,j. Al máximo \(D+x+z\) w ya aporta i,j,z y no puede tocar a a. El grado tres a de M omite así la pareja z,w con dos puntas comunes, contradiciendo P67. Esta conclusión no interviene en el cálculo de P70.

### P70. Revisión de las condiciones

Por P6, P11 y P16 se puede tomar un triángulo K de grado cinco con tres contactos por vértice en cada ala de orden \(m-1\). En efecto \(c=m+1,\ q=m+7,\ p(A)=p(B)=q-1\) dan \(e(A)=e(B)=3(m-1)-7\). La raíz triangular única cubre todo el ámbito. La fórmula (22) se obtiene de \(f(t)=3t-7\) hasta m por la simetría de P1. En un resto o máximo Y de tamaño entre cinco y \(m-1\) hay mínimo tres, y hay un grado tres por degeneración. También se puede pelar un máximo de tamaño m pues su complemento tiene mínimo cuatro en orden impar.

Contrasté directamente los filtros de capas en \(J=V-Y,\ |Y|=m-r\).

* En \(r=1\), una arista baja ij da \(e(Y+i+j)=3m-3>3(m+1)-7\). Por P15 su complemento es 3-degenerado. Requiere un tercero de grado cinco adyacente a ambos, pues de otro modo tendría mínimo cuatro. Todo grado tres de Y cubre ij, ya que si la omitiera \((Y-y)+i+j\) excedería \(f(m)\). Un triángulo bajo K deja \(J-K\) máximo de \(m-1\) al restar doce aristas. Un grado tres de esta ala ve exactamente dos de K por mínimo cinco y ausencia de \(K_4\), y proporciona la oreja. Un grado tres de Y también ve exactamente dos. Tres terceros en ij darían dos puntas en una misma ala, y lo mismo dos omisiones idénticas en Y. Aquí se usa la cadena hasta P65, incluido el caso \((2,0)\).
* Para \(r\ge2\) no hay arista entre padres. Para \(r\ge3\) un grado seis no llega a dos padres. Para \(r\ge4\) un grado siete no llega a tres. Se ganarían, respectivamente, 7, 10 y 13 aristas al añadir 2, 3 y 4 vértices, excediendo (22). En \(r=3\), si un grado siete ve tres padres, retirar dos de ellos de J deja una arista baja con el tercero. Su soporte no puede ser un padre original ni un grado seis, por las dos reglas ya probadas. Es otro grado siete que ve a los tres. Los dos retirados son grados tres en el máximo ampliado y omiten la misma punta del triángulo bajo, contradicción. Esto verifica directamente el uso de P66.
* En \(r=2\), pasar un padre a Y da un máximo de \(m-1\). Un seis vecino de dos padres necesita entonces otro seis vecino suyo y de ambos, por triangulación y por independencia de los padres. Si dos seises adyacentes comparten padre, su tercero bajo tras quitarlo no le era vecino, por ausencia de \(K_4\). Es otro padre común. Para la regla de omisiones se retira de Y un grado tres y se aplican las cotas de \(r=3\). Si el seis pasa a siete, el propio grado tres retirado ya es uno de sus padres. Queda a lo sumo un padre que el grado tres omitía. Se reproduce sólo la parte inicial de P68, sin usar P67 ni P69.

### Ampliaciones y recorrido

En cada paso \(k=|C|=a_0+a_1+1\). Con \(a_z\le8\), cada resto tiene tamaño al menos cinco. Todas las aplicaciones de (22) siguen en su intervalo, incluso al probar la retirada de un grado tres, pues el resto aún tiene tamaño al menos cuatro. Asimismo \(k+1\le12\le m\). Para \(x\in (L_z)_3\), \(Q=N(x)\cap C\) satisface \(2\le |Q|\le5\), ya que sus otros \(5-|Q|\) vecinos están en un máximo al que x aporta como máximo tres. El traslado descuenta contactos sólo en Q y deja un máximo al perder tres aristas. Se conservan las incidencias y el grado ocho.

Para todo S escribo \(u=|S|-a_t\) y \(b(u)=\max(0,2u-1)\). Con \(t=1-z\) el candidato x para el lado z aporta \(5-|Q\setminus S|\) a \(L_t+S\). De aquí se obtienen directamente los dos filtros
\[
 |Q\setminus S|\ge E_t(S)+2-b(u+1),\qquad
 |Q\cap S|\le 3|S|-4-e(S)\quad (|S|\ge3\text{ en la segunda cota}).
\]
En joint70 el primero equivale a \(5-|Q|+|Q\cap S|\le3+b(u+1)-E_t(S)\). La transformación por mínimos de superconjuntos es exacta tomando \(W=Q\cap S\) en una dirección y usando \(W\subseteq Q\cap S\) en la otra. El valor 10 para la cota interna cuando \(|S|<3\) es inocuo.

La demanda de pelado es necesaria. Si la parte opuesta tiene exceso positivo, por (23) es mayor que m y por P15 contiene un core. El lado actual debe ser 3-degenerado, al igual que un máximo de orden a lo sumo m considerado por el código. Cuando se detiene el pelado con resto W no vacío, en \(L_z+W\) los miembros de W tienen grado al menos cuatro. Sólo puede tener grado a lo sumo tres un grado tres de \(L_z\) que evite W. La demanda de un grado tres en Y sin tal testigo visible se justifica igual.

Un soporte de arista, oreja o segundo padre que falte en \(C-S\) necesita dos contactos allí y grado cinco en J. Como el resto oculto tiene mínimo tres, son exactamente dos y el testigo está en su capa tres. El compañero de un seis y dos padres exige análogamente tres contactos y grado seis. Los filtros de candidatos como futuros grados tres, cinco, seis y siete son instancias de las reglas anteriores sobre vecinos ya determinados. Omitir otras comprobaciones sólo amplía el recorrido.

Ambos programas parten de demandas incondicionales en cada lado. Una demanda sin opción elimina el estado. Si todas admiten opciones se toma una y se recorren todos sus conjuntos Q compatibles. En una realización verdadera habría un testigo de la demanda elegida y la rama con su Q conservaría esa realización. No se exige que todas las demandas usen testigos distintos. No hay cociente por simetrías. Un paso al margen \(a_z>8\) o un superviviente a tamaño once detiene la certificación con error.

### Reproducción independiente

Revisé el código final [joint70.cpp](pruebas/joint70.cpp) 961f9351b15e73cd5bf2 y reproduje [joint70.txt](datos/joint70.txt) bb128047c0f43283a518 con salida idéntica y retorno cero. Comprobé los índices sobre \(2^{11}\) máscaras, la enumeración completa de las submáscaras de contactos positivos, la generación de demandas y que el límite once se comprueba después de buscar opciones. El caso exploratorio de [couple74no.cpp](pruebas/couple74no.cpp) 56ed55c4e5cdab9097ce, argumentos 11 11 13, queda cubierto por esta raíz más general. No se depende de sus filtros adicionales de cores y ternas ni de su rutina inactiva de asignación conjunta.

Como contraste de ese primer cálculo, un core de t vértices con \(t\le11\) exigiría \(2t\le e\le 5t-n-7\) por P15 aplicado al exterior, imposible pues \(n\ge27\). En \(r=2\), un compañero de tres padres y un centro no puede permanecer oculto porque necesitaría cuatro contactos visibles además del mínimo tres. P68 da unicidad y P58, P67 justifican los contactos pedidos a los grados tres. En \(r\ge4\), trasladar \(r-4\) padres independientes si los hay conserva los demás y P61 impone \(p\le r-1\). Una arista entre dos seises que tocan padres permitiría añadir a Y sus extremos y uno o dos padres, ganando una arista de más. La supresión de demandas de evitación contenidas en otras es válida por inclusión. El filtro específico de la raíz 11 sólo se aplica al resto que aún no ha perdido un vértice, donde P58 obliga a un centro y al menos dos puntas.

El segundo verificador [audit70.cpp](pruebas/audit70.cpp) d0571df7d51f3913823e representa dominios mediante vectores de bits de 2048 posiciones. Para cada S prepara las máscaras Q con \(|Q\cap S|=j\) y las que alcanzan al menos j. Interseca directamente ambos dominios con las dos cotas anteriores y con cada regla local, sin la transformación de mínimos. Separa las demandas por lado y desempata en otro orden. Tras adaptar la raíz desde cinco a tres vértices se corrigió la inicialización de los dominios en tamaños tres y cuatro y se añade la comprobación de las tres ramas de tamaño cuatro. Sólo se conserva la ejecución corregida.

~~~sh
g++ -std=c++20 -O3 -march=native -fsanitize=undefined -fno-sanitize-recover=all -Wall -Wextra -Wpedantic pruebas/audit70.cpp -o pruebas/audit70.bin
pruebas/audit70.bin > datos/audit70.txt
~~~

Con GCC 13.3 en WSL, aserciones activas, ambos verificadores terminan sin aviso del sanitizador. [Registro independiente](datos/audit70.txt) 7dfd5ad3013a17a29cb2.

| Tamaño | Estados propios | Con opciones | Estados de joint70 | Con opciones |
|---|---:|---:|---:|---:|
| 3 | 1 | 1 | 1 | 1 |
| 4 | 3 | 3 | 3 | 3 |
| 5 | 9 | 9 | 9 | 9 |
| 6 | 75 | 75 | 75 | 75 |
| 7 | 537 | 525 | 537 | 525 |
| 8 | 5643 | 4125 | 5643 | 4125 |
| 9 | 21393 | 5250 | 21393 | 5388 |
| 10 | 22110 | 1716 | 22248 | 1758 |
| 11 | 13884 | 0 | 13926 | 0 |

El verificador independiente visitó 63 655 estados, con \(\max a_z=7\), sin llegar al límite de un millón. En ambos recorridos se agotan todas las ramas elegidas sin supervivientes de tamaño once. La inducción de cobertura excluye un contraejemplo sin \(K_4\) bajo las premisas indicadas. El dictamen es regional.
