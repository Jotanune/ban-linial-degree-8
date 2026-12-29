## A55. Triángulo de seises con un cuatro exterior

**VALID_WITH_SCOPE.** Revisión independiente del certificador sobre P84 de ACTIVE_PROOF.md, versión 9a20038c196f38e2d3a3, prefijo SHA-256. Se asumen P40 en orden impar, \(g=0,\ h=0,1,\ 13\le m\le30\), y las reducciones P1, P15–16, P21, P54 y P81–P83, verificadas estas últimas en A54.

### Reducción

Sea T máximo de \(m-3\) y C triángulo de seises en \(J=V-T\). El core \(J-C\) es máximo de \(m+1\). Retirar cualquiera de sus cuatros deja un máximo de m que es 3-degenerado. Por ello cada cuatro tiene un vecino cuatro. Un seis inicial que quedase a cuatro vería dos vértices de C, dando el diamante de P83. Un ocho no puede perder cuatro contactos. Quedan los padres que tocan un único miembro de C y los sietes que los ven a todos.

Los padres son independientes por P1. Los sietes ajustados tienen a z como único vecino en T, donde z es un testigo de P81 que omite C y ve a todos los cuatros del core. Son bajos en el complemento de \(X=T-z+C\). Una arista entre dos de ellos sería invisible para todos los grados tres de X, que están en \(T-z\), contra P16. Por tanto, si hay ajustados, hay una arista p,t entre un padre y un siete ajustados.

El inducido de \(C+t+p+z\) queda determinado. El cuarto de la clique es t. El padre p toca a uno de C, a t y a z. El vértice z toca además a t y omite C. Al retirar de J los cinco vértices de \(C+t+p\) se pierden \(3\cdot6+7+5-8=22\) aristas. Con \(e(J)=3|J|+1-h\) se obtiene un máximo de \(m-1\). \(T-z\) es máximo de \(m-4\). Ordenando C con el vecino de p primero, las columnas de contactos son \(2,2,2,0,2,3\) y \(2,3,3,3,3,3\).

### Comprobación

Se mantienen la envolvente y la cobertura de A54. Si el pelado de los marcados deja un core de hasta diez vértices, la masa mínima \((n+6)/3\ge11\) lo excluye. Una comprobación de orden catorce se relaja a 37 aristas para admitir \(m=13\). Sólo para \(r=1,2\) y \(D(L_z+S)=0\) se usan aquí las reglas adicionales. Este valor certifica un máximo por P54. El lado propio tiene mínimo tres y el otro mínimo cinco. La independencia de los padres en \(r=2\) y la cobertura de las aristas bajas en \(r=1\) se conservan al restringirse a los vértices conocidos. El verificador independiente comprueba estas condiciones también dentro del estado y exige un grado tres cuando falta uno visible.

En [joint84.cpp](pruebas/joint84.cpp) 242b52ba198623a9b07a, las variables f, ex y surplus son respectivamente \(1-F_z,\ D(L_z+S)-1,\ B(j)-1\). El programa anticipa la cota del otro resto y de la parte marcada por mínimos sobre superconjuntos. El lado propio tras la retirada queda comprobado en el estado hijo. El pelado por el primer criterio de P83 se anticipa con D igual a cero, dejando sin exigir algunos casos de D positivo. Ambas relajaciones son seguras porque sólo pueden añadir estados. H no representa el déficit real.

Reproduje la [salida original](datos/joint84.txt) 4d7e558220272895c6df con C++20 y pila de 64 MiB. La segunda implementación se compila como en A54 y se ejecuta con el argumento 84. [Registro independiente](datos/audit84.txt) 4456ea9d453566683246.

| Marcados | Estados propios | Con opciones | Estados originales | Con opciones |
|---|---:|---:|---:|---:|
| 6 | 1 | 1 | 1 | 1 |
| 7 | 1 | 1 | 1 | 1 |
| 8 | 13 | 13 | 13 | 13 |
| 9 | 177 | 71 | 177 | 71 |
| 10 | 682 | 261 | 682 | 261 |
| 11 | 1727 | 401 | 1727 | 377 |
| 12 | 3062 | 600 | 2898 | 564 |
| 13 | 8666 | 0 | 8216 | 0 |

El segundo árbol examina 14 329 estados, alcanza margen nueve y recorre 1684 ampliaciones de grado dos. Las diferencias de elección de demanda no afectan la cobertura. No se usó P84 como filtro en ninguno de los dos árboles de esta sección. Se descarta la presencia de un cuatro en \(J-C\), no la del triángulo C.

Si dos seises adyacentes u,v comparten padre i y un grado tres y del máximo E de orden \(m-2\) los omite, o bien omite i y viola la cobertura en \(E+i\), o bien toca i. En este último caso el triángulo i,u,v queda en la capa seis del complemento de \(E-y\), y la retirada del triángulo deja a y en cuatro. Esto contradice P84. La consecuencia para un vecino de grado cuatro de un grado tres x de una base X se obtiene aplicando este resultado a \(E=X-x\) con i igual a x.
