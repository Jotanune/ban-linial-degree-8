## A45. Auditoría independiente de P65

**VALID_WITH_SCOPE.** Si no hay \(K_4\), ninguna arista del triángulo elegido en P58 admite la distribución \((2,0)\) ni su inversa. La conclusión presupone P40 y P58–P64, incluidas las restricciones de la rama \(g=0,\ h=1,\ 13\le m\le28\). Siguen pendientes \((0,0),(1,0),(1,1)\) y las familias con \(K_4\).

Se revisaron ACTIVE_PROOF.md 6f3495ba813a4c6b3666, pruebas/p65.py 361f36a1d8e03f4156bb y datos/p65.txt 51c6fde967fa2fcc5ede. Las huellas son prefijos SHA-256. Se contrastaron las reglas de P23, P29, P58–P64 y se realizó un cómputo distinto del original.

### Cambio de marcos

1. En el complemento de un máximo de \(m-3\), cuatro padres de un vértice de grado siete fuerzan por P23 una pareja que los comparte. Al quitar dos padres, en el triángulo formado por los centros y un tercero, quedan los dos retirados en un ala y el cuarto padre en la otra, todos con grado tres en el ala correspondiente. P58, P59 y P64 ya excluyen esa multiplicidad o una mayor.
2. Para \((2,0)\), el exterior B de cada triángulo \(u,v,s\) es el mismo. Un grado tres de B ve exactamente dos de cada triángulo y no ve ambos centros. Dos grados tres darían mínimo cuatro en los siete vértices junto con los centros y S. Así hay un único y. En C, las seis posiciones tienen once aristas, que saturan \(f(6)\). En L, u y v conservan una plaza por los dos miembros de S que ocupan las otras dos en el ala, e y conserva una porque ve a u y a S además de sus tres vecinos en M.
3. La sustitución de y por v da el máximo \(M+v\) de tamaño \(m-1\). Los dos centros u,y y cada punta tienen grado cinco en el nuevo marco. Dos puntas ya están en el ala opuesta, luego no puede aparecer otra en ninguna de las dos alas. Por unicidad de la hoja exterior en ambos marcos, cada grado tres de M ve a y,v. Si omitiera a u, la cota de tres contactos en C dejaría dos puntas s,t omitidas. En \(H_s\) necesitaría dos testigos distintos de \(M_4\), pues v e y son independientes, \(M_3\) es independiente y un bajo de \(M_4\) sólo toca una posición de \(U+s\). La cobertura por t obliga a que ambos pasen a ser altos en \(H_t\). Se exigirían cuatro vecinos en M a un vértice de grado tres. Así \(M_3\) ve a U y omite S.
4. Si un miembro de \(M_4\) ve un solo centro de U y una sola punta, en los dos marcos de las puntas omitidas su arista al centro está en la capa baja. Del centro se han consumido al menos dos de sus tres plazas en M, una en el grado cuatro examinado y otra en un grado tres que ahora es alto. El único testigo posible tendría que ser bajo en ambos marcos, luego omite las dos puntas. La arista de los dos vecinos en M queda sin cubrir. En L un grado tres con sólo dos contactos en C debe tenerlos en la intersección \(S+u\) de los dos marcos. Si ambos son puntas, cada una de sus aristas necesita un testigo en L vecino de y. Sólo hay uno y tocar ambas puntas lo forzaría a pertenecer a \(L_3\), que es independiente. El único caso posible de dos contactos usa la única plaza de u en L.

### Población y dos testigos

La población de P2 da \(|B|+2|Z|=t\) al descontar los tres de U. Si otro alto de grado siete viera a S, su compañero de P23 no sería de U por los tres contactos máximos con C. Los dos pares y las tres puntas darían un core de siete. Un hijo de S que tocara U tendría grado tres o cuatro en M, pues tiene seis en J y un contacto en S. El grado tres omite S y el grado cuatro no puede ver exactamente uno de U y una punta, por el apartado anterior.

Un \(x\in L_3\) deja \(1+3+t-d_P(x)\le3\) padres en \(J+x\). Si \(t=4\), x ve a cinco padres y por tanto omite a u. La única excepción a los tres contactos en C exige ver a u, luego x ve a S entera. En \(J+x\) los tres de U tienen cero padres. Sus dos aristas internas consumen cuatro plazas y ningún grado ocho puede ver al nuevo padre x. Por (9) resulta \(-124+75+4+80=35\), mayor que \(m+5\).

Para un par de hijos sin marca i,j con vecino común en D, la primera parte de P63 se aplica con los mismos tamaños y da \(c,d,x_i,x_j\). Sean p,q los padres respectivos. Los dos testigos de \(L_3\) son distintos y uno, \(x_i\), ve tres de C. El hijo j está fuera de C. En \(H_i\) los vecinos de \(x_i\) en C distintos de p no pueden ser bajos. Los padres de \(S-p\) no pierden contactos, y ningún grado siete pierde más de dos en el triángulo antes de ganar uno. Si p estuviera fuera de S, los únicos bajos vecinos de \(x_i\) serían p,j. La triangulación y la oreja de P63 lo excluyen. La misma razón requiere un tercer vecino bajo z cuando \(p\in S\).

* Si \(p\ne q\), z debe ver a p,j. El grado original cinco contradice la independencia de los padres. El seis haría de z un hijo vecino de j, y el siete u ocho impide que z quede bajo.
* Si \(p=q\), las plazas de p en J ya son U e i,j. Entonces z ve a j para triangular \(x_i z\), y es de D. Debe perder dos vecinos en \(T_i\). No pueden ser c,d por la prohibición de \(K_4\) con j. Podemos nombrarlos c,i. Para la nueva pareja c,z, el vértice d ve a c,i,j y omite a z. Al quitar c,z y cualquiera de los dos hijos queda de grado cuatro y exige que el nuevo testigo le vea. Los anteriores lo omitían. Los nuevos son distintos entre sí porque cada uno ve al hijo que el otro omite. Los cuatro testigos ven a p, que sólo tiene tres vecinos en L.

Esto confirma que cada vértice de D puede recibir una sola incidencia de los hijos sin marca.

### Cómputo de (20)

Las reglas de P64 permanecen válidas con tres padres en S y \(\ell_i\) calculado desde dos plazas para cada uno de ellos. U no marca. Con tres padres se necesita un compañero en B, pues al menos uno de los padres está fuera de S. Con dos padres la disposición de tres marcas frente a una ya está excluida en las dos orientaciones por P64. El cálculo deja libres las disposiciones tres frente a dos. Los hijos sin marca de padres externos a S pueden aportar hacia U como máximo \(3g'\), con ocho plazas totales en M. Contando directamente los vértices de J se tiene
\[
 m+4=3+(3+t)+(t-2|Z|)+|Z|+\ell+|D|.
\]
La cota de D da exactamente (20).

El [verificador independiente](pruebas/audit65.py), huella 238dbcf7d9a84cf3d414, modifica el método de A44. Cada padre elige una máscara de vecinos entre los altos adicionales etiquetados. Las filas resultantes se comprueban sin alterar las etiquetas. Para cada alto se enumeran multiconjuntos de padres de sus hijos marcados. En la programación dinámica, por cada vector residual de hijos exigidos sólo se conserva el mayor K. Es suficiente porque las marcas futuras se limitan por la población original y el truncamiento a cero se puede aplicar tras cada fila. Mayor K para un mismo residual nunca aumenta la cota inferior. La eliminación de etiquetas se usa sólo para informar del número de listas. También se procesa la lista vacía con \(t=0\).

~~~powershell
python -B pruebas/audit65.py | Set-Content -Encoding ascii -LiteralPath datos/audit65.txt
~~~

[Registro](datos/audit65.txt) 2f1c465d0df550a996d5, salida 0.

| t | B | Z | Etiquetados | Listas | Mínimo de (20) |
|---|---|---|---:|---:|---:|
| 0 | 0 | 0 | 1 | 1 | 38 |
| 1 | 1 | 0 | 11 | 11 | 35 |
| 2 | 2 | 0 | 265 | 145 | 36 |
| 2 | 0 | 1 | 32 | 32 | 48 |
| 3 | 3 | 0 | 10 799 | 2 125 | 36 |
| 3 | 1 | 1 | 1 408 | 1 408 | 42 |

Se recuperan las 1, 11, 177 y 3 533 listas y los mínimos de 38, 35, 36 y 36. Todos superan 28.
