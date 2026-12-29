## A44. Auditoría independiente de P62–P64

**VALID_WITH_SCOPE.** Bajo las hipótesis pendientes de P40 y sin \(K_4\), ninguna arista del triángulo bajo de P58 admite la distribución \((2,1)\) ni su inversa. Quedan \((0,0),(1,0),(1,1),(2,0)\), hasta invertir las alas. Esta auditoría no excluye esas distribuciones ni el caso con \(K_4\).

Se revisaron ACTIVE_PROOF.md e8735d3763bf63bcb824, pruebas/p64.py 4a10bd632045bad4cc5b y datos/p64b.txt fffc410e5be214192312. Los identificadores son prefijos SHA-256. El certificador hizo la derivación y programó otra enumeración después de leer las del autor. Se usan P1–2, P7, P11, P16, P19, P23, P27, P29, P41, P43 y P58–61 ya revisadas. En particular \(13\le m\le28\), \(f(j)=3j-7\) para \(4\le j\le m\). Los parámetros de \(J=V-L\) y \(J'=V-M\) se cuentan por separado.

### P62

1. En \(J\), \(u,v\) tienen cuatro vecinos en S, uno entre sí y dos en M. El grado de y es \(3+4\). El de r es \(4+2\), sus únicos contactos en R son u y v. Así \(D=0\) en P2 y \(4+t=3+|B|+2|Z|\). El máximo W de P60 contiene \(R+y\) y ningún otro miembro de M. Por tanto cada elemento de \(M-y\) toca a lo sumo tres de \(R+y\). Un miembro de B con tres padres en S no puede usar de compañero a u,v,y y la otra pareja con esos tres y u,v daría mínimo cuatro en siete vértices. Como en M los dos vecinos de u son y,r, u no ve padres adicionales. Un padre adicional de v exigiría una pareja que viera los cinco, y uno de y una que viera a ese padre y todo Q. Ambas opciones quedan excluidas.
2. Al pasar a \(J+x\) con \(x\in L_3\) quedan \(1+p-d_P(x)\le3\) padres por P61. De aquí \(t\le3\). En igualdad los cinco contactos de x en J son padres. **Los cuatro de S están entre ellos** porque x omite ambos centros y P58 obliga a \(d_S(x)\ge b+3=4\). Así u,v,y no ven ningún padre en \(J+x\). Los únicos ascensos son de cinco a seis, y todo grado ocho ve a lo sumo dos de los tres padres porque omite a x. En (9) las aristas uv,uy restan cuatro plazas a los tres grados siete sin padres. Los otros altos contribuyen al menos \(20\cdot4\) por su población ponderada. Se obtiene \(-124+75+4+80=35>m+5\).
3. Ni y ni r son hijos de S. Si v tocase a un hijo de i en S, al quitar i y otra punta, en la arista baja resultante no podría intervenir r, que sigue de grado seis, ni u, que no toca al hijo, ni las otras puntas por unicidad del padre. Para y, \(M-y-r\) es máximo y su grado tres z ve a r por unicidad en \(M-y\). El conjunto \(W+r\) es máximo porque r ya toca u,v,y. Si z omitiera a y, sería de grado cuatro en M y vería a lo sumo dos de R. P60 lo forzaría a ver a u, sin plazas. Así z ve a r,y, tiene grado cinco en M y ve a lo sumo uno de R. Necesita uno para no ser padre adicional visto por y. Si fuese \(i\in Q\), al quitar i y otra \(j\in Q\) el tercer bajo de yz sólo puede ser el último vecino l de y en M. La cobertura de zl por j obliga a jl. Las dos opciones de j darían a l cuatro contactos en \(W+r+z\), máximo de tamaño a lo sumo doce, menor que m. Queda para z únicamente v o 0. Si l fuera hijo de un i en Q, quitar i y otra punta de Q dejaría yl sin triángulo, pues r,z siguen en seis, u no ve a l y ninguna otra punta lo ve. Esto prueba la restricción de contactos de los hijos de S.
4. En \(J'+y+r\) quedan como padres r y 0, además de los padres de L omitidos por ambos. Al ser \(M-y-r\) máximo de \(m-4\), P61 admite a lo sumo uno más. Los tres contactos totales de y,r con L limitan a cuatro los padres de L en \(J'\). En el cruce sobre \(u,v,1\), el ala \(L+2+3\) aporta a la suma de \(6-d\) a lo sumo \(2+4+3=9\), contando los tres vecinos de 0 en L. El ala \(M+0\) aporta a lo sumo \(2+t+4\), pues cada una de las puntas 2,3 toca sólo a dos de \(M-y\). P11 da \(m+8=q+1\le18+9+6+t\), es decir \(m\le25+t\). No se invoca el umbral \(n\ge37\) de otros recuentos.

### P63

Los hermanos no son adyacentes por P23. Para dos hijos de padres distintos adyacentes, tras quitar ambos padres el tercer bajo del triángulo no puede ser padre por unicidad, ni hijo porque sería hermano de uno de los dos, ni grado ocho por perder a lo sumo dos. Es un grado siete con ambos padres como en P27. Así ningún hijo sin marca ve a un hijo.

Supóngase que dos hijos sin marca i,j ven al mismo \(c\in D\). Al quitar los padres \(p,q\) una sola vez cada uno, i,j quedan bajos aislados. Quitar i conserva mínimo cinco. Cuando \(p=q\) se aplica P16 y para \(p\ne q\) P19, pues en este segundo caso se ha retirado un bajo aislado de un marco de exterior \(m-1\). El tercer bajo d del triángulo sobre cj vio a i, por el aislamiento previo de j. Un grado original siete tuvo que perder además un padre y uno de ocho dos, lo que marcaría a i o j. Tampoco pudo ser padre ni hijo. Por tanto \(c,d\in D\).

Al suprimir \(c,d,i\), todos los padres pierden a lo sumo una incidencia y los demás vértices a lo sumo dos por la prohibición de \(K_4\). El resto es un core y \(L+c+d+i\) es 3-degenerado. Las nueve aristas añadidas dan el máximo de m. Su primer grado tres \(x_i\) está en \(L_3\) y omite el triángulo. Ha de recuperar los grados de p y j en el complemento, ambos de cuatro. Análogamente \(x_j\) ve a i y omite j. Los dos testigos son distintos. Por P60, quien tiene sólo tres contactos en \(R+y\) ocupa la única plaza de u en L. Uno de los dos ve al menos cuatro de \(R+y\). Supongamos que sea \(x_i\).

Como j no está en \(R+y\), agota la quinta plaza. Por tanto p pertenece a S. Los vecinos bajos de \(x_i\) en \(H_i\) son exactamente p,j. Las demás puntas no han perdido una incidencia y los tres grados siete de \(R+y\) han perdido a lo sumo dos antes de ganar la nueva. La triangulación fuerza pj, luego \(p=q\). La oreja de P58 sólo puede ser vecina de p y j. En grado original cinco contradice la independencia de los padres, en seis sería hijo adyacente a j, en siete marcaría a j y en ocho no podría bajar a cinco. Queda probado el límite de un hijo sin marca por miembro de D.

### P64

* P23, P58 y P62 excluyen cinco padres en un mismo grado siete. Al retirar dos de los cinco, éstos tienen grado tres en el exterior y los dos no escogidos para el triángulo tienen grado tres en el ala opuesta. Esto daría al menos dos puntas en cada ala. Para tres o cuatro padres, el compañero que los ve a todos está en B porque a lo sumo dos proceden de S y u,v,y no ven a los demás.
* Si w de B marca un hijo c de i y ve además a j, la triangulación de wc tras quitar i,j requiere un hijo de j. Un grado siete que hubiera perdido ambos formaría un \(K_4\) con i,w,c. Por tanto todo grupo de w tiene marca si alguno la tiene. Con cuatro padres no hay cuatro plazas. Con tres, al reservar el compañero sólo cabría un hijo por padre y los tres serían mutuamente adyacentes, formando \(K_4\) con w.
* Para dos padres y una marca en cada grupo, la oreja de wcd no puede ser un padre ni otro hijo. Un grado siete que viese a w y a uno de c,d formaría una clique de cuatro con su padre. Si ve a c,d, marca hijos, luego no tiene más padres y procede de B. Se requiere por ello repetir la pareja. Con cuatro marcas frente a una se producen tres puntas intercambiables en una misma ala. Con tres frente a una, las dos puntas sobrantes y j obligan a \((2,1)\). En \(L+i\) el único grado tres es i. Su sucesor de P60 está en \(L_3\) y ve a i,w,d. Si i no pertenece a S, esos tres contactos están fuera de R, dejando menos de tres para R.
* Las cantidades \(\ell_i\) restan de los cinco vecinos de cada padre las incidencias con los altos, sin aristas entre padres. Las marcas de grado ocho sólo se definen cuando hay al menos dos padres. Solapamientos de marcas pueden dejar más hijos libres de los que se exigen. Al contar K se descuentan todas las incidencias de marca, incluso si dos filas marcaron el mismo hijo. Las seis plazas de u,v,y hacia hijos se reparten como máximo en \(1+2+3\) en M tras descontar uy. Sólo y puede tocar hijos de 0 y uno de sus tres vecinos es r. Entre los hijos de padres externos a S, sólo r podría tocar a los tres distinguidos. Es exactamente la justificación de la cota \(K'\). Por P63 hace falta al menos \((5f-K-K')_+\) en D. El recuento \(m+4=3+|B|+|Z|+4+t+\ell+|D|\) confirma (19).

### Reproducción independiente de (19)

En [pruebas/audit64.py](pruebas/audit64.py), versión 0b054c965bf37a0ab72c, cada padre elige una máscara de altos adicionales **etiquetados**. La lista se transpone para los filtros de padres y compañeros. Sólo se ordenan filas para informar cuántas listas sin etiquetas hay. El cálculo se realiza con todos los etiquetados. Para cada alto se generan multiconjuntos de padres de hijos marcados. El estado guarda el vector residual de hijos exigidos y el máximo de plazas K obtenible con él. Al incorporar una fila se restan sus marcas con truncamiento a cero. La identidad \(((a-b)_+-c)_+=(a-b-c)_+\) para \(b,c\ge0\) valida la actualización. Para el mismo vector residual una K menor nunca baja (19), y las próximas marcas se acotan por los \(\ell_i\) originales. Así se conserva el mínimo exacto de la relajación. Las reglas coinciden con las de pruebas/p64.py, sin usar sus listas ni su salida como entrada.

En PowerShell, con Python 3.12 y aserciones habilitadas, el cálculo terminó con salida 0.

~~~powershell
python -B pruebas/audit64.py | Set-Content -Encoding ascii -LiteralPath datos/audit64.txt
~~~

[Registro](datos/audit64.txt) 161ca6502ab900117796.

| t | B | Z | Etiquetados | Listas | Mínimo de (19) | Máximo de m |
|---|---|---|---:|---:|---:|---:|
| 0 | 1 | 0 | 11 | 11 | 29 | 25 |
| 1 | 2 | 0 | 262 | 142 | 27 | 26 |
| 1 | 0 | 1 | 32 | 32 | 38 | 26 |
| 2 | 3 | 0 | 10 952 | 2 176 | 29 | 27 |
| 2 | 1 | 1 | 1 408 | 1 408 | 33 | 27 |

Se reproducen las 11, 174 y 3 584 listas y los mínimos 29, 27 y 29. Los márgenes por t son 4, 1 y 2. La contradicción cubre las tres posibilidades de P62.
