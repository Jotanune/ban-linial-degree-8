## A56. Exclusión de la rama impar de P40

**VALID_WITH_SCOPE.** Auditoría independiente del certificador sobre P85–P86 de ACTIVE_PROOF.md, versión 9a20038c196f38e2d3a3, prefijo SHA-256. Se acepta que no queda contraejemplo en la rama impar de P40, bajo las reducciones anteriores del proyecto. Se asumen en particular P1, P15–16, P22–23, P41–43, P54, P72 y P83–84, con el control de A54–55. La conclusión no cubre el orden par.

### Raíces y ausencia de circularidad

P72 da \(a,b\le3\), \(s=a+b+1\le5\). Salvo invertir las alas, las seis parejas de P85 cubren los casos con tres a cinco puntas. El inducido tiene \(2s+1\) aristas y cada punta ve tres en cada resto. La columna de los centros es \(3-a,3-b\), por lo que ambos tienen grado ocho. Los máximos de tamaños \(m-a-1,m-b-1\) dan \(F_0=F_1=0\). Un candidato de grado propio tres cuya única vecindad marcada son los centros no ve ningún vértice ya retirado de su lado. En el ala inicial también tenía grado tres y no ve a las puntas iniciales. Se puede añadir a S.

* En las dos primeras raíces esta sexta punta contradice P72.
* La raíz \((2,1)\) no usa esa exclusión. En \((3,0)\), una nueva punta daría cinco y se usa lo anterior.
* Para tres puntas se usan las exclusiones de cuatro. Con ello quedan a lo sumo dos puntas en cualquier configuración de P72.

Si en el complemento de un máximo de \(m-2\) dos seises adyacentes tuvieran tres padres comunes, la elección de tres en P43 deja dos alas máximas de tamaño \(m-2\) y tres puntas independientes, la raíz \((1,1)\). Por P42 existe alguna pareja de seises adyacentes con al menos dos padres comunes. Para dos de ellos i,j, añadir i al máximo E da la base con triángulo bajo formado por j y los dos centros. En J se quitan \(2\cdot5+2\cdot6-5=17\) aristas para obtener el segundo resto, máximo de \(m-1\). Es exactamente la raíz \((1,0)\) de P86. Sólo aquí se limita a dos el número de padres comunes y se descarta la tercera punta por P85.

### Comprobación de las reglas

Rigen las desigualdades y el razonamiento de cobertura de A54. El mayor conjunto marcado al probar una retirada tiene dieciséis vértices. La relajación \(3l-6+\max(0,2(l-13)-1)\) cubre el peor caso \(m=13\). Los restos tienen al menos cuatro vértices mientras se visitan, y al menos tres tras una retirada tentativa. Se excluye un core visible de hasta diez por masa. Un resto que haya perdido un grado dos no se trata como máximo por defecto. Sólo se exigen las reglas adicionales cuando \(1\le r\le4\) y \(D(Y)=0\), que certifica maximalidad y mínimo tres por P54.

* En \(r=1\) se comprueban triangulación y cobertura de P16 y aciclicidad de los enlaces bajos de P22. No se piden orejas ni se prohíbe ver los tres miembros de un triángulo.
* En \(r\ge2\) rige independencia de los padres. En \(r=2\), pasar un padre al máximo fuerza el compañero de cada seis con dos padres. En una pareja adyacente de seises con padre común, P84 prohíbe omitir los dos centros y P41 limita a uno los padres comunes omitidos si se ve un solo centro. Las restricciones sobre conjuntos parciales de padres son necesarias por inclusión.
* En \(r=3,4\), un seis no puede ver dos padres y un siete con tres padres en \(r=3\) requiere el compañero de P23. En \(r=4\) las cuatro incorporaciones ganarían trece aristas, imposible ya por P1. En \(r=3\) cada triángulo de seises deja mínimo cinco por P84. Esta última comprobación puede aplicarse también a las filas aún candidatas.

Un soporte ausente de grado cinco, seis o siete necesita al menos dos, tres o cuatro contactos marcados en su lado. Su grado propio d en el resto queda acotado por tres pero puede ser dos. El programa comprueba \(d+|Q\cap(C-S)|\) **igual** al grado solicitado, exigiendo sólo que la máscara contenga las incidencias obligadas. Análogamente el grado tres faltante en Y satisface \(d+|Q\cap S|=3\) y el pelado admite \(\le3\).

### Simetría y reproducción

Se agrupan sólo centros iniciales entre sí y puntas iniciales entre sí con idénticos números de contactos y vecindarios coincidentes salvo el otro miembro. Cada transposición preserva todos los datos del estado. Dentro de las opciones que ya satisfacen la misma demanda, las que tienen igual grado propio, iguales contactos fuera de los grupos e iguales cardinales dentro de cada grupo producen hijos isomorfos. No se fija a qué ala perteneció cada punta y P72 admite cualquier reparto con las cantidades dadas. No se identifica una fila con otra que no satisfaga la demanda. El segundo programa representa esos cardinales como dígitos en base ocho y conserva la máscara de los vértices no agrupados. El máximo tamaño de un grupo es cinco.

Revisé [joint85.cpp](pruebas/joint85.cpp) 5bb88c6f80b0040f7270 y [joint86.cpp](pruebas/joint86.cpp) 0376e470ef525522e384 y reproduje sin diferencias [joint85.txt](datos/joint85.txt) 9ae072486c22eed3979c y [joint86.txt](datos/joint86.txt) 050957015cc71cdcc4d9 con C++20 y pila de 64 MiB. Se aplican las precisiones de A55 sobre los filtros anticipados. El programa independiente de A54 se ejecuta con argumentos 85 y la pareja de enteros correspondiente, o bien 86. Sus tablas prueban ambas desigualdades de los restos al tantear cada fila y usan otra regla para desempatar demandas.

| Raíz | Nodos originales | Nodos independientes | Traslados de grado dos | Mayor margen propio |
|---|---:|---:|---:|---:|
| (3,1) | 1502 | 1502 | 13 | 7 |
| (2,2) | 609 | 609 | 10 | 6 |
| (2,1) | 11196 | 11212 | 484 | 7 |
| (3,0) | 32128 | 32201 | 447 | 7 |
| (2,0) | 118365 | 118348 | 1069 | 7 |
| (1,1) | 148097 | 148087 | 2563 | 7 |
| (1,0) | 678574 | 678476 | 3273 | 7 |

[Registro independiente P85](datos/audit85.txt) 19fea7ed9a0829bb8a4e y [P86](datos/audit86.txt) c9c7b534b8fda168932d. En ambos recorridos se agotan todas las ramas elegidas sin llegar a quince vértices. La inducción desde los estados sin posibilidades hasta las raíces contradice P42 en toda la rama impar.

### Contraste más débil que también cierra la rama impar

Se puede prescindir de las conclusiones de P81–P84 manteniendo la desigualdad uniforme y la regla de pelado demostradas directamente en A54. En los máximos expuestos de \(m-3\) se quita la restricción a los triángulos. En los de \(m-2\), si un grado tres omite dos seises adyacentes con padre común, sólo se exige que vea a todos sus padres comunes por P41 y que éstos sean a lo sumo dos por P43. Es válido verificarlo en el subconjunto de padres conocidos. No se toca la regla para quien ve un solo centro. Las hipótesis de estas dos proposiciones son anteriores a P81.

En cada una de las seis raíces se añade el argumento final **--sin84**. Para la séptima se compila [audit86.cpp](pruebas/audit86.cpp) 2a9b5467082b63e57138, que reutiliza exactamente el motor de A54 con esta opción desactivada. GCC avisa de la falta de retorno explícito en la entrada original renombrada por el fichero auxiliar. Esa función no se invoca en la ejecución auxiliar y su propia entrada devuelve cero sólo al agotarse el árbol.

| Raíz | Nodos sin P84 | Traslados de grado dos |
|---|---:|---:|
| (3,1) | 2398 | 15 |
| (2,2) | 1632 | 15 |
| (2,1) | 32858 | 1355 |
| (3,0) | 59305 | 713 |
| (2,0) | 234471 | 5850 |
| (1,1) | 275734 | 8404 |
| (1,0) | 1379052 | 12514 |

[Seis primeras raíces](datos/audit85_sin84.txt) 01b3def7c9c080a5d756 y [raíz final](datos/audit86_sin84.txt) 4355c406c79ac62b5525. No se llega a quince marcados ni a un margen superior a siete. Con este recorrido se evita depender de las dos exclusiones computacionales de A54 y A55. Es un contraste adicional del mismo revisor.
