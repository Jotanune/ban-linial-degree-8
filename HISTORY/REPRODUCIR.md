# Reproducción de la prueba

La fuente canónica es [ACTIVE_PROOF.md](ACTIVE_PROOF.md). La [edición de lectura](LECTURA.html) integra el texto, el dictamen global, el control adicional, la comprobación de órdenes pequeños y las fuentes. Se puede abrir localmente sin conexión. Las fórmulas se representan con MathML.

## Qué se comprueba

La prueba combina deducciones matemáticas con comprobaciones finitas. El [dictamen A60](AUDIT60.md) detalla las dependencias, las hipótesis y los dominios. Los [informes de auditoría](AUDIT.md) justifican la cobertura de los cálculos. Por sí sola, la reproducción de las salidas sólo comprueba que se obtienen los mismos resultados con esos programas.

Desde la raíz del proyecto o del archivo descomprimido, usar Linux o WSL, Python 3.10 o posterior y un compilador g++ compatible con C++20. Las comprobaciones de la demostración sólo necesitan la biblioteca estándar de Python. La versión usada para la reproducción del cierre fue Python 3.12.3 y g++ 13.3.0. No desactivar las aserciones.

~~~sh
python3 -B pruebas/reproducir.py
~~~

El modo predeterminado verifica el inventario si está presente, contrasta los 96 registros de trabajo de P10 con las clases esperadas, comprueba los recuentos de los árboles y vuelve a calcular las cotas enteras, el catálogo de capas, el testigo de masa y los árboles en Python. En el archivo distribuido también se puede comprobar el inventario con la siguiente orden.

~~~sh
sha256sum -c SHA256SUMS
~~~

## Generación de los cálculos

Para compilar y repetir además los árboles de C++ de P30, P54 y P83–P90, comparando sus salidas completas con los registros, usar

~~~sh
python3 -B pruebas/reproducir.py --arboles --procesos 3
~~~

Para regenerar también los marcos de P10 usar

~~~sh
python3 -B pruebas/reproducir.py --todo --procesos 3
~~~

La opción --region repite sólo P10 además de las comprobaciones predeterminadas. P10 distribuye sus prefijos entre cuatro procesos para reproducir los registros originales. La opción --procesos controla las demás compilaciones y árboles. El programa trabaja con copias en un subdirectorio temporal de datos y conserva los registros originales. Los recorridos de P10 son la parte de mayor volumen. Véase [REGION.md](REGION.md) para el significado de una clase, los residuos y los criterios de descarte.

| Dominio | Comprobación principal | Evidencia |
|---|---|---|
| 16 a 24 | active.cpp y region.py | [30 clases, 54 trabajos](datos/audit_16_24b.log) |
| 25 y 26 | search02.cpp y fast_region.py | [12 clases, 42 trabajos](datos/audit_25_26.log) |
| P12, P16 y P21 | cross_count.py, profile_bound.py y jump4.py | [Cota 105](datos/cross_count.log), [cota 98](datos/profile_bound.log), [cuarto nivel](datos/audit_jump4.txt) |
| P24–P29 y P32 | forest_cover.py, linkfinal.py y profile25, 27, 29, 32 | [Catálogo](datos/linkfinal.log), [último recuento](datos/profile32.log) |
| P30 y P54 | rigid30.cpp y salto61.cpp | [Diez configuraciones](datos/rigid30.log), [salto del déficit](datos/salto61.log) |
| P83–P86 | diamond83.py y joint84, 85, 86 | [Árbol impar terminal](datos/joint86.txt), [segunda implementación](datos/audit86.txt) |
| P87–P90 | joint87, 88, 89, 90 | [Cuatro árboles pares](datos/joint90.txt), [segunda implementación](datos/audit90.txt) |

En los árboles, una hoja refutada incumple una condición necesaria. Una hoja que simplemente alcance el límite de tamaño con opciones válidas genera un fallo. Las listas de necesidades se recorren mediante la elección de una sola necesidad y **todas** las opciones admisibles para satisfacerla. En una necesidad disyuntiva se incluyen los dos lados. Ningún programa de la ruta aceptada se apoya en una respuesta de un solver SAT.

## Controles adicionales

[A59](AUDIT59.md) documenta la segunda implementación del cierre par y el control sin simetrías. La orden siguiente repite ese control en una copia de trabajo, pues escribe sus registros en datos.

~~~sh
ulimit -s 65536
bash pruebas/audit90plain.sh
~~~

[A61](AUDIT61.md) permite comprobar el tramo posterior a P40 con sólo un triángulo inicial y dos cálculos, uno por paridad. Se pueden reproducir sin cambiar los registros existentes.

~~~sh
ulimit -s 65536
g++ -std=c++20 -O3 -march=native pruebas/profile97.cpp -o datos/control97
datos/control97 0 2 > datos/control97_par.txt 2>&1 && cmp datos/control97_par.txt datos/profile97_0.txt
datos/control97 1 2 > datos/control97_impar.txt 2>&1 && cmp datos/control97_impar.txt datos/profile97_1.txt
~~~

Los totales son 2.764.530 y 894.521 estados, con cero supervivientes en ambos casos. Se comprueba que no se activa la salida de tres millones de nodos. Este control comparte rutinas con los cálculos terminales. La auditoría A60 de la demostración original no depende de él.

## Versiones y alcance

Las versiones examinadas están identificadas en A60. Las copias comprimidas de la prueba y la auditoría previa se pueden contrastar con sus huellas sin descomprimirlas en disco.

~~~sh
gzip -dc datos/active_a60.md.gz | sha256sum
gzip -dc datos/audit_a59.md.gz | sha256sum
~~~

Los valores completos figuran en [AUDIT.md](AUDIT.md). El archivo de lectura procede de los Markdown locales. Su generación opcional usa Pandoc con soporte de MathML mediante pruebas/lectura.py. Este paso de maquetación es independiente de los cálculos.

El resultado ha sido revisado dentro del equipo de agentes. No hay revisión externa ni formalización en Lean. Los originales bibliográficos se identifican en [FUENTES.md](FUENTES.md) y no son necesarios para ejecutar los verificadores. El archivo de reproducción contiene la prueba, las auditorías, los programas y los registros correspondientes. Los cálculos exploratorios interrumpidos y los umbrales de la literatura quedan fuera de las premisas del cierre.
