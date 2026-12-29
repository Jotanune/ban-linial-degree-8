# Guía de entrega

**Internal Partitions of 8-Regular Graphs**  
Javier Núñez Gallego-Albertos

Esta es la primera versión pública del preprint. El trabajo está cerrado internamente y sigue pendiente de revisión humana externa. El alcance es el grado ocho, sin hipótesis de conectividad ni de equilibrio entre las partes.

## Qué leer

1. Empieza por el [resumen de dos páginas](PAPER/summary.pdf). Incluye el enunciado, la estrategia y las cuestiones que se propone revisar.
2. Lee el [artículo en inglés](PAPER/main.pdf) y el [suplemento completo](PAPER/supplement.pdf). Presentan la ruta abreviada A61. La [corrección de P11](FINAL_PROOF/P11_CORRECTION.md) se aplica también a la prueba canónica A60.
3. Para consultar el original usa [las rutas de prueba](FINAL_PROOF/ROUTES.md), [A60](AUDIT60.md) y [A61](AUDIT61.md). La copia histórica está en `FINAL_PROOF/candidate.zip`. Las menciones antiguas a una formalización pendiente corresponden a su fecha de redacción.
4. Consulta el [estado final](LEAN/STATUS.md), el [enunciado con una relación de adyacencia](LEAN/BLStatement.lean) y el [informe de axiomas](LEAN/axioms.log). La [declaración de uso de IA](AI_DISCLOSURE.md) detalla las tareas asistidas.

## Cómo reproducir el resultado

Descomprime el ZIP en una carpeta nueva o clona el repositorio público. Abre una terminal en la carpeta que contiene este documento y `SHA256SUMS`. La comprobación de integridad funciona con Python 3.11 o posterior. En Windows se puede usar `py -3 -B verify_delivery.py`.

```bash
python3 -B verify_delivery.py
```

Para compilar usa Linux de 64 bits o WSL, con Python 3.11 o posterior, Git, elan y acceso inicial a las dependencias fijadas. El paquete contiene los fuentes del proyecto y todos sus certificados. La distribución de Lean y las bibliotecas externas se obtienen por separado. Elige un directorio de informes que todavía no exista.

```bash
export LEAN_NUM_THREADS=3
python3 -B LEAN/fresh_build.py --output /tmp/bl-report
```

El programa crea una copia temporal limpia, ejecuta `lake build` y compara los tres informes con los registrados. El resultado esperado incluye `BL.banLinial : BL.Target`, `BL.viaCheckpoint : BL.Target` y la coincidencia de los tres informes. Si hay una discrepancia, conserva los registros y consulta las [instrucciones de Lean](LEAN/README.md).

Ambas demostraciones usan los mismos siete certificados. El verificador se demuestra correcto en Lean. Las siete evaluaciones emplean `native_decide`, de modo que aparece `Lean.ofReduceBool` en ambos informes de axiomas y se confía en el compilador, el intérprete y el entorno de ejecución.

## Cómo presentar el trabajo

Expón el resultado con sus hipótesis completas. Todo grafo finito simple 8-regular con al menos 16 vértices admite dos partes no vacías que cubren el conjunto de vértices y en las que cada vértice tiene al menos cuatro vecinos de su misma parte. Las partes son disjuntas y pueden tener tamaños distintos.

El primer contacto puede limitarse a una invitación a revisar el resultado y a ofrecer el resumen. Si el investigador acepta, facilita el artículo, el suplemento, la [guía de revisión en inglés](REVIEWER_GUIDE.md) y la declaración de IA. Para reproducir la formalización se necesita la carpeta `LEAN/` completa. La revisión de los cálculos históricos se explica en [REPRODUCIBILITY](REPRODUCIBILITY/README.md).

El repositorio privado y el archivo histórico original se conservan. La copia pública excluye descargas de terceros, información interna de orquestación y ejecutables precompilados; consulta PUBLICATION_NOTES.md.
