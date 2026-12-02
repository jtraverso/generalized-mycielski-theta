# El número theta de Lovász de los grafos de Mycielski generalizados: suplemento formal en Lean

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com) · [ORCID 0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

Suplemento formal · Preprint 1.0 · 2 de diciembre de 2026  
DOI [10.5281/zenodo.24749843](https://doi.org/10.5281/zenodo.24749843)  
Repositorio de la publicación: [https://github.com/jtraverso/generalized-mycielski-theta](https://github.com/jtraverso/generalized-mycielski-theta)

## Resumen

Este suplemento relaciona los dos teoremas de transformación para grafos de Mycielski generalizados con sus declaraciones en Lean. Seguimos la prueba desde las coloraciones del grafo hasta las dos matrices por capas, identificamos los resultados sobre las coloraciones óptimas y su dependencia respecto de la altura, e indicamos cómo recompilar las fuentes de esta versión.

## 1. Los enunciados sobre grafos

Sea $G$ un grafo simple finito no vacío y sea $r$ un entero positivo. En Lean, `generalizedGraph r G` tiene $r$ capas y un ápice. La construcción ordinaria de Mycielski corresponde a $r=2$. La expresión `LovaszTheta.theta Gᶜ` denota el número theta de Lovász del complemento de $G$. El otro parámetro, `vectorChromatic G`, usa una desigualdad débil en las aristas. Para grafos con alguna arista, `vectorChromatic_isLeast_vectors` en `WeakLift.lean` lo identifica como el menor valor que admite una coloración por vectores unitarios. En grafos sin aristas vale uno.

Las dos identidades del Teorema 1.1 son `theta_eq_coneTransform` y `vectorChromatic_eq_coneTransform` en `WeakTransform.lean`. Cada una aplica la misma función real `coneTransform r` a su respectivo parámetro de entrada. Así, valores iguales en la base dan valores iguales en el cono, lo que responde a la pregunta 2 de Csonka y Simonyi para el número theta complementario. El dominio real del artículo es $\{1\}\cup[2,\infty)$. Si el parámetro de la base vale uno, el valor del cono es dos. Para cada entrada real $t\ge2$, la existencia del máximo escalar se demuestra en `real_scalar_optimum`, en `ScalarDomain.lean`.

## 2. De las coloraciones del grafo a las matrices por capas

Para un grafo con alguna arista, pongamos $b=1/(t-1)$, donde $t$ es el parámetro de la base. En una coloración estricta, el producto interior en cada arista es igual al opuesto de la pendiente. En una coloración débil, el opuesto de la pendiente es una cota superior. La implicación inversa de la fórmula de dos bloques utiliza certificados distintos para las dos convenciones.

- **Coloraciones estrictas.** `exists_theta_kernel` en `Duality.lean` obtiene los núcleos de compresión semidefinidos positivos a partir de matrices óptimas para los programas primal y dual de theta. `GraphPair.toBlocks` en `ConeBlocks.lean` comprime una coloración del cono en dos matrices indexadas por sus capas y su ápice. La fila y la columna del ápice en la segunda matriz son nulas. La declaración que caracteriza la mayor pendiente positiva factible es `cone_sdp_optimum` en `SDPOptimum.lean`.
- **Coloraciones débiles.** `exists_weak_kernel` en `WeakDualKernel.lean` obtiene pesos cuyos términos en las aristas tienen el signo necesario para sumar desigualdades. `WeakGraphPair.toScalar` en `WeakCompression.lean` extrae amplitudes escalares de una coloración débil. Para reconstruir una coloración del grafo se usan coeficientes no negativos en los productos interiores de las aristas de la base. Aquí interviene el sentido de la desigualdad débil en la prueba formal.

La equivalencia entre las restricciones escalares y matriciales para una pendiente dada es `scalarPath_iff_blocks` en `ScalarBlocks.lean`. Para $0\le s\le b$, `scalar_path_iff_greedy` en `AngleIteration.lean` decide la factibilidad escalar mediante $r-1$ aplicaciones de la fórmula de la mayor amplitud alcanzable en un paso y una comparación final con $s$.

## 3. Coloraciones óptimas y valores exactos

La existencia de un óptimo en el que ambos bloques tienen rango uno se demuestra en `exists_rank_one_optimum`, en `OptimalRank.lean`. La recurrencia óptima es `exists_optimal_recurrence` en `LayerRecurrence.lean`. Dada una coloración óptima de un grafo base con alguna arista en $d$ coordenadas, `optimal_color_add_coordinate` en `AngleOptimal.lean` y `weak_optimal_add_coordinate` en `TransformRates.lean` producen una coloración de su cono con la pendiente óptima, estricta o débil según corresponda, en $d+1$ coordenadas.

En altura tres, `existsUnique_admissible_sextic` en `GeneralUnique.lean` demuestra la unicidad de la raíz en el intervalo indicado. En ese intervalo son equivalentes la ecuación polinómica y la ecuación con radicales. La identificación con la transformada para cada real $k=t-1\ge1$ es `coneTransform_three_of_root` en `RealThree.lean`. Para el valor inicial tres, `theta_three_at_three` en `InputThree.lean` da los dos extremos racionales exactos de (4.5).

Para el valor inicial dos, `coneTransform_at_two` y `coneTransform_at_two_asymptotic` en `TransformRates.lean` dan la fórmula del ciclo impar y su término asintótico principal. Para cada $t>2$ fijo, `coneTransform_exponential_rate` en `ExponentialTransform.lean` da cotas inferior y superior explícitas, ambas múltiplos positivos de $(t-1+\sqrt{t(t-2)})^{-2r}$. La Sección 5.1 pregunta por las entradas variables $t=2+\lambda/r^2$ con $\lambda>0$ fijo. Este límite queda abierto en el artículo.

## 4. Reproducción de la verificación

La comparación de este artículo parte de dos formalizaciones del autor en Palomar. Una desarrolla la construcción ordinaria de Mycielski y la otra, la cota de Lovász para el pentágono. [Construcción de Mycielski](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-17-000009&version=2) · [Cota para el pentágono](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-21-000003&version=1)

La definición de `generalizedGraph` se encuentra en el archivo `Lift.lean` de este proyecto. Para el número theta complementario se importa `LovaszTheta.Duality`, de la biblioteca de Jinshan Mu. Las pruebas utilizan las declaraciones `exists_dual_certificate`, `exists_theta_maximizer` y `theta_le_of_majorant`. La versión de la biblioteca está fijada en la revisión con la que se compilaron las pruebas. [LovaszTheta](https://github.com/jinshanmu/LovaszTheta/tree/37019ecfa2c34ce22c8a9fe9f54e97efb01c71df)

Las fuentes de las demostraciones quedaron fijadas en la revisión `e0371067f9fd1c2ccc9857934827372a53e51190`. Su código es idéntico en la revisión compilada y auditada `8a781faccbf49f186f996f22ce3df9a9ab4b7ab3`. Esta última añade a `Audit.lean` una consulta directa sobre la fórmula exacta en la entrada dos, con lo que la auditoría abarca 76 declaraciones. El proyecto usa Lean 4.36.0, Mathlib en la revisión `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` y el proyecto LovaszTheta de Jinshan Mu en la revisión `37019ecfa2c34ce22c8a9fe9f54e97efb01c71df`.

Descomprima `mycielski-theta-lean-v1.0.zip` y abra el directorio que contiene `reproduce.py`. La comprobación completa requiere Python 3.11 o posterior, Git, Elan y acceso a la red en la primera compilación. Ejecute el siguiente comando.

```bash
python3 reproduce.py
```

El programa comprueba los archivos fuente y las revisiones de las diez dependencias, compila el módulo de dualidad externo y los 48 módulos de biblioteca del proyecto, y ejecuta las 76 consultas de axiomas. Entre las dependencias lógicas de las 76 declaraciones, la auditoría registrada solo encontró los axiomas estándar de Lean `propext`, `Classical.choice` y `Quot.sound`. El archivo comprimido contiene la salida verificada en `validation/checking-axioms.log`. Para comprobar el inventario de fuentes y las revisiones fijadas sin ejecutar Lean, utilice `python3 reproduce.py --source-only`.
