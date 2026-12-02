# Theta de Lovász del Mycielskiano generalizado

La altura `r` cuenta las capas antes del ápice. El Mycielskiano clásico tiene altura dos. El parámetro en los enunciados principales es `LovaszTheta.theta Gᶜ`, el óptimo del programa semidefinido de traza uno para el complemento de `G`.

| Enunciado de Lean | Resultado |
| --- | --- |
| [`cone_theta_mono`, `cone_theta_congr` y `exists_monotone_theta_transform`](Universal.lean) | Para grafos finitos no vacíos, el orden de sus valores de theta complementario se conserva al tomar el cono a la misma altura positiva. Esto define una función monótona sobre los valores alcanzados y responde a la pregunta 2 de Csonka y Simonyi. |
| [`cone_sdp_optimum`](SDPOptimum.lean) | Para entrada $t>1$, el mayor parámetro positivo factible en los dos bloques es $1/(\bar\vartheta(M_r(G))-1)$. Las restricciones dependen de $G$ solo a través de $1/(t-1)$. El segundo bloque tiene fila y columna nulas en el ápice. |
| [`scalarPath_iff_blocks`](ScalarBlocks.lean) y [`cone_scalar_optimum`](SDPOptimum.lean) | Los parámetros positivos factibles también se describen mediante amplitudes escalares no negativas sobre las capas. Una trayectoria escalar realiza los dos bloques como matrices de Gram de vectores en el plano. |
| [`theta_compl_lt_cone`](StrictGrowth.lean) | El cono aumenta estrictamente el theta complementario de cualquier grafo finito no vacío a toda altura positiva. Para una entrada sin aristas, el valor del cono es exactamente dos, por [`theta_compl_cone_of_no_edges`](EdgeBound.lean). |
| [`theta_three_increment`](ThetaThree.lean) y [`existsUnique_admissible_sextic`](GeneralUnique.lean) | Si $G$ tiene una arista y $k=\bar\vartheta(G)-1$, el incremento en altura tres es la única raíz de la [séxtica](ThreeLayerPolynomial.lean) en $0<h<\sqrt{k^2+1}-k$. |
| [`theta_three_at_two`](Anchor.lean) | Toda entrada dos da exactamente $1+1/\cos(\pi/7)$ en altura tres, también para $K_2$. |
| [`theta_three_at_three` y `theta_three_K3`](InputThree.lean) | El valor para toda entrada tres, en particular para $K_3$, está entre 3.0047352591985448115 y 3.0047352591985448116. Los extremos son racionales exactos. |
| [`real_scalar_optimum`](ScalarDomain.lean), [`coneTransform_three_of_root`](RealThree.lean) | Para cada entrada real $t\ge2$ el programa alcanza un máximo positivo. La fórmula de tres capas vale en todo ese dominio, incluidas las entradas que se especifican sin un grafo. |
| [`coneTransform_at_two` y `coneTransform_at_two_asymptotic`](TransformRates.lean) | Para toda altura positiva, $F_r(2)=1+1/\cos(\pi/(2r+1))$. Cuando $r$ tiende a infinito, $F_r(2)-2\sim\pi^2/(8r^2)$. |
| [`coneTransform_exponential_rate`](ExponentialTransform.lean) | A entrada fija $t>2$, sea $q=t-1+\sqrt{t(t-2)}$. El incremento $F_r(t)-t$ queda entre dos múltiplos positivos explícitos de $q^{-2r}$ para toda altura positiva. |
| [`vectorChromatic_isLeast`](WeakParameter.lean) y [`vectorChromatic_eq_coneTransform`](WeakTransform.lean) | El número cromático vectorial con desigualdad en las aristas es el mínimo del problema de Gram usual y obedece la misma función $F_r$ que el theta complementario. |
| [`exists_rank_one_optimum`](OptimalRank.lean), [`optimal_color_add_coordinate`](AngleOptimal.lean) y [`weak_optimal_add_coordinate`](TransformRates.lean) | El máximo se realiza con dos bloques de rango uno. Una coloración óptima estricta o débil en dimensión $d$ da una coloración óptima del mismo tipo en dimensión $d+1$. |
| [`scalar_path_iff_greedy`](AngleIteration.lean), [`furthestAmplitude_greatest`](AngleMap.lean) y [`exists_optimal_recurrence`](LayerRecurrence.lean) | En altura $r$ se decide la factibilidad con $r-1$ iteraciones de la fórmula del mayor paso permitido y una comparación con la pendiente. En el máximo, las amplitudes satisfacen una recurrencia racional de orden dos. |
| [`coneTransform_monotoneOn`](ScalarOrder.lean) | La función común es monótona en todo el intervalo $[2,\infty)$. |

## Demostración

[Duality.lean](Duality.lean) obtiene certificados óptimos primal y dual para el theta complementario. Un producto de Schur produce dos núcleos positivos. [KernelCompression.lean](KernelCompression.lean) y [ConeBlocks.lean](ConeBlocks.lean) los comprimen sobre los índices de las capas. En sentido inverso, la positividad de los bloques permite reconstruir una matriz de Gram para el cono.

Para tres capas, [Coordinates.lean](Coordinates.lean) y [Attainment.lean](Attainment.lean) construyen una coloración a partir de la raíz. [Optimality.lean](Optimality.lean) prueba que ninguna solución factible supera su parámetro. La identificación con el óptimo del grafo usa ambas desigualdades. El [texto matemático](../MYCIELSKI_F3.md) desarrolla la ecuación de tres capas.

En la extensión débil, [WeakDualSeparation.lean](WeakDualSeparation.lean) y [WeakDualWeight.lean](WeakDualWeight.lean) separan el cono de Gram de las restricciones estrictamente mejoradas. Los multiplicadores son no negativos y los correspondientes a aristas con holgura se anulan. [WeakDualKernel.lean](WeakDualKernel.lean) convierte estos multiplicadores en núcleos de compresión. [WeakCompression.lean](WeakCompression.lean) transforma una coloración del cono en una trayectoria escalar con la misma pendiente.

## Reproducción

Desde este directorio, ejecutar `lake update`, `lake exe cache get`, `lake build` y `lake env lean Audit.lean`. Las revisiones de mathlib y del proyecto LovaszTheta están fijadas en [lakefile.toml](lakefile.toml). La versión del compilador está en [lean-toolchain](lean-toolchain). El workflow comprueba las dependencias de los enunciados de [Audit.lean](Audit.lean) y admite los axiomas estándar `propext`, `Classical.choice` y `Quot.sound`.

Referencia de la pregunta publicada por B. Csonka y G. Simonyi, «Shannon Capacity, Lovász Theta Number and the Mycielski Construction», IEEE Transactions on Information Theory 70 (2024), sección 5, pregunta 2. [Artículo](https://doi.org/10.1109/TIT.2024.3394775)
