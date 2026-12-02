# El número theta de Lovász de los grafos de Mycielski generalizados

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com) · [ORCID 0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

Preprint 1.0 · 2 de diciembre de 2026  
DOI [10.5281/zenodo.24749843](https://doi.org/10.5281/zenodo.24749843)  
Repositorio de la publicación: [https://github.com/jtraverso/generalized-mycielski-theta](https://github.com/jtraverso/generalized-mycielski-theta)

## Resumen

En 2024, Csonka y Simonyi [1, pregunta 2] preguntaron si el número theta complementario de Lovász de un grafo determina el de su grafo de Mycielski generalizado. Demostramos que así ocurre para toda altura positiva. Si el grafo inicial tiene valor $t\ge2$ y la construcción tiene $r$ capas, el valor en el cono es $F_r(t)=1+1/s_r$, donde $s_r$ es el óptimo de un programa semidefinido con dos bloques de órdenes $r+1$ y $r$. El tamaño del programa es independiente del número de vértices del grafo inicial. La misma función transforma el número cromático vectorial de la base en el del cono. Existe una solución óptima en la que los dos bloques tienen rango uno. A partir de ella obtenemos una fórmula que extiende cualquier coloración vectorial óptima de la base, estricta o débil, de $d$ dimensiones a $d+1$. Para decidir si una pendiente es factible basta un cálculo escalar de $r-1$ pasos. A altura tres, para todo $t\ge2$, el incremento $F_3(t)-t$ es la única raíz de un polinomio de grado seis en un intervalo explícito. Cuando la altura crece, el incremento es asintótico a $\pi^2/(8r^2)$ en $t=2$. Para cada $t>2$ fijo, decrece como $(t-1+\sqrt{t(t-2)})^{-2r}$ salvo factores positivos que dependen solo de $t$.

**Palabras clave.** Número theta de Lovász, construcción de Mycielski generalizada, coloración vectorial, programación semidefinida.

## 1. Introducción

La construcción de Mycielski [12] conserva el grafo original y añade una copia de cada vértice. Cada copia se une a los vecinos originales del vértice que representa. Las copias forman un conjunto independiente y un nuevo vértice, el ápice, se une a todas ellas. Al partir de una sola arista se obtiene el pentágono de la Figura 1.

![Una arista y el pentágono que genera, con las copias y el ápice señalados.](figures/mycielski-pentagon.svg)

*Figura 1.* Se conserva la arista $uv$ de la base. La copia $u'$ se une a $v$, y $v'$ a $u$. Al unir el ápice $a$ a ambas copias se cierra el ciclo de longitud cinco.

La construcción de Mycielski generalizada de altura $r$ transforma el grafo de una sola arista en el ciclo impar $C_{2r+1}$. La fórmula de Lovász para ciclos impares y su identidad para grafos transitivos en vértices dan $1+1/\cos(\pi/(2r+1))$ para el número theta complementario de este ciclo [4, Corolario 5 y Teorema 8]. El Teorema 5.1 recupera ese valor directamente a partir del programa escalar. Demostramos que toda base cuyo número theta complementario es dos da el mismo valor. En general, una vez fijada la altura, basta conocer el valor en la base para determinar el de su grafo de Mycielski generalizado.

En todo el artículo, $G=(V,E)$ es un grafo simple finito con al menos un vértice y $\bar\vartheta(G)=\vartheta(\overline G)$. En la construcción generalizada [1, Definición 12], los vértices de $M_r(G)$ son los pares $(i,v)$ con $0\le i<r$ y $v\in V$, además de un ápice $\star$. La capa cero contiene una copia de $G$. Por cada $uv\in E$ y cada $0\le i<r-1$, unimos $(i,u)$ con $(i+1,v)$ y $(i,v)$ con $(i+1,u)$. Unimos el ápice con cada vértice de la capa $r-1$. Estas son todas las aristas. En particular, $M_2$ es la construcción ordinaria y $M_1$ añade un vértice adyacente a todos los vértices de $G$.

Csonka y Simonyi calcularon $\bar\vartheta(M_2(G))$ a partir de $\bar\vartheta(G)$ [1, Teorema 2] y preguntaron si el valor en la base también basta para $r>2$ [1, Sección 5, pregunta 2]. Tardif obtuvo una fórmula análoga para el número cromático fraccionario en toda altura [2]. Para la cota fraccionaria complementaria de Haemers sobre un cuerpo fijo, Csonka demostró una cota superior general y probó que se alcanza cuando el valor en la base coincide con su número de clique [3]. Aquí estudiamos dos parámetros definidos mediante coloraciones vectoriales.

Si $G$ tiene una arista y $t>1$, una *$t$-coloración vectorial estricta* asigna a cada vértice un vector unitario real $u_v$ con $\langle u_v,u_w\rangle=-1/(t-1)$ para cada arista $vw$. En una *$t$-coloración vectorial* la condición es $\langle u_v,u_w\rangle\le-1/(t-1)$. Usamos el calificativo *débil* cuando hace falta distinguirlas. El menor $t$ en la convención estricta es $\bar\vartheta(G)$ [5, Teorema 8.1]. En la convención débil es el número cromático vectorial, que denotamos por $\chi_{\mathrm v}(G)$. El producto interior de dos vectores unitarios es al menos $-1$, por lo que una arista obliga a que ambos parámetros sean al menos dos. En un grafo no vacío sin aristas ambos valen uno.

**Teorema 1.1.** Para cada entero $r\ge1$ existe una función no decreciente $F_r$ en $\{1\}\cup[2,\infty)$ tal que todo grafo finito no vacío $G$ satisface

$$
 \bar\vartheta(M_r(G))=F_r(\bar\vartheta(G)),\qquad
 \chi_{\mathrm v}(M_r(G))=F_r(\chi_{\mathrm v}(G)).
$$

Se tiene $F_r(1)=2$. Para cada real $t\ge2$, sea $b=1/(t-1)$. Si $s_r(b)$ es el mayor valor factible del programa de dos bloques (2.1), entonces $F_r(t)=1+1/s_r(b)>t$. El programa admite una solución óptima en la que los dos bloques tienen rango uno.

En cada identidad se evalúa la misma función en el valor que el parámetro correspondiente toma en $G$. Por ejemplo, todo grafo con $\bar\vartheta(G)=2$ da $\bar\vartheta(M_3(G))=1+\sec(\pi/7)$, como ocurre con una sola arista. Para un valor inicial de tres, el incremento es menor. En efecto, $F_3(3)$ está entre $3.00473$ y $3.00474$. La Sección 4 da su polinomio entero y un intervalo de ancho $10^{-19}$ que contiene la raíz.

Cubitt et al. [6, Definición 2 y Teorema 6] caracterizan el orden entre valores de theta complementaria mediante una relación expresada en términos de vectores complejos. Esa caracterización sugirió comparar las capas del cono. Para calcular la transformación común a las coloraciones estrictas y débiles, en la Sección 2 promediamos los productos interiores sobre las aristas del grafo base y conservamos un índice por capa. En la Sección 3 seguimos las amplitudes escalares resultantes a lo largo de un cuarto de circunferencia. En la Sección 4 resolvemos el caso de tres capas y en la Sección 5 estudiamos la dependencia respecto de la altura.

## 2. Dos matrices indexadas por las capas

En una coloración estricta del cono, denotamos por $s$ el valor absoluto del producto interior entre los vectores de dos vértices adyacentes. En una coloración débil, los productos interiores de las aristas deben ser a lo sumo $-s$. Cuanto mayor es $s>0$, menor es el parámetro de coloración $1+1/s$. Usamos el índice $r$ para el ápice. Para cada $0<b\le1$, maximizamos $s\ge0$ sobre matrices simétricas reales $A,B\succeq0$ sujetas a

$$
\begin{aligned}
 A_{ii}+B_{ii}&=1                 &&(0\le i\le r),\\
 B_{rr}&=0,                       & A_{r-1,r}&=-s,\\
 A_{00}-bB_{00}&=-s,              & A_{i,i+1}-bB_{i,i+1}&=-s\quad(0\le i<r-1).
\end{aligned} \tag{2.1}
$$

La segunda matriz es semidefinida positiva, de modo que $|B_{ir}|^2\le B_{ii}B_{rr}=0$. Se pueden eliminar, por tanto, la última fila y la última columna de $B$. Los órdenes de los bloques son $r+1$ y $r$, cualquiera que sea el número de vértices del grafo base.

**Teorema 2.1 (fórmula de dos bloques).** Sea $G$ un grafo con al menos una arista. Fijemos la convención de coloración estricta o débil, sea $t$ el parámetro correspondiente de $G$ y pongamos $b=1/(t-1)$. Para cada $s>0$, el cono $M_r(G)$ admite una coloración de pendiente $s$ en esta convención si y solo si (2.1) es factible. Su parámetro es $1+1/s_r(b)$, donde $s_r(b)$ es el máximo de (2.1).

### 2.1. De las matrices de Gram a una coloración estricta

Escribimos $A_{ij}=\langle e_i,e_j\rangle$ y $B_{ij}=\langle f_i,f_j\rangle$. En particular, $f_r=0$. Dada una coloración estricta óptima $u_v$ de la base, con producto interior $-b$ en las aristas, asignamos

$$
 y_{i,v}=e_i\oplus(f_i\otimes u_v),\qquad y_\star=e_r\oplus0.
$$

Las ecuaciones de la diagonal hacen que estos vectores sean unitarios. En una arista de la base, su producto interior es $A_{00}-bB_{00}$. En una arista entre las capas $i$ y $i+1$, es $A_{i,i+1}-bB_{i,i+1}$. En una arista incidente en el ápice, es $A_{r-1,r}$. Las tres expresiones valen $-s$. La implicación recíproca debe cubrir todas las coloraciones del cono, incluidas las que no exhiben la forma de esta construcción.

### 2.2. Elección de los pesos en el grafo base

Usamos la holgura complementaria en el grafo base para asignar a sus aristas ordenadas pesos de suma uno. Las coloraciones estrictas admiten pesos con signo porque todos los productos interiores en las aristas son iguales. Para promediar las desigualdades de una coloración débil se necesitan pesos no negativos. Los pesos son las entradas de $W=P-bQ$, donde $P$ y $Q$ son semidefinidas positivas. En la Sección 2.3 comprimimos $P$ y $Q$ por separado usando la coloración del cono y obtenemos así los dos bloques de (2.1).

Sean $J$ la matriz de unos y $\mathbf1$ el vector de unos. En el espacio de matrices simétricas reales usamos $\langle X,Z\rangle=\operatorname{tr}(XZ)$. La maximización estricta con traza uno es el programa theta de Lovász [4, Teorema 4] aplicado al complemento. La formulación vectorial y su dual se encuentran en Karger, Motwani y Sudan [5, Teorema 8.1 y su demostración]. Para la convención débil usamos los programas primal y dual del número cromático vectorial [7, programas (P) y (D)]. El dual maximiza $\langle J,X\rangle$ sobre $X\succeq0$ de traza uno, con $X_{uv}=0$ para vértices distintos no adyacentes. El primal minimiza $\tau$ sobre $Z\succeq0$ con diagonal $\tau-1$. La tabla recoge las condiciones en una arista $uv$.

| Convención | Maximización, entrada de $X$ en una arista | Minimización, entrada de $Z$ en una arista |
| --- | --- | --- |
| Estricta | Cualquier valor real | $Z_{uv}=-1$ |
| Débil | $X_{uv}\ge0$ | $Z_{uv}\le-1$ |

Al dividir $Z$ por $\tau-1$ se obtiene la matriz de Gram de una coloración. Recíprocamente, multiplicar la matriz de Gram de una $\tau$-coloración por $\tau-1$ da una matriz $Z$ factible. El mínimo es, por tanto, $t$. Por dualidad semidefinida, ambos programas alcanzan ese mismo valor. Como punto estrictamente factible para la maximización sirve $I/n+\epsilon A_G$, donde $n=|V|$, $A_G$ es la matriz de adyacencia y $\epsilon>0$ es suficientemente pequeño. Para la minimización sirven $\tau I-J$ con $\tau>n$ en la convención estricta y $(\tau+1)I-2J$ con $\tau+1>2n$ en la débil.

Tomemos matrices óptimas $X,Z$ y pongamos $D=\operatorname{diag}(X_{uu})$. Afirmamos que $\langle X,Z\rangle=0$ y que $X_{uv}(1+Z_{uv})=0$ en cada arista. La razón para la segunda identidad depende de la convención.

*Coloraciones estrictas.* En cada arista se cumple $Z_{uv}=-1$, lo que da de inmediato la identidad. Fuera de la diagonal, el soporte de $X$ está contenido en las aristas. Al sumar sobre los pares ordenados resulta $\langle X,Z\rangle=(t-1)\operatorname{tr}X-\sum_{u\ne v}X_{uv}=t-\langle J,X\rangle=0$.

*Coloraciones débiles.* Ahora $X_{uv}(1+Z_{uv})\le0$ en cada arista. Como $X,Z$ son semidefinidas positivas, se tiene $\langle X,Z\rangle\ge0$. Al desarrollar la traza y sumar y restar las entradas de $X$ fuera de la diagonal, obtenemos

$$
 0\le\langle X,Z\rangle
 =t-\langle J,X\rangle+
   \sum_{(u,v):\,uv\in E}X_{uv}(1+Z_{uv})\le0.
$$

Aquí $t-\langle J,X\rangle=0$. Cada sumando es no positivo, por lo que todos se anulan. En particular, una arista con $Z_{uv}<-1$ recibe peso cero en $X$.

En ambas convenciones usamos el producto entrada a entrada para definir

$$
 P=X/t,\qquad Q=(X\circ Z)/t,\qquad W=P-bQ.
$$

Por el teorema del producto de Schur, $P,Q\succeq0$. Las entradas diagonales de $P+Q$ son $X_{uu}$. Sus entradas en las aristas se anulan por la identidad anterior y ambas matrices se anulan en los pares distintos no adyacentes. Por tanto, $P+Q=D$. Como $\mathbf1^\top P\mathbf1=\langle J,X\rangle/t=1$ y $\mathbf1^\top Q\mathbf1=\langle X,Z\rangle/t=0$, el vector $Q^{1/2}\mathbf1$ tiene norma al cuadrado cero. Así, $Q\mathbf1=0$ y $P\mathbf1=D\mathbf1$.

Las entradas de $W$ son los pesos buscados. Suman uno, se anulan fuera de las aristas y tienen diagonal cero porque $b(t-1)=1$. En una arista, $W_{uv}=(1+b)X_{uv}/t$. En la convención débil este valor es no negativo. La convención estricta admite pesos con signo.

### 2.3. Compresión de una coloración del cono

Dada una coloración $y_{i,u}$ del cono de pendiente $s$, ponemos $y_{r,u}=y_\star$ para todo $u$. Para una matriz $K$ en la base definimos su compresión por

$$
 [K]_{ij}=\sum_{u,v\in V}K_{uv}\langle y_{i,u},y_{j,v}\rangle .
$$

Para comprobar que la compresión preserva la semidefinición positiva, supongamos $K\succeq0$ y escribamos $K_{uv}=\langle k_u,k_v\rangle$. Asociamos a la capa $i$ el vector $z_i=\sum_u k_u\otimes y_{i,u}$. Al desarrollar el producto interior tensorial se obtiene $[K]_{ij}=\langle z_i,z_j\rangle$. Por tanto, para cualesquiera coeficientes reales $\lambda_i$ de las capas,

$$
 \sum_{i,j}\lambda_i\lambda_j[K]_{ij}
 =\left\|\sum_i\lambda_i z_i\right\|^2\ge0.
$$

Aplicando este hecho a $P$ y $Q$ se obtiene $A=[P]\succeq0$ y $B=[Q]\succeq0$. Como $P+Q=D$, en la capa $i$ la suma de las entradas diagonales es $\sum_u D_{uu}\|y_{i,u}\|^2=1$. En el ápice $y_{r,v}$ es independiente de $v$, de modo que $Q\mathbf1=0$ implica $B_{ir}=0$ para todo $i$.

Queda comprobar las restricciones de las aristas. En la base tomamos $(i,j)=(0,0)$ y entre capas tomamos $j=i+1<r$. En ambos casos usamos la primera identidad que sigue. En las aristas incidentes en el ápice usamos la segunda, que se deduce de $P\mathbf1=D\mathbf1$.

$$
\begin{aligned}
 A_{ij}-bB_{ij}
    &=\sum_{(u,v):\,uv\in E} W_{uv}\langle y_{i,u},y_{j,v}\rangle,\\
 A_{r-1,r}
    &=\sum_u D_{uu}\langle y_{r-1,u},y_\star\rangle.
\end{aligned}
$$

*Coloraciones estrictas.* Cada producto interior de las sumas corresponde a una arista del cono y vale $-s$. En las dos sumas los coeficientes suman uno. Ambas expresiones valen, por tanto, $-s$, y se obtiene (2.1).

*Coloraciones débiles.* Cada producto interior es a lo sumo $-s$. Por la Sección 2.2, los pesos $W_{uv}$ de la primera suma son no negativos. Los coeficientes $D_{uu}$ de la segunda también lo son porque $X\succeq0$. Ambas expresiones son, por tanto, a lo sumo $-s$. Falta realizar la misma pendiente con igualdad en el programa de dos bloques.

### 2.4. Criterio escalar de factibilidad

Escribimos $a(x)=\sqrt{1-x^2}$ y $f_b(x,y)=xy+b\,a(x)a(y)$, con $x,y\in[0,1]$.

**Lema 2.2 (factibilidad escalar).** El programa de dos bloques de esta sección es factible en $s$ si y solo si $0\le s\le b$ y existen $x_0,\ldots,x_r\in[0,1]$ tales que

$$
 x_0=\sqrt{\frac{b-s}{1+b}},\qquad x_r=1,\qquad
 f_b(x_i,x_{i+1})\ge s\quad(0\le i<r). \tag{2.2}
$$

En particular, la última desigualdad es $x_{r-1}\ge s$.

*Demostración.* Conservando en $B$ la fila y la columna nulas del ápice, escribimos $x_i=\sqrt{A_{ii}}$ y $a_i=\sqrt{B_{ii}}$. Entonces $a_i=\sqrt{1-x_i^2}$ y $x_r=1$. La ecuación de la base da $(1+b)x_0^2=b-s$. En cada enlace, por Cauchy–Schwarz en las dos representaciones de Gram, se tiene $s=-A_{i,i+1}+bB_{i,i+1}\le x_ix_{i+1}+ba_i a_{i+1}$. Esto prueba la necesidad.

Recíprocamente, supongamos (2.2) y escribamos $f_i=f_b(x_i,x_{i+1})$. Tomamos $c_i=s/f_i$ si $f_i>0$ y $c_i=0$ si $f_i=0$. Entonces $0\le c_i\le1$ y $c_if_i=s$. A partir de cualquier vector unitario $v_0$ del plano, una rotación de ángulo $\arccos c_i$ da un vector unitario $v_{i+1}$ con $v_i\cdot v_{i+1}=c_i$. Las matrices de Gram de las dos familias

$$
 ((-1)^i x_i v_i)_{i=0}^r,\qquad (a_i v_i)_{i=0}^r
$$

tienen las diagonales prescritas y sus entradas en los enlaces satisfacen $A_{i,i+1}-bB_{i,i+1}=-c_if_i=-s$. La ecuación de la base y la fila nula de $B$ en el ápice se cumplen por construcción. $\square$

### 2.5. Equivalencia para coloraciones débiles

Para las matrices obtenidas al comprimir una coloración débil en la Sección 2.3, sea $x_i=\sqrt{A_{ii}}$, de modo que $a(x_i)=\sqrt{B_{ii}}$ y $x_r=1$. Cauchy–Schwarz da $A_{ij}\ge-x_ix_j$ y $B_{ij}\le a(x_i)a(x_j)$. Por tanto, las desigualdades obtenidas por compresión implican

$$
 f_b(x_i,x_{i+1})\ge s\quad(0\le i<r),\qquad
 x_0^2-b(1-x_0^2)\le-s.
$$

La ecuación exacta en la base exige $x_0=c$, con $c=\sqrt{(b-s)/(1+b)}$. De la desigualdad solo se deducen $s\le b$ y $x_0\le c$. Ponemos $x'_i=\max\{x_i,c\}$ en cada capa. Así obtenemos la amplitud inicial requerida, mientras que $x'_r=x_r=1$ mantiene fijo el ápice.

Consideremos un enlace con extremos $x\le y$. Si $c\le x$, ambos extremos permanecen en su lugar. Si $y\le c$, el nuevo valor del enlace es $f_b(c,c)=b+(1-b)c^2\ge b\ge s$. En el caso restante, $x<c<y$, basta comprobar el valor en $(c,y)$. Para $y$ fijo, la función $f_b(\cdot,y)$ es cóncava porque $a(x)=\sqrt{1-x^2}$ es cóncava en $[0,1]$. Por consiguiente,

$$
 f_b(c,y)\ge\min\{f_b(x,y),f_b(y,y)\}\ge s.
$$

El valor en el primer extremo es factible por hipótesis y en el segundo es $b+(1-b)y^2\ge b$. El orden inverso de los extremos se trata por simetría. La trayectoria ajustada satisface, por tanto, (2.2). La construcción de Gram del Lema 2.2 la realiza como solución exacta de (2.1).

En sentido inverso, tomemos una solución exacta de (2.1) y sus amplitudes diagonales. Se cumple ya $x_0=c$. Dada una coloración débil óptima $u_v$ de la base, ponemos

$$
 y_{i,v}=\big((-1)^i x_i,\ a(x_i)u_v\big),\qquad
 y_\star=\big((-1)^r,0\big).
$$

El producto interior en una arista de la base es a lo sumo $x_0^2-ba(x_0)^2=-s$. Entre capas consecutivas es a lo sumo $-f_b(x_i,x_{i+1})\le-s$. En el ápice es $-x_{r-1}\le-s$. Esto prueba la equivalencia débil.

**Ejemplo (ajuste de las dos primeras capas).** Tomemos $r=3$ y $t=3$, de modo que $b=1/2$. Al elegir $c=5/13$, la pendiente prescrita es $s=b-(1+b)c^2=47/169$. La primera fila corresponde a las amplitudes $(0,0,3/5,1)$, con el ápice al final. Las otras cuatro columnas muestran el valor en la base $x_0^2-b(1-x_0^2)$ y los tres valores de enlace $f_b(x_i,x_{i+1})$.

| Amplitudes | Base | Capas 0 y 1 | Capas 1 y 2 | Capa 2 y ápice |
| --- | ---: | ---: | ---: | ---: |
| $(0,0,3/5,1)$ | $-1/2$ | $1/2$ | $2/5$ | $3/5$ |
| $(5/13,5/13,3/5,1)$ | $-47/169$ | $97/169$ | $3/5$ | $3/5$ |

Para interpretar la primera fila como una coloración de $M_3(K_3)$, tomemos en la base tres vectores unitarios que forman entre sí ángulos de $120$ grados y apliquemos la fórmula anterior. En cada arista de la base el producto interior es $-1/2$. En los otros tres tipos de aristas es el opuesto del valor de enlace que figura en la tabla. Por tanto, la mayor pendiente débil que admite esta coloración concreta es $2/5$ y la determinan las aristas entre las capas uno y dos.

En la segunda fila elevamos las dos primeras amplitudes hasta $c$. En el primer enlace cambian ambos extremos. En el segundo solo cambia el primero y, como $a(5/13)=12/13$ y $a(3/5)=4/5$, se obtiene $f_b(5/13,3/5)=15/65+24/65=3/5$. El enlace con el ápice conserva su valor. Tras el ajuste, el valor en la base es exactamente $-s$ y los tres valores de enlace son al menos $s$.

Un símplex regular sobre los vértices del cono proporciona una pendiente positiva factible en ambas convenciones. El conjunto factible de (2.1) es cerrado y todas las entradas tienen valor absoluto a lo sumo uno por las restricciones diagonales. Por tanto, el máximo se alcanza. Si la base es no vacía y carece de aristas, el cono consiste en una estrella con al menos una arista y posiblemente algunos vértices aislados. Asignamos vectores unitarios opuestos a los dos lados de la estrella. La arista obliga a que la pendiente óptima sea exactamente uno. Con esto queda demostrado el Teorema 2.1 y se obtiene $F_r(1)=2$ en el Teorema 1.1. $\square$

## 3. Reducción escalar y coloraciones óptimas

Para $0<b\le1$, sea $s_r(b)$ el supremo de las pendientes factibles en (2.2). El Lema 3.1 demuestra que este supremo se alcanza. Por el Lema 2.2, coincide con el óptimo del programa de dos bloques (2.1) del Teorema 1.1. Extendemos la transformación a valores reales mediante la fórmula

$$
 F_r(t)=1+\frac{1}{s_r(1/(t-1))}\qquad(t\ge2). \tag{3.1}
$$

**Lema 3.1.** El máximo escalar existe y satisface $0<s_r(b)<b$.

*Demostración.* El conjunto de puntos factibles $(s,x_0,\ldots,x_r)$ es compacto. La pendiente $s=b/(1+b)$ es positiva y factible si tomamos $x_i=s$ para $0\le i<r$. En efecto, la ecuación de la base se cumple porque $(1+b)s^2=b-s$, cada enlace interior satisface $f_b(s,s)\ge b$ y el enlace final satisface $f_b(s,1)=s$. Para $s=b$, la condición $x_0=0$ obliga a que cada amplitud sucesiva $x_i$ sea nula, lo que contradice $x_r=1$. En particular,

$$
 0<s_r(b)<b,\qquad F_r(t)>t. \tag{3.2}
$$

$\square$

**Proposición 3.2 (criterio de un paso).** Para $0\le s\le b$, sea $U_s(x)$ el mayor $y\in[0,1]$ tal que $f_b(x,y)\ge s$. Si escribimos $D=x^2+b^2(1-x^2)$, se obtiene

$$
 U_s(x)=
 \begin{cases}
 1,&s\le x,\\[2mm]
 \displaystyle\frac{sx+b\sqrt{1-x^2}\sqrt{D-s^2}}{D},&x<s .
 \end{cases} \tag{3.3}
$$

Pongamos $g_0=\sqrt{(b-s)/(1+b)}$ y $g_{i+1}=U_s(g_i)$. Entonces $s$ es factible en altura $r$ si y solo si $g_{r-1}\ge s$.

*Demostración.* Como $f_b(x,1)=x$, el primer caso es inmediato. Si $x<s$, pongamos $K=b\sqrt{1-x^2}>0$. La recta $xy+Kv=s$ corta la circunferencia unitaria $y^2+v^2=1$. Además, $D=x^2+K^2\ge b^2\ge s^2$. El punto de intersección con mayor primera coordenada es

$$
 (y,v)=D^{-1}\big(sx+K\sqrt{D-s^2},\,sK-x\sqrt{D-s^2}\big).
$$

Su segunda coordenada es no negativa porque $s\ge x$. Este punto es el extremo derecho del arco factible en el primer cuadrante (Figura 2). En efecto, $f_b(x,x)\ge b\ge s$, $f_b(x,1)<s$ y la función $y\mapsto f_b(x,y)$ es cóncava. Esto demuestra (3.3). Las dos expresiones coinciden cuando $s=x$, por lo que $U_s(x)$ es conjuntamente continua en $(s,x)$ en el dominio indicado.

Para $0\le x\le y$, aumentar $x$ acercándolo a $y$ no puede disminuir $f_b(x,y)$. Si $x<1$, esto se sigue de $y\sqrt{1-x^2}\ge x\sqrt{1-y^2}$ y $b\le1$. El caso extremo se obtiene por continuidad. Para ver que $U_s$ es no decreciente, supongamos que $x'\ge x$. Si $x'<U_s(x)$, entonces $U_s(x)$ sigue siendo factible desde $x'$. Si $x'\ge U_s(x)$, se tiene $U_s(x')\ge x'\ge U_s(x)$ porque $f_b(x',x')\ge b$. Por inducción, $g_i$ es la mayor amplitud alcanzable en la capa $i$. La condición final de (2.2) demuestra el criterio. $\square$

![Una recta corta el cuarto de circunferencia unitaria en dos puntos. El arco grueso entre ambos es factible. La coordenada horizontal de su extremo derecho es 24/25.](figures/one-step-feasibility_es.svg)

*Figura 2.* Un paso de la Proposición 3.2. Para $b=3/4$, $x=3/5$ y $s=93/125$, la desigualdad del enlace sobre $y^2+v^2=1$ es $y+v\ge31/25$. La recta corta el cuarto de circunferencia en $(7/25,24/25)$ y $(24/25,7/25)$. La mayor amplitud factible en el paso siguiente es la coordenada horizontal del segundo punto, $U_s(x)=24/25$.

La Proposición 3.2 proporciona un método de bisección para calcular $F_r(t)$ en el intervalo de pendientes $[b/(1+b),b]$. En cada punto medio $s$, el criterio calcula $g_0,\ldots,g_{r-1}$ y conserva la mitad superior si $g_{r-1}\ge s$, o la inferior en caso contrario. Por la convexidad de (2.1), las pendientes factibles forman un intervalo. La evaluación de $1+1/s$ en sus dos extremos positivos da cotas para $F_r(t)$.

**Teorema 3.3 (rango uno y recurrencia óptima).** Para $s=s_r(b)$ existe una solución óptima en la que ambos bloques satisfacen $\operatorname{rank}A=\operatorname{rank}B=1$. Sus amplitudes cumplen

$$
\begin{gathered}
 x_{-1}=-x_0,\qquad x_0=\sqrt{\frac{b-s}{1+b}},\\
 x_{i+1}=\frac{2s x_i}{b^2+(1-b^2)x_i^2}-x_{i-1}
 \quad(0\le i<r),\qquad x_{r-1}=s,\quad x_r=1.
\end{gathered} \tag{3.4}
$$

Las amplitudes crecen estrictamente de $x_0$ a $x_r$. Dada una coloración vectorial estricta óptima $v\mapsto u_v\in\mathbb R^d$ para la entrada $t$, la siguiente asignación es una coloración óptima del cono en $\mathbb R^{d+1}$.

$$
 (i,v)\longmapsto\big((-1)^i x_i,\sqrt{1-x_i^2}\,u_v\big),\qquad
 \star\longmapsto\big((-1)^r,0\big). \tag{3.5}
$$

*Demostración.* Para la pendiente máxima $s<b$, la última amplitud obtenida al elegir en cada paso el mayor sucesor factible es igual a $s$. Si fuese mayor que $s$, la continuidad de la iteración finita (3.3) mantendría la factibilidad para una pendiente ligeramente mayor. Ninguna amplitud anterior puede alcanzar $s$, pues su mayor sucesor factible sería $1$ y la última amplitud también sería $1$. Así, tomando $x_i=g_i$ para $i<r$ y $x_r=1$, se obtiene

$$
 f_b(x_i,x_{i+1})=s\qquad(0\le i<r).
$$

En un enlace interior, la igualdad se sigue de que el sucesor es el mayor factible y es menor que 1. En el enlace final, la igualdad expresa precisamente que $x_{r-1}=s$. Como $f_b(x_i,x_i)\ge b>s$, en cada paso anterior al ápice la amplitud aumenta estrictamente. Además, $x_{r-1}=s<1=x_r$.

La igualdad en cada enlace permite usar un único vector unitario del plano en todas las capas de la construcción del Lema 2.2. Cada bloque es entonces la matriz de Gram de vectores en una recta. Explícitamente, $A=\alpha\alpha^\top$ y $B=aa^\top$, con $\alpha_i=(-1)^ix_i$ y $a_i=\sqrt{1-x_i^2}$. Ambos vectores son no nulos porque $\lvert\alpha_r\rvert=1$ y $a_0>0$. La fórmula (3.5) se obtiene tomando productos interiores en las aristas de la base, entre capas e incidentes en el ápice. La caracterización por dos bloques garantiza su optimalidad.

Para obtener la recurrencia, fijemos $x=x_i$. Toda amplitud vecina $y$ tal que $f_b(x,y)=s$ satisface

$$
 [b^2+(1-b^2)x^2]y^2-2sxy+s^2-b^2(1-x^2)=0.
$$

Ambas amplitudes adyacentes son soluciones de esta ecuación cuadrática. Para $i=0$, el predecesor reflejado $-x_0$ la satisface por la identidad $-x_0^2+b(1-x_0^2)=s$. Las dos raíces son distintas en cada paso porque las amplitudes crecen estrictamente. Su suma da (3.4). $\square$

Para una coloración débil óptima de la base, los coeficientes que multiplican en (3.5) los productos interiores en las aristas son no negativos. Por tanto, los mismos vectores dan una coloración débil a pendiente $s_r(b)$. Por el Teorema 2.1, esta coloración es óptima. Así, para ambas convenciones la dimensión es a lo sumo $d+1$.

**Corolario 3.4 (orden de los valores de entrada).** La función $F_r$ es no decreciente en $\{1\}\cup[2,\infty)$.

*Demostración.* Comparemos las pendientes de la base $0<b\le B\le1$ para una misma pendiente factible del cono $s$. Al reemplazar $b$ por $B$, el valor de cada enlace aumenta o se mantiene. También aumenta la amplitud inicial requerida, pues $(b-s)/(1+b)$ es creciente en $b$. Elevemos hasta el nuevo valor inicial todas las amplitudes que quedan por debajo de él. El argumento de concavidad de la Sección 2.5 preserva todos los enlaces. Así, $s_r(b)\le s_r(B)$. Como $t\mapsto1/(t-1)$ y $s\mapsto1+1/s$ son decrecientes, $F_r$ es no decreciente para $t\ge2$. En el punto restante del dominio, $F_r(1)=2<F_r(2)$ por (3.2). Esto completa la demostración del Teorema 1.1. $\square$

En altura uno, la condición final se reduce a $x_0\ge s$. Por la ecuación de la base, esto equivale a $(1+b)s^2+s-b\le0$. El miembro izquierdo se factoriza como $(s+1)((1+b)s-b)$, de modo que $s_1(b)=b/(1+b)$ y $F_1(t)=t+1$. Este resultado coincide con el de añadir un vértice universal.

## 4. La fórmula para tres capas

Para $r=3$, el programa tiene bloques de órdenes cuatro y tres. Una vez fijadas la amplitud inicial y la última arista que llega al ápice, solo queda por determinar la amplitud de una capa. Calculamos la mayor amplitud que puede alcanzar el primer paso y la amplitud mínima que exigen los dos pasos restantes. En el óptimo, ambos valores coinciden.

**Teorema 4.1.** Para cada real $k\ge1$, escribamos $F_3(k+1)=k+1+h$. Entonces $h$ es la única raíz en $0<h<\sqrt{k^2+1}-k$ de

$$
\begin{aligned}
P_k(h)={}&h^6+(4k-2)h^5+(4k^2-12k-1)h^4\\
 &-4(7k^2+k-1)h^3-(2k-1)(16k^2+10k-1)h^2\\
 &-2(2k-1)(2k+1)(2k^2-1)h+1.
\end{aligned} \tag{4.1}
$$

En particular, si $G$ tiene una arista y $k=\bar\vartheta(G)-1$, esta raíz es exactamente $\bar\vartheta(M_3(G))-\bar\vartheta(G)$.

*Demostración.* Pongamos $b=1/k$ y $s_0=b/\sqrt{1+b^2}$. Primero determinamos la pendiente óptima en $[s_0,b]$. Para $s$ en este intervalo, la amplitud inicial obligada $x=\sqrt{(b-s)/(1+b)}$ satisface $x<s$, pues $s_0>b/(1+b)$ y $x<s$ equivale a $s>b/(1+b)$. Al sustituir en (3.3), obtenemos

$$
 D=b-(1-b)s,\qquad D-s^2=(b-s)(1+s).
$$

Por tanto, la mayor amplitud alcanzable en el primer paso es

$$
 Y(s)=\sqrt{\frac{b-s}{1+b}}\,
       \frac{b+(1+b)s}{b-(1-b)s}. \tag{4.2}
$$

Supongamos que la amplitud de la capa intermedia es $u\in[0,1]$. Un segundo paso puede terminar en algún $v\ge s$ si y solo si $f_b(u,s)\ge s$. Para $u<s$, la necesidad se sigue de la concavidad de $f_b(u,\cdot)$ entre $u$ y cualquier $v\ge s$ factible, dado que $f_b(u,u)\ge s$. Para $u\ge s$, el paso hasta $v=1$ es factible, y la concavidad de $f_b(\cdot,s)$ entre $s$ y $1$ da $f_b(u,s)\ge s$. En ambos casos basta elegir $v=s$ para obtener la suficiencia. Por tanto, para $u<1$ podemos elevar al cuadrado los dos miembros no negativos de

$$
 b\sqrt{(1-u^2)(1-s^2)}\ge s(1-u).
$$

Tras cancelar $1-u$, se obtiene

$$
 u\ge Q(s):=\frac{(1+b^2)s^2-b^2}{b^2+(1-b^2)s^2}. \tag{4.3}
$$

El extremo $u=1$ también satisface ambas condiciones.

Así, la factibilidad en $[s_0,b]$ equivale a $Y(s)\ge Q(s)$. Al aumentar $s$, disminuye la amplitud inicial y, para cada amplitud fija, los conjuntos de sucesores permitidos decrecen por inclusión. Por la Proposición 3.2, $Y$ es no creciente. La función $Q$ es estrictamente creciente, como se ve al escribir $Q(s)=2s^2/[b^2+(1-b^2)s^2]-1$. En el extremo inferior se tiene $Y(s_0)>0=Q(s_0)$, y en el superior, $Y(b)=0<Q(b)=b^2/(2-b^2)$. Las dos funciones continuas se cortan en un único punto. La pendiente $s_*$ del cruce es factible y toda pendiente mayor hasta $b$ es infactible. Por tanto, $s_*=s_3(b)$.

Pongamos $s_*=1/(k+h)$. El intervalo $s_0<s_*<b$ se transforma en $0<h<\sqrt{k^2+1}-k$, y $Y(s_*)=Q(s_*)$ equivale a

$$
 \sqrt{\frac{h}{(k+1)(k+h)}}\,
 \frac{2k+1+h}{1+h}
 = \frac{1-2kh-h^2}{2k^2+2kh+h^2-1}. \tag{4.4}
$$

Ambos miembros y ambos denominadores son positivos en este intervalo. En particular, el numerador del miembro derecho es positivo por la cota superior de $h$. Al elevar al cuadrado y eliminar denominadores se obtiene la identidad

$$
\begin{aligned}
 &h(2k+1+h)^2(2k^2+2kh+h^2-1)^2\\
 &\quad -(k+1)(k+h)(1+h)^2(1-2kh-h^2)^2
   =-k(k+h+1)P_k(h).
\end{aligned}
$$

El factor $-k(k+h+1)$ nunca se anula en este intervalo. Por tanto, (4.1) y (4.4) tienen exactamente las mismas raíces en el intervalo indicado. La unicidad se sigue de la del cruce anterior y $F_3(k+1)=1+1/s_*=k+1+h$. $\square$

La raíz también determina explícitamente una coloración óptima. Pongamos $b=1/k$ y $s=1/(k+h)$. La trayectoria creciente del Teorema 3.3 tiene amplitudes

$$
 (x_0,x_1,x_2,x_3)=
 \left(\sqrt{\frac{b-s}{1+b}},\ Q(s),\ s,\ 1\right).
$$

En efecto, la mayor amplitud alcanzable en el primer paso es $Y(s)=Q(s)$ por (4.2)–(4.3), y la última capa tiene amplitud $s$ por la igualdad en el enlace con el ápice. La sustitución en (3.5) da los vectores de las tres capas.

**Ejemplo 4.2 (entradas dos y tres).** Para $k=1$, la séxtica se factoriza como

$$
 P_1(h)=(1+h)^3(h^3-h^2-9h+1).
$$

Con $c=1/(1+h)$, la ecuación cúbica se transforma en $8c^3-4c^2-4c+1=0$. La identidad $\cos(7\alpha)+1=(1+\cos\alpha)(8\cos^3\alpha-4\cos^2\alpha-4\cos\alpha+1)^2$ muestra que $c=\cos(\pi/7)$ es una solución en la rama requerida $1/\sqrt2<c<1$. Por tanto, $F_3(2)=1+\sec(\pi/7)$, como también se deduce de $M_3(K_2)=C_7$.

Para $k=2$, pongamos $z=3+h$. La sustitución en (4.1) da el siguiente polinomio de coeficientes enteros para el valor de salida.

$$
 R(z)=P_2(z-3)=z^6-12z^5+36z^4-8z^3-96z^2+96z+64.
$$

Para aislar la raíz admisible, pongamos $D=10^{19}$ y $N=30047352591985448115$. El cálculo en enteros da

$$
 181<D\,R(N/D)<182,\qquad
 -31<D\,R((N+1)/D)<-30.
$$

Estos signos se pueden comprobar con la regla de Horner usando únicamente enteros. Tomemos $(c_1,\ldots,c_6)=(-12,36,-8,-96,96,64)$. Para $n=N$ y $n=N+1$, partimos de $H_0=1$ y ponemos $H_j=nH_{j-1}+c_jD^j$ para $1\le j\le6$. Entonces $H_6=D^6R(n/D)$. La división por $D^5$ da los cocientes enteros $181$ y $-31$, respectivamente, con restos estrictamente entre cero y $D^5$ en ambos casos.

Los dos valores de prueba satisfacen $0<z-3<1/200$. En particular, $4(z-3)+(z-3)^2<1$, por lo que ambos pertenecen al intervalo admisible del Teorema 4.1. El cambio de signo y la unicidad en este intervalo dan

$$
 3.0047352591985448115
 <F_3(3)<
 3.0047352591985448116. \tag{4.5}
$$

La anchura del intervalo es exactamente $1/D=10^{-19}$. Para $G=K_3$, esto acota el número theta complementario del grafo de diez vértices $M_3(K_3)$. El Teorema 1.1 da el mismo intervalo para todo grafo base con $\bar\vartheta(G)=3$.

Como comprobación independiente de (4.5), resolvimos también los dos programas sobre los diez vértices de $M_3(K_3)$. En cada convención, los certificados racionales del primal y del dual dan dos cotas entre las que queda contenido todo el intervalo (4.5). Certo [8] comprobó con aritmética exacta las dos matrices de cada par de certificados.

## 5. Dependencia respecto de la altura

Fijemos la entrada $t$ y variemos el número de capas de un solo cono. Escribamos $\Delta_r(t)=F_r(t)-t$. En el extremo $t=2$ y en el interior $t>2$ se obtienen tasas de decaimiento distintas.

**Teorema 5.1 (estimaciones en función de la altura).** Para cada entero positivo $r$,

$$
  F_r(2)=1+\sec\!\left(\frac{\pi}{2r+1}\right),
  \qquad
  \Delta_r(2)\sim\frac{\pi^2}{8r^2}\quad(r\to\infty).
$$

Para cada real $t>2$, pongamos

$$
  b=\frac{1}{t-1},\qquad q=t-1+\sqrt{t(t-2)},\qquad
  D=1+\frac{\sqrt{2/b}}{q-1}.
$$

Entonces $q>1$ y en toda altura positiva se tiene

$$
  \frac{1}{b^2D^2}\,q^{-2r}
     \leq \Delta_r(t) \leq \frac{4(1+b)^2}{b^2}\,q^{-2r}.
$$

En particular, $\Delta_r(t)=\Theta_t(q^{-2r})$ para cada real $t>2$ fijo. En $t=2$ se aplica la fórmula trigonométrica. Si $p$ denota $\bar\vartheta$ o el número cromático vectorial, el Teorema 1.1 da $p(M_r(G))-p(G)=\Delta_r(t)$ para cada grafo finito no vacío $G$ con $p(G)=t\geq2$.

*Demostración.* Pongamos $b=1/(t-1)$. Recordemos que $F_r(t)=1+1/s_*$, donde $s_*$ es el mayor $s$ positivo para el que existen vectores unitarios $(x_i,a_i)$ del plano con coordenadas no negativas, $0\leq i\leq r$, que satisfacen

$$
\begin{gathered}
 x_0^2-ba_0^2=-s,\qquad (x_r,a_r)=(1,0),\\
 x_ix_{i+1}+ba_ia_{i+1}\geq s\qquad(0\leq i<r).
\end{gathered}
$$

La ecuación de la base da $b-s=(1+b)x_0^2$.

En $t=2$ se tiene $b=1$. Para una pendiente factible $s>0$, pongamos $d=\arccos s$ y escribamos $(x_i,a_i)=(\cos\phi_i,\sin\phi_i)$ con $0\leq\phi_i\leq\pi/2$. La ecuación de la base se transforma en $\cos(2\phi_0)=-s$, de modo que $2\phi_0=\pi-d$. En el ápice se tiene $\phi_r=0$. Como cada paso tiene producto interior $\cos(\phi_i-\phi_{i+1})\geq\cos d$, su longitud angular es a lo sumo $d$. Al sumar se obtiene

$$
 \frac{\pi-d}{2}=\phi_0\leq rd.
$$

Por consiguiente, $s\leq\cos(\pi/(2r+1))$. La igualdad se alcanza tomando $d=\pi/(2r+1)$ y $\phi_i=(r-i)d$. Estos ángulos satisfacen las condiciones de la base y del ápice, y dan producto interior $\cos d$ en cada paso. Esto demuestra la fórmula de $F_r(2)$. Su aplicación a $M_r(K_2)=C_{2r+1}$ también da el número theta complementario del ciclo impar directamente a partir del programa escalar. Cuando $r\to\infty$ se tiene $d\sim\pi/(2r)$, y la identidad

$$
 \sec d-1=\frac{2\sin^2(d/2)}{\cos d}
$$

da $\Delta_r(2)\sim\pi^2/(8r^2)$.

Supongamos ahora $t>2$, por lo que $0<b<1$. El número $q$ es la mayor raíz de $b(q^2+1)=2q$. Dada una trayectoria factible, escribamos $\delta=b-s$ e introduzcamos la coordenada $z=x/(1+a)$ en el cuarto de circunferencia. Esta toma valores de $0$ a $1$ y su inversa viene dada por

$$
 X(z)=\frac{2z}{1+z^2},\qquad A(z)=\frac{1-z^2}{1+z^2}.
$$

Para dos coordenadas sucesivas $u,v$, al sustituir y multiplicar por los denominadores positivos obtenemos la desigualdad del paso en la forma

$$
 2\bigl[b(u^2+v^2)-2uv\bigr]\leq\delta(1+u^2)(1+v^2).
 \tag{5.1}
$$

Primero acotamos superiormente el déficit $\delta_*=b-s_*$. Elijamos $z_i=q^{i-r}$ para $0\leq i\leq r$. La última coordenada es $1$, como exige la condición del ápice. Puesto que $z_{i+1}=qz_i$, el miembro izquierdo de (5.1) se anula en cada paso. La ecuación de la base fija el déficit de esta trayectoria en $\delta_0=(1+b)X(q^{-r})^2$. Si $b-\delta_0>0$, la trayectoria da $s_*\geq b-\delta_0$. La misma desigualdad se cumple cuando $b-\delta_0\leq0$ porque $s_*>0$. Como $X(z)\leq 2z$, se obtiene

$$
  \delta_*\leq\delta_0\leq4(1+b)q^{-2r}.
$$

Para la cota inferior, tomemos una trayectoria factible cualquiera. Como $u,v\in[0,1]$, de (5.1) se sigue que

$$
 b(v-qu)(v-u/q)=b(u^2+v^2)-2uv\leq2\delta.
$$

Si $v>qu$, entonces $v-u/q\geq v-qu>0$ y, por tanto, $v-qu\leq\sqrt{2\delta/b}$. Así, en todos los casos $z_{i+1}\leq qz_i+\sqrt{2\delta/b}$. Además, $z_0\leq x_0=\sqrt{\delta/(1+b)}\leq\sqrt\delta$. Al iterar hasta el ápice se obtiene

$$
 1=z_r
 \leq q^rz_0+\sqrt{2\delta/b}\,\frac{q^r-1}{q-1}
 \leq q^rD\sqrt\delta.
$$

En particular, $\delta_*\geq D^{-2}q^{-2r}$.

Para expresar la diferencia entre los parámetros del cono y de su base en términos del déficit de pendiente, usamos la trayectoria constante de la Sección 3. De ella se deduce que $b/(1+b)\le s_*\le b$. Puesto que

$$
 \Delta_r(t)=\frac1{s_*}-\frac1b=\frac{\delta_*}{bs_*},
$$

las dos cotas del déficit dan las desigualdades anunciadas. $\square$

### 5.1. Una pregunta abierta cerca de dos

Si $t=2+\varepsilon$, entonces $q-1=\varepsilon+\sqrt{\varepsilon(2+\varepsilon)}$. Como $q-1\sim\sqrt{2\varepsilon}$ cuando $\varepsilon\downarrow0$, es natural estudiar el régimen en el que $r\sqrt{t-2}$ permanece acotado. Para $\lambda>0$ fijo, ¿existe el límite

$$
 \lim_{r\to\infty} r^2\left[F_r\!\left(2+\frac{\lambda}{r^2}\right)
                         -\left(2+\frac{\lambda}{r^2}\right)\right]
$$

y, en caso afirmativo, cómo depende de $\lambda$? La fórmula en el extremo da el valor $\pi^2/8$ para $\lambda=0$. Para $\lambda>0$, las constantes del Teorema 5.1 dependen de la entrada, que ahora varía. Para determinar el límite hace falta una estimación uniforme cerca de dos.

## Apéndice A. Verificación formal en Lean

Dos formalizaciones anteriores en Palomar dieron origen al problema estudiado aquí. La primera trata la construcción ordinaria de Mycielski [9] y la segunda, la cota ortonormal de Lovász para la capacidad de Shannon y su aplicación al pentágono [10]. El desarrollo de este artículo define el cono generalizado en `Lift.lean`. Para el grafo base importa de la biblioteca LovaszTheta de Jinshan Mu el programa de theta con traza uno y sus resultados de dualidad [11].

Las pruebas se verificaron con Lean 4.36.0 y mathlib. Para grafos finitos no vacíos, las declaraciones `theta_eq_coneTransform` y `vectorChromatic_eq_coneTransform` prueban las dos identidades del Teorema 1.1 para la definición de theta complementario con traza uno y la definición del número cromático vectorial mediante matrices de Gram. Para entradas reales $t\ge2$, el desarrollo demuestra que el óptimo escalar se alcanza, así como el incremento estricto respecto de la base y la monotonía de la transformación. El caso sin aristas da $F_r(1)=2$. El teorema `exists_rank_one_optimum` da un optimizador cuyos dos bloques tienen rango uno. Las extensiones estricta y débil de (3.5) se comprueban por separado.

En altura tres, `existsUnique_admissible_sextic` prueba existencia y unicidad de la raíz en el intervalo del Teorema 4.1, y `coneTransform_three_of_root` identifica el valor de salida para todo real $t\ge2$. La declaración `theta_three_at_three` prueba (4.5) para todo grafo cuyo número theta complementario es tres. La formalización también demuestra la fórmula para el valor inicial dos y las dos cotas en altura del Teorema 5.1. El archivo de fuentes adjunto contiene el desarrollo y su índice de declaraciones, `Audit.lean`, que incluye expresamente `coneTransform_at_two`. La revisión de las fuentes de esta edición es `8a781faccbf49f186f996f22ce3df9a9ab4b7ab3`. El [suplemento formal](https://github.com/jtraverso/generalized-mycielski-theta/blob/main/preprints/MYCIELSKI/05_formalization/companion_es.pdf) identifica los módulos y explica cómo reproducir las comprobaciones.

## Agradecimientos

El autor agradece profundamente a su esposa María Paz y a sus hijos Lucas, Juan Cristóbal, Francisca, Raimundo y Benjamín por su amor, paciencia y apoyo.

## Uso de inteligencia artificial y herramientas computacionales

ChatGPT/Codex (OpenAI) colaboró en el desarrollo y la revisión de los argumentos, la formalización en Lean y la preparación del manuscrito. Lean y mathlib se utilizaron para verificar los resultados del Apéndice A. Los cálculos exactos, entre ellos la identidad y el aislamiento de la raíz del Ejemplo 4.2, se hicieron con Python. CVXPY proporcionó soluciones numéricas para los programas del grafo y de las capas. Para comprobar las cotas racionales inferiores y superiores de los programas del grafo utilizamos Certo 0.40.0, el verificador de certificados desarrollado por el autor [8]. Certo comprobó que las dos matrices racionales que sustentan cada par de cotas son semidefinidas positivas y verificó los certificados de signo del polinomio en el Ejemplo 4.2. El autor es responsable de los argumentos, las citas, el código y la presentación.

## Referencias

[1] B. Csonka and G. Simonyi. Shannon capacity, Lovász theta number and the Mycielski construction. *IEEE Transactions on Information Theory* **70** (2024), 7632–7646. [DOI](https://doi.org/10.1109/TIT.2024.3394775)

[2] C. Tardif. Fractional chromatic numbers of cones over graphs. *Journal of Graph Theory* **38** (2001), 87–94. [DOI](https://doi.org/10.1002/jgt.1025)

[3] B. Csonka. The fractional Haemers bound of the Mycielski construction. *IEEE Transactions on Information Theory* **72** (2026), 7208–7220. [DOI](https://doi.org/10.1109/TIT.2026.3716065) · [arXiv](https://arxiv.org/abs/2507.09811)

[4] L. Lovász. On the Shannon capacity of a graph. *IEEE Transactions on Information Theory* **25** (1979), 1–7. [DOI](https://doi.org/10.1109/TIT.1979.1055985)

[5] D. Karger, R. Motwani, and M. Sudan. Approximate graph coloring by semidefinite programming. *Journal of the ACM* **45** (1998), 246–265. [DOI](https://doi.org/10.1145/274787.274791) · [Versión de los autores](https://arxiv.org/abs/cs/9812008)

[6] T. Cubitt, L. Mančinska, D. Roberson, S. Severini, D. Stahlke, and A. Winter. Bounds on entanglement-assisted source-channel coding via the Lovász theta number and its variants. *IEEE Transactions on Information Theory* **60** (2014), 7330–7344. [DOI](https://doi.org/10.1109/TIT.2014.2349502)

[7] C. Godsil, D. E. Roberson, B. Rooney, R. Šámal, and A. Varvitsiotis. Vector coloring the categorical product of graphs. *Mathematical Programming* **182** (2020), 275–314. [DOI](https://doi.org/10.1007/s10107-019-01393-0)

[8] J. P. Traverso Gianini. *Certo* (certo-math), versión 0.40.0. Software, 2026. [Código fuente](https://github.com/jtraverso/certo-math/tree/df0ec25178a6a5fd4a26a815d05042503820aa54) · [PyPI](https://pypi.org/project/certo-math/0.40.0/)

[9] J. P. Traverso Gianini. *Graphs of large girth and large chromatic number: Erdős, Mycielski, and the fractional chromatic number of Mycielski graphs*. Registro Palomar, entrada PALOMAR-2026-10-17-000009, versión 2. [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-17-000009&version=2)

[10] J. P. Traverso Gianini. *Lovász’s bound on the Shannon capacity*. Registro Palomar, entrada PALOMAR-2026-10-21-000003, versión 1. [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-21-000003&version=1)

[11] J. Mu. *LovaszTheta*. Biblioteca de Lean, revisión `37019ec`. [GitHub](https://github.com/jinshanmu/LovaszTheta/tree/37019ecfa2c34ce22c8a9fe9f54e97efb01c71df)

[12] J. Mycielski. Sur le coloriage des graphs. *Colloquium Mathematicum* **3** (1955), 161–162. [10.4064/cm-3-2-161-162](https://doi.org/10.4064/cm-3-2-161-162)
