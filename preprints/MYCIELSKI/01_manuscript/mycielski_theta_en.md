# The Lovász theta number of generalized Mycielski graphs

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com) · [ORCID 0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

Preprint 1.0 · December 2, 2026  
DOI [10.5281/zenodo.24749843](https://doi.org/10.5281/zenodo.24749843)  
Publication repository: [https://github.com/jtraverso/generalized-mycielski-theta](https://github.com/jtraverso/generalized-mycielski-theta)

## Abstract

In 2024, Csonka and Simonyi [1, Question 2] asked whether the complementary Lovász theta number of a generalized Mycielski graph is determined by that of its base graph. We answer their question at every positive height. For a base value $t\ge2$ and $r$ layers, the new value is $F_r(t)=1+1/s_r$, where $s_r$ is the optimum of a semidefinite program with two blocks of orders $r+1$ and $r$. Its size is independent of the number of vertices of the base graph. The same function gives the ordinary vector chromatic number when evaluated at that parameter of the base. The two blocks have rank one at a common optimum. This gives an explicit lift of any optimal strict or weak coloring of the base from $d$ dimensions to $d+1$. A scalar test with $r-1$ steps decides feasibility at any trial slope. At height three and every $t\ge2$, the increment $F_3(t)-t$ is the unique root of a sextic on an explicit interval. As the height grows, the increment is asymptotic to $\pi^2/(8r^2)$ at $t=2$, and for each fixed $t>2$ it decays as $(t-1+\sqrt{t(t-2)})^{-2r}$ up to positive factors depending only on $t$.

**Keywords.** Lovász theta number, generalized Mycielski construction, vector coloring, semidefinite programming.

## 1. Introduction

Mycielski’s construction [12] keeps the original graph and adds a copy of each vertex. Each copy is adjacent to the original neighbors of its vertex, the copies form an independent set, and a new vertex, the apex, is joined to every copy. Starting from a single edge gives the pentagon in Figure 1.

![A single edge and its pentagon, with the copies and apex distinguished.](figures/mycielski-pentagon.svg)

*Figure 1.* The base edge $uv$ remains. The copy $u'$ is joined to $v$, and $v'$ to $u$. Joining the apex $a$ to both copies closes the five-cycle.

The height-$r$ generalized Mycielski construction takes a single edge to the odd cycle $C_{2r+1}$. Its complementary Lovász theta number is $1+1/\cos(\pi/(2r+1))$ by the odd-cycle formula and the identity for vertex-transitive graphs [4, Corollary 5 and Theorem 8]. Theorem 5.1 also recovers this value directly from the scalar program. We show that the same value is obtained from every base graph with complementary theta number two. More generally, at each height the value on the base graph determines the value on its generalized Mycielski graph.

Throughout, $G=(V,E)$ is a finite simple graph with at least one vertex, and $\bar\vartheta(G)=\vartheta(\overline G)$. The generalized Mycielski graph $M_r(G)$ [1, Definition 12] has vertices $(i,v)$ for $0\le i<r$ and $v\in V$, together with an apex $\star$. Layer zero contains a copy of $G$. For each $uv\in E$ and $0\le i<r-1$, join $(i,u)$ to $(i+1,v)$ and $(i,v)$ to $(i+1,u)$. Join the apex to every vertex in layer $r-1$. These are all the edges. In particular, $M_2$ is the ordinary construction and $M_1$ adds a vertex adjacent to all vertices of $G$.

Csonka and Simonyi computed $\bar\vartheta(M_2(G))$ from $\bar\vartheta(G)$ [1, Theorem 2]. They asked whether the base value also suffices for $r>2$ [1, Section 5, Question 2]. Tardif obtained an analogous formula for the fractional chromatic number at every height [2]. For the complementary fractional Haemers bound over a fixed field, Csonka proved a general upper bound and equality when the base bound equals the clique number [3]. We consider two parameters defined by vector colorings.

When $G$ has an edge and $t>1$, a *strict vector $t$-coloring* assigns each vertex a real unit vector $u_v$ with $\langle u_v,u_w\rangle=-1/(t-1)$ on every edge $vw$. In a *vector $t$-coloring* the condition is $\langle u_v,u_w\rangle\le-1/(t-1)$. We use *weak* when the distinction matters. The least $t$ in the strict convention is $\bar\vartheta(G)$ [5, Theorem 8.1]. In the weak convention it is the vector chromatic number, denoted by $\chi_{\mathrm v}(G)$. The inner product of two unit vectors is at least $-1$, so an edge forces either value to be at least two. Both parameters equal one on a nonempty edgeless graph.

**Theorem 1.1.** For each integer $r\ge1$ there is a nondecreasing function $F_r$ on $\{1\}\cup[2,\infty)$ such that every finite nonempty graph $G$ satisfies

$$
 \bar\vartheta(M_r(G))=F_r(\bar\vartheta(G)),\qquad
 \chi_{\mathrm v}(M_r(G))=F_r(\chi_{\mathrm v}(G)).
$$

We have $F_r(1)=2$. For every real $t\ge2$, put $b=1/(t-1)$. If $s_r(b)$ is the largest feasible value in the two-block program (2.1), then $F_r(t)=1+1/s_r(b)>t$. Both blocks can be chosen to have rank one at the same optimum.

The two identities use each parameter's own value on $G$. For example, any graph with $\bar\vartheta(G)=2$ gives $\bar\vartheta(M_3(G))=1+\sec(\pi/7)$, as for the single edge. At input three the change is smaller. The value $F_3(3)$ lies between $3.00473$ and $3.00474$. Section 4 gives its integer polynomial and an interval of width $10^{-19}$ containing the root.

Cubitt et al. [6, Definition 2 and Theorem 6] characterize the order of complementary theta values by a relation expressed in terms of complex vectors. That characterization suggested comparing the layers of the cone. To compute the common transformation for strict and weak colorings, Section 2 averages edge products over the base graph and retains one index per layer. Section 3 follows the resulting scalar amplitudes along a quarter circle. Section 4 works out the case of three layers, and Section 5 studies the height dependence.

## 2. Two matrices indexed by the layers

Write $s$ for the magnitude of the edge inner product on a strict coloring of the cone. For a weak coloring the edge inner products must be at most $-s$. A larger $s>0$ gives a smaller coloring parameter $1+1/s$. We use the index $r$ for the apex. For each $0<b\le1$, maximize $s\ge0$ over real symmetric matrices $A,B\succeq0$ subject to

$$
\begin{aligned}
 A_{ii}+B_{ii}&=1                 &&(0\le i\le r),\\
 B_{rr}&=0,                       & A_{r-1,r}&=-s,\\
 A_{00}-bB_{00}&=-s,              & A_{i,i+1}-bB_{i,i+1}&=-s\quad(0\le i<r-1).
\end{aligned} \tag{2.1}
$$

Positive semidefiniteness gives $|B_{ir}|^2\le B_{ii}B_{rr}=0$. The last row and column of $B$ can therefore be deleted. The two block sizes are $r+1$ and $r$, even when the base graph has arbitrarily many vertices.

**Theorem 2.1 (the two-block formula).** Let $G$ have an edge. Choose either the strict or the weak coloring convention, let $t$ be the corresponding parameter of $G$, and put $b=1/(t-1)$. For each $s>0$, the cone $M_r(G)$ admits a coloring of slope $s$ in this convention if and only if (2.1) is feasible. Its parameter is $1+1/s_r(b)$, where $s_r(b)$ is the maximum in (2.1).

### 2.1. Lifting two Gram matrices to a strict coloring

Write $A_{ij}=\langle e_i,e_j\rangle$ and $B_{ij}=\langle f_i,f_j\rangle$. In particular, $f_r=0$. Given an optimal strict coloring $u_v$ of the base with edge products $-b$, assign

$$
 y_{i,v}=e_i\oplus(f_i\otimes u_v),\qquad y_\star=e_r\oplus0.
$$

The diagonal equations make these vectors unit vectors. On a base edge, their inner product is $A_{00}-bB_{00}$. On an edge between layers $i$ and $i+1$, it is $A_{i,i+1}-bB_{i,i+1}$. On an edge to the apex, it is $A_{r-1,r}$. Each expression equals $-s$. The reverse implication must work for every coloring of the cone, including colorings that bear no visible relation to this construction.

### 2.2. Choosing the weights on the base graph

We use complementary slackness on the base graph to choose weights on its ordered edges that sum to one. Strict colorings allow signed weights because every edge inner product is the same. Weak colorings require nonnegative weights to average edge inequalities. We obtain the weights as the entries of $W=P-bQ$, where $P$ and $Q$ are positive semidefinite. Section 2.3 compresses $P$ and $Q$ separately against the cone coloring, producing the two blocks of (2.1).

Let $J$ be the all-ones matrix, $\mathbf1$ the all-ones vector, and $\langle X,Z\rangle=\operatorname{tr}(XZ)$ for real symmetric matrices. The strict trace-one maximization is the theta program of Lovász [4, Theorem 4] applied to the complement. The vector coloring formulation and its dual are given by Karger, Motwani, and Sudan [5, Theorem 8.1 and its proof]. For the weak convention we use the primal and dual programs for the vector chromatic number in [7, programs (P) and (D)]. The dual maximizes $\langle J,X\rangle$ over $X\succeq0$ of trace one, with $X_{uv}=0$ on distinct nonadjacent vertices. The primal minimizes $\tau$ over $Z\succeq0$ with diagonal $\tau-1$. The conditions on an edge $uv$ are as follows.

| Coloring convention | Maximization, edge entry of $X$ | Minimization, edge entry of $Z$ |
| --- | --- | --- |
| Strict | Any real value | $Z_{uv}=-1$ |
| Weak | $X_{uv}\ge0$ | $Z_{uv}\le-1$ |

Dividing $Z$ by $\tau-1$ gives the Gram matrix of a coloring. Conversely, multiplying the Gram matrix of a $\tau$-coloring by $\tau-1$ gives a feasible $Z$. Thus the minimum is $t$. Both programs attain that same value by semidefinite duality. For strict feasibility on the maximizing side take $I/n+\epsilon A_G$, where $n=|V|$, $A_G$ is the adjacency matrix, and $\epsilon>0$ is small. On the minimizing side take $\tau I-J$ with $\tau>n$ in the strict convention, or $(\tau+1)I-2J$ with $\tau+1>2n$ in the weak convention.

Choose optimal $X,Z$ and set $D=\operatorname{diag}(X_{uu})$. We claim that $\langle X,Z\rangle=0$ and $X_{uv}(1+Z_{uv})=0$ on each edge. The reason for the edge identity differs between the two conventions.

*Strict colorings.* On every edge $Z_{uv}=-1$, so the edge identity holds immediately. The off-diagonal support of $X$ lies on the edges. Summing over ordered pairs therefore gives $\langle X,Z\rangle=(t-1)\operatorname{tr}X-\sum_{u\ne v}X_{uv}=t-\langle J,X\rangle=0$.

*Weak colorings.* Now $X_{uv}(1+Z_{uv})\le0$ on every edge. Positive semidefiniteness of $X,Z$ gives $\langle X,Z\rangle\ge0$. Expand the trace, adding and subtracting the off-diagonal sum of $X$, to obtain

$$
 0\le\langle X,Z\rangle
 =t-\langle J,X\rangle+
   \sum_{(u,v):\,uv\in E}X_{uv}(1+Z_{uv})\le0.
$$

Here $t-\langle J,X\rangle=0$. Each summand is nonpositive, so each vanishes. In particular, a weak edge with $Z_{uv}<-1$ receives weight zero from $X$.

For either convention, use the entrywise product to define

$$
 P=X/t,\qquad Q=(X\circ Z)/t,\qquad W=P-bQ.
$$

By the Schur product theorem, $P,Q\succeq0$. The diagonal entries of $P+Q$ are $X_{uu}$. Its edge entries vanish by the edge identity, and both matrices vanish at distinct nonadjacent pairs. Hence $P+Q=D$. Since $\mathbf1^\top P\mathbf1=\langle J,X\rangle/t=1$ and $\mathbf1^\top Q\mathbf1=\langle X,Z\rangle/t=0$, the vector $Q^{1/2}\mathbf1$ has squared norm zero. Thus $Q\mathbf1=0$ and $P\mathbf1=D\mathbf1$.

The entries of $W$ are the desired weights. They sum to one, vanish at nonedges, and have zero diagonal since $b(t-1)=1$. On an edge, $W_{uv}=(1+b)X_{uv}/t$. In the weak convention this is nonnegative. The strict convention allows signed weights.

### 2.3. Compressing a coloring of the cone

Given a cone coloring $y_{i,u}$ of slope $s$, set $y_{r,u}=y_\star$ for every $u$. For a base matrix $K$ define its compression by

$$
 [K]_{ij}=\sum_{u,v\in V}K_{uv}\langle y_{i,u},y_{j,v}\rangle .
$$

To see that compression preserves positive semidefiniteness, suppose $K\succeq0$ and write $K_{uv}=\langle k_u,k_v\rangle$. The single vector associated with layer $i$ is $z_i=\sum_u k_u\otimes y_{i,u}$. Expanding the tensor inner product gives $[K]_{ij}=\langle z_i,z_j\rangle$. Consequently, for any real layer coefficients $\lambda_i$,

$$
 \sum_{i,j}\lambda_i\lambda_j[K]_{ij}
 =\left\|\sum_i\lambda_i z_i\right\|^2\ge0.
$$

Apply this fact to $P$ and $Q$ to get $A=[P]\succeq0$ and $B=[Q]\succeq0$. Since $P+Q=D$, the sum of the diagonal entries at layer $i$ is $\sum_u D_{uu}\|y_{i,u}\|^2=1$. At the apex $y_{r,v}$ is independent of $v$, so $Q\mathbf1=0$ gives $B_{ir}=0$ for every $i$.

It remains to check the edge constraints. At the base take $(i,j)=(0,0)$ and between layers take $j=i+1<r$. In both instances use the first identity below. For an edge to the apex use the second, which follows from $P\mathbf1=D\mathbf1$.

$$
\begin{aligned}
 A_{ij}-bB_{ij}
    &=\sum_{(u,v):\,uv\in E} W_{uv}\langle y_{i,u},y_{j,v}\rangle,\\
 A_{r-1,r}
    &=\sum_u D_{uu}\langle y_{r-1,u},y_\star\rangle.
\end{aligned}
$$

*Strict colorings.* Every displayed inner product comes from an edge of the cone and equals $-s$. Each set of coefficients sums to one. Both expressions therefore equal $-s$, giving all of (2.1).

*Weak colorings.* Every such inner product is at most $-s$. The weights $W_{uv}$ in the first sum are nonnegative by Section 2.2. The coefficients $D_{uu}$ in the second sum are nonnegative because $X\succeq0$. Both expressions are therefore at most $-s$. The remaining task is to realize the same slope with equality in the two-block program.

### 2.4. The scalar feasibility criterion

Write $a(x)=\sqrt{1-x^2}$ and $f_b(x,y)=xy+b\,a(x)a(y)$ for $x,y\in[0,1]$.

**Lemma 2.2 (scalar feasibility).** The two-block program of Section 2 is feasible at $s$ if and only if $0\le s\le b$ and there are $x_0,\ldots,x_r\in[0,1]$ such that

$$
 x_0=\sqrt{\frac{b-s}{1+b}},\qquad x_r=1,\qquad
 f_b(x_i,x_{i+1})\ge s\quad(0\le i<r). \tag{2.2}
$$

In particular, the final inequality is $x_{r-1}\ge s$.

*Proof.* With the zero apex row and column included in $B$, write $x_i=\sqrt{A_{ii}}$, $a_i=\sqrt{B_{ii}}$. Then $a_i=\sqrt{1-x_i^2}$ and $x_r=1$. The exact base equation gives $(1+b)x_0^2=b-s$. For each link, Cauchy–Schwarz in the two Gram representations gives $s=-A_{i,i+1}+bB_{i,i+1}\le x_ix_{i+1}+ba_i a_{i+1}$. This proves necessity.

Conversely, given (2.2), write $f_i=f_b(x_i,x_{i+1})$ and take $c_i=s/f_i$ when $f_i>0$, or $c_i=0$ when $f_i=0$. Then $0\le c_i\le1$ and $c_if_i=s$. Starting from any planar unit vector $v_0$, a rotation through $\arccos c_i$ gives a unit vector $v_{i+1}$ with $v_i\cdot v_{i+1}=c_i$. The Gram matrices of the two lists

$$
 ((-1)^i x_i v_i)_{i=0}^r,\qquad (a_i v_i)_{i=0}^r
$$

have the prescribed diagonal entries, and their link entries satisfy $A_{i,i+1}-bB_{i,i+1}=-c_if_i=-s$. The base equation and the zero row of $B$ at the apex hold by construction. $\square$

### 2.5. Equivalence for weak colorings

For the matrices compressed from a weak coloring in Section 2.3, put $x_i=\sqrt{A_{ii}}$, so $a(x_i)=\sqrt{B_{ii}}$ and $x_r=1$. Cauchy–Schwarz gives $A_{ij}\ge-x_ix_j$ and $B_{ij}\le a(x_i)a(x_j)$. Thus the compressed inequalities imply

$$
 f_b(x_i,x_{i+1})\ge s\quad(0\le i<r),\qquad
 x_0^2-b(1-x_0^2)\le-s.
$$

The exact base equation requires $x_0=c$, where $c=\sqrt{(b-s)/(1+b)}$. The inequality gives only $s\le b$ and $x_0\le c$. Set $x'_i=\max\{x_i,c\}$ at every layer. This gives the required start, while $x'_r=x_r=1$ keeps the apex fixed.

Consider one link with endpoints $x\le y$. If $c\le x$, both endpoints stay in place. If $y\le c$, the new link has value $f_b(c,c)=b+(1-b)c^2\ge b\ge s$. In the remaining case $x<c<y$, it suffices to check the value at $(c,y)$. For fixed $y$, the function $f_b(\cdot,y)$ is concave because $a(x)=\sqrt{1-x^2}$ is concave on $[0,1]$. Hence

$$
 f_b(c,y)\ge\min\{f_b(x,y),f_b(y,y)\}\ge s.
$$

The first endpoint value is feasible by assumption, and the second is $b+(1-b)y^2\ge b$. Symmetry covers the other ordering of a link. The adjusted path therefore satisfies (2.2). The Gram construction in Lemma 2.2 realizes it as an exact solution of (2.1).

In the other direction, take an exact solution of (2.1) and its diagonal amplitudes. Now $x_0=c$ already. With any optimal weak base coloring $u_v$, put

$$
 y_{i,v}=\big((-1)^i x_i,\ a(x_i)u_v\big),\qquad
 y_\star=\big((-1)^r,0\big).
$$

The base edge product is at most $x_0^2-ba(x_0)^2=-s$. On consecutive layers it is at most $-f_b(x_i,x_{i+1})\le-s$. At the apex it is $-x_{r-1}\le-s$. This proves the weak equivalence.

**Example (adjusting the first two layers).** Take $r=3$ and $t=3$, so $b=1/2$. Choose $c=5/13$, giving the prescribed slope $s=b-(1+b)c^2=47/169$. The first row uses the amplitudes $(0,0,3/5,1)$, with the apex last. The next four columns give the base value $x_0^2-b(1-x_0^2)$ and the three link values $f_b(x_i,x_{i+1})$.

| Amplitudes | Base | Layers 0 and 1 | Layers 1 and 2 | Layer 2 and apex |
| --- | ---: | ---: | ---: | ---: |
| $(0,0,3/5,1)$ | $-1/2$ | $1/2$ | $2/5$ | $3/5$ |
| $(5/13,5/13,3/5,1)$ | $-47/169$ | $97/169$ | $3/5$ | $3/5$ |

To read the first row as a coloring of $M_3(K_3)$, take three unit vectors at mutual angles of $120$ degrees on the base and use the formula above. Every base edge product is $-1/2$, and the products on the next three types of edges are the negatives of the corresponding link values. The largest weak slope of this particular coloring is therefore $2/5$, attained on the edges between layers one and two.

The second row raises the first two amplitudes to $c$. Both endpoints of the first link change. On the second link, only the first endpoint changes, and $a(5/13)=12/13$ and $a(3/5)=4/5$ give $f_b(5/13,3/5)=15/65+24/65=3/5$. The link to the apex keeps its value. After the adjustment the base value is exactly $-s$, and all three link values are at least $s$.

A regular simplex on the vertices of the cone supplies a positive feasible slope in both coloring conventions. Feasibility in (2.1) is closed, and every matrix entry has absolute value at most one by the diagonal constraints. Hence its maximum is attained. For a nonempty edgeless base the cone consists of a star with at least one edge and possibly some isolated vertices. Assign opposite unit vectors to the two sides of the star. The edge forces the optimal slope to be exactly one. This completes the proof of Theorem 2.1 and establishes $F_r(1)=2$ in Theorem 1.1. $\square$

## 3. Scalar reduction and optimal colorings

For $0<b\le1$, let $s_r(b)$ denote the supremum of the feasible slopes in (2.2). Lemma 3.1 shows that this supremum is attained. By Lemma 2.2 it is also the optimum of the two-block program (2.1) in Theorem 1.1. We extend the transform to real inputs by setting

$$
 F_r(t)=1+\frac{1}{s_r(1/(t-1))}\qquad(t\ge2). \tag{3.1}
$$

**Lemma 3.1.** The scalar maximum exists and satisfies $0<s_r(b)<b$.

*Proof.* The feasible set of $(s,x_0,\ldots,x_r)$ is compact. A positive feasible slope is $s=b/(1+b)$, with $x_i=s$ for $0\le i<r$. The base equation holds since $(1+b)s^2=b-s$, every interior link has $f_b(s,s)\ge b$, and the final link has $f_b(s,1)=s$. At $s=b$, the condition $x_0=0$ forces each successive $x_i$ to vanish, contradicting $x_r=1$. In particular,

$$
 0<s_r(b)<b,\qquad F_r(t)>t. \tag{3.2}
$$

$\square$

**Proposition 3.2 (one-step test).** For $0\le s\le b$, let $U_s(x)$ be the largest $y\in[0,1]$ for which $f_b(x,y)\ge s$. With $D=x^2+b^2(1-x^2)$, it is given by

$$
 U_s(x)=
 \begin{cases}
 1,&s\le x,\\[2mm]
 \displaystyle\frac{sx+b\sqrt{1-x^2}\sqrt{D-s^2}}{D},&x<s .
 \end{cases} \tag{3.3}
$$

Set $g_0=\sqrt{(b-s)/(1+b)}$ and $g_{i+1}=U_s(g_i)$. Then $s$ is feasible in height $r$ if and only if $g_{r-1}\ge s$.

*Proof.* Since $f_b(x,1)=x$, the first case is immediate. If $x<s$, put $K=b\sqrt{1-x^2}>0$. The line $xy+Kv=s$ intersects the unit circle $y^2+v^2=1$. Here $D=x^2+K^2\ge b^2\ge s^2$. The intersection with larger first coordinate is

$$
 (y,v)=D^{-1}\big(sx+K\sqrt{D-s^2},\,sK-x\sqrt{D-s^2}\big).
$$

Its second coordinate is nonnegative because $s\ge x$. This point is the right endpoint of the feasible arc in the first quadrant (Figure 2). Indeed $f_b(x,x)\ge b\ge s$, $f_b(x,1)<s$, and $y\mapsto f_b(x,y)$ is concave. This proves (3.3). The two formulas agree at $s=x$, so $U_s(x)$ is continuous jointly in $(s,x)$ on the indicated domain.

For $0\le x\le y$, raising $x$ toward $y$ cannot decrease $f_b(x,y)$. For $x<1$, this follows from $y\sqrt{1-x^2}\ge x\sqrt{1-y^2}$ and $b\le1$, and the endpoint follows by continuity. To see that $U_s$ is nondecreasing, suppose $x'\ge x$. If $x'<U_s(x)$, then $U_s(x)$ is still feasible from $x'$. If $x'\ge U_s(x)$, then $U_s(x')\ge x'\ge U_s(x)$ since $f_b(x',x')\ge b$. Induction now shows that $g_i$ is the largest reachable amplitude at layer $i$. The terminal constraint in (2.2) proves the criterion. $\square$

![A line cuts the unit quarter circle at two points. The heavy arc between them is feasible. Its right endpoint has horizontal coordinate 24/25.](figures/one-step-feasibility.svg)

*Figure 2.* A single step in Proposition 3.2. For $b=3/4$, $x=3/5$, and $s=93/125$, the link inequality on $y^2+v^2=1$ is $y+v\ge31/25$. The line meets the quarter circle at $(7/25,24/25)$ and $(24/25,7/25)$. The largest feasible next amplitude is the horizontal coordinate of the second point, $U_s(x)=24/25$.

Proposition 3.2 gives a bisection procedure for $F_r(t)$ on the slope interval $[b/(1+b),b]$. At each midpoint $s$, the test computes $g_0,\ldots,g_{r-1}$ and retains the upper half when $g_{r-1}\ge s$ or the lower half otherwise. Convexity of (2.1) makes the feasible slopes an interval, and taking $1+1/s$ at the two positive endpoints bounds $F_r(t)$.

**Theorem 3.3 (rank one and the optimal recurrence).** At $s=s_r(b)$ the two blocks admit a simultaneous optimizer with $\operatorname{rank}A=\operatorname{rank}B=1$. Its amplitudes satisfy

$$
\begin{gathered}
 x_{-1}=-x_0,\qquad x_0=\sqrt{\frac{b-s}{1+b}},\\
 x_{i+1}=\frac{2s x_i}{b^2+(1-b^2)x_i^2}-x_{i-1}
 \quad(0\le i<r),\qquad x_{r-1}=s,\quad x_r=1.
\end{gathered} \tag{3.4}
$$

They increase strictly from $x_0$ to $x_r$. Given an optimal strict vector coloring $v\mapsto u_v\in\mathbb R^d$ at input $t$, an optimal coloring of the cone in $\mathbb R^{d+1}$ is

$$
 (i,v)\longmapsto\big((-1)^i x_i,\sqrt{1-x_i^2}\,u_v\big),\qquad
 \star\longmapsto\big((-1)^r,0\big). \tag{3.5}
$$

*Proof.* At the maximum $s<b$, the terminal greedy amplitude equals $s$. If it exceeded $s$, continuity of the finite iteration (3.3) would preserve feasibility for a slightly larger slope. No earlier amplitude can reach $s$, since its next greedy successor would be $1$, forcing the terminal amplitude to be $1$ as well. Thus setting $x_i=g_i$ for $i<r$ and $x_r=1$ gives

$$
 f_b(x_i,x_{i+1})=s\qquad(0\le i<r).
$$

For an interior link, equality follows from maximality of its successor below 1. For the final link it is just $x_{r-1}=s$. Since $f_b(x_i,x_i)\ge b>s$, each greedy step before the apex is strictly increasing. Also $x_{r-1}=s<1=x_r$.

Every link is tight, so we can take all the planar unit vectors in Lemma 2.2 to be the same vector. Each block is then the Gram matrix of vectors on a line. Explicitly, $A=\alpha\alpha^\top$ and $B=aa^\top$, with $\alpha_i=(-1)^ix_i$ and $a_i=\sqrt{1-x_i^2}$. Both vectors are nonzero because $\lvert\alpha_r\rvert=1$ and $a_0>0$. Formula (3.5) follows by taking inner products at base, interlayer, and apex edges. Its value is optimal by the two-block characterization.

To obtain the recurrence, fix $x=x_i$. A neighbor $y$ with $f_b(x,y)=s$ satisfies

$$
 [b^2+(1-b^2)x^2]y^2-2sxy+s^2-b^2(1-x^2)=0.
$$

Both adjacent amplitudes solve this quadratic. At $i=0$ the reflected predecessor $-x_0$ solves it by $-x_0^2+b(1-x_0^2)=s$. At every step the two roots are distinct by strict increase. Their sum gives (3.4). $\square$

For a weak optimal coloring of the base, the coefficients of its edge products in (3.5) are nonnegative. The same vectors therefore give a weak coloring at slope $s_r(b)$. By Theorem 2.1 it is optimal. Thus both coloring conventions have the dimension bound $d+1$.

**Corollary 3.4 (order of the input values).** The function $F_r$ is nondecreasing on $\{1\}\cup[2,\infty)$.

*Proof.* Compare base slopes $0<b\le B\le1$ at the same feasible cone slope $s$. Every link value increases or stays fixed when $b$ is replaced by $B$. The required starting amplitude increases as well, since $(b-s)/(1+b)$ is increasing in $b$. Raise all amplitudes below the new starting value to that value. The concavity argument of Section 2.5 preserves every link. Thus $s_r(b)\le s_r(B)$. Since $t\mapsto1/(t-1)$ and $s\mapsto1+1/s$ are both decreasing, $F_r$ is nondecreasing for $t\ge2$. At the remaining input $F_r(1)=2<F_r(2)$ by (3.2). This completes the proof of Theorem 1.1. $\square$

At height one the terminal condition is simply $x_0\ge s$. Using the base equation, this becomes $(1+b)s^2+s-b\le0$. The left side factors as $(s+1)((1+b)s-b)$, so $s_1(b)=b/(1+b)$ and $F_1(t)=t+1$. This agrees with adjoining one universal vertex.

## 4. The three-layer formula

For $r=3$ the program has blocks of orders four and three. Only one layer amplitude remains to be matched once the starting amplitude and the last edge to the apex are fixed. We compute how far the first step can reach and how far the last two steps require it to reach. At the optimum those two values coincide.

**Theorem 4.1.** For every real $k\ge1$, write $F_3(k+1)=k+1+h$. Then $h$ is the unique root in $0<h<\sqrt{k^2+1}-k$ of

$$
\begin{aligned}
P_k(h)={}&h^6+(4k-2)h^5+(4k^2-12k-1)h^4\\
 &-4(7k^2+k-1)h^3-(2k-1)(16k^2+10k-1)h^2\\
 &-2(2k-1)(2k+1)(2k^2-1)h+1.
\end{aligned} \tag{4.1}
$$

In particular, if $G$ has an edge and $k=\bar\vartheta(G)-1$, this root is exactly $\bar\vartheta(M_3(G))-\bar\vartheta(G)$.

*Proof.* Put $b=1/k$ and $s_0=b/\sqrt{1+b^2}$. We first find the optimal slope in $[s_0,b]$. For $s$ in this interval the forced starting amplitude $x=\sqrt{(b-s)/(1+b)}$ satisfies $x<s$, because $s_0>b/(1+b)$ and $x<s$ is equivalent to $s>b/(1+b)$. In (3.3), substitution gives

$$
 D=b-(1-b)s,\qquad D-s^2=(b-s)(1+s).
$$

Thus the largest amplitude reachable after the first step is

$$
 Y(s)=\sqrt{\frac{b-s}{1+b}}\,
       \frac{b+(1+b)s}{b-(1-b)s}. \tag{4.2}
$$

Suppose the middle-layer amplitude is $u\in[0,1]$. A second step can end at some $v\ge s$ exactly when $f_b(u,s)\ge s$. For $u<s$, necessity follows from concavity of $f_b(u,\cdot)$ between $u$ and any feasible $v\ge s$, since $f_b(u,u)\ge s$. For $u\ge s$, the step to $v=1$ is feasible, and concavity of $f_b(\cdot,s)$ between $s$ and $1$ gives $f_b(u,s)\ge s$. Sufficiency in both cases follows by choosing $v=s$. For $u<1$ we may therefore square the nonnegative sides of

$$
 b\sqrt{(1-u^2)(1-s^2)}\ge s(1-u).
$$

After canceling $1-u$, this yields

$$
 u\ge Q(s):=\frac{(1+b^2)s^2-b^2}{b^2+(1-b^2)s^2}. \tag{4.3}
$$

The endpoint $u=1$ satisfies both conditions as well.

Hence feasibility on $[s_0,b]$ is equivalent to $Y(s)\ge Q(s)$. As $s$ increases, the initial amplitude decreases, and at each fixed amplitude the permissible successors form nested, decreasing sets. Proposition 3.2 therefore makes $Y$ nonincreasing. The function $Q$ is strictly increasing, as is seen by writing $Q(s)=2s^2/[b^2+(1-b^2)s^2]-1$. At the lower endpoint, $Y(s_0)>0=Q(s_0)$. At the upper endpoint, $Y(b)=0<Q(b)=b^2/(2-b^2)$. The continuous functions cross once. Their crossing $s_*$ is feasible, and every larger slope up to $b$ is infeasible. Thus $s_*=s_3(b)$.

Set $s_*=1/(k+h)$. The interval $s_0<s_*<b$ becomes $0<h<\sqrt{k^2+1}-k$, and $Y(s_*)=Q(s_*)$ becomes

$$
 \sqrt{\frac{h}{(k+1)(k+h)}}\,
 \frac{2k+1+h}{1+h}
 = \frac{1-2kh-h^2}{2k^2+2kh+h^2-1}. \tag{4.4}
$$

Both sides and both denominators are positive on this interval. In particular, the numerator on the right is positive by the upper bound on $h$. Squaring and clearing the denominators produces the identity

$$
\begin{aligned}
 &h(2k+1+h)^2(2k^2+2kh+h^2-1)^2\\
 &\quad -(k+1)(k+h)(1+h)^2(1-2kh-h^2)^2
   =-k(k+h+1)P_k(h).
\end{aligned}
$$

The factor $-k(k+h+1)$ never vanishes here. Thus (4.1) and (4.4) have precisely the same roots on the specified interval. Uniqueness follows from the unique crossing above, and $F_3(k+1)=1+1/s_*=k+1+h$. $\square$

The root also determines an optimal coloring explicitly. Set $b=1/k$ and $s=1/(k+h)$. The increasing path from Theorem 3.3 has amplitudes

$$
 (x_0,x_1,x_2,x_3)=
 \left(\sqrt{\frac{b-s}{1+b}},\ Q(s),\ s,\ 1\right).
$$

Indeed, the first greedy step reaches $Y(s)=Q(s)$ by (4.2)–(4.3), and the last layer has amplitude $s$ by the tight apex equation. Substitution in (3.5) gives the vectors in all three layers.

**Example 4.2 (inputs two and three).** When $k=1$ the sextic factors as

$$
 P_1(h)=(1+h)^3(h^3-h^2-9h+1).
$$

With $c=1/(1+h)$ the cubic becomes $8c^3-4c^2-4c+1=0$. The identity
$\cos(7\alpha)+1=(1+\cos\alpha)(8\cos^3\alpha-4\cos^2\alpha-4\cos\alpha+1)^2$
places $c=\cos(\pi/7)$ on the required branch $1/\sqrt2<c<1$. Hence $F_3(2)=1+\sec(\pi/7)$, as also follows from $M_3(K_2)=C_7$.

For $k=2$, set $z=3+h$. Substitution in (4.1) gives the integer polynomial for the output,

$$
 R(z)=P_2(z-3)=z^6-12z^5+36z^4-8z^3-96z^2+96z+64.
$$

To isolate the admissible root, set $D=10^{19}$ and $N=30047352591985448115$. Integer evaluation gives

$$
 181<D\,R(N/D)<182,\qquad
 -31<D\,R((N+1)/D)<-30.
$$

These signs can be checked by Horner's rule using only integers. Take $(c_1,\ldots,c_6)=(-12,36,-8,-96,96,64)$. For $n=N$ and $n=N+1$, start with $H_0=1$ and set $H_j=nH_{j-1}+c_jD^j$ for $1\le j\le6$. Then $H_6=D^6R(n/D)$. Division by $D^5$ gives integer quotients $181$ and $-31$, respectively, with remainders strictly between zero and $D^5$ in both cases.

The two trial values satisfy $0<z-3<1/200$. In particular, $4(z-3)+(z-3)^2<1$, so both lie in the admissible interval of Theorem 4.1. The sign change and uniqueness on this interval give

$$
 3.0047352591985448115
 <F_3(3)<
 3.0047352591985448116. \tag{4.5}
$$

The width is exactly $1/D=10^{-19}$. For $G=K_3$ this bounds the complementary theta number of the ten-vertex graph $M_3(K_3)$. Theorem 1.1 gives the same interval for every base graph with $\bar\vartheta(G)=3$.

As an independent check on (4.5), we also solved both graph programs on the ten vertices of $M_3(K_3)$. In each convention the rational primal and dual witnesses give bounds that enclose the entire interval (4.5). Certo [8] checked the two witness matrices in each pair by exact arithmetic.

## 5. Dependence on the height

Fix the input $t$ and vary the number of layers in a single cone. Write $\Delta_r(t)=F_r(t)-t$. The endpoint $t=2$ and the interior $t>2$ have different rates of decay.

**Theorem 5.1 (height estimates).** For every positive integer $r$,

$$
  F_r(2)=1+\sec\!\left(\frac{\pi}{2r+1}\right),
  \qquad
  \Delta_r(2)\sim\frac{\pi^2}{8r^2}\quad(r\to\infty).
$$

For every real $t>2$, set

$$
  b=\frac{1}{t-1},\qquad q=t-1+\sqrt{t(t-2)},\qquad
  D=1+\frac{\sqrt{2/b}}{q-1}.
$$

Then $q>1$, and at every positive height

$$
  \frac{1}{b^2D^2}\,q^{-2r}
     \leq \Delta_r(t) \leq \frac{4(1+b)^2}{b^2}\,q^{-2r}.
$$

In particular, $\Delta_r(t)=\Theta_t(q^{-2r})$ for each fixed real $t>2$. At $t=2$ the trigonometric formula applies. If $p$ denotes either $\bar\vartheta$ or the vector chromatic number, Theorem 1.1 gives $p(M_r(G))-p(G)=\Delta_r(t)$ for every finite nonempty graph $G$ with $p(G)=t\geq2$.

*Proof.* Put $b=1/(t-1)$. Recall that $F_r(t)=1+1/s_*$, where $s_*$ is the greatest positive $s$ for which there are nonnegative unit vectors $(x_i,a_i)$ in the plane, $0\leq i\leq r$, satisfying

$$
\begin{gathered}
 x_0^2-ba_0^2=-s,\qquad (x_r,a_r)=(1,0),\\
 x_ix_{i+1}+ba_ia_{i+1}\geq s\qquad(0\leq i<r).
\end{gathered}
$$

The base equation gives $b-s=(1+b)x_0^2$.

At $t=2$ we have $b=1$. For a feasible $s>0$, put $d=\arccos s$ and write $(x_i,a_i)=(\cos\phi_i,\sin\phi_i)$ with $0\leq\phi_i\leq\pi/2$. The base equation becomes $\cos(2\phi_0)=-s$, so $2\phi_0=\pi-d$. The apex has $\phi_r=0$. Since each step has inner product $\cos(\phi_i-\phi_{i+1})\geq\cos d$, its angular length is at most $d$. Summing gives

$$
 \frac{\pi-d}{2}=\phi_0\leq rd.
$$

Consequently $s\leq\cos(\pi/(2r+1))$. Equality is attained by taking $d=\pi/(2r+1)$ and $\phi_i=(r-i)d$. These angles give the required base and apex and make every step have inner product $\cos d$. This proves the formula for $F_r(2)$. Applying it to $M_r(K_2)=C_{2r+1}$ also gives the complementary theta number of the odd cycle directly from the scalar program. As $r\to\infty$, $d\sim\pi/(2r)$, and the identity

$$
 \sec d-1=\frac{2\sin^2(d/2)}{\cos d}
$$

gives $\Delta_r(2)\sim\pi^2/(8r^2)$.

Now let $t>2$, so $0<b<1$. The number $q$ is the larger root of $b(q^2+1)=2q$. For any feasible path write $\delta=b-s$ and introduce the coordinate $z=x/(1+a)$ on the quarter circle. It ranges from $0$ to $1$, with inverse

$$
 X(z)=\frac{2z}{1+z^2},\qquad A(z)=\frac{1-z^2}{1+z^2}.
$$

For successive coordinates $u,v$, substitution and multiplication by the positive denominators give the step inequality in the form

$$
 2\bigl[b(u^2+v^2)-2uv\bigr]\leq\delta(1+u^2)(1+v^2).
 \tag{5.1}
$$

We first bound the deficit $\delta_*=b-s_*$ from above. Choose $z_i=q^{i-r}$ for $0\leq i\leq r$. The last coordinate equals $1$, as required at the apex. Since $z_{i+1}=qz_i$, the left side of (5.1) vanishes on every step. The base equation sets the trial deficit to $\delta_0=(1+b)X(q^{-r})^2$. If $b-\delta_0>0$, the trial path gives $s_*\geq b-\delta_0$. The same inequality holds when $b-\delta_0\leq0$ because $s_*>0$. Using $X(z)\leq 2z$ gives

$$
  \delta_*\leq\delta_0\leq4(1+b)q^{-2r}.
$$

For the reverse estimate, take any feasible path. Since $u,v\in[0,1]$, (5.1) implies

$$
 b(v-qu)(v-u/q)=b(u^2+v^2)-2uv\leq2\delta.
$$

If $v>qu$, then $v-u/q\geq v-qu>0$, and hence $v-qu\leq\sqrt{2\delta/b}$. Thus in all cases $z_{i+1}\leq qz_i+\sqrt{2\delta/b}$. Also $z_0\leq x_0=\sqrt{\delta/(1+b)}\leq\sqrt\delta$. Iterating to the apex gives

$$
 1=z_r
 \leq q^rz_0+\sqrt{2\delta/b}\,\frac{q^r-1}{q-1}
 \leq q^rD\sqrt\delta.
$$

In particular, $\delta_*\geq D^{-2}q^{-2r}$.

To convert the slope deficit into a difference of graph parameters, use the constant path from Section 3. It gives $b/(1+b)\le s_*\le b$. Since

$$
 \Delta_r(t)=\frac1{s_*}-\frac1b=\frac{\delta_*}{bs_*},
$$

the two deficit estimates give the claimed inequalities. $\square$

### 5.1. An open question near two

If $t=2+\varepsilon$, then $q-1=\varepsilon+\sqrt{\varepsilon(2+\varepsilon)}$. Since $q-1\sim\sqrt{2\varepsilon}$ as $\varepsilon\downarrow0$, it is natural to examine the range in which $r\sqrt{t-2}$ stays bounded. For fixed $\lambda>0$, does

$$
 \lim_{r\to\infty} r^2\left[F_r\!\left(2+\frac{\lambda}{r^2}\right)
                         -\left(2+\frac{\lambda}{r^2}\right)\right]
$$

exist, and if so, how does it depend on $\lambda$? The endpoint formula gives the value $\pi^2/8$ at $\lambda=0$. For $\lambda>0$, the constants in Theorem 5.1 depend on the varying input. Determining the limit requires an estimate uniform near two.

## Appendix A. Formal verification in Lean

Two earlier Palomar formalizations led to this problem. One treats the ordinary Mycielski construction [9], and the other treats Lovász’s orthonormal bound for Shannon capacity and its application to the pentagon [10]. The present development defines the generalized cone in `Lift.lean`. For the base graph it imports the trace-one theta program and its duality results from Jinshan Mu’s LovaszTheta library [11].

The proofs were checked with Lean 4.36.0 and mathlib. For finite nonempty graphs, the declarations `theta_eq_coneTransform` and `vectorChromatic_eq_coneTransform` prove the two identities in Theorem 1.1 for the trace-one definition of complementary theta and the Gram matrix definition of the vector chromatic number. For real inputs $t\ge2$, the development proves attainment of the scalar optimum, a strict increase over the base value, and monotonicity of the transform. The edgeless case supplies $F_r(1)=2$. The theorem `exists_rank_one_optimum` gives one optimizer with both blocks of rank one. The strict and weak lifts in (3.5) are checked separately.

At height three, `existsUnique_admissible_sextic` proves existence and uniqueness of the root on the interval in Theorem 4.1, and `coneTransform_three_of_root` identifies the output for every real $t\ge2$. The declaration `theta_three_at_three` proves (4.5) for every graph with complementary theta number three. The formalization also proves the endpoint formula and both height estimates in Theorem 5.1. The accompanying source archive contains the full development and its declaration index, `Audit.lean`. The index explicitly includes `coneTransform_at_two`. The source revision for this edition is `8a781faccbf49f186f996f22ce3df9a9ab4b7ab3`. The [formal companion](https://github.com/jtraverso/generalized-mycielski-theta/blob/main/preprints/MYCIELSKI/05_formalization/companion_en.pdf) identifies the modules and gives reproduction instructions.

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo and Benjamín for their love, patience and support.

## Use of artificial intelligence and computational tools

ChatGPT/Codex (OpenAI) assisted with the development and checking of the arguments, the Lean formalization, and the preparation of this manuscript. Lean and mathlib were used to verify the results listed in Appendix A. Python was used for exact arithmetic, including the identity and root isolation in Example 4.2. CVXPY supplied numerical solutions to the graph and layer programs. To check the rational lower and upper bounds for the graph programs, we used Certo 0.40.0, the author's certificate verifier [8]. Certo checked positive semidefiniteness of the two rational witness matrices for each bound pair and replayed the polynomial sign certificates for Example 4.2. The author remains responsible for the arguments, citations, code and presentation.

## References

[1] B. Csonka and G. Simonyi. Shannon capacity, Lovász theta number and the Mycielski construction. *IEEE Transactions on Information Theory* **70** (2024), 7632–7646. [DOI](https://doi.org/10.1109/TIT.2024.3394775)

[2] C. Tardif. Fractional chromatic numbers of cones over graphs. *Journal of Graph Theory* **38** (2001), 87–94. [DOI](https://doi.org/10.1002/jgt.1025)

[3] B. Csonka. The fractional Haemers bound of the Mycielski construction. *IEEE Transactions on Information Theory* **72** (2026), 7208–7220. [DOI](https://doi.org/10.1109/TIT.2026.3716065) · [arXiv](https://arxiv.org/abs/2507.09811)

[4] L. Lovász. On the Shannon capacity of a graph. *IEEE Transactions on Information Theory* **25** (1979), 1–7. [DOI](https://doi.org/10.1109/TIT.1979.1055985)

[5] D. Karger, R. Motwani, and M. Sudan. Approximate graph coloring by semidefinite programming. *Journal of the ACM* **45** (1998), 246–265. [DOI](https://doi.org/10.1145/274787.274791) · [Author version](https://arxiv.org/abs/cs/9812008)

[6] T. Cubitt, L. Mančinska, D. Roberson, S. Severini, D. Stahlke, and A. Winter. Bounds on entanglement-assisted source-channel coding via the Lovász theta number and its variants. *IEEE Transactions on Information Theory* **60** (2014), 7330–7344. [DOI](https://doi.org/10.1109/TIT.2014.2349502)

[7] C. Godsil, D. E. Roberson, B. Rooney, R. Šámal, and A. Varvitsiotis. Vector coloring the categorical product of graphs. *Mathematical Programming* **182** (2020), 275–314. [DOI](https://doi.org/10.1007/s10107-019-01393-0)

[8] J. P. Traverso Gianini. *Certo* (certo-math), version 0.40.0. Software, 2026. [Source](https://github.com/jtraverso/certo-math/tree/df0ec25178a6a5fd4a26a815d05042503820aa54) · [PyPI](https://pypi.org/project/certo-math/0.40.0/)

[9] J. P. Traverso Gianini. *Graphs of large girth and large chromatic number: Erdős, Mycielski, and the fractional chromatic number of Mycielski graphs*. Palomar Registry, entry PALOMAR-2026-10-17-000009, version 2. [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-17-000009&version=2)

[10] J. P. Traverso Gianini. *Lovász’s bound on the Shannon capacity*. Palomar Registry, entry PALOMAR-2026-10-21-000003, version 1. [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-21-000003&version=1)

[11] J. Mu. *LovaszTheta*. Lean library, revision `37019ec`. [GitHub](https://github.com/jinshanmu/LovaszTheta/tree/37019ecfa2c34ce22c8a9fe9f54e97efb01c71df)

[12] J. Mycielski. Sur le coloriage des graphs. *Colloquium Mathematicum* **3** (1955), 161–162. [10.4064/cm-3-2-161-162](https://doi.org/10.4064/cm-3-2-161-162)
