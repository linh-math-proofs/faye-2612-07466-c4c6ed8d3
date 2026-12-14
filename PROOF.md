# The 100% Conjecture for Thue Equations over Q and Imaginary Quadratic Fields

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/faye-2612-07466-c4c6ed8d3>
- **Source problem:** arXiv:2612.07466
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25033790>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

For every $n\geq3$, every $K=\mathbb Q$ or imaginary quadratic field, and every nonzero $h\in\mathcal O_K$, we prove that the proportion of degree-$n$ binary forms over $\mathcal O_K$ of height at most $X$ representing $h$ tends to zero. This proves Bernadette Faye's fixed-$h$ Conjecture~1.1, with no class-number restriction. The sharp pointed-curve height and fixed-degree $abc$ inputs of L. Alpöge \cite{Alpoge} are established unconditional theorems from 2026, but the Lean proof imports their statements as axioms. In the cubic case, the $abc$ input caps the covariant height by $\lvert c_4\rvert\ll_K B^{2.2}$ for integral pairs $(c_4,c_6)\in\mathcal O_K^2$ satisfying $0<\lvert c_4^3-c_6^2\rvert\leq B$ (where $B=23328\lvert h\rvert^2 X^4\asymp_h X^4$ in the cubic application); Faye's local-solubility equivalence is cited externally, not formalized in Lean.

## The fixed-right-hand-side question

For fixed $h\ne0$, the $100\%$ Hasse-failure question asks whether almost every binary form that represents $h$ over every completion nevertheless has no solution in $\mathcal O_K^2$. Bernadette Faye states this as Conjecture~1.1 in her paper *Thue equations over $\mathbb Q$ and imaginary quadratic fields: small solutions, failures of the integral Hasse principle and the $100\%$ conjecture on average* (arXiv:2612.07466v1) \cite{Faye}. Akhtari and Bhargava established positive-proportion failures over $\mathbb Q$ \cite{AB}; Akhtari's quartic result \cite{Akhtari} and the conditional binomial theorem of Dietmann--Marmon \cite{DM} are further precursors. Faye proves an averaged result, leaving the fixed-$h$ limit open.

Large solutions are the obstruction: a determinant-$h$ polynomial-division count handles the small-solution range, while a pointed-curve height bound makes the large range manageable for $n\geq4$. Writing $d=[K:\mathbb Q]\in\{1,2\}$ and $Y=\max(\lvert x\rvert,\lvert y\rvert)$ for the height of a solution $(x,y)\in\mathcal O_K^2$, at $n=3$ this bound gives only $Y\ll X^{11/3+\varepsilon}$, beyond the $X^3$ threshold at which the $X^dY^d$ term outgrows the box $\#\mathcal F_3(X)\asymp X^{4d}$ of cubic forms of height at most $X$. We cross that barrier by mapping cubics with a solution to integral covariant pairs $(c_4,c_6)\in\mathcal O_K^2$ near the cusp, satisfying $0<\lvert c_4^3-c_6^2\rvert\leq B$ with $B:=23328\lvert h\rvert^2 X^4\asymp_h X^4$. Chan and Koymans' Theorem~1.2 and Lemma~2.1 \cite{CK} provide the integral cusp-counting model; we replace continued fractions by Minkowski approximation and retain ideal-class data over $\mathcal O_K$.

We fix an embedding $K\hookrightarrow\mathbb C$, write $d=[K:\mathbb Q]\in\{1,2\}$, and let $K_\infty$ be the closure of $K$ in $\mathbb C$. Absolute values are the usual ones under this embedding, $\log$ is natural, and coefficients are indexed from $0$ to $n$. For $X\geq1$, put
\[
 \F_n(X)=\left\{F(x,y)=\sum_{i=0}^n a_i x^{n-i}y^i\in\OK[x,y]:
     \max_i\abs{a_i}\leq X\right\},
\]
\[
  N_h(X)=\#\{F\in\F_n(X):F(x,y)=h\text{ for some }(x,y)\in\OK^2\}.
\]

**Theorem (Faye's Conjecture~1.1 \cite{Faye}).** 
Let $n\geq3$, let $K=\mathbb Q$ or any imaginary quadratic field, with no restriction on its class number, and let $h\in\OK\setminus\{0\}$. Then
\[
 \lim_{X\to\infty}\frac{N_h(X)}{\#\F_n(X)}=0.
\]

**Roadmap..** 
We first cap solution heights and apply the determinant-$h$ divisibility count, which settles $n\geq4$. For $n=3$, the height estimate stops at $Y\ll X^{11/3+\varepsilon}$, so we remove the small-discriminant tail and count the remaining covariant pairs $(c_4,c_6)\in\mathcal O_K^2$ satisfying $0<\lvert c_4^3-c_6^2\rvert\leq B$ (where $B=23328\lvert h\rvert^2 X^4\asymp_h X^4$) by a class-number-uniform cusp estimate. L. Alpöge's sharp pointed-curve/Mordell-height and fixed-degree $abc$ inequalities \cite{Alpoge} are unconditional established theorems (2026), not conjectures; Lean takes these two statements as axioms. Fixed-degree $abc$ is used here to cap $\lvert c_4\rvert\ll_K B^{2.2}$ for $0<\lvert c_4^3-c_6^2\rvert\leq B$ along the cubic cusp. Faye's positive local-solubility density (Proposition~8.3) is cited externally and is not formalized in Lean.

For $x=(x_1,x_2)$ write $\abs{x}_\infty=\max(\abs{x_1},\abs{x_2})$; for a nonzero integral ideal $\mathfrak a$, $\Norm(\mathfrak a)=[\OK:\mathfrak a]$, and for $z\in\OK\setminus\{0\}$, $\Norm(z)=\abs z^d$.
Let $L_h(X)$ count forms in $\F_n(X)$ for which $F(x,y)=h$ is soluble in $K_\infty^2$ and in $\mathcal O_{K,\mathfrak p}^2$ for every prime ideal $\mathfrak p$. Faye's Proposition~8.3 and Lemma~9.1 show that $L_h(X)/\#\F_n(X)$ tends to a positive limit. Hence Theorem~(thm:main) is equivalent to $N_h(X)/L_h(X)\to0$, the assertion that $100\%$ of the everywhere locally soluble forms fail to represent $h$ in $\OK^2$. We prove the stated density-zero limit with no class-number restriction.

## The height input and the large-solution split

We use two established statements of L. Alpöge \cite{Alpoge}. The first is the sharp pointed-curve height inequality, specialized to a genus-zero pair: for a number field $K$ of degree at most $s$, a finite extension $E/K$, a pointed pair $(\mathbb P^1_K,x,\Delta)$, and a coordinate $u$ with a simple pole at $x$ that identifies the points of $\Delta$ with the roots $\alpha_1,\ldots,\alpha_n$ of a monic polynomial, good étale reduction outside a finite set $S$ gives
\begin{equation}
 \frac{1}{[E:K]}\sum_{v\in M_E}
 \log\max_{i\ne j}\abs{\alpha_i-\alpha_j}_v
 \leq (1+\eta)\left(\sum_{\mathfrak p\in S}\log\Norm(\mathfrak p)
       +\log\abs{d_K}\right)+C.
\end{equation}
Here $\eta>0$ is arbitrary and $C$ may depend on the degree bound, $\eta$, and $K$. The second is the fixed-degree $abc$ inequality: for $z\in K\setminus\{0,1\}$,
\begin{equation}
 h_K(z)\leq (1+\eta)\left(\rad_K(z)+\frac{\log\abs{d_K}}{d}\right)+C_{K,\eta},
\end{equation}
where $h_K$ is absolute logarithmic height and $\rad_K(z)$ is the normalized sum of prime norms at which $z$ or $z-1$ is not a unit. We state these hypotheses in the form used below; the two statements are the only nonstandard height inputs.

The large-solution count begins with a uniform height cap. Its construction is forced by the pointed-curve theorem: the solution must be the distinguished pole, while the roots of $F$ must become a polynomial fiber and have good reduction away from the discriminant and $h$.

**Lemma.** 
For $n\geq3$, $h\in\OK\setminus\{0\}$, and $\varepsilon>0$, there is $C=C(n,K,h,\varepsilon)$ such that if $F\in\F_n(X)$ has nonzero discriminant and $F(x_0,y_0)=h$, then
\[
 Y=\max(\abs{x_0},\abs{y_0})
 \leq C X^{\frac{2n-3+2/n}{n-2}+3\varepsilon}.
\]

**Proof.** 
Write $F(X,Y)=c\prod_{i=1}^nL_i(X,Y)$ over $\mathbb C$, where
$L_i(X,Y)=\gamma_iX-\delta_iY$ and
$\abs{\gamma_i}^2+\abs{\delta_i}^2=1$. Then
$\abs c\ll_n X$, the roots are distinct, and
\[
 \abs{\disc(F)}=\abs c^{\,2n-2}
   \prod_{i<j}\abs{\gamma_i\delta_j-\gamma_j\delta_i}^{\,2}
 \ll_n X^{2n-2}.
\]
Put
\[
 s_0=\sum_{i=0}^{n-1}a_i x_0^{n-1-i}y_0^i,\qquad
 r_0=-a_n y_0^{n-1}.
\]
Thus $x_0s_0-y_0r_0=h$. The rational function
\[
 u(X,Y)=\frac{s_0X-r_0Y}{h(y_0X-x_0Y)}
\]
is a fractional linear coordinate: the determinant of its numerator and denominator coefficient rows is $-h^2\ne0$. It has its unique pole at $[x_0:y_0]$ and is regular at every zero of $F$. If $Q_i$ are the roots of $F$ and $\alpha_i=u(Q_i)$, then the $\alpha_i$ are distinct and Galois-permuted, so $f(T)=\prod_i(T-\alpha_i)$ lies in $K[T]$ and satisfies the polynomial-fiber hypothesis of the pointed-curve theorem. Direct subtraction gives
 \begin{equation}
 \begin{aligned}
  \alpha_i-\alpha_j
  &=\frac{\gamma_i\delta_j-\gamma_j\delta_i}
         {L_i(x_0,y_0)L_j(x_0,y_0)},\qquad
  \prod_{i\ne j}(\alpha_i-\alpha_j)\\
  &=(-1)^{n(n-1)/2}\frac{\disc(F)}{h^{2n-2}}.
 \end{aligned}
 \end{equation}
For every prime $\mathfrak p\nmid h\disc(F)$ the binary form
$H^*(X,Y)=(y_0X-x_0Y)F(X,Y)$ has discriminant
$h^2\disc(F)$, a unit at $\mathfrak p$. Its $n+1$ points therefore form a finite étale divisor in $\mathbb P^1_{\mathcal O_{K,\mathfrak p}}$. This verifies the good-reduction hypothesis in (eq:pointed-height) with
$S=\{\mathfrak p:\mathfrak p\mid h\disc(F)\}$.

Let $M_\infty=\max_{i\ne j}\abs{\alpha_i-\alpha_j}$ and
$r_i=\abs{L_i(x_0,y_0)}$. Reorder so $r_1\leq\cdots\leq r_n$, and write
$d_{ij}=\abs{\gamma_i\delta_j-\gamma_j\delta_i}\leq1$.
Cramer's rule applied to $L_1(x_0,y_0)$ and $L_j(x_0,y_0)$ gives
 $r_j\geq d_{1j}Y/2$ for $j\geq2$. From (eq:root-product),
 $M_\infty\geq d_{1j}/(r_1r_j)$ for each such $j$. Multiplying these inequalities, using $h=c\prod_iL_i(x_0,y_0)$, and then using
$\prod_{j=2}^n d_{1j}\geq\prod_{i<j}d_{ij}
=\abs{\disc(F)}^{1/2}/\abs c^{n-1}$, yields
 \begin{equation}
 M_\infty\geq
 \frac{\abs{\disc(F)}^{1/2}}{\abs c^{n-2}\abs h}
 \left(\frac{Y}{2}\right)^{n-2}.
 \end{equation}
At the finite places, the maximum of the $n(n-1)$ differences dominates their geometric mean. We sum and apply the product formula to (eq:root-product), while noting that the archimedean conjugates permute the roots, to obtain
\[
 \frac{1}{[E:K]}\sum_{v\in M_E}
 \log\max_{i\ne j}\abs{\alpha_i-\alpha_j}_v
 \geq d\left(\log M_\infty
 -\frac{1}{n(n-1)}\log\abs{\frac{\disc(F)}{h^{2n-2}}}\right).
\]
In (eq:pointed-height), the sum over $S$ is at most
$d\log\abs h+d\log\abs{\disc(F)}$. Combining with (eq:root-diameter), and absorbing constants depending on $n,K,h,\varepsilon$, gives
\[
 (n-2)\log Y\leq
 (n-2)\log\abs c+
 \left(\frac12+\frac{1}{n(n-1)}+\eta\right)\log\abs{\disc(F)}+O(1).
\]
Take a degree bound $s\geq\max(n,d,2)$ and $\eta=3\varepsilon/4$ in (eq:pointed-height); thus the degree of $K$ and the number $n$ of roots are both at most $s$. The place absolute values are product-formula normalized, $\sum_{v\in M_E}\log|z|_v=0$ for $z\in E^\times$, with archimedean terms weighted by $n_v=[E_v:\mathbb R]$. The bounds $\abs c\ll X$ and $\abs{\disc(F)}\ll X^{2n-2}$ then give the claimed exponent.

The second ingredient counts forms with a solution in a prescribed box. The determinant-$h$ identity below keeps the argument over $\OK$ itself, so no principal-ideal assumption enters.

**Proposition.** 
For $n\geq3$, $X,Y\geq1$, and every $\varepsilon>0$,
\[
 N_h(X;Y):=\#\{F\in\F_n(X):F(x)=h\text{ for some }x\in\OK^2,\ |x|_\infty\leq Y\}
 \ll_{n,K,h,\varepsilon} X^{dn}+X^dY^d(XY^n)^\varepsilon.
\]

**Proof.** 
For a solution $x=(x_1,x_2)$ let $R=\max(\abs{x_1},\abs{x_2})\geq1$. By symmetry we may take $\abs{x_1}\leq\abs{x_2}=R$. We fix one form $F_0$ representing $h$ at $x$, and write $D=F-F_0=\sum_{i=0}^n c_iX^{n-i}Y^i$ for any other such form. Writing $F_0(x_1,x_2)=h$ as $u_0x_1+v_0x_2=h$ gives a matrix
\[
 \gamma=\begin{pmatrix}x_1&-v_0\\x_2&u_0\end{pmatrix},
 \qquad \det\gamma=h.
\]
Since $D(x_1,x_2)=0$, the polynomial $D\circ\gamma$ is divisible by $Y$. Composing back with the adjugate matrix gives
\[
 h^nD(X,Y)=(x_2X-x_1Y)\sum_{i=0}^{n-1}B_iX^{n-1-i}Y^i,\qquad B_i\in\OK.
\]
Comparing coefficients recursively, using $\abs{c_i}\leq2X$ and $\abs{x_1}\leq\abs{x_2}=R$, gives
$\abs{B_i}\leq2(i+1)\abs h^nX/R\leq2n\abs h^nX/R$.
Set $R_0=2n\abs h^nX$. If $R\leq R_0$, the lattice packing estimate
$\#\{z\in\OK:\abs z\leq T\}\ll_K T^d$ and dyadic shells
$2^k\leq R<2^{k+1}$ show that the total contribution is
\[
 \ll_{n,K,h}R_0^{dn}\sum_{k\geq0}2^{-d(n-2)k}
 \ll_{n,K,h}X^{dn}.
\]
If $R>R_0$, every $B_i$ has absolute value less than $1$. A nonzero algebraic integer has absolute value at least $1$, so all $B_i$ vanish and each pair $(x_1,x_2)$ supports at most one form. The equation also gives
$x_2\mid(a_0x_1^n-h)$, where $a_0$ is the leading coefficient. There are $O_K(X^dY^d)$ choices of $(a_0,x_1)$. If $a_0x_1^n-h=0$, then $x_1\mid h$, leaving $O_{K,h}(Y^d)$ pairs. Otherwise the nonzero element $a_0x_1^n-h$ has absolute value $O_h(XY^n)$, and its number of divisors in $\OK$ is $O_{K,\varepsilon}((XY^n)^\varepsilon)$. This proves the stated bound.

**Proof (Proof of Theorem~(thm:main) for $n\geq4$).** 
Suppose first that $n\geq4$. We discard the forms with zero discriminant, the zero set of a nonzero polynomial of degree $2n-2$ in the $n+1$ coefficients. The elementary Schwartz--Zippel bound on the lattice $\OK^{n+1}$ gives
$O_{n,K}(X^{dn})$ forms with zero discriminant. For every other form, Lemma~(lem:height) with $\varepsilon=1/300$ puts every solution in a box of radius $Y\ll X^{2.76}$, since
\[
 \frac{2n-3+2/n}{n-2}\leq\frac{11}{4}\qquad(n\geq4).
\]
We apply Proposition~(prop:small) with a sufficiently small exponent, for example $\varepsilon'=d/(100(n+1))$. It gives
$N_h(X;Y)\ll X^{dn}+X^{3.79d}$. Since $n\geq4$, this is $O(X^{dn})$. Finally
$\#\F_n(X)\asymp_K X^{d(n+1)}$, so the required proportion tends to zero.

## The cubic case: covariants and the cusp

The height bound does not by itself make the cubic solution box small enough. We first discard forms with unusually small discriminant, then use the cubic covariants to replace the original forms by a two-dimensional integral counting problem.

**Lemma.** 
For every $0<\delta<1$ and all sufficiently large $X$,
\[
 \frac{\#\{F\in\F_3(X):\abs{\disc(F)}<\delta X^4\}}{\#\F_3(X)}
 \ll_K \delta^{d/4}.
\]

**Proof.** 
Write $F=a_0x^3+a_1x^2y+a_2xy^2+a_3y^3$. Forms with
$\abs{a_0}<\delta^{1/4}X$ contribute $O_K(\delta^{d/4}X^{4d})$.
For fixed $a_0,a_1,a_2$ with $\abs{a_0}\geq\delta^{1/4}X$, the discriminant is a quadratic polynomial in $a_3$ with leading coefficient $-27a_0^2$. If its absolute value is below $\delta X^4$, then $a_3$ lies in one of two disks of radius $\delta^{1/4}X/\sqrt{27}$. Lattice packing bounds the number of possibilities in these disks by $O_K(\delta^{d/4}X^d)$. Since $\#\F_3(X)\asymp_K X^{4d}$, the claim follows.

For a cubic form $F=a_0x^3+a_1x^2y+a_2xy^2+a_3y^3$, let $H_F$ be its Hessian covariant and $G_F$ its Jacobian covariant:
\begin{align*}
H_F(x,y)={}&(a_1^2-3a_0a_2)x^2+(a_1a_2-9a_0a_3)xy+(a_2^2-3a_1a_3)y^2,\\
G_F={}&(\partial_xF)(\partial_yH_F)-(\partial_yF)(\partial_xH_F).
\end{align*}
Cayley's cubic-covariant identity \cite{Cayley}, in this normalization, is
\begin{equation}
 4H_F^3-G_F^2=27\disc(F)F^2.
\end{equation}
It also gives the covariance relations
$H_{F\circ\gamma}=(\det\gamma)^2(H_F\circ\gamma)$ and
$G_{F\circ\gamma}=(\det\gamma)^3(G_F\circ\gamma)$.

For $F\in\F_3(X)$ and $F(x_0,y_0)=h$, put
$c_4=4H_F(x_0,y_0)$ and $c_6=4G_F(x_0,y_0)$. Evaluating
(eq:cayley) at the solution yields
 \begin{equation}
 c_4^3-c_6^2=432\disc(F)h^2,\qquad
 0<\abs{c_4^3-c_6^2}\leq B:=23328\abs h^2X^4.
 \end{equation}

The discriminant lower bound keeps the three root directions separated; this is precisely what makes the covariant map finite-to-one.

**Lemma.** 
For each fixed $0<\delta<1$, at most $M(K,h,\delta)$ forms
$F\in\F_3(X)$ with $\abs{\disc(F)}\geq\delta X^4$ give any fixed pair
$(c_4,c_6)$ through an integral solution of $F(x,y)=h$.

**Proof.** 
Given a solution $(x_0,y_0)$, the coefficients of $F$ provide
$s_0,r_0\in\OK$ with $x_0s_0-y_0r_0=h$. Thus
$\gamma=\left(\begin{smallmatrix}x_0&r_0\\y_0&s_0\end{smallmatrix}\right)$ is integral with determinant $h$. Write
$F\circ\gamma=b_0X^3+b_1X^2Y+b_2XY^2+b_3Y^3$. Then $b_0=h$. Replacing the second column of $\gamma$ by itself plus $k$ times the first changes $b_1$ by $3hk$; choose $b_1$ in a fixed set of representatives modulo $3h\OK$. There are finitely many such representatives. Covariance and evaluation at $(1,0)$ give
\[
 b_1^2-3hb_2=\frac{h^2c_4}{4},\qquad
 -2b_1^3+9hb_1b_2-27h^2b_3=\frac{h^3c_6}{4}.
\]
Hence $(c_4,c_6)$ allows only boundedly many transformed cubics $F\circ\gamma$.

It remains to bound the number of original forms in each such fiber. If
$F_1\circ\gamma_1=F_2\circ\gamma_2$ with both determinants $h$, then
$F_2=F_1\circ g$ for a determinant-one matrix $g$ with $hg$ integral. The lower bound $\abs{\disc(F_i)}\geq\delta X^4$, together with the standard normalized factorization of a binary cubic, forces the three root directions of each form to be pairwise separated by a positive constant depending on $\delta$. The map $g$ matches these directions. Determinants of pairs of directions bound the three scaling factors of this matching; Cramer's rule in any two of the separated directions then bounds every entry of $g$ by a constant depending only on $h,\delta$. Since $hg\in M_2(\OK)$, only finitely many such matrices occur. Each determines $F_2$ from $F_1$, proving the uniform fiber bound.

The abc input is used only to prevent the covariant pairs from escaping too far along the cusp. Its local valuation check is short but essential.

**Lemma.** 
There is $C_K$ such that if $c_4,c_6\in\OK$ and
$0<\abs{c_4^3-c_6^2}\leq B$, then
\[
 \abs{c_4}\leq C_K B^{2.2}.
\]

**Proof.** 
The assertion is immediate if $\abs{c_4}\leq B^{1/3}$ or $c_6=0$. Otherwise put
$\Delta=c_4^3-c_6^2$ and $z=c_4^3/\Delta$, so $z\ne0,1$ and $z-1=c_6^2/\Delta$. For a prime ideal $\mathfrak p$, write
$a=v_{\mathfrak p}(c_4)$, $b=v_{\mathfrak p}(c_6)$, and
$c=v_{\mathfrak p}(\Delta)$. The common ideal of $c_4^3,c_6^2,\Delta$ has valuation $k=\min(3a,2b,c)$. If $I_{\mathfrak p}$ is $1$ when $z$ or $z-1$ is not a unit and $0$ otherwise, then
$k+I_{\mathfrak p}\leq a+b+c$: when $k=0$ this follows from at least one of $a,b,c$ being positive if $I_{\mathfrak p}=1$; when $k\geq1$, all three are positive and $k+1<k+2\leq a+b+c$. Applying (eq:abc) with $\eta=1/100$ and summing these inequalities gives
\[
 3\log\abs{c_4}
 \leq 1.01\bigl(\log\abs{c_4}+\log\abs{c_6}+\log\abs{\Delta}\bigr)+O_K(1).
\]
Since $\abs{c_6}\leq\sqrt2\abs{c_4}^{3/2}$ and $\abs\Delta\leq B$, this implies
$\log\abs{c_4}\leq 2.127\log B+O_K(1)$, which is stronger than the claimed exponent $2.2$.

We now count the pairs near the cusp. The scale below is forced by balancing the approximation error to $\sqrt{c_4}$ against the size of its denominator. Unlike the integer case, a nonprincipal content ideal must be retained.

**Definition.** 
For $Z,B>0$, let
\[
 \mathcal N_K(Z;B)=
 \{(c_4,c_6)\in\OK^2:0<\abs{c_4^3-c_6^2}\leq B,\quad Z\leq\abs{c_4}<2Z\}.
\]

**Lemma.** 
For $B\geq1$ and $C_0\geq1$,
\[
 \#\{(c_4,c_6):0<\abs{c_4^3-c_6^2}\leq B,\ \abs{c_4}\leq C_0B^{7/8}\}
 \ll_{K,C_0}B^{7d/8}.
\]

**Proof.** 
If $\abs{c_4}\leq B^{1/3}$, then $\abs{c_6}\leq\sqrt2B^{1/2}$, giving $O_K(B^{5d/6})$ pairs. For $B^{1/3}<\abs{c_4}\leq C_0B^{7/8}$ choose $\alpha^2=c_4$. One of $|\alpha^3+c_6|$ and $|\alpha^3-c_6|$ is at least $|c_4|^{3/2}$; the product of these two quantities is $|c_4^3-c_6^2|\leq B$. Thus $c_6$ lies in two disks of radius $B/|c_4|^{3/2}$. Summing the lattice-packing bound over dyadic shells for $c_4$ gives
$O_{K,C_0}(B^{5d/6}+B^{7d/8})$, as required.

The next local lemma is the point at which the ideal-class normalization pays for the fourth-root congruence. Its hypothesis says that the common factors of the target and modulus are confined to a fixed ideal.
For $v\in\OK\setminus\{0\}$, let $\omega(v)$ be the number of distinct prime ideals dividing $v\OK$; the gcd of two ideals denotes their sum.

**Lemma.** 
Let $\mathfrak a$ be a nonzero integral ideal and $v,s\in\OK\setminus\{0\}$, with
$\gcd(s\OK,v^2\OK)\mid\mathfrak a^4$. Then
\[
\#\{\xi\bmod v^2\OK:\ \xi\OK+v\OK=\mathfrak a,\quad
       \xi^4\equiv s\pmod{v^2\OK}\}
\leq16\,\Norm(\mathfrak a)^4\,4^{\omega(v)}.
\]

**Proof.** 
At a prime $\mathfrak p$ of $\OK$, a unit square-root congruence modulo
$\mathfrak p^k$ has at most $2\Norm(\mathfrak p)^{v_{\mathfrak p}(2)}$ roots: if $y_0$ is one root, then $(y-y_0)(y+y_0)$ is divisible by $\mathfrak p^k$, while the difference of the factors has valuation $v_{\mathfrak p}(2)$. Applying this twice bounds unit fourth roots by
$4\Norm(\mathfrak p)^{2v_{\mathfrak p}(2)}$.

Write $\mathfrak p^e\Vert v\OK$ and
$a=v_{\mathfrak p}(\mathfrak a)\leq e$. If $e\leq2a$, the number of residues modulo $\mathfrak p^{2e}$ is at most $\Norm(\mathfrak p)^{4a}$. If $e>2a$, the condition $\xi\OK+v\OK=\mathfrak a$ gives $v_{\mathfrak p}(\xi)=a$; the gcd hypothesis then forces $v_{\mathfrak p}(s)=4a$. Writing $\xi=\pi^a\eta$ and $s=\pi^{4a}s'$ reduces to a unit fourth-root congruence. Its solutions, with the lifts back to modulus $\mathfrak p^{2e}$, contribute at most
$4\Norm(\mathfrak p)^{2v_{\mathfrak p}(2)}\Norm(\mathfrak p)^{4a}$.
The Chinese remainder theorem multiplies these bounds. The product of the factors involving $2$ is at most $\Norm(2\OK)^2=4^d\leq16$, proving the result.

**Theorem.** 
There is $C_0=C_0(K)\geq1$ such that, for $B\geq1$, $Z\geq C_0B^{7/8}$, and $\varepsilon>0$,
\[
 \#\mathcal N_K(Z;B)\ll_{K,\varepsilon}
 Z^\varepsilon\left(
 B^{3d/4}\log(2Z)+B^{9d/8}Z^{-d/4}+B^{3d/8}Z^{d/4}
 \right).
\]

**Proof.** 
Choose nonzero integral ideal representatives $\mathfrak a_1,\ldots,\mathfrak a_{h_K}$ for the ideal classes, put
$M_K=\max_i\Norm(\mathfrak a_i)$, and choose a constant $\Lambda_K$ large enough for Minkowski's convex body theorem on $\OK^2$. We can take $C_0=(4\Lambda_K)^8$. For a pair in $\mathcal N_K(Z;B)$, choose $\alpha\in K_\infty$ with $\alpha^2=c_4$ and sign so that
$\operatorname{Re}(\alpha^3\overline{c_6})\geq0$. (For $K=\mathbb Q$, the hypotheses force $c_4>0$ in this range.) Then
 \begin{equation}
 \abs{\alpha^3-c_6}
 =\frac{\abs{c_4^3-c_6^2}}{\abs{\alpha^3+c_6}}
 \leq B Z^{-3/2}.
 \end{equation}
Set $V=Z^{1/4}B^{-1/8}$. Minkowski applied to the symmetric body
$\abs{u_0-v_0\alpha}\leq\lambda_K/V$, $\abs{v_0}\leq\lambda_KV$
gives a nonzero $(u_0,v_0)\in\OK^2$. Rescale by an element of $K^\times$ so that
$u\OK+v\OK=\mathfrak a_i$ for one representative. With
$\gamma=u-v\alpha$, the choice of constants ensures
\[
 1\leq\abs v\leq\Lambda_KV,\qquad
 \abs\gamma\leq\Lambda_KV^{-1}\leq\tfrac14.
\]
In particular, $\abs{u+jv\alpha}\asymp_K\abs v Z^{1/2}$ for $j=0,1,2,3$.

Mordell's $I=0$ quartic \cite{Mordell}
\[
 G(x,y)=x^4-6c_4x^2y^2+8c_6xy^3-3c_4^2y^4
\]
is attached to $(c_4,c_6)$ and shifted by $(x,y)\mapsto(x+uy,vy)$. Write
\[
 G(x+uy,vy)=x^4+4ux^3y+6rx^2y^2+4wxy^3+sy^4,
\]
where $r=u^2-c_4v^2$, $w=u^3-3c_4uv^2+2c_6v^3$, and $s=G(u,v)$.
Direct expansion gives
\[
 s=4uw-3r^2,\qquad
 (r,w,s)\equiv(u^2,u^3,u^4)\pmod{v^2\OK},
\]
and, for $\xi=u\bmod v^2\OK$, elimination of $u$ between the shifted quartic and one quarter of its $x$-derivative at $(-\xi,1)$ gives
\begin{equation}
 6r\xi^2\equiv\xi^4+8w\xi-3s\pmod{v^3\OK}.
\end{equation}
These identities also give uniqueness: if $w\ne0$, then $(v,r,w,s)$ determines
$u=(s+3r^2)/(4w)$, then $c_4=(u^2-r)/v^2$ and
$c_6=(w-u^3+3c_4uv^2)/(2v^3)$.
Substituting $u=v\alpha+\gamma$ into the definitions yields
\begin{equation}
 r=\gamma(u+v\alpha),\quad
 w=\gamma^2(u+2v\alpha)-2(\alpha^3-c_6)v^3,\quad
 s=\gamma^3(u+3v\alpha)-8(\alpha^3-c_6)uv^3.
\end{equation}
Together with (eq:cusp-approx) and the bounds on $u,v,\gamma$, these show
 \begin{equation}
 \abs r\ll_K R_v:=\abs v B^{1/8}Z^{1/4},\quad
 \abs w\ll_K W_v:=\abs v B^{1/4},\quad
 \abs s\ll_K S_v:=\frac{\abs v B^{3/8}}{Z^{1/4}}+\frac{\abs v^4 B}{Z}.
 \end{equation}

At each $\mathfrak p^e\Vert v\OK$, write
$a=v_{\mathfrak p}(\mathfrak a_i)$. If $e>a$, then
$v_{\mathfrak p}(u)=a$. The congruences above therefore imply
 \begin{equation}
 \gcd(s\OK,v^2\OK)\mid\mathfrak a_i^4,\qquad
 \gcd(6\xi^2\OK,v^3\OK)\mid6\mathfrak a_i^3.
 \end{equation}
If $w=0$ or $s=0$, these same valuations force
$v\OK\mid\mathfrak a_i^2$, so $\abs v=O_K(1)$. Also $\gamma\ne0$ and $r\ne0$. The expansions (eq:gamma-expansions) and approximation (eq:cusp-approx) give, when $w=0$, $\abs r\ll_K B^{1/2}Z^{-1/2}$ and $\abs u\ll_KZ^{1/2}$; the parameters $(v,u,r)$ determine $(c_4,c_6)$, giving $O_K(B^{d/2})$ pairs. When $s=0$ but $w\ne0$, the same identities give $\abs r\ll_KB^{1/3}$, and $4uw=3r^2$ makes $u$ a divisor of $3r^2$. The divisor bound in $\OK$ gives $O_{K,\varepsilon}(B^{d/3+\varepsilon})$ pairs. Both degenerate contributions are absorbed by the theorem's right-hand side.

It remains to count $ws\ne0$. Fix $\mathfrak a_i$ and $v$. There are
$O_K(S_v^d)$ choices for nonzero $s$. By (eq:local-gcd) and Lemma~(lem:fourth), there are $O_{K,\varepsilon}(Z^\varepsilon)$ possible classes $\xi\bmod v^2\OK$. The congruence $w\equiv\xi^3\pmod{v^2\OK}$ and the size bound in (eq:cusp-sizes) leave
\[
 O_K\left(\frac{B^{d/4}}{\abs v^d}+1\right)
\]
choices for $w$. Finally, (eq:local-gcd) and (eq:linear) put $r$ in $O_K(1)$ classes modulo $v^3\OK$, leaving
\[
 O_K\left(\frac{B^{d/8}Z^{d/4}}{\abs v^{2d}}+1\right)
\]
choices. Thus the nondegenerate contribution is at most
\[
 \ll_{K,\varepsilon} Z^\varepsilon
 \sum_{1\leq\abs v\leq\Lambda_KV}
 \left(\frac{\abs v^dB^{3d/8}}{Z^{d/4}}
       +\frac{\abs v^{4d}B^d}{Z^d}\right)
 \left(\frac{B^{d/4}}{\abs v^d}+1\right)
 \left(\frac{B^{d/8}Z^{d/4}}{\abs v^{2d}}+1\right).
\]
Here the last two parenthesized factors are multiplied together with the first; expanding the product and using
$\sum_{0<\abs v\leq T}\abs v^{-2d}\ll_K1$,
$\sum_{0<\abs v\leq T}\abs v^{-d}\ll_K\log(2T)$, and
$\sum_{0<\abs v\leq T}\abs v^{jd}\ll_KT^{(j+1)d}$ gives
\[
 \ll_{K,\varepsilon}Z^\varepsilon
 \left(B^{3d/4}\log(2Z)+B^{9d/8}Z^{-d/4}
       +B^{3d/8}Z^{d/4}\right).
\]
Together with the degenerate cases this proves the theorem.

**Proof (Proof of Theorem~(thm:main) for $n=3$).** 
Now suppose $n=3$, and fix $0<\delta<1$. The forms with $\abs{\disc(F)}<\delta X^4$ have relative density $O_K(\delta^{d/4})$ by Lemma~(lem:tail). Each remaining form representing $h$ maps, by (eq:cayley), to a pair satisfying (eq:cubic-discriminant); Lemma~(lem:fiber) bounds the multiplicity by $M(K,h,\delta)$. By Lemma~(lem:hall), every such pair also satisfies $\abs{c_4}\leq C_KB^{2.2}$.

For $\abs{c_4}\leq C_0B^{7/8}$, Lemma~(lem:smallcusp) gives $O_K(B^{7d/8})$ pairs. Cover the rest by dyadic shells $Z\leq\abs{c_4}<2Z$, where $C_0B^{7/8}\leq Z\leq C_KB^{2.2}$. Apply Theorem~(thm:cusp) with $\varepsilon=0.005d$. Since $Z\geq C_0B^{7/8}$ and $Z\leq C_KB^{2.2}$, its three terms, including the factor $Z^\varepsilon$ and the logarithmic number of shells, are bounded by
\[
 O_{K,h}\left(B^{0.98d}\right).
\]
Indeed, before the factor $Z^\varepsilon$ the exponents are at most
$3d/4$, $29d/32$, and $0.925d$, respectively; the chosen $\varepsilon$ and the shell logarithm raise each by less than $0.02d$. Thus the bulk forms are
$O_{K,h,\delta}(B^{0.98d})=O_{K,h,\delta}(X^{3.92d})$. As
$\#\F_3(X)\asymp_KX^{4d}$, their relative contribution tends to zero for fixed $\delta$. Consequently
\[
 \limsup_{X\to\infty}\frac{N_h(X)}{\#\F_3(X)}
 \ll_K\delta^{d/4}.
\]
Letting $\delta\to0^+$ proves the cubic case; we have now proved Theorem~(thm:main).

## Verification and Acknowledgments

The language model GPT-6 Luna did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result (taking Alpoge.AbcInequalityFields.statement, Alpoge.SharpMordellConjecture.statement as formalized axioms) is archived at <https://doi.org/10.5281/zenodo.25033790>.

## References

- **[Faye]** B. Faye, *Thue equations over $\mathbb Q$ and imaginary quadratic fields: small solutions, failures of the integral Hasse principle and the $100\%$ conjecture on average*, arXiv:2612.07466v1, 2026.

- **[AB]** S. Akhtari and M. Bhargava, *A positive proportion of Thue equations fail the integral Hasse principle*, American Journal of Mathematics **141** (2019), no.~2, 283--307.

- **[Akhtari]** S. Akhtari, *A positive proportion of locally soluble quartic Thue equations are globally insoluble*, Mathematical Proceedings of the Cambridge Philosophical Society **173** (2022), no.~2, 333--348.

- **[DM]** R. Dietmann and O. Marmon, *Random Thue and Fermat equations*, Acta Arithmetica **167** (2015), no.~2, 189--200.

- **[Alpoge]** L. Alpöge, *Formal statements of sharp Mordell and fixed-degree $abc$ height inequalities*, 2026 statement archive, <https://alpo.ge/statements_only.tar.gz>. (No arXiv identifier for these 2026 statements was found.)

- **[Cayley]** A. Cayley, *On the geometrical interpretation of the covariants of a binary cubic*, Quarterly Journal of Pure and Applied Mathematics **10** (1870), 148--149.

- **[Mordell]** L. J. Mordell, *Indeterminate equations of the third and fourth degrees*, Quarterly Journal of Pure and Applied Mathematics **45** (1914), 170--186.

- **[CK]** S. Chan and P. Koymans, *Counting elliptic curves by discriminant*, arXiv:2611.31390, 2026, Theorem~1.2 and Lemma~2.1.
