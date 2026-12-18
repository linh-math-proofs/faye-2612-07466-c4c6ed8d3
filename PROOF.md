# Exact Asymptotics and the 100% Conjecture for Thue Equations over Q and Imaginary Quadratic Fields

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/faye-2612-07466-c4c6ed8d3>
- **Source problem:** arXiv:2612.07466
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25033790>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

Let $K$ be $\mathbb{Q}$ or any imaginary quadratic field of arbitrary class number $h_K \ge 1$, let $d = [K:\mathbb{Q}] \in \{1,2\}$, let $n \ge 3$, and let $h \in \mathcal{O}_K \setminus \{0\}$. Conditionally on the pointed-line height hypothesis~(eq:line-height) (\nolinkurl{SharpMordellLineHeight}, reproducing the \nolinkurl{LineHeightWith} inequality formulated in Alp\"oge's 2026 statement archive~\cite{Alpoge}—a substantive Diophantine hypothesis which in particular implies an effective $abc$-type inequality over $\mathbb{Q}$), we prove an exact class-group asymptotic for the number $N_h(X)$ of degree-$n$ binary forms $F \in \mathcal{O}_K[x,y]$ of height at most $X$ representing $h$ over $\mathcal{O}_K^2$:
\[
  \lim_{X \to \infty} X^{-dn} N_h(X)
  = \frac{1}{e_n} \sum_{\mathfrak{d}^n \mid h\mathcal{O}_K} \kappa_{n,K}([\mathfrak{d}]) > 0.
\]
Conditionally on~(eq:line-height), this resolves both the fixed-$h$ $100\%$ conjecture (Conjecture~1.1) and the refined asymptotic conjecture (Conjecture~9.2) of Bernadette Faye (`arXiv:2612.07466v1`), as well as Marques's limiting-constant question (`arXiv:2509.09934`, Remark~3.1), without any class-number hypothesis. The single height hypothesis~(eq:line-height) yields both a sharp pointed-line solution-height cap for all $n \ge 3$ and a uniform cubic-Hessian bound $\lvert 4 H_F(x_0, y_0)\rvert \ll \lvert \disc(F)\rvert^{2+\varepsilon}$ with no separate $abc$ hypothesis; in degree~$3$, combining this with Cayley's cubic covariants and a class-group adaptation of Chan and Koymans's Mordell-quartic cusp estimate yields a uniform power saving on large solutions. The conditional fixed-$h$ density-zero limit $N_h(X)/\#\mathcal{F}_n(X) \to 0$ is verified in Lean using only standard axioms (zero custom axioms), with \nolinkurl{Faye261207466.SharpMordell.SharpMordellLineHeight} passed as an explicit theorem hypothesis; the conditional exact asymptotic, sharper tail exponents, and Faye's local-solubility equivalence are established in prose.

## Introduction and Main Results

Over $\Q$, Akhtari and Bhargava~\cite{AB19} proved that a positive proportion of degree-$n$ Thue equations $F(x,y) = h$ fail the integral Hasse principle and stated the folk $100\%$ conjecture that almost all everywhere locally soluble Thue equations have no integral solution; Akhtari~\cite{Ak22} proved an analogous positive-proportion result for quartic forms, and Dietmann and Marmon~\cite{DM15} settled the binomial family $a x^n + b y^n = h$ conditionally on the $abc$ conjecture. In her paper *Thue equations over $\Q$ and imaginary quadratic fields: small solutions, failures of the integral Hasse principle and the $100\%$ conjecture on average*~\cite{Faye26}, Bernadette Faye formulated the fixed-$h$ $100\%$ conjecture over $\Q$ and imaginary quadratic fields (Conjecture~1.1) together with a refined asymptotic prediction for $X^{-dn} N_h(X)$ (Conjecture~9.2, answering the limiting-constant question over $\Q$ in Marques~\cite[Remark~3.1]{Ma25}, whose preprint was later withdrawn with gaps). Faye proved the small-solution asymptotic (Theorem~B) under the hypothesis
\[
  (\star) \qquad h_K = 1 \quad \text{or} \quad h \in \OK^\times,
\]
and established the $100\%$ conjecture on average over $h$ when $h_K = 1$ (Theorem~E), leaving both pointwise conjectures open.

The obstruction in~\cite{Faye26} is the contribution of large solutions: elementary congruence bounds yield $o(\#\F_n(X))$ up to $Y = o\bigl(X^n / (\log X)^{(n-1)/d}\bigr)$ (Theorem~A) and the exact $X^{dn}$ asymptotic up to $Y = o\bigl(X^{n-1} / (\log X)^{(n-1)/d}\bigr)$ (Theorem~B, i.e., below $X^2$ when $n = 3$), whereas Faye's Subspace-Theorem bound above $X^{n-1/2}$ (Theorems~C and~E) operates only on average over $h$, leaving arbitrarily large solutions uncontrolled pointwise. We break this barrier across all degrees $n \ge 3$ and arbitrary class number $h_K \ge 1$ conditionally on a single pointed-line height hypothesis~(eq:line-height), reproducing the \nolinkurl{LineHeightWith} component of \nolinkurl{Alpoge.SharpMordellConjecture.statement} from Alp\"oge's 2026 statement archive~\cite{Alpoge} (a substantive Diophantine condition which is assumed explicitly throughout rather than proved here; see Section~(sec:height)). Applied once to $\mathbb{P}^1_K$ with a simple pole at the solution $[x_0 : y_0]$ and divisor $V_+(F)$ (Section~(sec:height)), hypothesis~(eq:line-height) forces the sharp pointed-line height cap $\size{(x_0, y_0)} \ll X^{\frac{2n-3}{n-2}+\varepsilon}$ for every $n \ge 3$. For $n \ge 4$, this exponent is at most $5/2 + \varepsilon < n - 1$, so every nondegenerate solution lies well inside the elementary counting range.

At $n = 3$, the height cap reaches $X^{3+\varepsilon}$, above the $X^2$ threshold needed for an $o(X^{3d})$ tail; this $X^{3+\varepsilon}$ exponent reflects Hall's genuine extremal barrier (cubics with $Y_0 \gg X^3$ and $\abs{4H_F} \gg \abs{\disc(F)}^2$) rather than a proof artifact, so degree~$3$ cannot be closed by a pointwise height cap alone. However, the same pointed-line height hypothesis~(eq:line-height) directly bounds the cubic Hessian by $\abs{4 H_F(x_0, y_0)} \ll \abs{\disc(F)}^{2+\varepsilon}$ without any separate $abc$ hypothesis (Section~(sec:height)). In Section~(sec:cubic), Cayley's syzygy transfers large cubic solutions to integral covariant pairs $(c_4, c_6) \in \OK^2$ near the cusp $0 < \abs{c_4^3 - c_6^2} \ll \abs{\disc(F)}$, where extending Chan and Koymans's shifted Mordell-quartic estimate~\cite[Theorem~1.2]{CK26} to arbitrary imaginary quadratic rings $\OK$ and pairing it with a uniform orbit fiber bound yields a uniform power saving on large solutions. Finally, Section~(sec:asymptotic) removes~$(\star)$ via a determinant-$h$ factorization and a generalized hyperplane-slice count: a solution's content ideal $\mathfrak{d} = x_1\OK + x_2\OK$ determines the covolume of the affine hyperplane slice $F(x) = h$, so non-principal ideal classes carry genuinely distinct slice weights and replace $\tau_n(h)\kappa_{n,K}$ by the class-group sum $\sum_{\mathfrak{d}^n \mid h\OK} \kappa_{n,K}([\mathfrak{d}])$.

### Notation and statements

Let $K$ be $\Q$ or an imaginary quadratic field of discriminant $d_K$ and arbitrary class number $h_K \ge 1$, and set $d = [K:\Q] \in \{1, 2\}$. Fix an embedding $K \subset \C$, let $K_\infty$ be the closure of $K$ in $\C$ ($\R$ if $d = 1$, $\C$ if $d = 2$), and let $\abs{\cdot}$ be the usual absolute value on $\C$; all logarithms are natural, and coefficients of degree-$n$ forms are indexed from $0$ to $n$. For $z \in K$, write $N(z) = \abs{z}^d = \abs{N_{K/\Q}(z)}$, and for a nonzero integral ideal $\mathfrak{a} \subseteq \OK$, write $N(\mathfrak{a}) = [\OK : \mathfrak{a}]$.

For $r \ge 0$, set $D(r) = \{z \in K_\infty : \abs{z} \le r\}$ and $N_K(r) = \#(\OK \cap D(r))$, and let $D = D(1)$ have Lebesgue measure $V_K$ (so $V_\Q = 2$ for $d = 1$ and $V_K = \pi$ for $d = 2$). The lattice covolume is $\covol(\Z) = 1$ for $d = 1$ and $\covol(\OK) = \sqrt{\abs{d_K}}/2$ for $d = 2$. For $x = (x_1, x_2) \in \C^2$, write $\size{x} = \max(\abs{x_1}, \abs{x_2})$ and $\norm{x} = (\abs{x_1}^2 + \abs{x_2}^2)^{1/2}$. For $n \ge 3$, $h \in \OK \setminus \{0\}$, and $X \ge 1$, put
\begin{align*}
  \F_n(X) &= \Bigl\{F(x,y) = \sum_{i=0}^n a_i x^{n-i} y^i \in \OK[x,y] : H(F) := \max_{0 \le i \le n} \abs{a_i} \le X\Bigr\}, \\
  N_h(X) &= \#\bigl\{F \in \F_n(X) : F(x) = h \text{ for some } x \in \OK^2\bigr\}, \\
  L_h(X) &= \#\bigl\{F \in \F_n(X) : F(x) = h \text{ is soluble in } K_\infty^2 \\
         &\qquad\qquad\qquad\qquad \text{and in } \mathcal{O}_{\mathfrak{p}}^2 \text{ for every nonzero prime } \mathfrak{p}\bigr\}.
\end{align*}
Set $e_n = \#\{\zeta \in \OK^\times : \zeta^n = 1\}$ and $\tau_n(h) = \#\{\mathfrak{d} \subseteq \OK : \mathfrak{d}^n \mid h\OK\}$. Following~\cite[Section~1.3]{Faye26}, for every $x = (x_1, x_2) \in \OK^2 \setminus \{(0,0)\}$ define $w(x) = (x_1^n, x_1^{n-1}x_2, \dots, x_2^n) \in \OK^{n+1}$, the real-$dn$-dimensional hyperplane $W_x = \{t \in K_\infty^{n+1} : \sum_{i=0}^n t_i w_i(x) = 0\}$, and the slice density
\[
  \nu_K(x) := \frac{\vol_{dn}(D^{n+1} \cap W_x)}{\covol(\OK)^n \norm{w(x)}^d} = \frac{V_K^{n+1} \varphi_x(0)}{\covol(\OK)^n},
\]
where $\varphi_x$ is the density of $\sum_{i=0}^n w_i(x) U_i$ for independent uniform random variables $U_0, \dots, U_n$ on $D$.

**Theorem.** 
Let $K$ be $\Q$ or an imaginary quadratic field ($d = [K:\Q] \in \{1, 2\}$, arbitrary $h_K \ge 1$) and let $n \ge 3$. For every ideal class $\mathcal{C} \in \Cl(K)$ and any nonzero integral ideal $\mathfrak{d} \in \mathcal{C}$, the series
\[
  \kappa_{n,K}(\mathcal{C}) := \sum_{\substack{x \in \OK^2 \\ x_1\OK + x_2\OK = \mathfrak{d}}} N(\mathfrak{d})^n \nu_K(x)
\]
converges unconditionally to a strictly positive real constant depending only on $n$, $K$, and $\mathcal{C}$ (independent of the representative $\mathfrak{d} \in \mathcal{C}$). Moreover, assuming the pointed-line height hypothesis~(eq:line-height) (\nolinkurl{SharpMordellLineHeight} from~\cite{Alpoge}), for every $h \in \OK \setminus \{0\}$,
\[
  \lim_{X \to \infty} X^{-dn} N_h(X)
  = \frac{1}{e_n} \sum_{\mathfrak{d}^n \mid h\OK} \kappa_{n,K}([\mathfrak{d}]) > 0.
\]

**Corollary (Conjecture~1.1 of Faye~\cite{Faye26}, conditional on~(eq:line-height)).** 
Assume the pointed-line height hypothesis~(eq:line-height). For every $n \ge 3$, every $K \in \{\Q\} \cup \{\text{imaginary quadratic fields}\}$ (arbitrary $h_K \ge 1$), and every $h \in \OK \setminus \{0\}$,
\begin{gather*}
  \lim_{X \to \infty} X^d \frac{N_h(X)}{\#\F_n(X)}
  = \frac{\covol(\OK)^{n+1}}{e_n V_K^{n+1}} \sum_{\mathfrak{d}^n \mid h\OK} \kappa_{n,K}([\mathfrak{d}]) > 0, \\
  \text{and in particular}\qquad
  \lim_{X \to \infty} \frac{N_h(X)}{\#\F_n(X)} = 0.
\end{gather*}
Equivalently, $\lim_{X \to \infty} N_h(X)/L_h(X) = 0$: conditionally on~(eq:line-height), $100\%$ of the forms $F \in \F_n(X)$ for which $F(x,y) = h$ is everywhere locally soluble have no solution in $\OK^2$.

**Corollary (Conjecture~9.2 of Faye~\cite{Faye26} and Marques~\cite{Ma25}, conditional on~(eq:line-height)).** 
Assume the pointed-line height hypothesis~(eq:line-height) and Faye's Condition~$(\star)$ ($h_K = 1$ or $h \in \OK^\times$). Then every ideal $\mathfrak{d}$ with $\mathfrak{d}^n \mid h\OK$ is principal, and writing $\kappa_{n,K} := \kappa_{n,K}([\OK]) = \sum_{u_1\OK + u_2\OK = \OK} \nu_K(u)$ and $C_{n,K} := \covol(\OK)\sum_{u_1\OK + u_2\OK = \OK} \varphi_u(0) = \covol(\OK)^{n+1} V_K^{-(n+1)} \kappa_{n,K}$, we have for every $n \ge 3$
\[
  \lim_{X \to \infty} X^{-dn} N_h(X) = e_n^{-1} \tau_n(h) \kappa_{n,K},
  \qquad
  \lim_{X \to \infty} X^d \frac{N_h(X)}{\#\F_n(X)} = \frac{\tau_n(h) C_{n,K}}{e_n}.
\]

The analytic engine behind Theorem~(thm:asymptotic) is the following uniform power-saving theorem.

**Theorem.** 
Let $K$ be $\Q$ or an imaginary quadratic field ($d = [K:\Q] \in \{1, 2\}$, arbitrary $h_K \ge 1$), $n \ge 3$, and $h \in \OK \setminus \{0\}$. Part~(core:disc) is unconditional; parts~(core:height)--(core:tail) hold assuming the pointed-line height hypothesis~(eq:line-height) (\nolinkurl{SharpMordellLineHeight} from~\cite{Alpoge}).

-  $\#\{F \in \F_n(X) : \disc(F) = 0\} \ll_{n,K} X^{(n-1)d}$ for all $X \ge 1$.

-  For every $\varepsilon > 0$, $X \ge 1$, $F \in \F_n(X)$ with $\disc(F) \neq 0$, and $(x_0, y_0) \in \OK^2$ with $F(x_0, y_0) = h$,
\[
  \size{(x_0, y_0)}
  \ll_{n,K,h,\varepsilon} X\,\abs{\disc(F)}^{\frac{1}{2(n-2)} + \frac{\varepsilon}{4(n-2)}}
  \ll_{n,K,h,\varepsilon} X^{\frac{2n-3}{n-2} + \varepsilon}.
\]

-  When $n = 3$, for every $\varepsilon > 0$, $X \ge 1$, $F(x,y) = \sum_{i=0}^3 a_i x^{3-i} y^i \in \F_3(X)$ with $\disc(F) \neq 0$, and $(x_0, y_0) \in \OK^2$ with $F(x_0, y_0) = h$, the Hessian
\[
  H_F(x,y) := (a_1^2 - 3 a_0 a_2)x^2 + (a_1 a_2 - 9 a_0 a_3) x y + (a_2^2 - 3 a_1 a_3) y^2
\]
satisfies $\abs{4 H_F(x_0, y_0)} \ll_{K,h,\varepsilon} \abs{\disc(F)}^{2+\varepsilon}$ uniformly in $X \ge 1$.

-  For all $X \ge 1$,
\begin{multline*}
  \#\bigl\{F \in \F_n(X) : \disc(F) = 0 \text{ or } F(x) = h \text{ for some } x \in \OK^2 \\
  \text{with } \size{x} > X^{n - 1.05}\bigr\}
  \ll_{n,K,h} X^{(n - 1/4)d}.
\end{multline*}

\begin{figure}[ht]
\centering
\begin{tikzpicture}[
  font=\footnotesize,
  >=Stealth,
  reg/.style={draw, rounded corners=2pt, align=center, inner sep=3.5pt, minimum height=1.1cm},
  box/.style={draw, rounded corners=2pt, align=center, inner sep=4pt}
]
  
  \node[reg, text width=2.35cm] (r1)
    {$[1, R_*]$\\[-1pt]{\scriptsize Slice lemma}\\[-1pt]{\scriptsize main $X^{dn}$}};
  \node[reg, text width=2.6cm, right=0.18cm of r1] (r2)
    {$(R_*, R_0]$\\[-1pt]{\scriptsize $\det\gamma=h$ div.}\\[-1pt]{\scriptsize $O(R_*^{-d(n-2)}X^{dn})$}};
  \node[reg, text width=2.6cm, right=0.18cm of r2] (r3)
    {$(R_0, X^{n-1.05}]$\\[-1pt]{\scriptsize divisor count}\\[-1pt]{\scriptsize $O(X^{(n-0.025)d})$}};
  \node[reg, text width=2.5cm, right=0.18cm of r3, fill=black!5] (r4)
    {$> X^{n-1.05}$\\[-1pt]{\scriptsize Theorem~(thm:core)(core:tail)}\\[-1pt]{\scriptsize $O(X^{(n-1/4)d})$}};

  
  \path (r1.south west) -- (r4.south east) coordinate[midway] (topmid);
  \node[box, text width=7.5cm, below=0.55cm of topmid] (alp)
    {Pointed-line height hypothesis~(eq:line-height) on $\mathbb{P}^1_K$\\[-1pt]{\scriptsize refined prime by prime via Sylvester-matrix check}};

  
  \path (alp.south) ++(0,-0.55) coordinate (botmid);
  \node[box, text width=4.95cm, anchor=north east] (ge4) at ([xshift=-0.2cm]botmid)
    {**Degree $n \ge 4$**\\[1pt]
     $\size{x_0} \ll X^{\frac{2n-3}{n-2}+\varepsilon} \le X^{5/2+\varepsilon}$\\[1pt]
     {\scriptsize $+\;\disc(F)=0$ bound $\Rightarrow$ tail $O(X^{(n-1)d})$}};
  \node[box, text width=5.45cm, anchor=north west] (eq3) at ([xshift=0.2cm]botmid)
    {**Degree $n = 3$**\\[1pt]
     $\abs{4H_F(x_0, y_0)} \ll \abs{\disc(F)}^{2+\varepsilon}$\\[1pt]
     {\scriptsize Cayley + $\OK$ Chan--Koymans + fibers $\Rightarrow O(X^{(3-1/4)d})$}};

  \draw[->, dashed] (alp.east) -| (r4.south);
  \draw[->] (alp.south) ++(-1.3,0) -- (ge4.north);
  \draw[->] (alp.south) ++(1.3,0) -- (eq3.north);
\end{tikzpicture}
\caption{Solution-size regime partition (Section~(sec:asymptotic)) and the degree-$n \ge 4$ versus degree-$3$ large-solution pipeline (Sections~(sec:height)--(sec:cubic)).}

\end{figure}

### Verification scope

The fixed-$h$ density-zero limit $N_h(X)/\#\F_n(X) \to 0$ of Corollary~(cor:100) is formalized and independently verified in Lean using only standard axioms (zero custom axioms), conditional on the explicit pointed-line height hypothesis `\small SharpMordellLineHeight` (defined standalone in the Lean specification under \nolinkurl{Faye261207466.SharpMordell}, reproducing verbatim the \nolinkurl{LineHeightWith} component of \nolinkurl{Alpoge.SharpMordellConjecture.statement} from~\cite{Alpoge}) passed as a theorem premise to \nolinkurl{main_target}. Theorem~(thm:asymptotic), Corollary~(cor:refined), the exact $X^{-d}$ rate in Corollary~(cor:100), and the sharp quantitative bounds in Theorem~(thm:core)(core:height)--(core:tail) are established conditionally on~(eq:line-height) in prose below (whereas Theorem~(thm:core)(core:disc), Lemmas~(lem:landau), (lem:hess-lower), (lem:local-roots), and~(lem:slice), Propositions~(prop:fiber) and~(prop:small), and Theorem~(thm:cusp) are unconditional); the equivalence between $N_h(X)/\#\F_n(X) \to 0$ and $N_h(X)/L_h(X) \to 0$ relies on the positive local-solubility density proved unconditionally in~\cite[Proposition~8.3]{Faye26} and is not formalized in Lean.

### Counting conventions

Every nonzero $z \in \OK$ satisfies $N(z) = \abs{z}^d \ge 1$ and hence $\abs{z} \ge 1$. Fix once and for all nonzero integral ideal-class representatives $\mathfrak{a}_1, \dots, \mathfrak{a}_{h_K} \subseteq \OK$, and set $m_i := N(\mathfrak{a}_i) \in \Z_{\ge 1}$ and $M_K := \max_{1 \le i \le h_K} m_i$ ($M_\Q = 1$). Extending Faye's packing lemma~\cite[Lemma~2.1]{Faye26} from principal ideals to arbitrary ideals, any coset of a nonzero ideal $\mathfrak{b} \subseteq \OK$ has pairwise separation at least $N(\mathfrak{b})^{1/d}$ and therefore meets $D(r)$ in at most $(2r N(\mathfrak{b})^{-1/d} + 1)^d$ points for $r \ge 0$; we also recall $N_K(X) = (V_K/\covol(\OK)) X^d (1 + o(1))$~\cite[eq.~(2)]{Faye26} and write $\tau_K(\mathfrak{a})$ and $\omega(\mathfrak{a})$ for the number of ideal divisors and distinct prime ideal factors of a nonzero ideal $\mathfrak{a} \subseteq \OK$.

## Zero-Discriminant Bound and Universal Height Cap

To bound both the zero-discriminant locus and the projective leading factor of any binary form without assuming $a_0 \neq 0$, we use an algebraic homogeneous form of Landau's inequality~\cite{Lan05}.

**Lemma (Blaschke--Landau inequality).** 
Every nonzero binary form $G(x,y) = \sum_{r=0}^m g_r x^{m-r} y^r = c_G \prod_{j=1}^m (\gamma_j x - \delta_j y) \in \C[x,y] \setminus \{0\}$ of degree $m \ge 0$, normalized with $\abs{\gamma_j}^2 + \abs{\delta_j}^2 = 1$ for all $j$, satisfies
\begin{equation}
  2^{-m/2} H(G) \le \abs{c_G} \le 2^{m/2} \sqrt{m+1}\, H(G).
\end{equation}
Consequently, for any nonzero homogeneous forms $P_1, Q_1 \in \C[x,y]$ of degrees $k$ and $n - 2k$ ($1 \le k \le \lfloor n/2 \rfloor$),
\begin{equation}
  H(P_1^2 Q_1) \ge \frac{1}{2^n \sqrt{n+1}}\, H(P_1)^2 H(Q_1).
\end{equation}

**Proof.** 
Since $\abs{\gamma_j} + \abs{\delta_j} \le \sqrt{2}$, expanding $G$ yields $H(G) \le \sum_{r=0}^m \abs{g_r} \le \abs{c_G} \prod_{j=1}^m (\abs{\gamma_j} + \abs{\delta_j}) \le 2^{m/2} \abs{c_G}$, proving the left inequality of~(eq:landau).

For the right inequality, write $G(x,y) = y^e \widetilde{G}(x,y)$ where $e = \#\{j : \gamma_j = 0\}$ (each $\gamma_j = 0$ has $\abs{\delta_j} = 1$). If $e = m$, then $\abs{c_G} = H(G)$ immediately. Otherwise, applying Landau's Mahler-measure inequality~\cite{Lan05} ($\abs{a}\prod_j \max(1,\abs{\theta_j}) \le \norm{p}$ for $p(T) = a\prod_j(T - \theta_j) \in \C[T]$) to $\widetilde{G}(T, 1)$ together with $\max(\abs{\gamma_j}, \abs{\delta_j}) \ge 2^{-1/2}$ gives
\begin{align*}
  2^{-m/2} \abs{c_G}
  &\le \abs{c_G} \prod_{j=1}^m \max(\abs{\gamma_j}, \abs{\delta_j})
   = \Bigl(\abs{c_G} \prod_{\gamma_j \neq 0} \abs{\gamma_j}\Bigr) \prod_{\gamma_j \neq 0} \max\Bigl(1, \frac{\abs{\delta_j}}{\abs{\gamma_j}}\Bigr) \\
  &\le \norm{\widetilde{G}(T,1)} \le \sqrt{m+1}\, H(G).
\end{align*}
Multiplying unit-norm factorizations of $P_1$ and $Q_1$ gives $\abs{c_{P_1^2 Q_1}} = \abs{c_{P_1}}^2 \abs{c_{Q_1}}$, so applying~(eq:landau) to $P_1$, $Q_1$, and $P_1^2 Q_1$ yields
\[
  H(P_1)^2 H(Q_1) \le 2^{n/2} \abs{c_{P_1^2 Q_1}} \le 2^n \sqrt{n+1}\, H(P_1^2 Q_1). \qedhere
\]

A routine codimension-$1$ hypersurface bound for $\disc(F) = 0$ (such as Schwartz--Zippel~\cite[eq.~(4)]{Faye26}) gives only $O(X^{dn})$, which has the same order as the $X^{dn}$ main term of Theorem~(thm:asymptotic) and would overwhelm it. Factoring out the repeated factor in $K[x,y]$ and clearing denominators via ideal-class representatives saves a full power of $X^d$.

**Proof (Proof of Theorem~(thm:core)(core:disc)).** 
The zero form contributes $1 \le X^{(n-1)d}$. For any nonzero $F \in \F_n(X)$ with $\disc(F) = 0$, since $\operatorname{char} K = 0$ we may factor $F = P^2 Q$ in $K[x,y]$ for nonzero homogeneous forms $P, Q \in K[x,y]$ of degrees $k \in \{1, \dots, \lfloor n/2 \rfloor\}$ and $n - 2k$.

To clear denominators integrally, let $c(A)$ denote the fractional $\OK$-ideal generated by the coefficients of a nonzero $A \in K[x,y]$. Choose $i \in \{1, \dots, h_K\}$ and $\beta \in K^\times$ with $\beta c(P) = \mathfrak{a}_i$, and set $P_1 := \beta P$ and $Q_1 := m_i^2 \beta^{-2} Q$. By Gauss's lemma for the fractional content ideal $c(\cdot)$, we have $c(P_1) = \mathfrak{a}_i \subseteq \OK$ and $\mathfrak{a}_i^2 c(\beta^{-2} Q) = c(F) \subseteq \OK$; since $m_i \OK \subseteq \mathfrak{a}_i$, it follows that $c(Q_1) \subseteq m_i^2 \mathfrak{a}_i^{-2} \subseteq \OK$. Hence $P_1, Q_1 \in \OK[x,y] \setminus \{0\}$ satisfy $m_i^2 F = P_1^2 Q_1$, which uniquely determines $F$ from $(i, k, P_1, Q_1)$.

Put $C_{n,K} := 2^n \sqrt{n+1}\, M_K^2 \ge 16$. By~(eq:factor-height), $H(P_1)^2 H(Q_1) \le C_{n,K} X$, and since $H(P_1), H(Q_1) \ge 1$, we have $1 \le H(P_1) \le (C_{n,K} X)^{1/2}$. Fix $i$ and $k$, and partition $H(P_1)$ into dyadic intervals $R \le H(P_1) < 2R$ with $R = 2^j$ and $0 \le j \le J := \lfloor \frac{1}{2}\log_2(C_{n,K} X) \rfloor$. Since $2R \ge 2$ and $C_{n,K} X/R^2 \ge 1$, there are at most $N_K(2R)^{k+1} \ll_{n,K} R^{(k+1)d}$ choices of $P_1$ and $N_K(C_{n,K} X / R^2)^{n-2k+1} \ll_{n,K} (X/R^2)^{(n-2k+1)d}$ choices of $Q_1$. Summing over $0 \le j \le J$ gives
\[
  \ll_{n,K} X^{(n - 2k + 1)d} \sum_{j=0}^J 2^{j E d}, \qquad E := 5k - 2n - 1 \in \Z.
\]
If $E < 0$, the geometric sum is $O(1)$ and $k \ge 1$ gives $n - 2k + 1 \le n - 1$, yielding $\ll_{n,K} X^{(n-1)d}$. If $E = 0$, then $5k = 2n + 1 \ge 7$ with $2n+1$ odd forces $k \ge 3$ ($n - 2k + 1 \le n - 5$), while $J + 1 \ll_{n,K} \log(2X) \le X^d$, giving $\ll_{n,K} X^{(n-4)d} \le X^{(n-1)d}$. If $E > 0$, the geometric sum is $\ll_{n,K} X^{Ed/2}$, and the resulting exponent is
\[
  \Bigl(n - 2k + 1 + \frac{5k - 2n - 1}{2}\Bigr)d
  = \frac{k + 1}{2} d \le \frac{n + 2}{4} d \le \Bigl(n - \frac{7}{4}\Bigr)d < (n - 1)d
\]
for $n \ge 3$. Summing over $1 \le i \le h_K$ and $1 \le k \le \lfloor n/2 \rfloor$ proves Theorem~(thm:core)(core:disc).

We now state the pointed-line height hypothesis used throughout the paper, reproducing the `\small LineHeightWith` component of \nolinkurl{Alpoge.SharpMordellConjecture.statement} (via `\small HeightAckermannBounds`) from Alp\"oge's 2026 statement archive~\cite{Alpoge}; in the companion Lean formalization it is stated verbatim as `\small SharpMordellLineHeight` inside \nolinkurl{Faye261207466.SharpMordell}. For every pair of integers $s \ge 1$ and $n \le s$, set $\varepsilon_s := (s+1)^{-1}$ and $B_s := \ack(16, s+5)$. Let $L$ be a number field with $[L:\Q] \le s$, let $E/L$ be a finite extension, and let $P = (C, p_0, \Delta)$ be a genus-$0$ pointed pair over $L$. Suppose $u \in L(C)$ and a monic polynomial $f \in L[T]$ satisfy $L(u) = L(C)$, $u \notin \mathcal{O}_{C,p_0}$, and the divisibility condition that $f \mid p$ if and only if $p(u)$ vanishes on $\Delta$, with $f(T) = \prod_{i=1}^n (T - \alpha_i)$ over $E$. The hypothesis asserts that for every finite set $S$ of nonzero prime ideals of $\mathcal{O}_L$ outside which $(C, \{p_0\} \cup \Delta)$ has finite \'etale reduction,
\begin{equation}
  \frac{\operatorname{diffHeight}(\alpha)}{[E : L]}
  \le (1 + \varepsilon_s)\Bigl(\sum_{\mathfrak{p} \in S} \log N(\mathfrak{p}) + \log\abs{d_L}\Bigr) + B_s.
\end{equation}
Here $\operatorname{diffHeight}(\alpha) = \sum_{v \in M_E} \log \max_{i \neq j} \abs{\alpha_i - \alpha_j}_v$ is the unnormalized projective logarithmic Weil height over $E$, where $\abs{z}_v = \abs{\sigma_v(z)}^{n_v}$ with $n_v = [E_v : \R]$ at archimedean places $v \in M_E^\infty$ ($\sum_{v \in M_E^\infty} n_v = [E:\Q]$) and $\abs{z}_{\mathfrak{P}} = N(\mathfrak{P})^{-v_{\mathfrak{P}}(z)}$ at finite places $\mathfrak{P} \mid \mathfrak{p}$, so that $\prod_{v \in M_E} \abs{z}_v = 1$ for all $z \in E^\times$.

We emphasize that~(eq:line-height) is assumed as an explicit hypothesis rather than proved in this note or cited from a refereed proof: the archive~\cite{Alpoge} supplies the formal statement, and the Lean proof passes `\small SharpMordellLineHeight` as an explicit hypothesis to \nolinkurl{main_target}. This is a substantive Diophantine condition: for instance, applying~(eq:line-height) over $L = E = \Q$ to $(\mathbb{P}^1_\Q, \infty, \{0, a, a+b\})$ for coprime positive integers $a, b$ (with affine coordinate $u$ and $S$ the primes dividing $ab(a+b)$) yields $\log(a+b) \le (1 + \varepsilon_s)\log\operatorname{rad}(ab(a+b)) + B_s$, an effective $abc$-type inequality over $\Q$. Accordingly, every theorem and corollary below that invokes~(eq:line-height) is stated conditionally on it.

To apply~(eq:line-height) uniformly without branching on $y_0 = 0$, we place the simple pole at $[x_0 : y_0]$ using a linear form built directly from the identity $F(x_0, y_0) = h$; this renders every root difference a quotient of linear factors and, when $n = 3$, expresses the cubic Hessian $H_F(x_0, y_0)$ directly as a sum of squared root differences.

**Proof (Proof of Theorem~(thm:core)(core:height)--(core:hess)).** 
Fix an integer $s \ge \max(n, 2, \lceil 4/\varepsilon \rceil)$ so that $\varepsilon_s = (s+1)^{-1} \le \varepsilon/4$ and $d \le 2 \le s$. Let $F(x,y) = \sum_{i=0}^n a_i x^{n-i} y^i \in \F_n(X)$ satisfy $\disc(F) \neq 0$, and let $(x_0, y_0) \in \OK^2$ satisfy $F(x_0, y_0) = h \neq 0$, so $Y_0 := \size{(x_0, y_0)} \ge 1$.

Consider the pointed pair $P = (\mathbb{P}^1_K,\; p_0 = [x_0 : y_0],\; \Delta = V_+(F))$, where $p_0 \notin \Delta$ since $F(x_0, y_0) = h \neq 0$. Setting $s_0 := \sum_{i=0}^{n-1} a_i x_0^{n-1-i} y_0^i \in \OK$ and $r_0 := -a_n y_0^{n-1} \in \OK$ gives $x_0 s_0 - y_0 r_0 = F(x_0, y_0) = h \neq 0$. Thus the fractional linear map
\[
  u(x, y) := \frac{s_0 x - r_0 y}{h (y_0 x - x_0 y)} \in K(\mathbb{P}^1)
\]
has determinant $-h^2 \neq 0$ and therefore defines an automorphism of $\mathbb{P}^1_K$ with unique pole at $p_0$. In particular, $K(u) = K(\mathbb{P}^1)$, $u \notin \mathcal{O}_{\mathbb{P}^1_K, p_0}$, and $u$ is regular on $\Delta$.

We now pass to a splitting field to construct the monic polynomial $f(T)$. Let $E/K$ be the Galois splitting field of $F$ in $\C$ (extending $K \subset \C$), and factor $F(x,y) = c \prod_{i=1}^n L_i(x,y)$ with $L_i(x,y) = \gamma_i x - \delta_i y$ and $\norm{(\gamma_i, \delta_i)} = 1$. By Lemma~(lem:landau), $\abs{c} \le 2^{n/2}\sqrt{n+1}\, X$, and $\abs{\disc(F)} = \abs{c}^{2n-2} \prod_{1 \le i < j \le n} \abs{\gamma_i \delta_j - \gamma_j \delta_i}^2$. The $n$ roots $Q_i = [\delta_i : \gamma_i] \in \mathbb{P}^1(E)$ have distinct values $\tilde{\alpha}_i := u(Q_i) \in E$ permuted by $\operatorname{Gal}(E/K)$, so $f(T) := \prod_{i=1}^n (T - \tilde{\alpha}_i) \in K[T]$ is monic and divides $p \in K[T]$ if and only if $p(u)$ vanishes on $\Delta$.

Next we verify good \'etale reduction outside the finite set $S$ of nonzero prime ideals $\mathfrak{p} \subset \OK$ dividing $h \disc(F)$. Fix $\mathfrak{p} \notin S$ and put $\mathcal{O} := \mathcal{O}_{K,\mathfrak{p}}$. The degree-$(n+1)$ binary form $H^*(x,y) := (y_0 x - x_0 y) F(x,y)$ in $\mathcal{O}[x,y]$ has discriminant $\disc(H^*) = F(x_0, y_0)^2 \disc(F) = h^2 \disc(F) \in \mathcal{O}^\times$, so its reduction $\overline{H^*} \in (\OK/\mathfrak{p})[x,y]$ retains degree $n+1$ and nonzero discriminant.

Consequently, the closed subscheme $Z = V_+(H^*) \subset \mathbb{P}^1_{\mathcal{O}}$ is locally cut out by a non-zero-divisor modulo $\mathfrak{p}$ (hence flat over the DVR $\mathcal{O}$) and is proper with $n+1$ simple geometric points on both fibers. Thus $Z$ is finite \'etale over $\Spec \mathcal{O}$ with generic fiber $\{p_0\} \cup \Delta$, so $P$ has finite \'etale reduction outside $S$, and~(eq:line-height) applies with $L = K$.

Since $y_0 \delta_i - x_0 \gamma_i = -L_i(x_0, y_0) \neq 0$, evaluating $u$ at $Q_i$ gives $\tilde{\alpha}_i = -(s_0 \delta_i - r_0 \gamma_i)/(h L_i(x_0, y_0))$. Subtracting and using $x_0 s_0 - y_0 r_0 = h$ cancels $h$ from the numerator, yielding
\begin{equation}
  \tilde{\alpha}_i - \tilde{\alpha}_j = \frac{\gamma_i \delta_j - \gamma_j \delta_i}{L_i(x_0, y_0) L_j(x_0, y_0)},
  \qquad
  \disc(f) = \prod_{1 \le i < j \le n} (\tilde{\alpha}_i - \tilde{\alpha}_j)^2 = \frac{\disc(F)}{h^{2n-2}}
\end{equation}
for all $1 \le i, j \le n$. Moreover, setting $\gamma_0 := \begin{psmallmatrix} x_0 & -r_0 \\ y_0 & -s_0 \end{psmallmatrix} \in M_2(\OK)$ ($\det \gamma_0 = -h$) and $\widetilde{F}(Z_1, Z_2) := (F \circ \gamma_0)(Z_1, Z_2) = \sum_{k=0}^n b_k Z_1^{n-k} Z_2^k \in \OK[Z_1, Z_2]$, we have $b_0 = F(x_0, y_0) = h$ and $\widetilde{F}(s_0 x - r_0 y, y_0 x - x_0 y) = h^n F(x,y)$. Substituting $Z_1/Z_2 = h u(x,y)$ shows that $\widetilde{F}(hT, 1) = h^{n+1}\bigl(T^n + \sum_{k=1}^n \frac{b_k}{h^{k+1}} T^{n-k}\bigr)$ vanishes at $\tilde{\alpha}_1, \dots, \tilde{\alpha}_n$, hence
\begin{equation}
  f(T) = T^n + \sum_{k=1}^n \frac{b_k}{h^{k+1}} T^{n-k}.
\end{equation}
When $n = 3$, the elementary symmetric polynomials $e_1 = -b_1/h^2$ and $e_2 = b_2/h^3$ of $f$ together with $\GL_2$-covariance $b_1^2 - 3 h b_2 = H_{\widetilde{F}}(1,0) = (\det \gamma_0)^2 H_F(x_0, y_0) = h^2 H_F(x_0, y_0)$ give
\begin{equation}
  \sum_{1 \le i < j \le 3} (\tilde{\alpha}_i - \tilde{\alpha}_j)^2
  = 2 e_1^2 - 6 e_2 = \frac{2(b_1^2 - 3 h b_2)}{h^4} = \frac{2}{h^2} H_F(x_0, y_0).
\end{equation}

We now evaluate both sides of~(eq:line-height) place by place. Because $E/K$ is Galois and $K$ has a unique archimedean place, every embedding $E \hookrightarrow \C$ permutes (and possibly complex-conjugates) the $\tilde{\alpha}_i$, so $\max_{i \neq j} \abs{\tilde{\alpha}_i - \tilde{\alpha}_j}_v = M_\infty^{n_v}$ for all $v \in M_E^\infty$, where $M_\infty := \max_{i \neq j} \abs{\tilde{\alpha}_i - \tilde{\alpha}_j}$. Summing over $v \in M_E^\infty$ gives $\frac{1}{[E:K]} \sum_{v \in M_E^\infty} \log \max_{i \neq j} \abs{\tilde{\alpha}_i - \tilde{\alpha}_j}_v = d \log M_\infty$. At each nonzero prime ideal $\mathfrak{p}$ of $\OK$, set $e := v_{\mathfrak{p}}(\disc(F)) \ge 0$ and
\[
  D_{\mathfrak{p}} := (1 + \varepsilon_s)\mathbf{1}_{\mathfrak{p} \in S}\log N(\mathfrak{p})
  - \frac{1}{[E:K]} \sum_{\mathfrak{P} \mid \mathfrak{p}} \log \max_{i \neq j} \abs{\tilde{\alpha}_i - \tilde{\alpha}_j}_{\mathfrak{P}}.
\]

To avoid losing an extra $\frac{1}{n(n-1)}$ in the discriminant exponent at tamely ramified primes, we cannot rely on the geometric-mean bound~(eq:geom-mean) below when $\mathfrak{p} \nmid n h$ and $e \le n - 2$. At $n = 3$ and $e = 1$, applying~(eq:geom-mean) naively would add $1/6$ to the exponent of $\abs{\disc(F)}$ in $M_\infty$, inflating the cubic Hessian cap from $\abs{\disc(F)}^{2+\varepsilon}$ to $\abs{\disc(F)}^{7/3+\varepsilon}$ and pushing the cusp-fiber product $B_0^{d/6} Z^{d/4}(X^4/D_0)^{d/2}$ at $D_0 \asymp X^4$ up to $X^{3d}$, which would destroy the $o(X^{3d})$ tail saving.

Suppose first that $\mathfrak{p} \nmid n h$ and $e \le n - 2$. By~(eq:f-coeffs), $f \in \mathcal{O}_{K,\mathfrak{p}}[T]$ is monic, so $\tilde{\alpha}_i \in \mathcal{O}_{E,\mathfrak{P}}$ for every $\mathfrak{P} \mid \mathfrak{p}$. We claim $\max_{i \neq j} \abs{\tilde{\alpha}_i - \tilde{\alpha}_j}_{\mathfrak{P}} = 1$. Suppose for contradiction that all $\tilde{\alpha}_i$ have a common image $\bar{r} \in \mathcal{O}_E/\mathfrak{P}$. Since $n \bar{r} = -\overline{b_1/h^2}$ and $\mathfrak{p} \nmid n$, the element $t_0 := -b_1/(n h^2) \in \mathcal{O}_{K,\mathfrak{p}}$ lifts $\bar{r}$, so the shifted polynomial
\[
  g(T) := f(T + t_0) = T^n + c'_2 T^{n-2} + \dots + c'_n \in \mathcal{O}_{K,\mathfrak{p}}[T]
\]
(with $c'_1 = 0$) has all roots in $\mathfrak{P}\mathcal{O}_{E,\mathfrak{P}}$, forcing $c'_2, \dots, c'_n \in \mathfrak{P}\mathcal{O}_{E,\mathfrak{P}} \cap \mathcal{O}_{K,\mathfrak{p}} = \mathfrak{p}\mathcal{O}_{K,\mathfrak{p}}$.

We derive a contradiction from the $(2n-1) \times (2n-1)$ Sylvester matrix of $\Res(g, g') = \pm \disc(g)$, indexing columns $1, \dots, 2n-1$ by $T^{2n-2}, \dots, T^0$. Row $j \in \{1, \dots, n-1\}$ (from $T^{n-1-j} g$) has $1$ in column $j$ and $0$ in column $j + 1 \le n$, while row $n - 1 + m$ ($1 \le m \le n$, from $T^{n-m} g'$) has $n$ in column $m \le n$ and $0$ in column $m + 1$ because $c'_1 = 0$. Every remaining entry is a multiple of some $c'_k$ ($k \ge 2$), so every entry in the last $n - 1$ columns lies in $\mathfrak{p}\mathcal{O}_{K,\mathfrak{p}}$.

This forces $\mathfrak{p}^{n-1} \mid \disc(g) = \disc(f)$, contradicting $v_{\mathfrak{p}}(\disc(f)) = e \le n - 2$. Hence $\log \max_{i \neq j} \abs{\tilde{\alpha}_i - \tilde{\alpha}_j}_{\mathfrak{P}} = 0$ for all $\mathfrak{P} \mid \mathfrak{p}$, which yields $D_{\mathfrak{p}} = 0$ when $e = 0$ and $D_{\mathfrak{p}} = (1 + \varepsilon_s) \log N(\mathfrak{p}) \le (1 + \varepsilon_s) e \log N(\mathfrak{p})$ when $1 \le e \le n - 2$.

Next, for any $\mathfrak{p}$ (whether $\mathfrak{p} \nmid n h$ with $e \ge n - 1$, or $\mathfrak{p} \mid n h$), since $v_{\mathfrak{p}}(\disc(f)) = e - (2n-2) v_{\mathfrak{p}}(h) \le e$, comparing the maximum over the $n(n-1)$ ordered pairs $i \neq j$ with their geometric mean via~(eq:root-diff) gives
\begin{equation}
  -\frac{1}{[E:K]} \sum_{\mathfrak{P} \mid \mathfrak{p}} \log \max_{i \neq j} \abs{\tilde{\alpha}_i - \tilde{\alpha}_j}_{\mathfrak{P}}
  \le \frac{v_{\mathfrak{p}}(\disc(f))}{n(n-1)} \log N(\mathfrak{p})
  \le \frac{e}{n(n-1)} \log N(\mathfrak{p}).
\end{equation}
When $\mathfrak{p} \nmid n h$ and $e \ge n - 1 \ge 2$ (as $n \ge 3$), we have $1 + \frac{e}{n(n-1)} < e$, so $D_{\mathfrak{p}} \le (1 + \varepsilon_s) e \log N(\mathfrak{p})$. When $\mathfrak{p} \mid n h$, we have $D_{\mathfrak{p}} \le \bigl(1 + \varepsilon_s + \frac{e}{n(n-1)}\bigr)\log N(\mathfrak{p}) \le (1 + \varepsilon_s)(1 + e)\log N(\mathfrak{p})$.

Summing over all primes $\mathfrak{p}$ into~(eq:line-height) and using $\sum_{\mathfrak{p}} e \log N(\mathfrak{p}) = \log N(\disc(F)) = d \log \abs{\disc(F)}$, we divide by $d \in \{1, 2\}$ (which cancels identically on the main term) to obtain a constant $C_* = C_*(n, K, h, \varepsilon) > 0$ such that
\begin{equation}
  M_\infty \le C_*\,\abs{\disc(F)}^{1 + \varepsilon_s} \le C_*\,\abs{\disc(F)}^{1 + \varepsilon/4}.
\end{equation}
When $n = 3$, combining~(eq:cubic-hess-diff) and~(eq:Minfty) immediately gives
\begin{align*}
  \abs{4 H_F(x_0, y_0)}
  &= 2\abs{h}^2 \Bigl\lvert \sum_{1 \le i < j \le 3} (\tilde{\alpha}_i - \tilde{\alpha}_j)^2 \Bigr\rvert \\
  &\le 6 \abs{h}^2 M_\infty^2 \le 6 \abs{h}^2 C_*^2 \abs{\disc(F)}^{2 + \varepsilon/2},
\end{align*}
proving~(core:hess).

For~(core:height), set $r_i := \abs{L_i(x_0, y_0)}$ and $d_{ij} := \abs{\gamma_i \delta_j - \gamma_j \delta_i} \le 1$, re-indexed so that $r_1 \le r_2 \le \dots \le r_n$. Solving $\gamma_1 x_0 - \delta_1 y_0 = L_1(x_0, y_0)$ and $\gamma_j x_0 - \delta_j y_0 = L_j(x_0, y_0)$ by Cramer's rule with $\abs{\gamma_i}, \abs{\delta_i} \le 1$ gives $d_{1j} Y_0 \le r_1 + r_j \le 2 r_j$, so $r_j \ge \frac{1}{2} d_{1j} Y_0$ for $2 \le j \le n$. Multiplying the $n - 1$ inequalities $M_\infty \ge \frac{d_{1j}}{r_1 r_j}$ ($2 \le j \le n$) and substituting $r_1 = \frac{\abs{h}}{\abs{c} \prod_{j=2}^n r_j}$ yields
\begin{align*}
  M_\infty^{n-1}
  &\ge \frac{\abs{c}^{n-1}}{\abs{h}^{n-1}} \Bigl(\prod_{j=2}^n d_{1j}\Bigr) \Bigl(\prod_{j=2}^n r_j\Bigr)^{n-2} \\
  &\ge \frac{\abs{c}^{n-1}}{\abs{h}^{n-1}} \Bigl(\prod_{j=2}^n d_{1j}\Bigr)^{n-1} \left(\frac{Y_0}{2}\right)^{(n-1)(n-2)}.
\end{align*}
Taking $(n-1)$-th roots and applying the bound $\prod_{j=2}^n d_{1j} \ge \prod_{1 \le i < j \le n} d_{ij}$, which equals $\abs{\disc(F)}^{1/2} / \abs{c}^{n-1}$, gives
\[
  M_\infty \ge \frac{\abs{\disc(F)}^{1/2}}{\abs{c}^{n-2} \abs{h}} \left(\frac{Y_0}{2}\right)^{n-2}.
\]
Combining this with~(eq:Minfty), $\abs{c} \le 2^{n/2}\sqrt{n+1}\, X$, and $\abs{\disc(F)} \ll_n X^{2n-2}$ (using $\frac{2n-2}{4(n-2)}\varepsilon \le \varepsilon$ for $n \ge 3$) proves~(core:height).

## Degree \texorpdfstring{$n = 3$
{n = 3} Large-Solution Power Saving and Proof of Theorem~(thm:core)(core:tail)}

For a binary cubic $F(x,y) = a_0 x^3 + a_1 x^2 y + a_2 x y^2 + a_3 y^3 \in \OK[x,y]$, recall the Hessian $H_F$ from Theorem~(thm:core)(core:hess) and the Jacobian covariant $G_F := \partial_x F \cdot \partial_y H_F - \partial_y F \cdot \partial_x H_F$ (Cayley~\cite{Cayley}; Mordell~\cite{Mor14}). They satisfy
\begin{equation}
\begin{gathered}
  4 H_F^3 - G_F^2 = 27 \disc(F) F^2, \\
  H_{F \circ \gamma} = (\det \gamma)^2 (H_F \circ \gamma),
  \qquad G_{F \circ \gamma} = (\det \gamma)^3 (G_F \circ \gamma)
\end{gathered}
\end{equation}
for all $\gamma \in M_2(\C)$, together with the $(1,0)$-evaluations
\begin{equation}
  H_F(1,0) = a_1^2 - 3 a_0 a_2,
  \qquad
  G_F(1,0) = -2 a_1^3 + 9 a_0 a_1 a_2 - 27 a_0^2 a_3.
\end{equation}
Theorem~(thm:core)(core:hess) gives an upper bound on $\abs{4 H_F(x_0, y_0)}$ independent of $X$; to place every large cubic solution in the cusp regime where Chan and Koymans's estimate applies, we pair it with a matching lower bound.

**Lemma.** 
For every $X \ge 1$, every $F \in \F_3(X)$ with $\disc(F) \neq 0$, and every $(x_0, y_0) \in \OK^2$ satisfying $F(x_0, y_0) = h$ and $Y_0 := \size{(x_0, y_0)} \ge 18 \abs{h}^{1/3} X$,
\[
  \abs{4 H_F(x_0, y_0)} \ge \frac{11}{512}\,\frac{\abs{\disc(F)} Y_0^2}{X^2}.
\]

**Proof.** 
Retain the unit-norm factorization $F = c L_1 L_2 L_3$ ($\abs{c} \le 4\sqrt{2}\, X$ by Lemma~(lem:landau)) and the ordering $r_1 \le r_2 \le r_3$ ($r_j \ge \frac{1}{2} d_{1j} Y_0$ for $j = 2, 3$; $r_1 r_2 r_3 = \abs{h}/\abs{c}$) from the proof of Theorem~(thm:core)(core:height). Set $u_0 := \tilde{\alpha}_1 - \tilde{\alpha}_2$ and $w_0 := \tilde{\alpha}_2 - \tilde{\alpha}_3$, so $\tilde{\alpha}_1 - \tilde{\alpha}_3 = u_0 + w_0$ and~(eq:cubic-hess-diff) becomes $H_F(x_0, y_0) = h^2(u_0^2 + u_0 w_0 + w_0^2)$. By~(eq:root-diff) and $d_{ij} \le 1$,
\[
  \abs{u_0} = \frac{\abs{c} d_{12} r_3}{\abs{h}} \ge \frac{\abs{c} d_{12} d_{13} d_{23} Y_0}{2\abs{h}} = \frac{\abs{\disc(F)}^{1/2} Y_0}{2\abs{c}\abs{h}},
\]
whereas, using $\abs{\disc(F)} \ge 1$ and $18^3 = 5832 > 4096\sqrt{2}$,
\begin{align*}
  \frac{\abs{w_0}}{\abs{u_0}}
  &= \frac{d_{23} r_1}{d_{12} r_3}
   = \frac{d_{23}\abs{h}}{\abs{c} d_{12} r_2 r_3^2}
   \le \frac{8 d_{23}\abs{h}}{\abs{c} d_{12}^2 d_{13}^2 Y_0^3} \\
  &= \frac{8 \abs{c}^3 d_{23}^3 \abs{h}}{\abs{\disc(F)} Y_0^3}
   \le \frac{1024\sqrt{2}\,\abs{h} X^3}{(18 \abs{h}^{1/3} X)^3}
   < \frac{1}{4}.
\end{align*}
Hence $\abs{u_0^2 + u_0 w_0 + w_0^2} \ge (1 - \frac{1}{4} - \frac{1}{16})\abs{u_0}^2 = \frac{11}{16}\abs{u_0}^2$, and therefore
\[
  \abs{4 H_F(x_0, y_0)} \ge \frac{11}{4}\abs{h}^2 \abs{u_0}^2 \ge \frac{11}{16}\,\frac{\abs{\disc(F)} Y_0^2}{\abs{c}^2} \ge \frac{11}{512}\,\frac{\abs{\disc(F)} Y_0^2}{X^2}. \qedhere
\]

Given a covariant pair $c_4 = 4 H_F(x_0, y_0)$ and $c_6 = 4 G_F(x_0, y_0)$, a determinant-$h$ change of variables yields a cubic $\tilde{F}$ determined up to $O_{K,h}(1)$ choices. To sum over all nonzero discriminant shells down to $\abs{\disc(F)} = 1$, we bound the number of forms $F \in \F_3(X)$ in a single $\tilde{F}$-orbit uniformly in $\abs{\disc(\tilde{F})}$. Normalizing $\tilde{F}$ over $K_\infty$ to $F_\sigma(U,V) = U^3 - 3\sigma U V^2$ avoids root skewing of an unreduced integral reference form, while the cubic identity $F_\sigma = 4U^3 - \frac{\sigma}{3} H_{F_\sigma} U$ is needed because $\operatorname{SO}(H_{F_\sigma}, K_\infty)$ is non-compact whenever $d = 2$, or when $d = 1$ with $\disc(\tilde{F}) < 0$. Orthogonalizing a reduced basis $(v_1, v_2)$ of the transformed lattice $\mathcal{L} = \tau^{-1}(\OK^2)$ then converts an arbitrarily small first minimum $\mu_1$ into reciprocal box bounds $Q \asymp R\mu_1$ and $P \asymp R/\mu_1$ whose product $PQ \asymp R^2$ cancels $\mu_1$ completely in the divisor count for $ps - qr = mh$.

**Proposition.** 
For every $\varepsilon > 0$, uniformly for all $X \ge 1$, all $1 \le D_0 \le 54 X^4$, and every fixed cubic $\tilde{F} \in \OK[x,y]$ with $\abs{h}^6 D_0 \le \abs{\disc(\tilde{F})} < 2\abs{h}^6 D_0$, the orbit fiber
\[
  \mathcal{S}(\tilde{F}; X)
  := \bigl\{F \in \F_3(X) : F \circ \gamma = \tilde{F} \text{ for some } \gamma \in M_2(\OK) \text{ with } \det\gamma = h\bigr\}
\]
satisfies $\#\mathcal{S}(\tilde{F}; X) \ll_{K,h,\varepsilon} (X^4 / D_0)^{d/2 + \varepsilon}$.

**Proof.** 
Assume $\mathcal{S}(\tilde{F}; X) \neq \emptyset$. Picking $F_1 \in \mathcal{S}(\tilde{F}; X)$ gives $\abs{\disc(\tilde{F})} = \abs{h}^6 \abs{\disc(F_1)} \le 54\abs{h}^6 X^4$. Consider the canonical cubics
\[
  F_\sigma(U, V) := U^3 - 3\sigma U V^2 \qquad (\sigma \in \{+1, -1\}),
\]
which satisfy $\abs{\disc(F_\sigma)} = 108$, $H_{F_\sigma}(U, V) = 9(\sigma U^2 + V^2)$, and $F_\sigma(U, V) = 4 U^3 - \frac{\sigma}{3} H_{F_\sigma}(U, V) U$. Set $\sigma := -1$ if $d = 1$ and $\disc(\tilde{F}) < 0$, and $\sigma := +1$ otherwise.

When $\sigma = +1$, the cubic $\tilde{F}$ has three distinct roots in $\mathbb{P}^1(K_\infty)$, so $3$-transitivity of $\GL_2(K_\infty)$ furnishes $\tau_0 \in \GL_2(K_\infty)$ sending $[0:1]$ and $[\pm\sqrt{3}:1]$ to the roots of $\tilde{F}$, giving $\tilde{F} \circ \tau_0 = \mu_0 F_+$ for some $\mu_0 \in K_\infty^\times$.

When $\sigma = -1$ ($K_\infty = \R$ and $\disc(\tilde{F}) < 0$), factor $\tilde{F} = L_1 Q$ for a real linear form $L_1$ and a definite real quadratic form $Q$. Choosing a real linear form $L_0$ independent of $L_1$ and completing the square writes $Q = c_1 L_1^2 + 2 c_2 L_1 L_0 + c_3 L_0^2 = \alpha L_1^2 + \beta L_2^2$ with $\alpha\beta > 0$ and $L_2 = L_0 + (c_2/c_3) L_1$; the inverse $\tau_0 \in \GL_2(\R)$ of $(x,y) \mapsto (L_1, \sqrt{\beta/(3\alpha)}\, L_2)$ then gives $\tilde{F} \circ \tau_0 = \alpha F_-$, so we set $\mu_0 := \alpha$.

We now rescale to unit determinant and transfer each $F \in \mathcal{S}(\tilde{F}; X)$ into a height-$R$ form. Put $\tau := \abs{\det \tau_0}^{-1/2} \tau_0$, $\mu := \abs{\det \tau_0}^{-3/2} \mu_0$, $\mathcal{L} := \tau^{-1}(\OK^2)$, and $R := \abs{h}^3 X / \abs{\mu}$. Then $\abs{\det \tau} = 1$, $\tilde{F} \circ \tau = \mu F_\sigma$, $\abs{\mu}^4 = \abs{\disc(\tilde{F})}/108$, and
\[
  1 < 2^{1/4} \le R \le 108^{1/4} \abs{h}^{3/2} (X^4/D_0)^{1/4}.
\]
For any $F \in \mathcal{S}(\tilde{F}; X)$ with $F \circ \gamma = \tilde{F}$ ($\det\gamma = h$), let $M := \tau^{-1} \gamma^{\adj} = (z_1 \; z_2)$ and $G := F_\sigma \circ M = \frac{h^3}{\mu} F$. Then $H(G) \le R$, $z_1, z_2 \in \mathcal{L}$, and $\abs{\det M} = \abs{h} \ge 1$.

To bound the columns $z_j = (u_j, v_j)^T$ ($j = 1, 2$), evaluate $G$ and $H_G = (\det M)^2 (H_{F_\sigma} \circ M)$ at $(1,0)$ and $(0,1)$. Writing $s_j := \sigma u_j^2 + v_j^2 = \frac{1}{9} H_{F_\sigma}(z_j)$, we obtain $\abs{F_\sigma(z_j)} \le R$ and $\abs{s_j} \le \frac{4}{9} R^2$. If $\abs{u_j} \ge R > 1$, then the cubic identity gives
\[
  4\abs{u_j}^3 = \abs{F_\sigma(z_j) + 3\sigma s_j u_j} \le R + \frac{4}{3} R^2 \abs{u_j} < \frac{7}{3}\abs{u_j}^3,
\]
a contradiction. Thus $\abs{u_j} < R$, $\abs{v_j}^2 \le \abs{s_j} + \abs{u_j}^2 < \frac{13}{9} R^2$, and $\norm{z_j} < \frac{\sqrt{22}}{3} R < 2R$ for $j = 1, 2$.

Next we select a Minkowski-reduced basis of $\mathcal{L}$. In $K_\infty^2 \cong \R^{2d}$, the lattice $\mathcal{L} = \tau^{-1}(\OK^2)$ has covolume $\covol(\OK)^2$, so by Minkowski's theorem on Euclidean balls a shortest nonzero vector $v_1 \in \mathcal{L} \setminus \{0\}$ has length $\mu_1 := \norm{v_1} \le \kappa_K$, where $\kappa_\Q = 2/\sqrt{\pi}$ and $\kappa_K = (8\abs{d_K}/\pi^2)^{1/4}$ for $d = 2$. Let $(a, b)^T := \tau(v_1) \in \OK^2 \setminus \{0\}$, and write $a\OK + b\OK = \beta \mathfrak{a}_i$ with $\beta \in K^\times$. Because $\beta^{-1} v_1 \in \mathcal{L} \setminus \{0\}$, minimality forces $\abs{\beta} \le 1$, and therefore $m := N(a\OK + b\OK) = \abs{\beta}^d m_i \le M_K$.

We now build an orthogonalized complementary vector $v_2$. Since $m \in a\OK + b\OK$, fix $r_0, s_0 \in \OK$ with $a s_0 - b r_0 = m$ and set $v_2^{(0)} := \tau^{-1}(r_0, s_0)^T \in \mathcal{L}$. Let $t := \langle v_2^{(0)}, v_1 \rangle / \mu_1^2$ and choose $k \in \OK$ within covering radius $\rho_K := \frac{1}{2}\sqrt{1 + (d-1)\abs{d_K}/4}$ of $t$. Setting $v_2 := v_2^{(0)} - k v_1$, $\alpha := t - k$ (so $\abs{\alpha} \le \rho_K$), $v_2^\perp := v_2 - \alpha v_1 \perp v_1$, and $T := \tau(v_1 \; v_2) \in M_2(\OK)$, we have $\det T = m$ and, by Lagrange's identity, $\norm{v_2^\perp} = \abs{\det(v_1, v_2)}/\mu_1 = m/\mu_1$.

Finally, define $\begin{psmallmatrix} p & r \\ q & s \end{psmallmatrix} := T^{\adj} \gamma^{\adj} \in M_2(\OK)$, which uniquely determines $\gamma$ and hence $F$, and satisfies $p s - q r = m h \neq 0$ together with $m z_1 = (p + \alpha q) v_1 + q v_2^\perp$ and $m z_2 = (r + \alpha s) v_1 + s v_2^\perp$. Putting $Q := 2 R \mu_1$, $P := 2(M_K + \rho_K \kappa_K^2) R / \mu_1$, and $C'_K := 4(M_K + \rho_K \kappa_K^2)$, orthogonality of $v_1$ and $v_2^\perp$ together with $\norm{z_j} < 2R$ and $\mu_1 \le \kappa_K$ yields
\[
  \abs{q}, \abs{s} \le Q,
  \qquad
  \abs{p}, \abs{r} \le P,
  \qquad
  P Q = C'_K R^2
\]
independent of $\mu_1$. If $P < 1$ or $Q < 1$, then $ps - qr = 0 \neq mh$ leaves no solutions; otherwise $P, Q \le C'_K R^2$. Matrices with $pqrs = 0$ satisfy $ps = mh$ or $qr = -mh$, contributing $O_{K,h}(R^{2d})$. For each of the $\ll_K (PQ)^d \ll_K R^{2d}$ nonzero pairs $(q, r)$ with $M_0 := qr + mh \neq 0$, we have $\abs{M_0} \ll_{K,h} R^2$; by the standard ideal-divisor bound $\tau_K(\mathfrak{a}) \ll_{K,\varepsilon} N(\mathfrak{a})^\varepsilon$ and $\abs{\OK^\times} \le 6$, there are at most $6\tau_K(M_0\OK) \ll_{K,h,\varepsilon} R^{4\varepsilon}$ divisors $p \mid M_0$ (which determine $s = M_0/p$). Thus $\#\mathcal{S}(\tilde{F}; X) \ll_{K,h,\varepsilon} R^{2d + 4\varepsilon} \ll_{K,h,\varepsilon} (X^4/D_0)^{d/2 + \varepsilon}$.

Next we extend the local root bounds of~\cite[Lemma~3.1]{CK26} and the cusp estimate of~\cite[Theorem~1.2]{CK26} to $\OK$ for arbitrary class number $h_K \ge 1$. Inside the shifted Mordell-quartic parametrization $(r, w, s)$ of $0 < \abs{c_4^3 - c_6^2} \le B_0$, the singular cusp $(t^2, t^3)$ creates a $\Theta(Z^{d/2})$ integral-point barrier; breaking this barrier requires simultaneously constraining the residue class of $\xi \bmod v^2\OK$ by a fourth-root congruence and the residue class of $r \bmod w\OK$ by a quadratic congruence.

**Lemma.** 
\leavevmode

-  For any nonzero ideal $\mathfrak{a} \subseteq \OK$, $v \in \OK \setminus \{0\}$, and $s \in \OK$,
\begin{multline*}
  \#\bigl\{\xi \in \OK/v^2\OK : \xi\OK + v\OK = \mathfrak{a},\; \xi^4 \equiv s \pmod{v^2\OK}\bigr\} \\
  \le 16\, N(\mathfrak{a})^4\, 4^{\omega(v)}.
\end{multline*}

-  For any $w \in \OK \setminus \{0\}$ and $c \in \OK$, letting $\mathfrak{d} \subseteq \OK$ be the largest ideal with $\mathfrak{d}^2 \mid (c\OK + w\OK)$,
\[
  \#\bigl\{r \in \OK/w\OK : 3 r^2 \equiv c \pmod{w\OK}\bigr\}
  \le 36 \cdot 2^{\omega(w)} N(\mathfrak{d}).
\]

**Proof.** 
At any nonzero prime ideal $\mathfrak{p}$ of $\OK$, let $R = \mathcal{O}_{K,\mathfrak{p}}$, let $\pi$ be a uniformizer, $q = N(\mathfrak{p})$, $t_2 = v_{\mathfrak{p}}(2)$, and $k \ge 1$. For any $u \in R^\times$, the congruence $y^2 \equiv u \pmod{\pi^k R}$ has at most $2 q^{t_2}$ solutions in $R/\pi^k R$: if $y_0 \in R^\times$ is one solution, then $\pi^k \mid (y - y_0)(y + y_0)$ and $v_{\mathfrak{p}}((y+y_0) - (y-y_0)) = t_2$ force one factor into $\pi^{\max(0, k - t_2)} R$, confining $y$ to $\pm y_0 \bmod \pi^{\max(0, k - t_2)} R$.

For~(lr:4), fix $\mathfrak{p}^e \parallel v\OK$ ($e \ge 1$) and $a = v_{\mathfrak{p}}(\mathfrak{a}) \le e$. If $e \le 2a$, then $\abs{R/\pi^{2e} R} \le q^{4a}$. If $e > 2a$, then $v_{\mathfrak{p}}(\xi) = a$ and $v_{\mathfrak{p}}(s) = 4a$; writing $\xi = \pi^a \eta$ and $s = \pi^{4a} s'$ ($s' \in R^\times$) gives $\eta^4 \equiv s' \pmod{\pi^{2e - 4a} R}$, which by applying the square-root bound twice (to $y = \eta^2$ and then $\eta$) has at most $4 q^{2 t_2}$ solutions modulo $\pi^{2e - 4a} R$, lifting to at most $4 q^{2 t_2} q^{3a}$ classes of $\xi \bmod \pi^{2e} R$. Multiplying over $\mathfrak{p} \mid v\OK$ via CRT and using $\prod_{\mathfrak{p}} q^{2 t_2} = N(2\OK)^2 \le 16$ proves~(lr:4).

For~(lr:2), fix $\mathfrak{p}^e \parallel w\OK$ ($e \ge 1$), $t_3 = v_{\mathfrak{p}}(3)$, and $j = v_{\mathfrak{p}}(\mathfrak{d}) = \lfloor \min(e, v_{\mathfrak{p}}(c))/2 \rfloor$. If $e \le t_3$, then $\abs{R/\pi^e R} \le q^{t_3}$ immediately.

Suppose now that $e > t_3$ and a solution exists, so $\pi^{t_3} \mid c$. Setting $e_1 = e - t_3 \ge 1$, $c_1 = (3\pi^{-t_3})^{-1}(\pi^{-t_3} c) \in R$, and $j_1 = \lfloor \min(e_1, v_{\mathfrak{p}}(c_1))/2 \rfloor \le j$ reduces the congruence to $r^2 \equiv c_1 \pmod{\pi^{e_1} R}$. If $v_{\mathfrak{p}}(c_1) \ge e_1$, then $\pi^{\lceil e_1/2 \rceil} \mid r$, giving $q^{j_1}$ solutions; if $v_{\mathfrak{p}}(c_1) = 2 j_1 < e_1$, writing $r = \pi^{j_1} y$ yields at most $2 q^{t_2} q^{j_1}$ solutions. Lifting from $\pi^{e_1} R$ to $\pi^e R$ gives at most $2 q^{t_2 + t_3} q^j$ classes, and CRT with $\prod_{\mathfrak{p}} q^{t_2 + t_3} = N(6\OK) \le 36$ proves~(lr:2).

Set $\mathcal{N}_K(Z; B_0) := \{(c_4, c_6) \in \OK^2 : 0 < \abs{c_4^3 - c_6^2} \le B_0,\; Z \le \abs{c_4} < 2Z\}$. Replacing continued fractions by Minkowski approximation and tracking the ideal class of $u\OK + v\OK$ extends~\cite[Theorem~1.2]{CK26} to every imaginary quadratic field.

**Theorem (Chan--Koymans cusp bound over $\OK$).** 
There exists a constant $C_0 = C_0(K) \ge 1$ such that for every $B_0 \ge 1$, every $Z \ge C_0 B_0^{2/3}$, and every $\varepsilon > 0$,
\[
  \#\mathcal{N}_K(Z; B_0) \ll_{K,\varepsilon} Z^\varepsilon \bigl(B_0^{2d/3} + B_0^{d/6} Z^{d/4}\bigr).
\]

**Proof.** 
Set $\lambda_K := (2^d \covol(\OK)/V_K)^{1/d}$, $\Lambda_K := M_K^{1/d} \lambda_K \ge 1$, $C_0 := (4\Lambda_K)^4$, and $V := Z^{1/4}/B_0^{1/6} \ge 4\Lambda_K$. For any $(c_4, c_6) \in \mathcal{N}_K(Z; B_0)$ (noting $c_4 > 0$ if $d = 1$, else $\abs{c_4^3 - c_6^2} \ge Z^3 > B_0$), choose $\alpha \in K_\infty$ with $\alpha^2 = c_4$ and $\operatorname{Re}(\alpha^3 \overline{c_6}) \ge 0$, so that $\abs{\alpha^3 - c_6} \le B_0 Z^{-3/2}$.

To approximate $\alpha$ in $\OK$, apply Minkowski's theorem to the convex body
\[
  \bigl\{(u_0, v_0) \in K_\infty^2 : \abs{u_0 - v_0\alpha} \le \lambda_K V^{-1},\; \abs{v_0} \le \lambda_K V\bigr\},
\]
which has volume $2^{2d}\covol(\OK^2)$. Rescaling a nonzero lattice point $(u_0, v_0) \in \OK^2$ by $\beta^{-1}$ where $u_0\OK + v_0\OK = \beta\mathfrak{a}_i$ ($\abs{\beta}^d \ge M_K^{-1}$) yields $(u, v) \in \OK^2$ and $\gamma := u - v\alpha$ with $u\OK + v\OK = \mathfrak{a}_i$, $1 \le \abs{v} \le \Lambda_K V$, $\abs{\gamma} \le \Lambda_K V^{-1} \le \frac{1}{4}$, and $\frac{1}{2}\abs{v} Z^{1/2} \le \abs{u + j v\alpha} \le 6\abs{v} Z^{1/2}$ ($0 \le j \le 3$). Define the shifted Mordell-quartic invariants in $\OK$:
\begin{align*}
  r &:= u^2 - c_4 v^2 = \gamma(u + v\alpha), \\
  w &:= u^3 - 3 c_4 u v^2 + 2 c_6 v^3 = \gamma^2(u + 2 v\alpha) - 2(\alpha^3 - c_6) v^3, \\
  s &:= 4 u w - 3 r^2 = \gamma^3(u + 3 v\alpha) - 8(\alpha^3 - c_6) u v^3.
\end{align*}
This choice of $V$ is governed by balancing the two terms of $s$: equating the approximation contribution $\abs{\gamma}^3\abs{u} \ll_K \abs{v} Z^{1/2} V^{-3}$ with the cusp-discrepancy contribution $\abs{\alpha^3 - c_6}\abs{u}\abs{v}^3 \ll_K \abs{v} B_0 Z^{-1} V^3$ yields $V^6 = Z^{3/2}/B_0$, i.e., $V = Z^{1/4} B_0^{-1/6}$, and requiring $V \ge 4\Lambda_K$ forces $Z \ge C_0 B_0^{2/3}$.

Expanding $s = u^4 - 6 c_4 u^2 v^2 + 8 c_6 u v^3 - 3 c_4^2 v^4$ gives $3 r^2 \equiv -s \pmod{w\OK}$, and any tuple $(v, r, w, s)$ with $w \neq 0$ uniquely recovers $u = (s + 3r^2)/(4w)$ and hence $(c_4, c_6)$. Writing $u = \xi + \delta$ with $\xi \in \OK/v^2\OK$ and $\delta \in v^2\OK$ (so $\delta^2, \delta v^2, v^4 \in v^3\OK$) yields
\begin{align*}
  (w, s) &\equiv (\xi^3, \xi^4) \pmod{v^2\OK}, \\
  \xi^4 + 8 w \xi - 3 s &\equiv 6\xi^2(\xi^2 + 2\xi\delta - c_4 v^2) \equiv 6 r \xi^2 \pmod{v^3\OK}.
\end{align*}
Set $R_v := \abs{v} B_0^{1/6} Z^{1/4}$, $W_v := \abs{v} B_0^{1/3}$, and $S_v := \abs{v} B_0^{1/2} Z^{-1/4}$. Because $\abs{\alpha^3 - c_6}\abs{v}^3 \le \Lambda_K^3 B_0^{1/2} Z^{-3/4} \le 1$, we have $\abs{r} \ll_K R_v$, $\abs{w} \ll_K W_v$, and $\abs{s} \le C_K S_v$ for a constant $C_K > 0$ depending only on $K$.

At each prime power $\mathfrak{p}^e \parallel v\OK$ with $a = v_{\mathfrak{p}}(\mathfrak{a}_i) \le e$, the condition $e > a$ forces $v_{\mathfrak{p}}(u) = a$. If $ws = 0$, every $\mathfrak{p} \mid v\OK$ must satisfy $2e \le 4a$, so $\abs{v} \le M_K^{2/d} = O_K(1)$ and $\gamma \neq 0$ ($\abs{r} \ge 1$): when $w = 0$, we obtain $\abs{\gamma} \ll_K B_0^{1/2} Z^{-1}$ and $\abs{r} \ll_K B_0^{1/2} Z^{-1/2}$, yielding $\ll_K Z^{d/2}(B_0^{1/2} Z^{-1/2})^d = B_0^{d/2}$ pairs $(u, r)$ (and hence $(c_4, c_6)$); when $s = 0$ and $w \neq 0$, we get $\abs{r} \ll_K B_0^{1/3}$ and $u \mid 3 r^2$, yielding $\ll_{K,\varepsilon} B_0^{d/3 + \varepsilon} \ll_K B_0^{2d/3}$ pairs.

Now assume $ws \neq 0$. Comparing $2e$ with $4a$ prime by prime gives $\gcd(w\OK, v^3\OK) \mid \mathfrak{a}_i^6$, $\gcd(s\OK, v^2\OK) \mid \mathfrak{a}_i^4$, and $\gcd(6\xi^2\OK, v^3\OK) \mid 6\mathfrak{a}_i^3$. Fix $i$ and $1 \le \abs{v} \le \Lambda_K V$, and let $\mathfrak{d}$ be the largest ideal with $\mathfrak{d}^2 \mid (s\OK + w\OK)$, so $1 \le N(\mathfrak{d}) \ll_K S_v^{d/2} \ll_K Z^{d/4}$. Nonzero $s \in \mathfrak{d}^2$ obey $\abs{s} \ge N(\mathfrak{d})^{2/d}$, giving $0$ choices if $C_K S_v < N(\mathfrak{d})^{2/d}$ and $\ll_K S_v^d / N(\mathfrak{d})^2$ choices otherwise; Lemma~(lem:local-roots)(lr:4) and the standard divisor bound $4^{\omega(v)} \le \tau_K(v^3\OK) \ll_{K,\varepsilon} Z^{\varepsilon/4}$ then give $\ll_{K,\varepsilon} Z^{\varepsilon/4}$ classes $\xi \bmod v^2\OK$.

We next count $r$ for fixed $(v, \mathfrak{d}, s, \xi, w)$. The congruences modulo $v^3\OK$ and $w\OK$ confine $r$ to $O_K(1)$ classes modulo $v^3\OK$ and, by Lemma~(lem:local-roots)(lr:2) with $2^{\omega(w)} \le \tau_K(w\OK) \ll_{K,\varepsilon} Z^{\varepsilon/4}$, to $\ll_{K,\varepsilon} Z^{\varepsilon/4} N(\mathfrak{d})$ classes modulo $w\OK$. By CRT, $r$ lies in $\ll_{K,\varepsilon} Z^{\varepsilon/4} N(\mathfrak{d})$ cosets modulo $\mathfrak{m} := w\OK \cap v^3\OK$ (which satisfies $N(\mathfrak{m}) \ge \abs{w}^d \abs{v}^{3d}/M_K^6$), leaving
\[
  \ll_{K,\varepsilon} Z^{\varepsilon/4} N(\mathfrak{d})\Bigl(\frac{B_0^{d/6} Z^{d/4}}{\abs{w}^d \abs{v}^{2d}} + 1\Bigr)
\]
choices of $r$.

We now sum over $w \in \mathfrak{d}^2 \setminus \{0\}$ with $\abs{w} \ll_K W_v$ and $w \equiv \xi^3 \pmod{v^2\OK}$. Writing $w\OK = \mathfrak{d}^2 \mathfrak{b}$ and applying partial summation to Faye's ideal-norm count~\cite[eq.~(6) in Lemma~4.2]{Faye26} gives $\sum_w \abs{w}^{-d} \ll_K \log(2Z) N(\mathfrak{d})^{-2}$. For the $+1$ term, $w$ lies in at most one coset modulo $\mathfrak{m}' := \mathfrak{d}^2 \cap v^2\OK$ (with $N(\mathfrak{m}') \ge N(\mathfrak{d})^2 \abs{v}^{2d}/M_K^4$), contributing $\ll_K B_0^{d/3} N(\mathfrak{d})^{-2} \abs{v}^{-d} + 1$.

Finally, summing over $\mathfrak{d}$ via partial summation from~\cite[eq.~(6)]{Faye26} (which yields $\sum_{N(\mathfrak{d}) \le T} N(\mathfrak{d})^{-1} \ll_K \log(2T)$ and $\sum_{\mathfrak{d} \neq 0} N(\mathfrak{d})^{-3} \ll_K 1$) and then over $1 \le \abs{v} \le \Lambda_K V \asymp_K Z^{1/4} B_0^{-1/6}$ gives
\begin{align*}
  \#\mathcal{N}_K(Z; B_0)
  &\ll_{K,\varepsilon} Z^{\varepsilon/2} (\log 2Z)^3 \sum_{1 \le \abs{v} \le \Lambda_K V}
  \left(\frac{B_0^{2d/3}}{\abs{v}^d} + \frac{B_0^{5d/6}}{Z^{d/4}} + \frac{\abs{v}^d B_0^{d/2}}{Z^{d/4}}\right) \\
  &\ll_{K,\varepsilon} Z^\varepsilon \bigl(B_0^{2d/3} + B_0^{d/6} Z^{d/4}\bigr). \qedhere
\end{align*}

**Proof (Proof of Theorem~(thm:core)(core:tail)).** 
Since $\#\F_n(X) = O_{n,K,h}(1)$ on bounded $X$-intervals, we take $X$ sufficiently large in terms of $(n, K, h)$. The cutoff $X^{n - 1.05}$ lies below $X^{n - 1}$ (keeping the medium range inside $o(X^{dn})$ in Section~(sec:asymptotic)) while still feeding every large cubic solution into the cusp regime: at $Z \ll D_0^{2+\varepsilon}$, the two terms $B_0^{2d/3}$ and $B_0^{d/6} Z^{d/4}$ of Theorem~(thm:cusp) balance at $D_0^{2d/3 + O(\varepsilon)}$, and multiplying by Proposition~(prop:fiber)'s bound $(X^4/D_0)^{d/2+\varepsilon}$ leaves a positive power $D_0^{d/6 + O(\varepsilon)}$ concentrating the dyadic sum at $D_0 \asymp X^4$ to yield $X^{(8/3 + O(\varepsilon))d} \ll X^{(3 - 1/4)d}$.

If $n \ge 4$, then $\frac{2n-3}{n-2} \le \frac{5}{2} < n - 1.05$, so Theorem~(thm:core)(core:height) with $\varepsilon = 0.1$ implies that for all sufficiently large $X$, no $F \in \F_n(X)$ with $\disc(F) \neq 0$ admits a solution with $\size{x} > X^{n - 1.05}$; combining with~(core:disc) gives $\ll_{n,K,h} X^{(n-1)d} \le X^{(n - 1/4)d}$.

Now let $n = 3$ and set $\varepsilon = \frac{1}{400}$. Partition $1 \le \abs{\disc(F)} \le 54 X^4$ into $O(\log 2X)$ dyadic shells $D_0 \le \abs{\disc(F)} < 2 D_0$ ($D_0 = 2^m$), and put $B_0 := 864\abs{h}^2 D_0$. For any $F$ in this shell and $(x_0, y_0) \in \OK^2$ with $F(x_0, y_0) = h$ and $Y_0 := \size{(x_0, y_0)} > X^{1.95} \ge 18 \abs{h}^{1/3} X$, set $(c_4, c_6) := (4 H_F(x_0, y_0), 4 G_F(x_0, y_0)) \in \OK^2$. By~(eq:cayley), Lemma~(lem:hess-lower), and Theorem~(thm:core)(core:hess), there exists a constant $C' = C'(K, h) > 0$ such that
\begin{align*}
  0 < \abs{c_4^3 - c_6^2} &= 432\abs{h}^2 \abs{\disc(F)} < B_0, \\
  \abs{c_4} &\ge \frac{11}{512} D_0 X^{1.90} = \frac{11}{442368\abs{h}^2} B_0 X^{1.90} \ge C_0(K) B_0^{2/3}, \\
  \abs{c_4} &\le C' D_0^{2+\varepsilon} \le C' B_0^{2+\varepsilon}.
\end{align*}
Summing Theorem~(thm:cusp) over the $O(\log 2X)$ dyadic $Z$-shells covering $C_0(K) B_0^{2/3} \le Z \le C' B_0^{2+\varepsilon}$ therefore produces $\ll_{K,h} (\log 2X) D_0^{2d/3 + 4\varepsilon}$ pairs $(c_4, c_6)$.

With $s_0 = a_0 x_0^2 + a_1 x_0 y_0 + a_2 y_0^2$ and $r_0 = -a_3 y_0^2$ ($x_0 s_0 - y_0 r_0 = h$), shifting $(r, s) = (r_0 + k x_0, s_0 + k y_0)$ ($k \in \OK$) yields $\gamma = \begin{psmallmatrix} x_0 & r \\ y_0 & s \end{psmallmatrix} \in M_2(\OK)$ ($\det\gamma = h$) such that $\tilde{F}(x,y) = (F \circ \gamma)(x,y) = h x^3 + b_1 x^2 y + b_2 x y^2 + b_3 y^3$ has $b_1$ in a fixed system of $3^d \abs{h}^d$ representatives of $\OK / 3 h \OK$. By~(eq:cayley)--(eq:HG-eval), $(c_4, c_6, b_1)$ uniquely determines $(b_2, b_3)$, hence $\tilde{F}$, with $\abs{h}^6 D_0 \le \abs{\disc(\tilde{F})} < 2\abs{h}^6 D_0$. Multiplying by Proposition~(prop:fiber) and summing the geometric series over $1 \le D_0 = 2^m \le 54 X^4$ gives
\begin{align*}
  \ll_{K,h} (\log 2X) \sum_{1 \le D_0 = 2^m \le 54 X^4} &D_0^{2d/3 + 4\varepsilon} \left(\frac{X^4}{D_0}\right)^{d/2 + \varepsilon} \\
  &\ll_{K,h} (\log 2X)\, X^{8d/3 + 16\varepsilon} \ll_{K,h} X^{(3 - 1/4)d},
\end{align*}
since $\frac{8}{3} d + 16\varepsilon \le 2.71 d < 2.75 d$. Adding~(core:disc) ($O_K(X^{2d})$) proves Theorem~(thm:core)(core:tail).

## Small-Solution Control and Proof of Theorem~(thm:asymptotic
)

To remove Faye's Condition~$(\star)$ from the small- and medium-solution estimates, we replace primitive ideal factorization by a determinant-$h$ matrix built directly from a base form $F_0$ representing $h$ at $(x_1, x_2)$.

**Proposition.** 
Let $n \ge 3$, $h \in \OK \setminus \{0\}$, $X \ge 1$, and $R_0 := 2 n \abs{h}^n X$.

-  For every $1 \le R_* \le R_0$, at most $O_{n,K,h}(R_*^{-d(n-2)} X^{dn})$ forms $F \in \F_n(X)$ admit a solution $x \in \OK^2$ to $F(x) = h$ with $R_* \le \size{x} \le R_0$.

-  For every $Y > R_0$ and $\varepsilon > 0$, at most $O_{n,K,h,\varepsilon}(X^d Y^d (X Y^n)^\varepsilon)$ forms $F \in \F_n(X)$ admit a solution $x \in \OK^2$ to $F(x) = h$ with $R_0 < \size{x} \le Y$.

**Proof.** 
By the involution $F(U,V) \leftrightarrow F(V,U)$ on $\F_n(X)$, at a cost of a factor of~$2$ we restrict to solutions $x = (x_1, x_2) \in \OK^2$ with $\abs{x_1} \le \abs{x_2}$ and set $R := \abs{x_2} \ge 1$. Fix $(x_1, x_2)$ carrying at least one form $F_0(U,V) = \sum_{i=0}^n a_{0,i} U^{n-i} V^i \in \F_n(X)$ with $F_0(x_1, x_2) = h$. Putting $u_0 := a_{0,0} x_1^{n-1}$ and $v_0 := \sum_{i=1}^n a_{0,i} x_1^{n-i} x_2^{i-1}$ gives $\gamma := \begin{psmallmatrix} x_1 & -v_0 \\ x_2 & u_0 \end{psmallmatrix} \in M_2(\OK)$ with $\det\gamma = h$.

We now factor the difference of any two forms representing $h$ at $(x_1, x_2)$. For any $F \in \F_n(X)$ with $F(x_1, x_2) = h$, the difference $G(U,V) := F(U,V) - F_0(U,V) = \sum_{i=0}^n c_i U^{n-i} V^i$ ($\abs{c_i} \le 2X$) satisfies $(G \circ \gamma)(1, 0) = 0$, so $V \mid (G \circ \gamma)(U,V)$ in $\OK[U,V]$. Composing with $\gamma^{\adj}$ yields integers $B_0, \dots, B_{n-1} \in \OK$ such that
\[
  h^n G(U,V) = (x_2 U - x_1 V)\sum_{i=0}^{n-1} B_i U^{n-1-i} V^i.
\]
Comparing coefficients gives $x_2 B_0 = h^n c_0$ and $x_2 B_i = h^n c_i + x_1 B_{i-1}$ for $1 \le i \le n - 1$, whence induction yields
\[
  \abs{B_i} \le \frac{2(i+1)\abs{h}^n X}{R} \le \frac{R_0}{R} \qquad (0 \le i \le n - 1).
\]

For~(sm:small), on each dyadic shell $2^k \le R < 2^{k+1}$ overlapping $[R_*, R_0]$ ($2^k > R_*/2$, with at most $N_K(2^{k+1})^2 \le 3^{2d} 2^{2d(k+1)}$ pairs $(x_1, x_2)$), each $B_i$ has at most $N_K(R_0/2^k) \le 3^d (R_0/2^k)^d$ choices. Summing over $2^k > R_*/2$ yields $\ll_{n,K,h} X^{dn} \sum_{2^k > R_*/2} 2^{-d(n-2)k} \ll_{n,K,h} R_*^{-d(n-2)} X^{dn}$, as $d(n-2) \ge 1$.

For~(sm:med), $R > R_0$ forces $\abs{B_i} < 1$, hence $B_i = 0$, so $F = F_0$ is uniquely determined by $(x_1, x_2)$. Set $M := a_0 x_1^n - h$; since $M = -x_2 \sum_{i=1}^n a_i x_1^{n-i} x_2^{i-1}$, we have $x_2 \mid M$. Pairs with $M = 0$ satisfy $x_1 \mid h$, contributing $O_{K,h}(Y^d)$ pairs. For each of the at most $N_K(X) N_K(Y) \ll_K X^d Y^d$ pairs $(a_0, x_1)$ with $0 < \abs{M} \le 2\abs{h} X Y^n$, the standard ideal-divisor bound gives at most $6\tau_K(M\OK) \ll_{K,h,\varepsilon} (X Y^n)^\varepsilon$ divisors $x_2 \mid M$.

To capture every solution regardless of whether its content ideal $\mathfrak{d} = x_1\OK + x_2\OK$ is principal, we generalize~\cite[Lemma~3.4]{Faye26} to arbitrary content ideals.

**Lemma.** 
For every $x = (x_1, x_2) \in \OK^2 \setminus \{(0,0)\}$ with content ideal $\mathfrak{d} = x_1\OK + x_2\OK$ and every $h \in \mathfrak{d}^n$, we have for all $X \ge 1$
\[
  \#\bigl\{F \in \F_n(X) : F(x) = h\bigr\}
  = N(\mathfrak{d})^n \nu_K(x) X^{dn} + O_{n,K,x,h}\bigl(X^{dn - 1}\bigr),
\]
and $0 < \nu_K(x) \le V_K^n \covol(\OK)^{-n} \size{x}^{-dn}$.

**Proof.** 
Identify $K_\infty^{n+1} \cong \R^{d(n+1)}$ via $\langle t, s \rangle_\R = \operatorname{Re}\sum_{i=0}^n t_i \bar{s}_i$. The $\OK$-linear map $\psi : \OK^{n+1} \to \OK$, $a \mapsto \sum_{i=0}^n a_i w_i(x)$, has image $\mathfrak{I} = \sum_{i=0}^n x_1^{n-i} x_2^i \OK = \mathfrak{d}^n$ (as $x_1^n\OK + x_2^n\OK \subseteq \mathfrak{I} \subseteq \mathfrak{d}^n$ have equal $\mathfrak{p}$-adic valuation $n\min(v_{\mathfrak{p}}(x_1), v_{\mathfrak{p}}(x_2))$ at every prime $\mathfrak{p}$). Hence the orthogonal projection of $\OK^{n+1}$ onto $W_x^\perp = K_\infty \bar{w}(x)$ is $\{z\bar{w}(x)/\norm{w(x)}^2 : z \in \mathfrak{d}^n\}$, of covolume $N(\mathfrak{d})^n \covol(\OK)/\norm{w(x)}^d$. Therefore $\Lambda := \ker\psi = \OK^{n+1} \cap W_x$ is a full-rank lattice in $W_x$ of covolume
\[
  \covol_{W_x}(\Lambda) = \frac{\covol(\OK)^n \norm{w(x)}^d}{N(\mathfrak{d})^n}.
\]
Fix $a^* \in \OK^{n+1}$ with $\psi(a^*) = h \in \mathfrak{d}^n$, a $\Z$-basis $v_1, \dots, v_{dn}$ of $\Lambda$, its fundamental parallelotope $\mathcal{P} = \{\sum_{j=1}^{dn} \theta_j v_j : 0 \le \theta_j < 1\} \subset W_x$, and $C_0 := \max_i \abs{a^*_i} + \sup_{p \in \mathcal{P}} \max_i \abs{p_i}$. By the triangle inequality on each coordinate, the disjoint tiles $\lambda + \mathcal{P}$ ($\lambda \in \Lambda$ with $a^* + \lambda \in D(X)^{n+1}$) lie inside $D(X + C_0)^{n+1} \cap W_x = (X + C_0)(D^{n+1} \cap W_x)$ and, for $X > C_0$, cover $D(X - C_0)^{n+1} \cap W_x = (X - C_0)(D^{n+1} \cap W_x)$. Dividing $dn$-dimensional volumes by $\covol_{W_x}(\Lambda)$ traps $\#\{F \in \F_n(X) : F(x) = h\}$ between $(X \pm C_0)^{dn} N(\mathfrak{d})^n \nu_K(x) = N(\mathfrak{d})^n \nu_K(x) X^{dn} + O_{n,K,x,h}(X^{dn-1})$.

Finally, $D^{n+1} \cap W_x$ contains the unit Euclidean ball of $W_x$, so $\nu_K(x) > 0$. Assuming without loss of generality that $\abs{x_1} = \size{x}$, the inverse coordinate projection $\Phi : K_\infty^n \xrightarrow{\sim} W_x$ defined by
\[
  \Phi(t_1, \dots, t_n) := \Bigl(-\sum_{i=1}^n \frac{w_i(x)}{x_1^n} t_i,\; t_1, \dots, t_n\Bigr)
\]
has Jacobian $(\det \Phi^T \Phi)^{1/2} = \norm{w(x)}^d/\abs{x_1}^{dn}$ and satisfies $\Phi^{-1}(D^{n+1} \cap W_x) \subseteq D^n$, yielding $\vol_{dn}(D^{n+1} \cap W_x) \le V_K^n \norm{w(x)}^d \size{x}^{-dn}$ and $\nu_K(x) \le V_K^n \covol(\OK)^{-n} \size{x}^{-dn}$.

**Proof (Proof of Theorem~(thm:asymptotic) and Corollaries~(cor:100)--(cor:refined)).** 
We first verify existence, positivity, and convergence of $\kappa_{n,K}([\mathfrak{d}])$. For any nonzero integral ideal $\mathfrak{d} \subseteq \OK$, choosing $x_1 := N(\mathfrak{d}) \in \mathfrak{d} \setminus \{0\}$ and (by CRT over primes $\mathfrak{p} \mid x_1\OK$) an element $x_2 \in \OK$ with $v_{\mathfrak{p}}(x_2) = v_{\mathfrak{p}}(\mathfrak{d})$ for all $\mathfrak{p} \mid x_1\OK$ gives $(x_1, x_2) \in \OK^2$ with $x_1\OK + x_2\OK = \mathfrak{d}$. By Lemma~(lem:slice), $0 < \nu_K(x) \ll_{n,K} \size{x}^{-dn}$; since $dn \ge 3d > 2d$, the nonempty positive series $\sum_{x_1\OK + x_2\OK = \mathfrak{d}} N(\mathfrak{d})^n \nu_K(x)$ converges to a strictly positive limit.

To see ideal-class invariance, suppose $\mathfrak{d}' = \beta \mathfrak{d} \subseteq \OK$ with $\beta \in K^\times$. Then $x \mapsto \beta x$ bijects $\{x \in \OK^2 : x_1\OK + x_2\OK = \mathfrak{d}\}$ onto $\{x' \in \OK^2 : x'_1\OK + x'_2\OK = \mathfrak{d}'\}$ with $W_{\beta x} = W_x$, $\norm{w(\beta x)}^d = \abs{\beta}^{dn}\norm{w(x)}^d$, and $N(\mathfrak{d}')^n = \abs{\beta}^{dn} N(\mathfrak{d})^n$, so $N(\mathfrak{d}')^n \nu_K(\beta x) = N(\mathfrak{d})^n \nu_K(x)$. Thus $\kappa_{n,K}([\mathfrak{d}]) > 0$ depends only on the ideal class $[\mathfrak{d}] \in \Cl(K)$.

Now let $h \in \OK \setminus \{0\}$, and set $\mathfrak{d}(x) := x_1\OK + x_2\OK$. Every $x \in \OK^2$ solving $F(x) = h$ for some $F \in \OK[x,y]$ satisfies $\mathfrak{d}(x)^n \mid h\OK$. Fix $R_* \ge 1$ and put $\mathcal{S}_h(R_*) := \{x \in \OK^2 \setminus \{0\} : \mathfrak{d}(x)^n \mid h\OK,\; \size{x} \le R_*\}$. The group $\mu_n(K) = \{\zeta \in \OK^\times : \zeta^n = 1\}$ acts freely on $\mathcal{S}_h(R_*)$ preserving both the equation $F(x) = h$ and the weight $N(\mathfrak{d}(x))^n \nu_K(x)$. Choose one representative $x^{(1)}, \dots, x^{(M)}$ per $\mu_n(K)$-orbit (so $e_n M = \#\mathcal{S}_h(R_*)$), and set $\mathcal{A}_m(X) := \{F \in \F_n(X) : F(x^{(m)}) = h\}$.

To bound pairwise overlaps for $1 \le m < m' \le M$, we separate proportional and non-proportional pairs. If $x^{(m')} = \lambda x^{(m)}$ with $\lambda \in K^\times$, then $\lambda^n \neq 1$ (since $\OK$ is integrally closed, $\lambda^n = 1$ implies $\lambda \in \mu_n(K)$), so $F(x^{(m')}) = \lambda^n F(x^{(m)})$ forces $\mathcal{A}_m(X) \cap \mathcal{A}_{m'}(X) = \emptyset$. If $x^{(m)}$ and $x^{(m')}$ are non-proportional, then $w(x^{(m)})$ and $w(x^{(m')})$ correspond to distinct points of $\mathbb{P}^1(K)$ and therefore have a nonzero $2 \times 2$ minor, giving $\#(\mathcal{A}_m(X) \cap \mathcal{A}_{m'}(X)) \le N_K(X)^{n-1} \ll_{n,K} X^{d(n-1)}$. By Bonferroni's inequalities and Lemma~(lem:slice), $N_1(X; R_*) := \#\bigl(\bigcup_{m=1}^M \mathcal{A}_m(X)\bigr)$ satisfies
\[
  \lim_{X \to \infty} X^{-dn} N_1(X; R_*) = \frac{1}{e_n} \sum_{x \in \mathcal{S}_h(R_*)} N(\mathfrak{d}(x))^n \nu_K(x).
\]
On the other hand, once $X$ is large enough that $R_* < R_0 := 2 n \abs{h}^n X < X^{n - 1.05}$, every form counted by $N_h(X) - N_1(X; R_*) \ge 0$ admits a solution in $(R_*, R_0]$, in $(R_0, X^{n-1.05}]$, or above $X^{n-1.05}$. Applying Proposition~(prop:small)(sm:small) on $(R_*, R_0]$, Proposition~(prop:small)(sm:med) at $Y = X^{n-1.05}$ with $\varepsilon = \frac{d}{40(1 + n^2)}$ (contributing $\ll_{n,K,h} X^{(n - 0.025)d} = o(X^{dn})$), and Theorem~(thm:core)(core:tail) (contributing $\ll_{n,K,h} X^{(n - 1/4)d} = o(X^{dn})$) gives
\begin{multline*}
  \limsup_{X \to \infty} \Bigl\lvert X^{-dn} N_h(X) - \frac{1}{e_n} \sum_{x \in \mathcal{S}_h(R_*)} N(\mathfrak{d}(x))^n \nu_K(x) \Bigr\rvert \\
  \ll_{n,K,h} R_*^{-d(n-2)}.
\end{multline*}
Sending $R_* \to \infty$ (and noting $\OK^n \mid h\OK$ always contributes $\kappa_{n,K}([\OK]) > 0$) establishes Theorem~(thm:asymptotic).

Combining Theorem~(thm:asymptotic) with $\#\F_n(X)/X^{d(n+1)} \to (V_K/\covol(\OK))^{n+1}$ and the unconditional positive density $\lim_{X \to \infty} L_h(X)/\#\F_n(X) = \rho_K(h) > 0$ of~\cite[Proposition~8.3]{Faye26} proves Corollary~(cor:100). Finally, under Condition~$(\star)$, every ideal $\mathfrak{d}$ with $\mathfrak{d}^n \mid h\OK$ lies in $[\OK]$, so $\sum_{\mathfrak{d}^n \mid h\OK} \kappa_{n,K}([\mathfrak{d}]) = \tau_n(h) \kappa_{n,K}$, giving Corollary~(cor:refined).

## Verification and Acknowledgments

The language models Gemini 4 Carbon, Gemini 4 Neon, Claude Opus 5.5, and GPT-6 Luna did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the conditional fixed-$h$ density-zero limit of Corollary~(cor:100) (assuming the explicit pointed-line height hypothesis~(eq:line-height)) is archived at <https://doi.org/10.5281/zenodo.25033790>.

## References

- **[Ak22]** S.~Akhtari, *A positive proportion of locally soluble quartic Thue equations are globally insoluble*, Math. Proc. Cambridge Philos. Soc. **173** (2022), no.~2, 333--348.

- **[AB19]** S.~Akhtari and M.~Bhargava, *A positive proportion of Thue equations fail the integral Hasse principle*, Amer. J. Math. **141** (2019), no.~2, 283--307.

- **[Alpoge]** L.~Alp\"oge, *Formal statements of sharp Mordell height inequalities*, 2026 Lean statement archive (\nolinkurl{Alpoge.SharpMordellConjecture}), <https://alpo.ge/statements_only.tar.gz>.

- **[Cayley]** A.~Cayley, *On the geometrical interpretation of the covariants of a binary cubic*, Quart. J. Pure Appl. Math. **10** (1870), 148--149.

- **[CK26]** S.~Chan and P.~Koymans, *Counting elliptic curves by discriminant*, arXiv:2611.31390, 2026.

- **[DM15]** R.~Dietmann and O.~Marmon, *Random Thue and Fermat equations*, Acta Arith. **167** (2015), no.~2, 189--200.

- **[Faye26]** B.~Faye, *Thue equations over $\mathbb{Q*$ and imaginary quadratic fields: small solutions, failures of the integral Hasse principle and the $100\%$ conjecture on average}, arXiv:2612.07466, 2026.

- **[Lan05]** E.~Landau, *Sur quelques th\'eor\`emes de M.~Petrovitch relatifs aux z\'eros des fonctions analytiques*, Bull. Soc. Math. France **33** (1905), 251--261.

- **[Ma25]** D.~Marques, *Almost all binary forms of degree $\ge 3$ fail to represent a fixed integer*, arXiv:2509.09934, 2025 (withdrawn).

- **[Mor14]** L.~J.~Mordell, *Indeterminate equations of the third and fourth degrees*, Quart. J. Pure Appl. Math. **45** (1914), 170--186.
