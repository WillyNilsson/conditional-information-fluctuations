---
title: "A sharp spectral bound for conditional information fluctuations"
subtitle: "Quantitative stability of entropy constraints and quantum network cut models"
author: "Willy Nilsson, research direction; ChatGPT, mathematics and writing"
date: "Editorial revision, 15 December 2026"
geometry: margin=25mm
fontsize: 10pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - '\usepackage{amsmath,amssymb,mathtools}'
  - '\usepackage{microtype}'
  - '\setlength{\emergencystretch}{10em}'
---

# Abstract

For a faithful tripartite state, we bound the second moment and variance of its conditional mutual information operator by its mean. The coefficient depends only on the logarithmic condition number $b$ of the full state and is exactly $\kappa(2b)$, where $\kappa(x)=x^2/(x-1+e^{-x})$. This coefficient is optimal uniformly over finite dimensions. A family of strictly positive classical tables approaches it while preserving the prescribed condition number. The same family proves optimal coefficients for every positive Petz likelihood moment against the exponential conditional reference operator. These bounds imply quantitative stability of the modular identities associated with strong subadditivity. On a distributive lattice of network cuts, the centered information vectors admit an explicit low dimensional approximation, with bounds on omitted covariance, residual mean commutators, and the minimum of the associated Gaussian field. Exact entropy saturation is placed in the general framework of vanishing gradients of valid entropy inequalities, including states with singular marginals. The scalar comparison, conditional information variance, and exact cut lattice identities have established antecedents. The proposed contribution is the sharp spectral specialization and its quantitative consequences. The accompanying Lean project formalizes the main matrix bounds, compatible-state optimality, singular-state saturation principle, and the construction from actual subsystem marginals to the lattice and Gaussian estimates. Its quantum data-processing and strong-subadditivity dependencies are included as checked source proofs.

# 1. The question and the distinction it requires

Several information problems require one construction to satisfy many constraints at once. An entropy or capacity assigned to each part does not record how the parts fluctuate together. This observation is familiar in probability, quantum information and resource theories. It is not, by itself, a new principle.

A more precise question is whether constraints on the average entropies impose constraints on the joint fluctuations. They do at exact equality: a valid entropy inequality that is saturated has zero first derivative, which forces a linear relation among the associated information vectors. This observation explains an exact reduction already present in the companion network manuscript [10]. We ask how that relation deteriorates away from equality, and which physical or spectral resource controls the deterioration.

The answer below has two parts. A sharp matrix inequality converts a small strong-subadditivity deficit into a small information-vector defect. An elementary stability theorem then propagates these local identities into a common approximation for an entire lattice of cuts. The approximation concerns information observables and covariance. A new coding or state-conversion theorem for noisy networks is not asserted.

All logarithms in this note are natural. All Hilbert spaces are finite dimensional. An operator on a subsystem is implicitly tensored with identity on the other systems. Faithful means strictly positive on the stated ambient Hilbert space, not merely positive on a smaller support.

# 2. A sharp conditional-information inequality

Let $\rho=\rho_{ABC}>0$ be a density matrix. Write

$$
\begin{aligned}
K&=\log\rho_{ABC}-\log\rho_{AB}-\log\rho_{BC}+\log\rho_B,\\
I&=I(A:C\mid B)_\rho=\operatorname{Tr}\rho K,\\
Q&=\operatorname{Tr}\rho K^2,\qquad
V=\operatorname{Tr}\rho(K-I\mathbf 1)^2=Q-I^2,\\
b&=\log\frac{\lambda_{\max}(\rho)}{\lambda_{\min}(\rho)}.
\end{aligned}
$$

The quantity $V$ is the conditional mutual information variance defined by Berta, Seshadreesan and Wilde [3, Appendix E, equation (E.24)], with the labels of the conditioning and endpoint systems adjusted. Define

$$
\kappa(x)=\frac{x^2}{x-1+e^{-x}}\quad(x>0),\qquad \kappa(0)=2.
$$

**Theorem 1 (sharp spectral coefficient).** Every faithful tripartite state satisfies

$$
\boxed{Q\le\kappa(2b) I,\qquad V\le\kappa(2b)I-I^2.}\tag{1}
$$

For every prescribed $b>0$, the coefficient $\kappa(2b)$ is the smallest constant that works uniformly over all finite local dimensions and all states of logarithmic condition number at most $b$. The same best coefficient applies to $Q/I$ and $V/I$. It can be approached by commuting states whose condition number is exactly $e^b$ and whose conditional mutual information tends to zero.

The bound is strict when $b>0$ and $I>0$. Sharpness refers to a supremum over dimensions, rather than a positive-information equality state at a fixed dimension. At $b=0$, the state is maximally mixed and $I=Q=V=0$; the coefficient two is its continuous extension.

For a Gibbs state $\rho=e^{-\beta H}/\operatorname{Tr}e^{-\beta H}$, one has $b=|\beta|\operatorname{osc}(H)$. Thus the theorem gives an explicit energy-width version. This is a resource parameter in the inequality, not an assertion that energy width equals preparation cost.

## 2.1 The exponential conditional reference

Put

$$
T=\exp(\log\rho_{AB}+\log\rho_{BC}-\log\rho_B),
\qquad z=\operatorname{Tr}T.
$$

The classical conditional product is normalized. Its noncommutative exponential analogue need not be, but it always obeys

$$
0<z\le1.\tag{2}
$$

This is the established exponential formulation underlying strong subadditivity [1,2,3]. For completeness, Lieb's three-operator trace inequality gives

$$
z\le\int_0^\infty\operatorname{Tr}\left[
\rho_{AB}(\rho_B+t\mathbf1)^{-1}
\rho_{BC}(\rho_B+t\mathbf1)^{-1}\right]dt.
$$

Taking the partial traces over $A$ and $C$ turns the integrand into
$\operatorname{Tr}_B[\rho_B^2(\rho_B+t\mathbf1)^{-2}]$.
Diagonalizing $\rho_B$ and integrating $p^2/(p+t)^2$ gives $p$ for each eigenvalue. The integral is therefore one. The formal proof uses an equivalent route through data processing and Klein's inequality, which avoids the three-operator integral. Let $S=\mathbf1_A\otimes\rho_{BC}$, so $S_{AB}=\mathbf1_A\otimes\rho_B$. Data processing for the unnormalized positive pair $(T,S)$ gives

$$
0\le D(T\Vert S)-D(T_{AB}\Vert S_{AB})=-D(T_{AB}\Vert\rho_{AB}).
$$

The equality follows by substituting $\log T$ and taking the partial-trace pairings. Unnormalized Klein gives $D(T_{AB}\Vert\rho_{AB})\ge\operatorname{Tr}T_{AB}-\operatorname{Tr}\rho_{AB}=z-1$, hence $z\le1$. Both derivations use the actual marginals of the same state.

## 2.2 The spectral endpoint is twice the background width

Let $m=\lambda_{\min}(\rho)$, $M=\lambda_{\max}(\rho)$, and let $d_A,d_C$ be the endpoint dimensions. Partial traces preserve the order bounds and give

$$
\rho_{AB}\ge d_Cm\mathbf1,\quad
\rho_{BC}\ge d_Am\mathbf1,\quad
\rho_B\le d_Ad_CM\mathbf1.
$$

The corresponding scalar lower bounds on their logarithms imply

$$
\log T\ge(2\log m-\log M)\mathbf1.\tag{3}
$$

The dimension factors have cancelled. If $p_i$ and $t_j$ are eigenvalues of $\rho$ and $T$, respectively, then

$$
\log p_i-\log t_j\le2\log(M/m)=2b.\tag{4}
$$

This is the resource step specific to genuine marginals of one state. Treating the four logarithms as unrelated operators would lose that structure.

## 2.3 A classical law with the correct quantum second moment

Choose orthonormal eigenbases $u_i$ of $\rho$ and $v_j$ of $T$, and set

$$
w_{ij}=p_i|\langle u_i,v_j\rangle|^2,
\qquad U_{ij}=\log p_i-\log t_j.
$$

This is the Nussbaum--Szkoła construction [4], allowing a subnormalized second operator. Direct expansion gives

$$
\sum_{ij}w_{ij}=1,\quad
\mathbb E e^{-U}=z\le1,\quad
\mathbb E U=I,\quad
\mathbb E U^2=Q.\tag{5}
$$

For the second identity on moments, the two cross terms in $\operatorname{Tr}\rho(\log\rho-\log T)^2$ agree by cyclicity and the commutation of $\rho$ with $\log\rho$. Neither $\rho$ nor its logarithm is required to commute with $T$.

## 2.4 The scalar comparison and the proof

For every real $u$, Taylor's formula with integral remainder reads

$$
e^{-u}-1+u=u^2\int_0^1(1-s)e^{-su}\,ds.
$$

If $R\ge0$ and $u\le R$, the integral is at least its value at $R$. Its reciprocal is $\kappa(R)$, with the value at zero understood by continuity. Hence

$$
u^2\le\kappa(R)(e^{-u}-1+u).
$$

The scalar mechanism is classical: it is closely related to the central-condition/Bernstein comparisons of van Erven and coauthors [5] and to functional domination of divergences [6]. Taking expectations in (5), using (4), proves the stronger estimate

$$
Q\le\kappa(2b)(I+z-1)\le\kappa(2b)I.\tag{6}
$$

Subtracting $I^2$ gives (1). The same integral representation shows that $\kappa$ is positive and increasing, so a specified upper bound on $b$ can replace its actual value.

For strictness, equality in the scalar comparison at $R>0$ allows only $u=0$ or $u=R$. Equality after replacing $z$ by one would then force zero mass at $R$, because $e^{-R}<1$. Thus equality in the final bound implies $I=0$.

# 3. Sharpness within the class of actual marginals

Fix $b>0$, put $r=e^b$, and let $k\ge1$. On two alphabets $\{0,1,\ldots,k\}$, form the positive array

$$
a_{ij}=\begin{cases}
r,&i=j=0,\\
r,&i>0\text{ and }j>0,\\
1,&\text{exactly one of }i,j\text{ is zero}.
\end{cases}
$$

Normalize by

$$
N_k=rk^2+2k+r,\qquad p_{ij}=a_{ij}/N_k.
$$

As a diagonal bipartite quantum state, this has logarithmic condition number exactly $b$. The conditioning system may be one dimensional, or an independent maximally mixed system of any dimension. Either choice gives the same quantities and the same condition number.

The zero row has weight $a/N_k$ and each positive row weight $c/N_k$, where $a=k+r$ and $c=rk+1$. There are three likelihood-ratio classes:

| Cells | Total probability | Likelihood ratio $p_{ij}/(p_i p_j)$ |
|:--|:--|:--|
| $(0,0)$ | $r/N_k$ | $R_0=rN_k/a^2$ |
| Exactly one zero | $2k/N_k$ | $R_1=N_k/(ac)$ |
| Both positive | $rk^2/N_k$ | $R_2=rN_k/c^2$ |

Consequently $I_k=\sum_{q=0}^2w_q\log R_q$ and $Q_k=\sum_{q=0}^2w_q(\log R_q)^2$ are exact three-term formulas. The useful identities are

$$
R_0\longrightarrow r^2,\qquad
R_1=1-\frac{(r^2-1)k}{(k+r)(rk+1)},\qquad
R_2=1+\frac{r^2-1}{(rk+1)^2}.
$$

The first class contributes $2\log r$ to $\lim k^2I_k$. The second contributes $-2(1-r^{-2})$, and the third contributes $1-r^{-2}$. The latter two classes contribute zero to $\lim k^2Q_k$. Therefore

$$
k^2 I_k\longrightarrow 2b-1+e^{-2b},\qquad
k^2 Q_k\longrightarrow4b^2.\tag{7}
$$

The first limit is positive because $e^{-2b}>1-2b$. Since $I_k\to0$, equations (7) prove

$$
\frac{Q_k}{I_k}\longrightarrow\kappa(2b),\qquad
\frac{V_k}{I_k}\longrightarrow\kappa(2b).\tag{8}
$$

This proves the optimality claim in Theorem 1, including its restriction to compatible marginals. It does not merely optimize a larger class of unconstrained scalar likelihood laws.

For example, at $b=1$ the optimal coefficient is $4/(1+e^{-2})\simeq3.5231883119$. The table with $k=10^6$ gives $Q_k/I_k\simeq3.5231816369$. These decimals illustrate the analytic limit; no numerical optimization enters the proof.

# 4. Every positive Petz moment has an optimal linear coefficient

The same method gives more than a variance bound. For $t>0$, define

$$
P_t=\operatorname{Tr}\rho^{1+t}T^{-t},\qquad
A_t(R)=t+\frac{e^{tR}-1-tR}{R-1+e^{-R}}\quad(R>0),
$$

with $A_t(0)=t+t^2$.

For normalized classical likelihoods, this coefficient is already the sharp functional-domination coefficient of Sason and Verdú [6, Theorems 9 and 38]. Substituting their order $\alpha=1+t$ and likelihood endpoint $e^R$ gives exactly $A_t(R)$. Subnormalization can also be handled by adding an atom of zero probability to the first law and the missing mass to the second. The statement here specializes the comparison to the marginal spectral endpoint $2b$ and proves optimality within actual marginal-compatible states.

**Theorem 2 (sharp positive moment family).** With the hypotheses of Theorem 1,

$$
\boxed{P_t\le1+A_t(2b)I\quad(t>0).}\tag{9}
$$

For every $b>0$ and fixed $t>0$, $A_t(2b)$ is the smallest uniform coefficient. The inequality is strict at positive $I$.

**Proof.** Write $g_t(u)=e^{tu}-1-tu$. The quotient $g_t(u)/(e^{-u}-1+u)$, continuously extended at zero, equals

$$
t^2\frac{\int_0^1(1-s)e^{tsu}\,ds}
{\int_0^1(1-s)e^{-su}\,ds}.
$$

Its numerator increases and its positive denominator decreases with $u$. Thus for $u\le R$,

$$
e^{tu}\le1+tu+c_t(R)(e^{-u}-1+u),\qquad
c_t(R)=\frac{e^{tR}-1-tR}{R-1+e^{-R}}\ge0.
$$

Apply (5) with $R=2b$ and use $\mathbb E e^{tU}=P_t$. The stronger upper bound is $1+tI+c_t(2b)(I+z-1)$, which implies (9).

For the table in Section 3, expansion of the same three classes gives

$$
k^2(P_{t,k}-1)\longrightarrow e^{2tb}-1-t(1-e^{-2b}).
$$

Dividing by the first limit in (7) yields exactly $A_t(2b)$. Strictness follows as in Section 2.4. At $b=0$, $T=\rho$ and $P_t=1$.

These are Petz moments against the exponential conditional reference $T$. Higher moments of the spectral law are not generally $\operatorname{Tr}\rho K^q$ for $q>2$. Equation (9) is not an identification with an optimized or sandwiched Rényi conditional mutual information, nor with a coding error exponent.

# 5. What entropy saturation forces

There is a useful exact principle behind the matrix bound and the network application. Let $\omega$ be any finite multipartite density matrix. For a collection of subsystems $S$, define

$$
L_S=-\log\omega_S,\quad H_S=S(\omega_S),\quad
v_S=(L_S-H_S\mathbf1)\sqrt\omega.
$$

Use the Hilbert--Schmidt inner product, and extend marginal logarithms by zero on their kernels. Their action on $\sqrt\omega$ is independent of that extension.

**Proposition 3 (active entropy constraints).** Suppose $F(\omega)=\sum_Sa_SH_S-c\ge0$ is a valid inequality for all states on the stated systems, where all coefficients are real. At a state with $F(\omega)=0$,

$$
\sum_Sa_Sv_S=0.\tag{10}
$$

Thus each linearly independent saturated entropy constraint annihilates the corresponding fluctuation Gram matrix. This is an equality consequence, not a reconstruction of the entire state from its entropies.

**Proof.** Purify $\omega$ to a unit vector $\psi$. Along a normalized perturbation with real tangent vector $w$, the derivative of $H_S$ is $2\operatorname{Re}\langle w,L_S\psi\rangle$. The valid function $F$ has a minimum at the given vector, so its derivative vanishes in every tangent direction. Therefore $(\sum_Sa_SL_S)\psi$ is a real multiple of $\psi$. Its expectation determines that multiple as $\sum_Sa_SH_S=c$, proving (10) in the purification and hence in Hilbert--Schmidt form.

The derivative remains valid at singular marginals. Under a smooth perturbation of a pure vector, the mass created in an original marginal kernel is $O(t^2)$, so its entropy contribution is $O(t^2|\log|t||)$. The positive spectral cluster has the ordinary differentiable functional calculus. The formal proof treats a state as a normalized amplitude $M$, with $\omega=MM^\dagger$, and proves the entropy derivative through the Hermitian dilation $\left(\begin{smallmatrix}0&M\\M^\dagger&0\end{smallmatrix}\right)$. The scalar function $g(s)=-s^2\log s^2$, extended by $g(0)=0$, is continuously differentiable at zero. A proved trace differentiation lemma and the dilation identity then give the required entropy derivative even along perturbations that change the rank. Applying it in the centered gradient direction proves (10) without a full-rank or fixed-support hypothesis.

For the strong-subadditivity inequality, (10) becomes

$$
v_X+v_Y=v_{X\cap Y}+v_{X\cup Y}.\tag{11}
$$

Equality conditions for strong subadditivity are established quantum Markov theory [2,7]. The companion assistance paper already uses (11) and the associated exact lattice representation [10]. The next section supplies quantitative stability.

# 6. Stable joint fluctuations on a lattice of cuts

Let $\mathcal L$ be a nonempty finite collection of subsets closed under union and intersection. Suppose the sets contain a fixed first terminal, exclude a fixed second terminal, and otherwise use at most $h$ helper systems. Write $\bot=\bigcap\mathcal L$ and $\top=\bigcup\mathcal L$. Let $\omega$ be any state with faithful top marginal $\omega_\top$ and

$$
\log\frac{\lambda_{\max}(\omega_\top)}{\lambda_{\min}(\omega_\top)}\le b.
$$

All smaller marginals are faithful and have logarithmic condition number at most $b$, by partial tracing the two scalar order bounds. Set

$$
f_{XY}=H_X+H_Y-H_{X\cap Y}-H_{X\cup Y},\qquad
0\le f_{XY}\le\varepsilon.
$$

Apply Theorem 1 to the union marginal, with the exclusive parts as endpoints and the intersection as conditioning system. The centered information vectors obey

$$
\|v_X+v_Y-v_{X\cap Y}-v_{X\cup Y}\|_2^2
\le\kappa(2b)f_{XY}-f_{XY}^2
\le\kappa(2b)\varepsilon.\tag{12}
$$

The $-f_{XY}^2$ term can be retained pair by pair. Set $\delta=\sqrt{\kappa(2b)\varepsilon}$ for a uniform bound.

## 6.1 Explicit reconstruction

Let $J$ be the join-irreducible elements of $\mathcal L$, excluding its bottom, and write $m=|J|$. For $j\in J$, let $j^-$ be its unique lower cover. Every lattice element corresponds to the ideal of join-irreducibles below it. Define

$$
\widehat v_X=v_\bot+\sum_{j\subseteq X}(v_j-v_{j^-}),\qquad
k_X=|\{j\in J:j\subseteq X\}|.
$$

**Theorem 4 (stable cut representation).** One has $m\le h$ and

$$
\boxed{\|v_X-\widehat v_X\|_2\le(k_X-1)_+\delta.}\tag{13}
$$

The model vectors lie in a real linear space of dimension at most $m+1\le h+1$.

**Proof.** To see $m\le h$, associate a join-irreducible $j$ with a helper in $j\smallsetminus j^-$. The intersection of all lattice elements containing that helper must be $j$: it is contained in $j$, and if it were strictly smaller it would be contained in $j^-$, a contradiction. Distinct join-irreducibles require distinct helpers.

For (13), remove a maximal element $j$ from the ideal below $X$. The remaining ideal represents an element $X'$ with $X'\cap j=j^-$ and $X'\cup j=X$. Equation (12) bounds the discrepancy between $v_X$ and $v_{X'}+v_j-v_{j^-}$ by $\delta$. Reconstruction has that same recursive expression without error. The empty ideal and one-element ideals are exact. Induction and the triangle inequality give $(k_X-1)_+\delta$.

This combinatorial argument works in any normed abelian group, independently of quantum theory. Both the general finite distributive-lattice theorem and its actual quantum cut construction are formalized in Lean.

## 6.2 Omitted variance and residual mean commutators

Form the real Gram matrix

$$
C_{XY}=\operatorname{Re}\langle v_X,v_Y\rangle_2,
\qquad N=|\mathcal L|,
$$

and order its eigenvalues decreasingly. It is positive semidefinite. The rank-$m+1$ model in (13) and the least-squares characterization of singular values imply

$$
\boxed{\sum_{a>m+1}\lambda_a(C)
\le\kappa(2b)\varepsilon\sum_{X\in\mathcal L}(k_X-1)_+^2
\le N(m-1)_+^2\kappa(2b)\varepsilon.}\tag{14}
$$

Indeed, the sum on the left is the minimum squared Hilbert--Schmidt error when approximating the matrix of columns $v_X$ by a matrix of rank at most $m+1$. Equation (13) supplies one such approximation. Regard complex Hilbert--Schmidt matrices as a real Hilbert space; every model coefficient is real, so no additional factor of two enters the dimension.

For nested cuts the imaginary part of $\langle v_X,v_Y\rangle_2$ vanishes: reduce to the larger subsystem and use commutation of its marginal with its own logarithm. Taking the imaginary part of the inner product of $v_X$ with the defect in (12), then interchanging $X,Y$, gives

$$
|\operatorname{Im}\langle v_X,v_Y\rangle_2|
\le\min(\|v_X\|_2,\|v_Y\|_2)\delta
\le\frac b2\sqrt{\kappa(2b)\varepsilon}.\tag{15}
$$

The last step uses the elementary variance bound $b^2/4$ for a variable supported in an interval of width $b$. The absolute mean commutator is twice the imaginary part in (15).

At zero deficit, (14) recovers the exact rank bound already in the network manuscript. At positive deficit, (14) controls total omitted variance and (15) controls residual expected noncommutation. It does not make the observables commute as operators.

## 6.3 A nonuniform entropy certificate

The successive SSA deficits in the reconstruction telescope to

$$
E_X=H_\bot+\sum_{j\subseteq X}(H_j-H_{j^-})-H_X\ge0.
$$

Cauchy--Schwarz applied to the sum of their square-root bounds yields, when $k_X\ge1$,

$$
\|v_X-\widehat v_X\|_2^2
\le(k_X-1)\kappa(2b)E_X.\tag{16}
$$

For the bottom element the error is zero. This can improve the use of a uniform maximum deficit. The entropy expression is independent of the order in which maximal ideal elements are removed.

If every cut in the lattice is within $\eta$ of a common minimum, then $f_{XY}\le2\eta$. Equations (13)--(15) apply with $\varepsilon=2\eta$. The family of all near-minimum cuts need not itself be closed under union and intersection. The lattice assumption must be checked; it is not supplied by approximate optimality alone.

## 6.4 A certified comparison of Gaussian minima

Let $W$ be a real isonormal Gaussian process on the real span of all vectors involved. Couple
$G_X=W(v_X)$ and $\widehat G_X=W(\widehat v_X)$.
For $0<\alpha<1$, put

$$
t_\alpha=(m-1)_+\delta\sqrt{2\log(2N/\alpha)}.
$$

A Gaussian tail bound and a union bound give

$$
\Pr\{\max_X|G_X-\widehat G_X|>t_\alpha\}\le\alpha.
$$

Consequently, for every real threshold $r$,

$$
\begin{aligned}
\Pr\{\min_X\widehat G_X\ge r+t_\alpha\}-\alpha
&\le\Pr\{\min_XG_X\ge r\}\\
&\le\Pr\{\min_X\widehat G_X\ge r-t_\alpha\}+\alpha.
\end{aligned}\tag{17}
$$

Each sample of the model minimum has the form of a common Gaussian offset plus the minimum weight of an ideal in the poset $J$. It can be evaluated by a directed minimum cut [9]. This reduces the number of variables per sample to at most $h+1$; it does not make exact multivariate Gaussian integration automatically efficient.

Equation (17) is a Gaussian comparison. For positive deficits, no new quantum operational central-limit theorem is inferred from it. The exact pure-state operational theorem in [10] has its own hypotheses and proof.

# 7. Why a spectral hypothesis is needed

A linear estimate with a coefficient depending only on the local dimensions cannot hold, even for classical binary systems. For $0<s<1/2$, set

$$
p_{11}=s-s^2,\quad p_{10}=p_{01}=s^2,\quad p_{00}=1-s-s^2.
$$

Both marginals are Bernoulli$(s)$ and all entries are positive. The information density equals $\log((1-s)/s)$ at $(1,1)$, its negative on the off-diagonal cells, and a quantity asymptotic to $s$ at $(0,0)$. Thus

$$
I\sim s\log(1/s),\quad Q\sim s\log^2(1/s),\quad
V/I\sim\log(1/s)\longrightarrow\infty.\tag{18}
$$

The variance itself still tends to zero. At fixed finite dimensions, continuity of the information vectors and compactness imply that a vanishing SSA deficit forces its modular vector defect to vanish. For a direct continuity justification, truncate each logarithm below at $-M$. The squared Hilbert--Schmidt error in its action on $\sqrt\omega$ is at most $4d_S e^{-M-2}$, since $\lambda(\log\lambda+M)^2\le4e^{-M-2}$ when $\lambda\le e^{-M}$. The truncated maps are continuous, so the information vectors are their uniform limits. Equation (18) rules out a uniform *linear* rate, rather than that qualitative statement.

If dimensions may grow, even absolute variance need not vanish with the mean unless additional resources are controlled. One faithful example has marginals
$q=(1-p,p/D,\ldots,p/D)$ and joint distribution

$$
P=(1-p^2)\operatorname{diag}(q)+p^2q\otimes q,
\qquad D=\lceil e^{1/\sqrt p}\rceil.
$$

Its diagonal likelihood ratios are $p^2+(1-p^2)/q_i$ and its off-diagonal ratio is $p^2$. Directly summing the three diagonal/off-diagonal classes gives $I\sim\sqrt p\to0$ and $V\to1$. The logarithmic condition number diverges. The auxiliary diagnostic includes these compressed formulas without allocating the large array.

The faithful-state hypothesis also matters. Some pure network examples have union marginals of rank smaller than their ambient dimension. Their exact identities are covered by Section 5, but Theorem 1 cannot be applied by simply ignoring their zero eigenvalues. Such an extension would require control of how the crossed marginal logarithms act outside the support.

# 8. Relation to earlier work and scope of the contribution

Strong subadditivity, its exponential formulation, and quantum Markov equality conditions are established results [1,2,7]. Conditional mutual information variance and the exponential reference were already used in [3]. Nussbaum--Szkoła laws provide the standard spectral reduction [4]. The scalar variance mechanism is present in [5], and the normalized positive-moment coefficient in Theorem 2 is exactly the scalar coefficient in [6, Theorems 9 and 38]. None of those ingredients is claimed as new here.

Quantitative control of modular operators from small conditional mutual information also predates this note. The marginal-phase comparison in the OpenAI area-law manuscript [8, Lemma 5.2] gives a bound without a spectral lower bound. Differentiating that phase estimate at zero yields, as an inference, a squared modular-vector defect bound of order $I\log(ed/I)$ at small $I$, with a dimension parameter and a universal constant. The present estimate is linear in $I$ when $b$ is fixed, has an explicit best coefficient, and comes with compatible-marginal sharpness examples. It makes a stronger resource assumption. It should not be described as the first CMI-to-modular-defect estimate.

The exact entropy-cut lattice identity and $h+1$ rank reduction already appear in the repository at commit `612f037c56b35f3f3ff63a318060444acd8fb944` [10]. Here they serve as the equality boundary for the quantitative reconstruction, covariance-tail and Gaussian-comparison estimates.

A targeted primary-source search did not identify Theorems 1 and 2 with the same global spectral parameter and sharpness construction, or the combined quantitative lattice statement. This is a bounded literature audit, not a proof of novelty. The proposed contribution is those precise formulations and their proofs. No independent human review or scientific acceptance has occurred.

The concurrent companion manuscript on thermal interaction bounds [11] uses the same scalar coefficient with a different resource parameter. Its canonical, or Bogoliubov--Kubo--Mori, variance theorem controls fluctuations by interaction width without bounding the local energy widths. Its ordinary conditional-information bound requires a specified commuting product reference, and it gives an obstruction to an unrestricted ordinary bound based only on interaction strength. Here $b$ is the logarithmic condition number of the full state. In a Gibbs state it includes the full Hamiltonian width. Theorem 1 is therefore compatible with that obstruction. The companion's classical formalization and written quantum arguments are separate from the complete ordinary-variance matrix and cut-lattice proof chain supplied here.

The unrestricted asymptotic capacity of the companion seven-site network is not settled by these results. Neither a finite exact obstruction nor the present covariance estimates supply the missing unrestricted capacity theorem.

# 9. Verification and reproducibility

This is an editorial revision of [certXiv:2612.00093v1](https://certxiv.org/abs/certxiv:2612.00093v1), published on 14 December 2026, based on repository source `48c7d9b547d6457355599e21167b38c0153d98e4`. It removes one contextual citation and clarifies the theorem correspondence and historical verification evidence. The mathematical results and Lean 4.33.1 proof sources are unchanged. The separate Lean 4.35.0 Palomar port is not the proof edition described here.

The accompanying formal project covers Theorems 1 and 2 from an actual faithful complex density matrix: its entrywise partial traces, exponential conditional reference, trace-mass bound, spectral overlap law, exact moments, sharp constants, and centered variance. The reference mass is derived from quantum data processing and unnormalized Klein, whose source proofs are included. The explicit sharpness tables are actual positive diagonal density matrices with unit trace, the prescribed spectral width and proved asymptotic ratios. Strictness at positive information is also checked.

Proposition 3 is formalized for arbitrary positive semidefinite states and pure states. The entropy derivative at singular marginals is proved inside the project. A direct specialization uses the included full strong-subadditivity theorem to obtain (11), and the vanishing of its actual logarithmic defect on the square-root state, without faithfulness.

Theorem 4 and the estimates (12)--(17) are formalized through the actual product-basis marginal construction, general finite distributive lattices, real Gram eigenvalue tails, the nonuniform entropy certificate, nested-covariance reality, and a Gaussian process with the stated covariance. The reduction of minimum ideal weight to a directed cut is also proved. A separate covariance isometry identifies calculations on the faithful top marginal with the corresponding calculations in any ambient positive semidefinite state, including a purification. Full ambient faithfulness is therefore unnecessary for the network application.

The declaration `finite_distributive_covariance_tail` in `CovarianceTail` gives the sharper $m+1$ covariance tail in (14) when applied to the actual field `CanonicalCuts.latticeVector`. Its norm-defect hypothesis is supplied by `CanonicalCuts.lattice_norm_defect`; `Scalar.coefficient_monotone` permits the upper bound $b$ on the actual spectral width. The count $m$ is `Fintype.card (Irreducibles L)`. An injective helper-coordinate lattice map gives $m\le h$ through `LatticeStability.irreducible_card_le`, and `CanonicalCuts.physical_covariance_tail` records the resulting $h+1$ bound. These declarations all lie in the `EntropyFluctuation` namespace.

The root Lean library imports every project proof module. The release verifier rebuilds all project and reachable vendored quantum sources, recursively checks the axioms of all project declarations, requires every declaration in the claim registry to be present, and replays the complete imported environment with Lean's kernel. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The exact machine receipts, declaration types, logs and source hashes are in `results/formal`. This is replay using Lean's own kernel, rather than an independently implemented proof checker.

For the preserved version-1 source `48c7d9b547d6457355599e21167b38c0153d98e4`, [certXiv verification job `job-168113a27555`](https://certxiv.org/api/v1/jobs/job-168113a27555) completed with TCB-0 on 14 December 2026. Its [public report](https://certxiv.org/objects/verifications/job-168113a27555/TKYTJKNBQD6YS7VAV4KAEZRDTA/report.json) records a successful build and Lean kernel replay. This later venue replay is separate from the source-bound fresh replay documented in `VERIFICATION.md`. At the recorded observation, the venue had not linked its nineteen author claim mappings to standing declaration checks; the venue label does not certify those mappings or scientific novelty.

The formal scope is the principal results and quantitative consequences just listed. The illustrative counterexample asymptotics and fixed-dimension continuity discussion in Section 7 retain written arguments and numerical diagnostics; they are not included in the Lean claim registry. Neither this project nor its Gaussian formalization establishes the unrestricted quantum network capacity or an operational central-limit theorem discussed in Section 8.

The numerical diagnostic independently constructs 300 complex faithful tripartite states over three dimension choices and five spectral widths. It checks the raw and centered inequalities, the stronger trace-mass estimate, the spectral endpoint, and the actual Nussbaum--Szkoła moment identities. Six additional states test an exact quantum Markov product and perturbations of it. High precision three-class calculations test the sharpness limits and positive moments. Five lattice examples check actual marginal logarithms, reconstruction errors, covariance tails and imaginary covariance bounds. These are diagnostics, not proofs.

`VERIFICATION.md` describes the compiler, audit procedure, trust base and reproduction commands. The machine-generated `results/formal/verification.json` records successful completion and the exact source hashes; absence of that receipt means the release gate has not completed. `PRIOR_ART.md` records the literature comparisons. Research direction and publication authorization are by Willy Nilsson; ChatGPT carried out the mathematical development, formalization, implementation, internal checking and writing. Mathlib and QICLean provide separately credited upstream mathematical proofs. The supporting comparisons to previous repository work identify that work separately.

# References

1. E. H. Lieb and M. B. Ruskai, *Proof of the strong subadditivity of quantum-mechanical entropy*, Journal of Mathematical Physics 14 (1973), 1938--1941. [DOI](https://doi.org/10.1063/1.1666274).

2. M. B. Ruskai, *Inequalities for Quantum Entropy: A Review with Conditions for Equality*, Journal of Mathematical Physics 43 (2002), 4358--4375; erratum 46 (2005), 019901. [Primary preprint](https://arxiv.org/abs/quant-ph/0205064).

3. M. Berta, K. P. Seshadreesan and M. M. Wilde, *Rényi generalizations of the conditional quantum mutual information*, Journal of Mathematical Physics 56 (2015), 022205. In particular equation (2.1) and Appendix E. [Primary preprint](https://arxiv.org/abs/1403.6102).

4. M. Nussbaum and A. Szkoła, *The Chernoff lower bound for symmetric quantum hypothesis testing*, Annals of Statistics 37 (2009), 1040--1057. [Primary preprint](https://arxiv.org/abs/quant-ph/0607216).

5. T. van Erven, P. D. Grünwald, N. A. Mehta, M. D. Reid and R. C. Williamson, *Fast Rates in Statistical and Online Learning*, Journal of Machine Learning Research 16 (2015), 1793--1861. In particular Theorem 5.4 and Lemma 5.6. [Primary paper](https://jmlr.org/papers/volume16/vanerven15a/vanerven15a.pdf).

6. I. Sason and S. Verdú, *f-Divergence Inequalities*, IEEE Transactions on Information Theory 62 (2016), 5973--6006. [Primary preprint](https://arxiv.org/abs/1508.00335).

7. P. Hayden, R. Jozsa, D. Petz and A. Winter, *Structure of states which satisfy strong subadditivity of quantum entropy with equality*, Communications in Mathematical Physics 246 (2004), 359--374. [Primary preprint](https://arxiv.org/abs/quant-ph/0304007).

8. OpenAI, *A two-dimensional area law from a global spectral gap*, manuscript dated September 24, 2026, Lemma 5.2, marginal-phase comparison. [Original source](https://github.com/openai/math/blob/main/preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026/build/sections/04-conditional.tex).

9. J.-C. Picard and M. Queyranne, *On the structure of all minimum cuts in a network and applications*, Mathematical Programming Study 13 (1980), 8--16. [DOI](https://doi.org/10.1007/BFb0120902).

10. W. Nilsson, research direction; ChatGPT/Codex and credited reviewers, *How reliably can helpers distill Bell pairs?*, companion research note, Section on the joint law at the threshold. [Pinned source](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/612f037c56b35f3f3ff63a318060444acd8fb944/notes/assistance.tex). The physical-information companion used for the scalar proof implementation is [pinned separately](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/9c85e817994522f61e912f7466e802c373ce39f5/research/information-unification).

11. W. Nilsson, research direction, with ChatGPT mathematical development, *Sharp interaction bounds for ordinary and canonical information fluctuations*, certXiv:2612.00084, version 1 (2026). [Companion manuscript](https://certxiv.org/abs/certxiv:2612.00084v1). Its quantum statements are written proofs; its stated formal scope is the classical conditional Gibbs bound.
