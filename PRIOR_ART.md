# Prior-art audit: spectral CMI fluctuation bound

Audit date: 2026-12-13. This audit records the sources checked and the resulting limits on the originality claim.

## Current candidate

For a faithful tripartite state rho with global logarithmic condition number B, define

M = log rho_ABC - log rho_AB - log rho_BC + log rho_B,
I = Tr rho M,
kappa(t) = t^2 / (t - 1 + exp(-t)), kappa(0) = 2.

The candidate statement is Tr rho M^2 <= kappa(2B) I, hence Var_rho(M) <= kappa(2B) I - I^2. The proposed n-by-n classical family establishes optimality of the multiplicative constant over dimensions. I independently checked its asymptotic ratio numerically at 50-digit precision for B=.1,1,3 and n through 10^7.

Targeted searches did not locate this exact global-condition-number CMI inequality or the marginal-compatible sharpness construction. This supports a provisional novelty claim limited to that precise statement; it does not prove absence from the literature.

## Most relevant earlier results

### Conditional mutual information variance is already defined

Mario Berta, Kaushik P. Seshadreesan, Mark M. Wilde, "Renyi generalizations of the conditional quantum mutual information," J. Math. Phys. 56, 022205 (2015), arXiv:1403.6102.

Primary full text: https://arxiv.org/pdf/1403.6102

- Equation (2.1) writes CMI as relative entropy against exp(log rho_AC + log rho_BC - log rho_C).
- Appendix E, equation (E.24), defines exactly Tr rho (M-I)^2 as conditional mutual information variance.
- Equations (E.22)-(E.30) connect it to expansion of Renyi CMI near order one.

The quantity, exponential reference, and its status as a second-order information measure cannot be claimed new.

### Scalar exponential-moment-to-variance mechanism is classical

Tim van Erven, Peter D. Grunwald, Nishant A. Mehta, Mark D. Reid, Robert C. Williamson, "Fast Rates in Statistical and Online Learning," JMLR 16 (2015), 1793-1861.

Primary full text: https://jmlr.org/papers/volume16/vanerven15a/vanerven15a.pdf

- Before Theorem 5.4 they define k(x)=(exp(x)-x-1)/x^2, k(0)=1/2, and credit monotonicity to Freedman (1975).
- Lemma 5.6 states k(-2a) Var(X) <= E[X] + log E[exp(-X)] <= k(2a) Var(X) for X in [-a,a].
- Theorem 5.4 relates the central condition E exp(-eta X)<=1 to the Bernstein second-moment/mean condition for bounded losses.
- The candidate coefficient is the reciprocal kappa(t)=1/k(-t). Its direct one-sided uncentered derivation uses the same standard scalar domination.

Do not advertise the scalar coefficient family or the exponential-moment mechanism as a new mathematical principle. The sharper contribution is the CMI-specific reduction to an endpoint 2B and proof that marginal compatibility does not improve the resulting constant.

Related systematic framework: Igal Sason and Sergio Verdu, "f-Divergence Inequalities," IEEE Trans. Information Theory 62(11), 5973-6006 (2016), DOI 10.1109/TIT.2016.2603151.

Primary full text: https://arxiv.org/pdf/1508.00335

Theorems 1 and 6 give optimal functional-domination constants, including bounded relative-information domains. Theorems 9 and 38 also contain the positive power-moment coefficient used here, expressed through bounded likelihood ratios. Appending a zero-probability atom covers subnormalized reference laws, so subnormalization alone does not establish a new scalar result. The precise candidate contribution is the conditional-information endpoint 2B together with optimality under the compatibility constraints of genuine marginals.

### Earlier CMI-to-modular-vector control without spectral regularity

OpenAI, "A two-dimensional area law from a global spectral gap," September 24, 2026, Lemma 5.2 (Marginal-phase comparison).

Primary repository: https://github.com/openai/math/tree/main/preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026

Exact primary source file, inspected through GitHub connector:
https://github.com/openai/math/blob/main/preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026/build/sections/04-conditional.tex

For eta=I(x:F|U), d=dim(x), y=min(1,eta), and R_eta=sqrt(y)+sqrt(eta log(ed/y)), the lemma bounds a difference of conditional modular phases on a purification by C |sinh(pi u)| R_eta with universal unspecified C. It allows singular states via supported completions and does not require the Hamiltonian assumptions of the later area-law application.

Our inference, rather than a quoted theorem from that text: divide by |u| and let u tend to zero to obtain ||M sqrt(rho)||_2 <= C pi R_eta, giving second moment O(eta log(ed/eta)) at small eta.

The spectral candidate gives a linear-in-eta improvement when B is bounded. It is not the first result controlling a modular SSA defect by small CMI. Use the original unspecified universal C; an independent QICLean blueprint uses explicit 2 but that strengthening was not fully audited.

### Modular commutator connection is established and active

Isaac H. Kim et al., "Modular commutator in gapped quantum many-body systems," Phys. Rev. B 106, 075147 (2022), DOI 10.1103/PhysRevB.106.075147.

Primary: https://journals.aps.org/prb/abstract/10.1103/PhysRevB.106.075147
Primary manuscript: https://arxiv.org/abs/2110.10400

Connects modular commutator, conditional mutual information, time reversal, and modular flow. A bound on the imaginary part of modular-vector Gram entries should be framed as a quantitative corollary, not introduction of the concept.

Tai Hsuan Yang, "Modular commutator as a robust topological invariant and approximate Markovianity," arXiv:2609.09019 (September 2026).

Primary abstract: https://arxiv.org/abs/2609.09019

The indexed primary abstract claims approximate-Markov deformation stability, trace-norm continuity, and quantitative CMI lower bounds for nonzero commutator. Full primary text was not retrievable in this audit, so exact theorem-by-theorem comparison remains unresolved.

## Exact lattice theorem status

The current public repository main, commit 612f037c56b35f3f3ff63a318060444acd8fb944, already has exact modular-vector valuation, rank <= h+1, and minimum-weight-ideal optimization in notes/assistance.tex in its section on modular cut lattices. It must not be presented as a new result of this audit.

External ingredients are standard:

- Ruskai (2002), SSA equality iff the logarithmic identity, with support qualifications: https://arxiv.org/abs/quant-ph/0205064 ; DOI 10.1063/1.1497701.
- Hayden-Jozsa-Petz-Winter (2004), structure of states saturating SSA: https://authors.library.caltech.edu/records/32x52-dme03 .
- Submodular minimizers form a distributive lattice; Birkhoff representation gives a poset of join irreducibles.
- Picard-Queyranne (1980), structure of all minimum cuts, DOI 10.1007/BFb0120902.

Approximate consequences must assume an actual sublattice on which all relevant SSA deficits are bounded. The family of near-minimum cuts need not itself be closed under union and intersection.

## Scope recommendation

Suitable provisional claim: a sharp bound on CMI information variance in terms of global logarithmic condition number, with a robust modular-lattice compression consequence.

Avoid claiming a new physical law, a new information variance, the first quantitative approximate-Markov modular estimate, a new scalar exponential-moment argument, or novelty of the exact lattice theorem already in the repository.

The broad local-versus-global transformation theme already has precise resource-theoretic treatment in Christandl et al., "The resource theory of tensor networks," Quantum 8, 1560 (2024): https://arxiv.org/html/2307.07394v3 . That work is conceptually relevant background, not the closest antecedent to the sharp quantitative theorem.

## Concurrent thermal companion

The published companion [*Sharp interaction bounds for ordinary and canonical information fluctuations*, certXiv:2612.00084v1](https://certxiv.org/abs/certxiv:2612.00084v1) also uses the scalar coefficient kappa. Its physical resource is an interaction width. Its general quantum thermal bound concerns canonical (Bogoliubov--Kubo--Mori) variance; its ordinary conditional-information bound imposes a specified commuting product reference. Its obstruction concerns an unrestricted ordinary bound from interaction strength alone. The present theorem uses the spectral width of the complete density matrix, which includes the full Hamiltonian width in a Gibbs state. The assumptions and variance functionals must be retained when comparing the results.

The companion's version-1 abstract explicitly identifies its Lean scope as the finite classical conditional Gibbs bound and presents its quantum arguments and optimality limits as written proofs. The present package supplies the complete ordinary quantum conditional-information proof chain and the quantitative cut-lattice consequences. Shared scalar mechanisms and the compatible-state sharpness construction do not support independent priority claims within this concurrent research program.
