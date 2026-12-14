# Conditional-information venue preparation

This is a preparation package for supervisor review. No external submission has been made. The scientific source is [`7014513c7c18b0f4ed82a95111835bd0be97ad90`](https://github.com/WillyNilsson/conditional-information-fluctuations/tree/7014513c7c18b0f4ed82a95111835bd0be97ad90), on the isolated local branch `supervisor/2026-12-14-conditional-venue-prep`.

## The exact result to assess

For every finite tripartite complex density matrix `rho` that is positive definite on its entire ambient space and has trace one, form the actual partial traces and

\[
K=\log\rho_{ABC}-\log\rho_{AB}-\log\rho_{BC}+\log\rho_B,\quad
I=\operatorname{Tr}\rho K,\quad
b=\log\!\frac{\lambda_{\max}(\rho)}{\lambda_{\min}(\rho)}.
\]

The source proves

\[
\operatorname{Tr}\rho K^2\leq \kappa(2b) I,\qquad
\operatorname{Tr}\rho(K-I\mathbf1)^2\leq\kappa(2b)I-I^2,
\quad
\kappa(x)=\begin{cases}x^2/(x-1+e^{-x}),&x\ne0,\\2,&x=0.\end{cases}
\]

The final theorem's mathematical premises are positivity and unit trace of the actual matrix, with positive finite subsystem dimensions. The exponential-reference trace bound, marginal construction, spectral overlap law and conditional-information/entropy identity are proved in the source closure. No desired trace inequality or supplied physical bridge is assumed by the endpoint.

For every prescribed `b > 0` and every coefficient `c < kappa(2b)`, the sharpness theorem constructs an actual faithful trace-one diagonal state on dimensions `(k+1, 1, k+1)` with exactly that width and `c I < Tr rho K^2`. A separate theorem gives `c I < Var_rho(K)`. Thus the coefficient is optimal uniformly over finite dimensions, including genuine compatible marginals; it is not claimed to be attained by a fixed finite positive-information state. The source also proves strict finite-state bounds, the zero-width endpoint, positive Petz-moment bounds, singular exact saturation and quantitative cut-lattice consequences.

The [principal claim map](principal-claims.json) preserves the exact audited theorem types and the complete 19-group, 61-declaration claim registry. Manuscript Section 7's illustrative asymptotics and fixed-dimension continuity remain written/diagnostic material. No operational quantum-network central-limit theorem or unrestricted seven-site capacity formula is asserted.

## Hexagon source package

- [Source ZIP](hexagon/conditional-information-fluctuations-hexagon-source.zip): only `paper.tex` and `REFERENCES.bib`; no Lean files or proof attachments.
- [Compiled PDF](hexagon/paper.pdf): built with actual pdfLaTeX in two passes, with no final LaTeX warnings.
- [Build receipt](hexagon-build.json): exact source/output hashes, commands and document-body preservation.
- [Metadata draft](hexagon-metadata-draft.json): responsible human author, public ORCID and remaining venue fields.

Only the author and PDF-author metadata were changed for this candidate: Willy Nilsson is the human author, and the original Section 9 disclosure explicitly credits ChatGPT's mathematical and technical work. The entire scientific document body after `\begin{document}` and the bibliography remain byte-for-byte identical to the existing generated source. Original manuscripts, PDFs, proof files and historical receipts were preserved. The 11-page result was visually reviewed at page-overview level, with the title page, sharpness table, verification section and references inspected in detail; no clipping or overlapping text was observed.

On a configured TeX Live installation, rebuild with:

```sh
python3 publication/venue-prep-2026-12-14/build_hexagon.py
```

The script requires ordinary pdfLaTeX, Poppler's `pdfinfo` and `pdffonts`, and standard article/AMS/Latin Modern packages. The bibliography is already typeset inline by the original cite processor; no BibTeX or external image download is needed. The source archive is sufficient for ordinary pdfLaTeX compilation. The preparation environment needed a local format/search-path repair using already installed TeX files; this did not change the manuscript or engine.

## Evidence and prior-publication audit

[Source audit](source-audit.json) independently matches all 126 formal-source hashes and all 112 recorded command-log hashes to the preserved release receipt. All 61 principal declarations occur in the 1,197-declaration audit, and their recorded transitive axioms are limited to `propext`, `Classical.choice` and `Quot.sound`.

The existing [GitHub Actions run 49184969795](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49184969795) was also checked live: it completed successfully at source `92d861ef2b17c14af122e570b3e23000b6196cfe`. Its source rebuild and fresh Lean-kernel replay remain the proof evidence. This preparation performed identity checks and typesetting, and does not claim a new independent Lean replay or human expert review.

[Prior-publication record](prior-publication.json) distinguishes the public source releases from the prepared certXiv form. The repository's existing status records no submitted certXiv identifier and says final attachment and author-agreement steps remained pending. The published thermal and information-fluctuation companion editions are different works. Reconcile the existing form before another submission.

## Supervisor decision still needed

The proposed scientific addition is the sharp ordinary conditional-information bound with the complete density matrix's spectral width, including optimality under genuine marginal compatibility. The information variance, exponential conditional reference, scalar comparison mechanism and exact cut-lattice antecedents are established literature. The [existing primary-source comparison](../../PRIOR_ART.md) makes those distinctions; it is a bounded assessment of originality, not a novelty guarantee.

The supervisor should assess this precise addition and prior submission history, confirm the remaining venue fields, including a contact email if required, and choose the final venue and edition. [Palomar preparation](PALOMAR_PORT_PLAN.md) currently has substantive toolchain and module-system blockers. This package grants no new submission approval.

Preparation and source/evidence audit: ChatGPT. Research direction and orchestration: Willy Nilsson. Earlier proof contributions and upstream credits remain unchanged.
