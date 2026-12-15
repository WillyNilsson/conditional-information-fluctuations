# certXiv submission preparation and publication status

Title: **A sharp spectral bound for conditional information fluctuations**

Responsible human author: **Willy Nilsson, Independent researcher**. Research direction and publication authorization: Willy Nilsson. Mathematics, formalization, implementation and writing: ChatGPT. Imported proofs retain their upstream attribution and licence.

## Current status, 15 December 2026

The first edition is published as [certXiv:2612.00093v1](https://certxiv.org/abs/certxiv:2612.00093v1), dated 14 December 2026, under CC BY 4.0. Its later [verification job](https://certxiv.org/api/v1/jobs/job-168113a27555) completed at 19:13:39 UTC on 14 December with TCB-0 for exact proof source 48c7d9b547d6457355599e21167b38c0153d98e4. The nineteen author mappings remain a separate unresolved venue linkage; see VERIFICATION.md for the precise evidence boundary.

The current working manuscript is an editorial revision dated 15 December. Its mathematics and Lean 4.33.1 proof sources are unchanged. The [new preparation package](venue-prep-2026-12-15/README.md) contains the independently reviewed revision and a 12-page pdfLaTeX source/PDF pair. No new certXiv version or Hexagon submission has been made by this preparation. The earlier dated preparation directory and published edition remain preserved. The separate Lean 4.35.0 Palomar source port does not replace this proof edition.

## Public verified release

The complete standalone source package is public at:

https://github.com/WillyNilsson/conditional-information-fluctuations

Initial standalone release commit: `e8b4e981481871d65daba94dd723c1124d9bef55`.

The same package is included in the shared research repository:

https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/main/research/entropy-fluctuation-rigidity

Initial shared-repository publication commit: `5c0745ad5bb87f0836fdc06f8fc49cc21ed2c511`.

The standalone release root and the shared-repository package subtree both have Git tree hash `8565a809011cd59b52d1f23b8628d34a701f43c7`. Later status-only documentation changes do not alter the formal source binding.

Complete source rebuilding, recursive axiom auditing and fresh kernel replay passed in [GitHub Actions run 49184969795](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49184969795), for source commit `92d861ef2b17c14af122e570b3e23000b6196cfe`. The exact 126-file proof/configuration/provenance binding is in `../results/formal/verification.json`.

## Historical preparation before the first publication

Category: `quant-ph`. Requested verification tier: `TCB-0`, subject to certXiv's own replay and returned verdict. Repository URL:

https://github.com/WillyNilsson/conditional-information-fluctuations

The submission form has been prepared with the matching title, abstract, bibliography, source-repository URL and explicit human/AI credit. At that earlier preparation checkpoint, the final attachment and author-agreement steps remained pending. The completed publication and later replay are recorded in the current status above; this paragraph is retained as history.

Submission files:

- `conditional_information_fluctuations.pdf`: complete typeset manuscript.
- `manuscript_source.md`: matching citation-keyed source.
- `manuscript_source.tex`: matching generated LaTeX.
- `../REFERENCES.bib`: bibliography.
- `../formal/CLAIMS.json`: complete declaration registry, retained in the public source package.

The text/reference preflight passed with twelve parsed references, ten registry matches and no nonexistent or mismatched reference identifiers. Two directly linked repository manuscripts were unresolved by the bibliographic registries. The exact checked source and bibliography hashes are in `../results/certxiv-preflight.json`. This preflight is not a publication or a proof-replay verdict.

## Replay selection and scope

The standalone repository contains this root `certxiv.json`:

```json
{"lean": ["formal"]}
```

The adapted standalone GitHub workflow is `../.github/workflows/verify.yml`. The containing shared research repository keeps its own root manifest and uses its separate `entropy-fluctuation.yml` workflow.

The documented new-paper author schema accepts a repository URL but does not expose commit pinning. The dedicated repository places this project on its default branch, avoiding ambiguity about which nested project or nondefault branch is replayed. The Python diagnostics write files and are not included in certXiv's read-only Python replay; a separate GitHub job reproduces them.

Do not supply a custom `claims` field to the replay manifest. certXiv derives public claims from replayed declarations; the complete local claim registry remains the reference for this project's scope. Inspect the platform's returned declaration evidence and tier after submission. A successful GitHub replay does not preassign a certXiv tier.

The core theorem statements, compatible-state optimality, singular-state saturation principle and lattice/Gaussian construction are formalized. Section 7's illustrative counterexample asymptotics and fixed-dimension continuity discussion remain written/diagnostic material outside the Lean claim registry. The paper asserts no unrestricted quantum-network capacity theorem or resolution of the seven-site asymptotic rate question.
