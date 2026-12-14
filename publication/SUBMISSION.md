# Prepared certXiv submission

Title: **A sharp spectral bound for conditional information fluctuations**

Responsible human author: **Willy Nilsson, Independent researcher**. Research direction and publication authorization: Willy Nilsson. Mathematics, formalization, implementation and writing: ChatGPT.

Category: `quant-ph`. Requested verification tier: `TCB-0`, subject to certXiv's own replay and returned verdict. Complete source rebuilding, recursive axiom auditing and fresh kernel replay passed in [GitHub Actions run 49184969795](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49184969795); the exact source binding is in `../results/formal/verification.json`.

## Submission files

- `conditional_information_fluctuations.pdf`: complete typeset manuscript.
- `manuscript_source.md`: matching citation-keyed source.
- `manuscript_source.tex`: matching generated LaTeX.
- `../REFERENCES.bib`: bibliography.
- `../formal/CLAIMS.json`: complete declaration registry, retained in the public source package.

The text/reference preflight passed with twelve parsed references, ten registry matches and no nonexistent or mismatched reference identifiers. Two directly linked repository manuscripts were unresolved by the bibliographic registries. The exact checked source and bibliography hashes are in `../results/certxiv-preflight.json`.

## Repository selection

The public release source is at:

https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/main/research/entropy-fluctuation-rigidity

For a new certXiv paper, use a dedicated public repository with this package on its default branch and this root `certxiv.json`:

```json
{"lean": ["formal"]}
```

The package includes this standalone manifest at `../certxiv.json` and an adapted standalone GitHub workflow at `../.github/workflows/verify.yml`. These apply when this package is placed at the new repository root. The containing research repository keeps its own root manifest and uses its separate `entropy-fluctuation.yml` workflow.

The documented new-paper REST author schema accepts a repository URL but does not expose commit pinning. A nondefault artifact branch must therefore not be assumed to be selected. The manuscript's Python diagnostics write files and are not included in certXiv's read-only Python replay. Their separate GitHub job reproduces them.

Do not supply a custom `claims` field to the replay manifest. certXiv derives public claims from replayed declarations; the complete local claim registry remains the reference for the scope of this project. Inspect the platform's returned declaration evidence and tier after submission. A local successful replay does not preassign a certXiv tier.

## Author flow

The site requires a signed-in author connection, preview of the exact PDF/source/repository, and its publication agreement. No certXiv submission or acceptance is represented by this preparation file. The existing GitHub connector can publish to the current repository, while creating the dedicated repository requires a browser sign-in in this session.
