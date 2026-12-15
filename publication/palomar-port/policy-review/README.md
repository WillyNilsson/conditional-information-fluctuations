# Conditional-information Palomar policy refresh

Observed 2026-12-14T22:13:12Z. This bounded, read-only AI review supports preparation from `48c7d9b547d6457355599e21167b38c0153d98e4` while preserving [certXiv93v1](https://certxiv.org/abs/certxiv:2612.00093v1).

## Decision

The official Policy and Submission heads remain **948d98a183daabdf3936c9524d3900ebe896d790** and **e54accd4d2753bddebc7a485cad6f6ca73ec6df5**, respectively: no change from the accepted number-field preflight. The installed **Lean 4.35.0** and canonical **Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679** are a compatible preparation choice. The official Mathlib toolchain matches exactly. Lean 4.35.0 also belongs to the pinned renderer support window; its Verso commit is **5136a4b205444dd987fe9fd45706b95b81feeaac**. The minimum, v4.35.0-rc2, is not a finite version allowlist. [Toolchain minimum](https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/toolchains.json), [renderer manifest](https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/verso-toolchains.json), [Mathlib toolchain](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/lean-toolchain).

## Preserve the nested layout

The existing `formal/` project and contained `formal/vendor/QICLean` path dependency are permitted. They do not need consolidation. All supplied options are repository-relative:

```json
{
  "project_path": "formal",
  "comparator_config_path": "formal/comparator.json",
  "formalization_metadata_path": "formal/formalization.yaml",
  "authorization_relationship": "I am a responsible author or maintainer"
}
```

The metadata option is explicit but redundant at that default location. Commit a valid selected-project manifest, retain exactly one Lakefile in each package, and keep path dependencies and their packages directories inside the checkout without symlinks. The root license remains `LICENSE` at repository root; selecting `formal/` does not move it. Retain the vendored Apache-2.0 license and attribution, documenting that separate-work scope in a README or NOTICE. Use one complete standard root CC-BY-4.0 text matching the metadata. [Pinned policy, §§2.4 and 6](https://github.com/PalomarRegistry/PalomarPolicy/blob/948d98a183daabdf3936c9524d3900ebe896d790/CONTRIBUTING.md).

## Statement and source obligations

Every committed regular Lean source, including unused and vendored files, needs `module` and at most 10,000 physical lines. A `lakefile.lean` alone is exempt from the header. Challenge is limited to 1,000 lines and 100 KiB. Its complete import closure cannot include this project's definitions or vendored QICLean; it must stay within Lean core and the authenticated allowlisted roots and their pinned closures. Mathlib, Tau Ceti and CSLib are supported; the short how-to page omits CSLib. Solution may use the contained vendor. Comparator must compare the exact stated types and close proof dependencies using at most `propext`, `Quot.sound` and `Classical.choice`. [Allowlist](https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/allowed-challenge-repositories.json), [policy §§2.1–2.3](https://github.com/PalomarRegistry/PalomarPolicy/blob/948d98a183daabdf3936c9524d3900ebe896d790/CONTRIBUTING.md).

## Metadata and execution

Use v0.4 metadata, human author/maintainer fields, truthful AI-method and completed-review descriptions, and explicit source-based provenance for the already published result. The public description must distinguish selected Comparator claims from the wider project. Classification allows one to eight arXiv codes and zero to eight MSC codes. [Checked profile](https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/formalization-profile.json), [upstream format](https://github.com/mathlib-initiative/formalization.yaml/blob/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/README.md).

Use the reusable workflow at the exact Submission SHA, set `pipeline_commit` to that same SHA, `mode: full`, `execution_profile: palomar-standard-v1`, and a 12-character lowercase alphanumeric request ID. Preserve the exact candidate commit throughout. The executable pipeline uses the chosen Lean toolchain's Comparator/exporter/kernel/NanoDa; con-ron and con-leche for 4.35.0 are explicitly overridden to release 4.37.0-rc2 at `97c12b4b3a30da846df0acb6ea9bedffa21428ea`. Their archive and binary digests are recorded in the accompanying JSON. Do not substitute separate ad hoc checker revisions. [Workflow](https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/.github/workflows/submission.yml), [checker overrides](https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/checker-revisions.json), [pipeline guide](https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/README.md).

A complete port, exact-source full preflight, rendering and editorial review remain outstanding. Local compilation or a standalone Comparator pass is not the full preflight. This refresh did not rebuild scientific proofs or repeat Git ancestry authentication for the already accepted Mathlib pin. No source, account or remote state was changed.

