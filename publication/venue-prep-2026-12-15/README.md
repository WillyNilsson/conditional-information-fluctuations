# Conditional-information editorial revision, 15 December 2026

This reviewed candidate follows [certXiv:2612.00093v1](https://certxiv.org/abs/certxiv:2612.00093v1), published on 14 December 2026 under CC BY 4.0. It is an editorial revision prepared for a separate, already authorized Hexagon submission. No new certXiv version or Hexagon deposit is recorded by this preparation package.

## What changed

The manuscript removes one contextual citation, renumbers the thermal companion consistently, and makes the precise covariance-tail correspondence easier to check. The generic result uses rank m+1; the helper-coordinate lattice map gives m≤h and the named physical result has rank h+1. The revision also identifies the completed historical venue replay, distinguishes it from the fresh source replay, and records the remaining limitation of the nineteen author claim mappings. It includes an explicit predecessor-edition note and an updated editorial date. A line-break setting prevents long declaration names from overflowing the page.

The mathematical results, Sections 1–7, all Lean proof sources, dependency pins, claim registry and original verification evidence are unchanged. The preserved proof edition is source 48c7d9b547d6457355599e21167b38c0153d98e4 on Lean 4.33.1. The separately developed Lean 4.35.0 Palomar port is outside this edition. The entire dated 14 December preparation directory and all previously submitted sources remain untouched.

## Review and verification

The [independent editorial review](independent-editorial-review.json) and [static checks](static-evidence-checks.json) authenticate 126 proof/configuration hashes, 110 historical rebuilt-source hashes and 112 log hashes. All 61 principal declarations appear in the 1,197-row historical audit with only the three permitted axioms. These are identity and correspondence checks against existing evidence, not a new Lean execution or independent human review. The later certXiv job and its limits are described in the current manuscript and VERIFICATION.md.

The [build receipt](hexagon-build.json) records two successful pdfLaTeX passes, 12 pages, no final LaTeX warnings, and exact file hashes. The submission source contains only paper.tex and REFERENCES.bib. The source has a human author line for the venue and retains the explicit account of ChatGPT's mathematical and technical work. Its document body equals the current generated editorial source byte for byte; it is not claimed to equal the historical certXiv manuscript. The [visual review](visual-review.json) records all-page inspection and detailed checks of the changed sections.

The faithful-top-marginal hypothesis remains explicit. Section 7 asymptotics and fixed-dimension continuity remain written and diagnostic material. The paper does not settle unrestricted network capacity or an operational central-limit theorem. A bounded prior-art comparison is not a novelty guarantee.

## Files and reproduction

- [Prepared PDF](hexagon/paper.pdf)
- [Source ZIP](hexagon/conditional-information-fluctuations-hexagon-source.zip)
- [Current prior-publication record](prior-publication.json)
- [Submission metadata](submission-metadata.json)
- [Build program](build_hexagon.py)

Run python3 build_paper.py, followed by python3 publication/venue-prep-2026-12-15/build_hexagon.py, with the documented Pandoc/TeX tools. The latter checks the frozen generated-source and bibliography hashes before building. An optional local format-directory argument supports the existing execution environment's TeX installation without embedding that environment in the source ZIP.

Willy Nilsson supplies research direction and authorization. ChatGPT performed the editorial preparation and review; earlier mathematical and upstream credits are preserved. No personal mathematical verification by Willy is claimed.
