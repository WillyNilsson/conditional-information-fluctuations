module

-- Modified for the Palomar Lean 4.35.0 port; see PALOMAR_PORT_NOTES.md in the QICLean package.
/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors

Modified for the entropy-fluctuation-rigidity formalization (2026):
compatibility backport to Lean v4.33.1. See PORT_NOTES.md.
-/
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

/-!
# Reducibility compatibility for the pinned Mathlib version

Upstream QICLean uses this module to restore irreducibility after Mathlib's
v4.37 migration to `@[no_expose] def`. In the pinned v4.33.1 source, `cfc`,
`cfcₙ`, `LinearMap.IsSymmetric.eigenvalues`,
`LinearMap.IsSymmetric.eigenvectorBasis`, and the private real operations
are already declared with `irreducible_def`. Consequently the upstream
attribute changes and private-name metaprogram are unnecessary in this
backport. This module retains the imports and adds no declarations.
-/

end -- Palomar public export section
