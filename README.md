# Non-oscillation of gradient trajectories for definable potentials

**Thang Do, Arnulf Jentzen, and Benno Kuckuck**

[Read the paper (PDF)](definable_gradient_nonoscillation_preprint.pdf) ·
[Paper-to-Lean index](lean/PaperIndex.md) ·
[Verification instructions](lean/README.md#build-and-check) ·
[LaTeX source](definable_gradient_nonoscillation_preprint.tex)

A gradient trajectory of a definable continuously differentiable potential
can enter and leave a definable set only finitely many times. This holds
in every o-minimal expansion of the real field. The trajectory need not be
definable, bounded, or convergent, and the differential equation need not
have unique solutions.

This repository contains the paper and its Lean 4 formalization. Release
`v1.0.0` pairs the first version of the paper with its formal proofs.
Download the PDF to follow its internal cross-references and links to Lean.

## Inspect the main results

Paper | Formal statement | Proof
--- | --- | ---
Theorem 1.1 | [Euclidean gradient trajectories](lean/DefinableGradient/MainStatements.lean#L35) | [euclidean_original](lean/DefinableGradient/IncidenceOriginal.lean#L26)
Corollary 1.2 | [Locally definable data](lean/DefinableGradient/MainStatements.lean#L45) | [local_incidence_original](lean/DefinableGradient/LocalOriginal.lean#L123)
Theorem 1.3 | [Ambient Riemannian metrics](lean/DefinableGradient/MainStatements.lean#L61) | [ambient_original](lean/DefinableGradient/IncidenceOriginal.lean#L21)

The [index](lean/PaperIndex.md) also covers the intermediate results,
definitions, and settings. To compare the hypotheses and conclusions with
the paper, start with the [definitions](lean/DefinableGradient/Definitions.lean)
and the [main statements](lean/DefinableGradient/MainStatements.lean).

## Check the proofs

With [elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
cd lean
lake exe cache get
lake build
```

Lean and Mathlib are pinned to **v4.37.0**. The build includes an
[axiom audit](lean/Audit.lean) that rejects local axioms and dependencies
on axioms other than `propext`, `Classical.choice`, and `Quot.sound`.
This includes rejecting proofs that use `sorry`. Checking that the formal
statements express the intended mathematics is a separate review.
See the [Lean guide](lean/README.md) for the proof structure and further checks.

## Rebuild the paper

From the repository root, run
`tectonic definable_gradient_nonoscillation_preprint.tex`.
The [bibliography](definable_gradient_nonoscillation_preprint.bib),
[style](gradient.bst), and [abbreviations](preprint_abbreviations.tex)
are included. The paper describes the use of AI in the research and formalization.

## Licensing

The Lean formalization and tools in [lean/](lean/) are licensed under the
[Apache License, Version 2.0](lean/LICENSE).

The manuscript, including its PDF and sources, is [separately copyrighted](LICENSE).
© 2026 Thang Do, Arnulf Jentzen, and Benno Kuckuck. All rights reserved.
