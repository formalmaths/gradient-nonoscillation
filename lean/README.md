# Non-oscillation of definable gradient trajectories in Lean

This is the Lean 4 formalization of the [definable paper](../definable_gradient_nonoscillation_preprint.tex).
The [paper-to-Lean index](PaperIndex.md) follows the paper section by section.
It links the TeX source to the Lean statements and their proofs, including
the intermediate results, definitions and settings.

The formalization and tools in this directory are licensed under the
[Apache License, Version 2.0](LICENSE). This license does not cover the paper.

## Build and check

From this directory, with Lean's toolchain manager `elan` installed:

```sh
lake exe cache get
lake build
```

The [toolchain](lean-toolchain) and [Mathlib dependency](lakefile.toml) are pinned
to v4.37.0. The first command retrieves Mathlib's build cache. The default
build checks the proof library **and** [Audit.lean](Audit.lean). Expect
substantial output from the library's `#print axioms` commands.

The audit checks the types of the three results in §1 and Proposition 7.3.
It also inspects all declarations defined by the imported `DefinableGradient`
modules, including private helpers. It fails on a local axiom or a dependency
on any axiom other than `propext`, `Classical.choice` and `Quot.sound`.
In particular, a proof using `sorry` would fail this check. As with other
Lake targets, an unchanged audit may be cached.

After building, run these independently as needed:

```sh
lake env lean Audit.lean                # rerun the enforcing check
lake env lean review/CheckPaper.lean    # inspect six key results
lake env lean review/ResultsAudit.lean  # inspect all numbered results
```

## Where to start

[MainStatements.lean](DefinableGradient/MainStatements.lean) gives the precise hypotheses.
The names below are in the namespace `DefinableGradient`.

Paper | Statement | Proof
--- | --- | ---
Theorem 1.1, Euclidean | [`EuclideanIncidenceStatement`](DefinableGradient/MainStatements.lean#L35) | [`euclidean_original`](DefinableGradient/IncidenceOriginal.lean#L26)
Corollary 1.2, locally definable | [`LocalIncidenceStatement`](DefinableGradient/MainStatements.lean#L45) | [`local_incidence_original`](DefinableGradient/LocalOriginal.lean#L123)
Theorem 1.3, ambient metric | [`AmbientIncidenceStatement`](DefinableGradient/MainStatements.lean#L61) | [`ambient_original`](DefinableGradient/IncidenceOriginal.lean#L21)
Proposition 7.3, annular | [`AnnularIncidenceStatement`](DefinableGradient/OpenDomains.lean#L102) | [`annular_original`](DefinableGradient/IncidenceOriginal.lean#L16)

[`OMinimal`](DefinableGradient/Definitions.lean#L46) packages the five conditions of
Definition 1.4. The results quantify over such a structure. Definability
of the trajectory is not assumed. [`FiniteConvexUnion`](DefinableGradient/Definitions.lean#L30)
expresses the conclusion about the set of incidence times.

## Following the proof

Start at the short proofs in [BlockOriginal.lean](DefinableGradient/BlockOriginal.lean)
and [IncidenceOriginal.lean](DefinableGradient/IncidenceOriginal.lean), then follow the
lemmas they call. Files ending in `Original` often assemble a numbered
result from smaller steps.

1. **§§2–6: the block theorem.** [Rank reduction](DefinableGradient/ScalarMain.lean#L30)
   puts a least-rank failure into a normal chart. The energy comparison
   and excursion arguments [force access](DefinableGradient/PolarItineraryOriginal.lean#L17)
   for its canonical field. The cap and return arguments
   [exclude that access](DefinableGradient/ReturnExclusionOriginal.lean#L167).
   This contradiction proves [Theorem 2.22](DefinableGradient/BlockOriginal.lean#L17).
2. **§7 and §1: incidence.** The [point case](DefinableGradient/BlockOriginal.lean#L27)
   gives [incidence at a finite limit](DefinableGradient/BlockOriginal.lean#L32).
   Combine it with [convergence from a cluster point](DefinableGradient/OpenClusterOriginal.lean#L23)
   in the endpoint chart to obtain Proposition 7.3. The ambient theorem
   follows, then the Euclidean theorem. [LocalOriginal.lean](DefinableGradient/LocalOriginal.lean)
   uses compactness to pass from local data to a finite definable cover.
3. **§§8–9: consequences and limits.** See the
   [variation](DefinableGradient/VariationOriginal.lean#L21) and
   [unit tangent](DefinableGradient/TangentOriginal.lean#L55) results, then the
   [examples in §9](PaperIndex.md#section-9).

## Comparing statements

In the [index](PaperIndex.md), open a result's **Check** link to see its
`#check` and `#print axioms` commands. For a separately named statement,
an `example` also checks the proof against that statement and `#print`
shows its definition. To compare the mathematics, pay particular attention
to the following choices:

- [§1](PaperIndex.md#section-1): `LowerLimitZero` asks for arbitrarily small
  values strictly beyond every interior time in the chosen direction. In
  the inversion case, the last inequality in Theorem 1.3 excludes the center
  on an interior tail.
- [§2](PaperIndex.md#section-2): the filter is maximal among those preserving
  unbounded alternation. It need not be an ultrafilter.
- [§3](PaperIndex.md#section-3) and [§4](PaperIndex.md#section-4): access uses
  a fixed two-sided annulus. The conclusions of Theorem 3.32 share witnesses.
  Distinguish the original filter from its exterior refinement; in Theorem 4.8
  the bound on the number of pieces is chosen before the tolerance.
- [§5](PaperIndex.md#section-5) and [§6](PaperIndex.md#section-6): the cap
  atlas is uniform in the cap parameter, and Lemma 5.19 tests both signs
  simultaneously. The middle two return times may coincide. The multiplicity
  bound precedes the choice of cap radius.
- [§7](PaperIndex.md#section-7): in Proposition 7.3 the extra definability
  and local Lipschitz hypotheses on the ambient metric apply only to the
  finite-union conclusion. The chart metric has separate hypotheses.
- [§8](PaperIndex.md#section-8): the clock may stop. In Corollary 8.7 the
  tail can depend on the secant center, but the limiting direction cannot.
- [§9](PaperIndex.md#section-9): compare which metric hypothesis fails in
  each example. In particular, rapid convergence to the Euclidean metric
  at infinity does not give derivative control.

## Library versus review files

- [DefinableGradient.lean](DefinableGradient.lean) is the library entry
  point. Use `import DefinableGradient`. The library sources are under
  [DefinableGradient/](DefinableGradient/); the
  [Verification module](DefinableGradient/Verification.lean) brings the proof files together.
  When adding a proof module, make sure it is reachable from this entry
  point so the audit sees it.
- [Audit.lean](Audit.lean) depends on the library, not the reverse.
  It enforces the axiom policy; checking that each formal statement captures
  its paper counterpart remains a mathematical review.
- The [review/](review/) directory contains optional scripts, including
  [CheckPaper.lean](review/CheckPaper.lean).
  They import the library to inspect types, definitions and dependencies.
  They are not imported by the library or run by the default build.
  For a paper review, start with [ResultsAudit.lean](review/ResultsAudit.lean).
  [ProofTypes.lean](review/ProofTypes.lean) enables `pp.all` and
  `pp.proofs` for thousands of checks and can print hundreds of megabytes.

## Maintaining the paper index

From the **repository root**, with Python 3.11 or newer (no extra packages,
Lean build or TeX installation required):

```sh
python3 lean/paper_index.py          # regenerate after an edit
python3 lean/paper_index.py --check  # validate without writing
```

Commit any changes to the generated [index](PaperIndex.md) and
[result checks](review/ResultsAudit.lean) with the source edits. Do not edit
these two files by hand. GitHub Actions runs the read-only check on pushes
and pull requests.

Moving a declaration, inserting prose or reordering statements requires
only regeneration. For new, renamed or removed items, edit
[PaperIndex.toml](PaperIndex.toml). Keys are TeX labels, never numbers.
In Lean comments, cite TeX labels rather than manuscript line ranges.
Names include all namespaces below `DefinableGradient`. For example:

```toml
[results]
"nri:block" = ["block_original", "BlockAssertionStatement"]
"lem:at-origin" = ["decay_at_endpoint"]

[definitions]
"set:local" = ["LocalFlow", "LocalTrajectory"]
```

For a result, list the proof first and the proposition second, omitting
the proposition when the type is inline. For a definition or setting,
list one or more declarations per label. If one item has two labels,
map both; they share a row. Paper order determines the numbering.

The [generator](paper_index.py) reads this paper's shared theorem counter,
ordinary theorem environments with labels at the start, and `athm` headers.
It locates explicit declarations in `DefinableGradient/` by namespace and
name. It does not expand arbitrary TeX or Lean macros or check mathematical
equivalence. If those conventions change, update the generator and its
tests. After changing a proof mapping, also run the Lean results audit above.
