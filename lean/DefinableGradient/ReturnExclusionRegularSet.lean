module

public import DefinableGradient.ReturnExclusionRegularHeight

import Mathlib.Tactic.Linarith

/-! # The open member W₇ for the simultaneous regularity test -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

open Return WidthVisits
variable (D : CapData) {S : AtlasInput D → ℝ}
local notation "ℓ" => (D.C.m + 1)
local notation "𝕍" => (Icc (3 / 5 : ℝ) (9 / 10))
variable {ν : Point D.C.k × ℝ} {a : Point D.C.m → ℝ}
    {U W : Set (Point D.C.m)} {O : Set (Point (D.C.m + 1))}
    {R : Point (D.C.m + 1) → Mat (D.C.m + 1)} {E : Point D.C.m → Mat (D.C.m + 1)}
    {n : ℕ+} {r : ℕ} {F : Fin r → Point (D.C.m + 1) × ℝ → ℝ} {τ l : ℝ}

/-- Proposition 6.8 (prop:return, eq:return-regular-count and
eq:return-regular-set). Use the row identities and the level count
for each band and each row, then apply Lemma 6.6 on the restricted
width domain. The same W₇ works for all heights in the threshold interval. -/
theorem regular_set {N : ℕ+} {b : ℝ}
    (hN : ∀ h : ℝ, 0 < h → ∀ ξ ∈ D.C.U, ∀ z : Point ℓ, ∀ s a : ℝ, a ∈ Ioo b (2 * b) →
      ∀ X : Set (ℝ × ℝ), X ⊆ Ioi 0 ×ˢ univ → IsOpen X → ∀ t f : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 1 t X → ContDiffOn ℝ 1 f X → X = rowDomain D S ν h ξ →
      EqOn f (rowValue D S ν h ξ z) X →
      (∀ p ∈ X, t p = S (ν, Lift.pair ξ (p.1 * h), p.2)) →
      {p ∈ X | t p = s ∧ |f p| = a ∧
        LinearMap.det (fderiv ℝ (fun u ↦ (t u, f u)) p).toLinearMap ≠ 0}.encard ≤ N.val)
    (hν : ν ∈ D.parameters) (hr : 0 < r) (hrn : r ≤ n.val)
    (hb : b ∈ Ioc (0 : ℝ) 1) (hτ : 0 < τ) (hl : 0 < l)
    (hsmall : 2 * (D.C.m + 1 : ℝ) * n.val * (l + 4 * N.val / τ) * ν.2 / b < 1 / 25)
    (ha : a ∈ D.C.accessed) (hU : U ∈ D.C.baseFamily) (hu : IsOpen U)
    (hc : ContDiffOn ℝ 3 a U) (hW : W ∈ D.C.baseFamily) (hw : IsOpen W) (hs : W ⊆ U)
    (hO : O ⊆ D.C.polarDomain) (hdO : D.C.S.DefSet O) (ho : IsOpen O)
    (hp : O ⊆ Lift.cylinder U (Ioi 0))
    (hy : ∀ ξ ∈ W, ∀ v ∈ 𝕍, Lift.pair ξ (v * a ξ) ∈ O)
    (hR : ContDiffOn ℝ 1 R O) (hdR : D.C.S.DefMatrix O R)
    (he : ∀ y ∈ O, R y = E (Lift.base y) * rowProject y)
    (hF : ∀ j, ContDiffOn ℝ 2 (F j) (O ×ˢ Ioo 0 ν.2) ∧
      Cap.DefGraph D.C.S (O ×ˢ Ioo 0 ν.2) (singletonCoord ∘ F j))
    (hband : ∀ y ∈ O, (⋃ j, (fun s ↦ F j (y, s)) '' Ioo 0 ν.2) ⊆ D.energies (D.capAt ν) y)
    (hi : ∀ j, ∀ y ∈ O, ∀ s ∈ Ioo 0 ν.2,
      0 < deriv (fun t ↦ F j (y, t)) s ∧ S (ν, y, F j (y, s)) = s) :
    let φ := fun j ↦ workRow D.L.a D.L.gbar R (F j)
    (∀ V ⊆ W, D.C.S.DefSet V →
      DefProduct D.C.S {z | z.1 ∈ V ∧ z.2 ∈ Regular.bad a D.L.gbar φ b τ l ν.2 z.1}) ∧
    ∃ W' ∈ D.C.baseFamily, IsOpen W' ∧ W' ⊆ W ∧ ∀ ξ ∈ W',
      volume (Regular.bad a D.L.gbar φ b τ l ν.2 ξ) ≤
        ENNReal.ofReal (2 * (D.C.m + 1 : ℝ) * n.val * (l + 4 * N.val / τ) * ν.2 / b) ∧
      ENNReal.ofReal (2 * (D.C.m + 1 : ℝ) * n.val * (l + 4 * N.val / τ) * ν.2 / b) <
        ENNReal.ofReal (1 / 25) := by
  intro φ
  have hm (j : Fin r) (y) (hy' : y ∈ O) (s) (hs' : s ∈ Ioo 0 ν.2) :
      (ν, y, F j (y, s)) ∈ D.attained :=
    ⟨hν, hO hy', hband y hy' (mem_iUnion.mpr ⟨j, s, hs', rfl⟩)⟩
  have hcnt (j i) (ξ) (hξ : ξ ∈ W) (s) (hs' : s ∈ Ioo 0 ν.2) (c) (hc' : c ∈ Ioo b (2 * b)) :
      let f := fun v ↦ φ j i (Lift.pair ξ (v * a ξ)) s
      {v ∈ 𝕍 | |f v| = c ∧ deriv f v ≠ 0}.encard ≤ N.val := by
    have hξ' := hW.1 hξ
    refine regular_count D (E := E ξ) hN i ho (hF j).1 (hm j) (hi j)
      (ha.1.1 ξ hξ') hξ' (hy ξ hξ) ?_ hs' hc'
    intro v hv
    rw [he _ hv, (Lift.Annulus.projections ξ (v * a ξ)).1]
  have hφ (j i) := Regular.row D i hO ho hR hdR (hF j).1 (hF j).2
    (fun y hy s hs ↦ (hi j y hy s hs).1)
  let col := (width_domain D.C ha hU hu hc).2.1
  let C := width D.C ha (access D.C ha).1 hU hu hc col
  have hf : C.family = {A ∈ D.C.baseFamily | A ⊆ U} :=
    family_eq D.C ha (access D.C ha).1 hU hu hc col
  have hW' : W ∈ C.family := by rw [hf]; exact ⟨hW, hs⟩
  have hG (ξ) (hξ : ξ ∈ W) : ‖(D.C.g ξ)⁻¹‖ ≤ D.C.H := by
    have hx := hW.1 hξ
    have hd := (D.C.distance ξ hx).1.1
    have hd' : 0 ≤ D.C.δ ξ * (‖iteratedFDeriv ℝ 2 D.C.P ξ‖ + ‖fderiv ℝ D.C.N ξ‖) := by
      positivity
    linarith [D.C.chartBound ξ hx, norm_nonneg (D.C.g ξ), norm_nonneg (D.C.N ξ),
      norm_nonneg (fderiv ℝ D.C.P ξ)]
  obtain ⟨hP, hop, hd, _⟩ := work_matrix hp ho hdO hR hdR
  obtain ⟨hdef, W', hW'', hw', hs', hvol⟩ := Regular.height C (g := D.L.gbar) (φ := φ)
    hr hrn hb hτ hl hν.2.1 hsmall D.C.bounds.1 hW' hw hG hP hop hd ho hy
    (fun y hy ↦ (work_metric D.C D.L hO y hy).2) hφ hcnt
  rw [hf] at hW''
  exact ⟨hdef, W', hW''.1, hw', hs', hvol⟩

#print axioms regular_set

end DefinableGradient.Polar.Exclusion
