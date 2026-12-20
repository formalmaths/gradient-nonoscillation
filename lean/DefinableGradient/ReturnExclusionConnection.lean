module

public import DefinableGradient.ReturnExclusionConnectionProduct
public import DefinableGradient.ReturnExclusionLiftData

/-! # Row estimates in the polar connection -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (C : Excursions.Data) (L : Field C)
    {a : Point C.m → ℝ} {U W : Set (Point C.m)}
    {Y : Set (Point (C.m + 1))} {q : ℕ+} {j : Point (C.m + 1) → Point q}
    {f : Point (C.m + 1) → Point (Lift.length C q + 1)}
    (ha : a ∈ C.accessed) (hU : U ∈ C.baseFamily) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 3 a U) (hW : W ∈ C.baseFamily) (hw : IsOpen W) (hsub : W ⊆ U)
    (hyb : Bornology.IsBounded Y) (hyo : IsOpen Y) (hyd : C.S.DefSet Y)
    (hys : Y ⊆ Lift.cylinder U (Ioo 0 1))
    (hfb : Bornology.IsBounded (f '' Y)) (hfd : C.S.DefMap Y f) (hfc : ContDiffOn ℝ 1 f Y)
    (hpair : ∀ x ∈ W, ∀ v ∈ Icc (3 / 5 : ℝ) (9 / 10), Lift.pair x (v * a x) ∈ Y)
    (hlist : ∀ y ∈ Y, f y = Lift.list C j a y)
    (hd : ∀ x ∈ W, ∀ v ∈ Icc (3 / 5 : ℝ) (9 / 10), ∀ i,
      a x * ‖Lift.dObs f i (Lift.pair x (v * a x))‖ ≤ 1)

open WidthVisits

/-- Proposition 6.8 (prop:return, eq:return-connection).
Apply Lemma 4.12 to the observations from Lemma 4.9 and to the lift
of Lemma 4.11. Identify its product connection with the polar one
on the open positive cylinder. -/
theorem connection_rows {M : ℝ} (hM : C.H ≤ M) (hm : ∀ x ∈ W, ‖C.M (C.P x)‖ ≤ M) :
    let D := liftData C ha hU ho hc hW hw hsub hyb hyo hyd hys hfb hfd hfc hpair hlist hd
    ∀ G : Set (Point C.m), G ∈ D.family → IsOpen G → G ⊆ W →
    ∀ E : Point C.m → Mat (C.m + 1), ContDiffOn ℝ 1 E G → (∀ x ∈ G, 0 < (E x).det) →
    ∀ R : Point (C.m + 1) → Mat (C.m + 1),
    (∀ y ∈ Lift.cylinder G (Ioi 0), R y = E (Lift.base y) * rowProject y) →
    Lift.Jet D G E R → Lift.Cover D G R →
    ∃ W₂ ∈ C.baseFamily, IsOpen W₂ ∧ W₂ ⊆ G ∧
    ∀ y : Point (C.m + 1), y ∈ D.annulus → Lift.base y ∈ W₂ →
    ∀ (i : Fin (C.m + 1)) (v w : Point (C.m + 1)),
      ⟪w, toEuclideanLin (L.gbar y) w⟫ ≤ 1 →
      |Lift.row R i y w| ≤ factor C M ∧
      |L.a y * dualRow L.gbar R i y v w + Lift.last v * Lift.row R i y w| ≤
        stability C M * sSup (range (fun j ↦ |Lift.row R j y v|)) := by
  intro D G hG hgo hgW E he hdet R hr hj hcov
  have hdim := (access C ha).1
  have hb := Connection.metric C hdim hW hM hm
  obtain ⟨σ, τ, hστ⟩ := Connection.list_entries C hlist
  obtain ⟨W₂, h₂, ho₂, hs₂, hr₂⟩ := Lift.rows_original D M (C.bounds.1.trans hM)
    hb σ τ hστ G hG hgo hgW E he hdet R hr hj hcov
  have h₂' : W₂ ∈ C.baseFamily ∧ W₂ ⊆ U := by
    have h : W₂ ∈ (width C ha hdim hU ho hc (width_domain C ha hU ho hc).2.1).family := h₂
    rw [family_eq] at h
    exact h
  have hconst : Lift.rowConstant D M = stability C M := by
    have h : (ell C : ℝ) = (D.m : ℝ) + 1 := by
      change ((C.m + 1 : ℕ) : ℝ) = (C.m : ℝ) + 1
      simp
    unfold Lift.rowConstant stability
    rw [h]
    rfl
  refine ⟨W₂, h₂'.1, ho₂, hs₂, ?_⟩
  intro y hy hby i v w hw
  have hup : y ∈ C.polarDomain := ⟨h₂'.1.1 hby, hy.1.2⟩
  have heq : L.gbar =ᶠ[𝓝 y] Lift.Comparison.productMetric D := by
    filter_upwards [(PolarTests.domain_data C).1.mem_nhds hup] with x hx
    exact Comparison.diagonal_eq C L hx
  erw [Connection.row_unit D heq.self_of_nhds w] at hw
  obtain ⟨hrow, hdual⟩ := hr₂ y hy hby v w i hw
  refine ⟨hrow, ?_⟩
  erw [Connection.row_identity D (h₂'.2 hby) heq, L.radius y hup, ← hconst]
  exact hdual

#print axioms connection_rows

end DefinableGradient.Polar.Exclusion
