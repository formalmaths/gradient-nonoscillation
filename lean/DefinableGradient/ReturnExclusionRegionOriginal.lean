module

public import DefinableGradient.ReturnExclusionRegionDomain
public import DefinableGradient.ReturnExclusionConnection
public import DefinableGradient.ReturnExclusionInput

/-! # The final observation and comparison domains for the same width -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

open Lift.Annulus
variable (C : Excursions.Data) {a : Point C.m → ℝ}
    {Y : Set (Point (C.m + 1))} {W : Set (Point C.m)}
local notation "V₀" => Icc (3 / 5 : ℝ) (9 / 10)

/-- Proposition 6.8 (prop:return, eq:return-input to eq:return-rows,
eq:return-sharp). Use the same accessed width for the annulus transfer,
lift and connection. Restrict to W₂ only after both comparison matrices
and the bounded observations have been chosen. -/
theorem final_region (L : Field C) {P : Set (Point (C.m + 1))} {U₀ : Set ℝ}
    {W₀ : Set (Point C.m)} {M : ℝ} {q : ℕ+} {j : Point (C.m + 1) → Point q}
    (hM : C.H ≤ M) (hW₀ : W₀ ∈ C.baseFamily) (ho₀ : IsOpen W₀)
    (hm : ∀ x ∈ W₀, ‖C.M (C.P x)‖ ≤ M)
    (hU₀ : U₀ ∈ C.exterior) (hP : P ∈ C.polarFamily) (hp : IsOpen P)
    (hj : Packet (m := ⟨C.m + 1, Nat.succ_pos _⟩) (p := q) C.S P j) :
    ∃ a ∈ C.accessed, ∃ U₁ ∈ C.𝓓, ∃ U ∈ C.baseFamily, IsOpen U ∧ ContDiffOn ℝ 3 a U ∧
    U₁ ⊆ C.𝓙 ∩ C.B ⁻¹' U ∧ U₁ ∩ C.cut a (1 / 8) ⊆ U₀ ∧
    Recurrent C.J C.𝓓 (C.J \ C.cut a (1 / 16)) ∧
    ∃ W ∈ C.baseFamily, IsOpen W ∧ W ⊆ U ∧
    ∃ (O : Set (Point (C.m + 1))) (E : Point C.m → Mat (C.m + 1))
      (R : Point (C.m + 1) → Mat (C.m + 1))
      (Z : Point C.m → Point ((C.m + 1) * (C.m + 1 + 1))),
    let u := quotient a
    let A := O ∩ u ⁻¹' V₀
    O ⊆ P ∧ O ⊆ Lift.cylinder W (Ioi 0) ∧ IsOpen O ∧ C.S.DefSet O ∧
    (∀ b ∈ W, ∀ v ∈ V₀, Lift.pair b (v * a b) ∈ O) ∧
    ContDiffOn ℝ 1 Z W ∧ Bornology.IsBounded (Z '' W) ∧ C.S.DefMap W Z ∧
    ContDiffOn ℝ 1 R O ∧ C.S.DefMatrix O R ∧
    (∀ y ∈ O, R y = E (Lift.base y) * rowProject y) ∧
    (∀ y ∈ A, (R y).det ≠ 0) ∧ (∀ y ∈ A, ‖R y‖ ≤ kappa C) ∧
    (∀ y ∈ A, ∀ v : Point (C.m + 1),
      ‖toEuclideanLin (R y) v‖ ≤ kappa C * Lift.last y *
        (‖fderiv ℝ Z (Lift.base y) (Lift.base v)‖ + |fderiv ℝ u y v|)) ∧
    (∀ y ∈ A, ∀ v : Point (C.m + 1),
      let K := kappa C * ‖toEuclideanLin (R y) v‖
      L.a y * |fderiv ℝ (Lift.Annulus.height a) y v| ≤ K ∧
        ∀ r, L.a y * |fderiv ℝ (fun z ↦ j z r) y v| ≤ K) ∧
    ∀ y ∈ A, ∀ i, ∀ v w : Point (C.m + 1), ⟪w, toEuclideanLin (L.gbar y) w⟫ ≤ 1 →
      |Lift.row R i y w| ≤ factor C M ∧
      |L.a y * dualRow L.gbar R i y v w + Lift.last v * Lift.row R i y w| ≤
        stability C M * sSup (range (fun j ↦ |Lift.row R j y v|)) := by
  obtain ⟨a, ha, U₁, h₁, W, hW, U, hU, Y, f, hw, ho, hyb, hyo, hyd, hys,
    hfb, hfd, hfc, hsub, hu, hc, hcut, _, hpair, hlist, hd⟩ := input C L hU₀ hP hp hW₀ ho₀ hj
  have hwu := hsub.trans inter_subset_left
  have hyu := hys.trans inter_subset_right
  let D := liftData C ha hU ho hc hW hw hwu hyb hyo hyd hyu hfb hfd hfc hpair hlist hd
  obtain ⟨G, hG, hgo, E, R, Z, he, _, hr, hrd, hz, hzb, hzd, hgw, hed, heq, hdet, hjet, hcov,
    hpay⟩ := lifted C ha hU ho hc hW hw hwu hyb hyo hyd hyu hfb hfd hfc hpair hlist hd
  obtain ⟨V, hV, hvo, hvg, hrw⟩ := connection_rows C L ha hU ho hc hW hw hwu hyb hyo hyd hyu
    hfb hfd hfc hpair hlist hd hM (fun x hx ↦ hm x (hsub hx).2)
    G hG hgo hgw E he hed R heq hjet hcov
  let O := Y ∩ Lift.cylinder V (Ioi 0)
  let A := O ∩ quotient a ⁻¹' V₀
  have hvw := hvg.trans hgw
  have hdim := (WidthVisits.access C ha).1
  obtain ⟨hop, hod⟩ := final_domain C hdim hyd hyo hV hvo
  have hop' : O ⊆ P := inter_subset_left.trans (hys.trans inter_subset_left)
  have hog : O ⊆ Lift.cylinder G (Ioi 0) := fun _ h ↦ ⟨hvg h.2.1, h.2.2⟩
  have haa : A ⊆ D.annulus := fun _ h ↦ ⟨⟨hvw h.1.2.1, h.1.2.2⟩, h.2⟩
  have hag : ∀ y ∈ A, Lift.base y ∈ G := fun _ h ↦ hvg h.1.2.1
  have hj' : 0 < (C.m + 1) * (C.m + 1 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hS := C.S.defMap_subset hdim hj' hzd hV.2.1 hvg
  have hR := C.S.defMap_subset (Nat.succ_pos C.m)
    (Nat.mul_pos (Nat.succ_pos C.m) (Nat.succ_pos C.m)) hrd hod hog
  refine ⟨a, ha, U₁, h₁, U, hU, ho, hc, fun _ h ↦ ⟨(hu h).1, hwu (hu h).2⟩,
    hcut.1, hcut.2, V, hV, hvo, hvw.trans hwu, O, E, R, Z, hop', inter_subset_right, hop, hod, ?_,
    hz.mono hvg, hzb.subset (image_mono hvg), hS, hr.mono hog, hR,
    fun y h ↦ heq y (hog h), fun y h ↦ hdet y (hog h.1), ?_, ?_, ?_, ?_⟩
  · intro x hx v hv
    obtain ⟨hh, hs, _⟩ := final_band C ha hV (fun b hb ↦ hpair b (hvw hb))
    have he := hh.trans hs
    exact (show Lift.pair x (v * a x) ∈ A from
      he.subset ⟨(x, v), ⟨hx, hv⟩, rfl⟩).1
  · intro y hy
    exact (hjet y (haa hy) (hag y hy) ⟨0, hdim⟩).1
  · exact fun y hy ↦ hpay y (haa hy) (hag y hy)
  · intro y hy v K
    rw [L.radius y (hP.1 (hop' hy.1))]
    exact list_controls C hyo hlist hy.1.1 (R y) (hcov y (haa hy) (hag y hy)) v
  · exact fun y hy ↦ hrw y (haa hy) hy.1.2.1

#print axioms final_region

end DefinableGradient.Polar.Exclusion
