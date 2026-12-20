module

public import DefinableGradient.CapObserveTotal

/-! # Open sublevel sets for the observation derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Control
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)
local notation "κ₂" => (Subtype.mk (κ + κ) (Nat.add_pos_left B.C.k.pos _) : ℕ+)

variable {V : Set (Point (B.C.m + 1))} {n : ℕ+}
    {j : Point (B.C.m + 1) → Point n} {ζ : ℝ}

/-- Lemma 5.8 (lem:cap-controls, before eq:cap-small-j). Obtain the
open member E_i itself by applying 4.4 at ζ/2. -/
theorem small_entry (hv : V ∈ B.C.polarFamily) (ho : IsOpen V)
    (hj : Packet (m := ℓ) (p := n) B.C.S V j) (hz : 0 < ζ) (i : Fin n) :
    let E := {y ∈ V | B.L.a y * ‖fderiv ℝ (fun b ↦ j b i) y‖ < ζ}
    E ∈ B.C.polarFamily ∧ IsOpen E := by
  intro E
  let f := fun b ↦ j b i
  have hT := (polar_tests_original B.C).1
  have hu := (hT.members _ hv).1
  have hm := Nat.succ_pos B.C.m
  have hc : ContDiffOn ℝ 1 f V := contDiffOn_euclidean.mp hj.2.1 i
  have hd : B.C.S.DefScalar V f := RankAux.coord_def hm n.pos hj.2.2 i
  have hb : Bornology.IsBounded (f '' V) := by
    obtain ⟨M,hM⟩ := hj.1.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨M,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (PiLp.norm_apply_le (j y) i).trans (hM _ (mem_image_of_mem _ hy))
  obtain ⟨W,hw,hh⟩ := (polar_tests_original B.C).2.2 V hv ho f hb hd hc _ (half_pos hz)
  have hE : B.C.S.DefSet E := by
    have hg := gradient_def B.C.S (n := ℓ) ho hc hd
    have ht : Test B.C.S (fun y ↦ ∃ g : Point μ, (y ∈ V ∧ g = gradient f y) ∧
        y (Fin.last B.C.m) * ‖g‖ < ζ) := by
      apply exists_point hm hm
      apply Test.conj (graph hg (Nat.add_pos_left hm _) hm (first _ _) (second _ _))
      apply with_norm B (P := fun x r ↦ fstCoord μ μ x (Fin.last B.C.m) * r < ζ)
        (Nat.add_pos_left hm _) (second _ _)
      exact (((first μ μ (Fin.last B.C.m)).lift 1).mul (second _ 1 0)).lt
        (Formula.const ζ) B.C.S
    apply iff_test ht
    intro y
    change _ ↔ y ∈ V ∧ B.L.a y * ‖fderiv ℝ f y‖ < ζ
    constructor
    · rintro ⟨_,⟨hy,rfl⟩,he⟩
      rw [B.L.radius y (hu hy)]
      rw [gradient,LinearIsometryEquiv.norm_map] at he
      exact ⟨hy,he⟩
    · rintro ⟨hy,he⟩
      refine ⟨_,⟨hy,rfl⟩,?_⟩
      rw [gradient,LinearIsometryEquiv.norm_map,← B.L.radius y (hu hy)]
      exact he
  constructor
  · refine hT.supersets V hv W hw E (fun _ h ↦ hu h.1) hE ?_
    rintro y ⟨hy,hy'⟩
    have h : ‖y (Fin.last B.C.m) • fderiv ℝ f y‖ ≤ ζ / 2 := (hh y hy hy').trans_eq (mul_one _)
    rw [norm_smul,Real.norm_of_nonneg (hu hy).2.le,← B.L.radius y (hu hy)] at h
    exact ⟨hy,h.trans_lt (half_lt_self hz)⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy,he⟩
    have ha := ((Polar.Comparison.radius_data B.C B.L).1.continuousOn.mono hu)
    have h := (ha.mul (hc.continuousOn_fderiv_of_isOpen ho le_rfl).norm).continuousAt
      (ho.mem_nhds hy)
    exact inter_mem (ho.mem_nhds hy) (h.eventually (gt_mem_nhds he))

#print axioms small_entry

end DefinableGradient.Bands.Control
