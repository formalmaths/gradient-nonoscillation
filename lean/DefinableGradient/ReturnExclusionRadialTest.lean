module

public import DefinableGradient.ReturnExclusionRadialLabel
public import DefinableGradient.ReturnExclusionSmoothSlice

/-! # The radial energy and label test -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Levels Cover


open Bands Levels.Choice

variable (D : CapData) {S : AtlasInput D → ℝ}
local notation "κ" => D.C.k.val
local notation "μ" => D.C.m
local notation "ℓ" => (μ + 1)

/-- Proposition 6.8 (prop:return, before eq:return-row-domain). The
admissible radial set Q at the given fixed energy. The radius must
give a unique root and must lie in the closed interval [1/2,1]. -/
def radialDomain (S : AtlasInput D → ℝ) (ν : Point κ × ℝ) (π : Point μ × ℝ × Point μ)
    (E : ℝ) : Set ℝ :=
  {R ∈ Icc (1/2) 1 ∩ uniqueRadii D.C π | (rootPoint D.C π R,E) ∈ smoothSlice D S ν}

/-- Proposition 6.8 (prop:return, eq:return-radial-count). Quantify the
unique placement using the graph X. On the smooth domain the energy
is attained, so the joint graph of the inverse label applies. -/
theorem radial_test (hS : AtlasGraph D (singletonCoord ∘ S))
    (hd : D.C.S.DefSet (Atlas.input D '' {z | z.2 ∈ smoothSlice D S z.1}))
    {n : ℕ} {w : Point n → Point κ} {b E s h R : Point n → ℝ} {ξ p : Point n → Point μ}
    (hn : 0 < n) (hw : Tuple w) (hb : Term b) (hx : Tuple ξ)
    (hh : Term h) (hp : Tuple p) (he : Term E) (hs : Term s) (hr : Term R) :
    Test D.C.S (fun t ↦ (w t, b t) ∈ D.parameters ∧ (ξ t, h t, p t) ∈ rootParameters D.C ∧
      R t ∈ radialDomain D S (w t, b t) (ξ t, h t, p t) (E t) ∧
      S ((w t, b t), rootPoint D.C (ξ t, h t, p t) (R t), E t) = s t) := by
  have h' : Test D.C.S (fun t ↦ R t ∈ Icc (1/2) 1 ∧ ∃ y : Point ℓ,
      ((ξ t,h t,p t) ∈ rootParameters D.C ∧ R t ∈ uniqueRadii D.C (ξ t,h t,p t) ∧
        y = rootPoint D.C (ξ t,h t,p t) (R t)) ∧
      (y,E t) ∈ smoothSlice D S (w t,b t) ∧
      (((w t,b t),y,E t) ∈ D.attained ∧ S ((w t,b t),y,E t) = s t)) := by
    apply (hr.inSet D.C.S (convex_Icc _ _)).conj
    apply exists_point hn (Nat.succ_pos _)
    have hn' := Nat.add_pos_left hn ℓ
    have hy := second n ℓ
    apply (root_test D.C (families D.C D.L).choose hn'
      (hx.lift ℓ) (hh.lift ℓ) (hp.lift ℓ) (hr.lift ℓ) hy).conj
    exact (radial_slice_test D hd hn' (hw.lift ℓ) (hb.lift ℓ) hy (he.lift ℓ)).conj
      (radial_label_test D hS hn' (hw.lift ℓ) (hb.lift ℓ) hy (he.lift ℓ) (hs.lift ℓ))
  apply iff_test h'
  intro t
  constructor
  · rintro ⟨ha,_,⟨hπ,hu,rfl⟩,hy,hatt,hval⟩
    exact ⟨hatt.1,hπ,⟨⟨ha,hu⟩,hy⟩,hval⟩
  · rintro ⟨_,hπ,⟨⟨ha,hu⟩,hy⟩,hval⟩
    exact ⟨ha,_,⟨hπ,hu,rfl⟩,hy,(smoothDomain_data _ _).1 hy,hval⟩

#print axioms radialDomain
#print axioms radial_test

end DefinableGradient.Polar.Exclusion
