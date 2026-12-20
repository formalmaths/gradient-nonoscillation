module

public import DefinableGradient.VariationEndFlow
public import DefinableGradient.ClockCases

/-! # Corollary 8.5 (nri:variation), a common cutoff after finitely many incidence tests -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations
open Formula OMinimal Minimum Blocks

variable (C : Clock) {z : ℝ}
local notation "O" => oriented C.I z
local notation "x" => turn C.θ z
local notation "D" => chartD C.U (C.p z) (C.v z) (C.ε z)

/-- Corollary 8.5(i) (nri:variation). For every
member of the finite partition, test incidence with its intersection
with U. Move strictly beyond all resulting cutoffs and chart entry.
The partition member containing the image of b then contains the tail. -/
theorem variation_cutoff (hz : z ∈ C.Z)
    (hi : ∀ A ⊆ C.U, C.S.DefSet A → ∃ d ∈ O, ∃ e : ℕ, (e = 0 ∨ e = 1) ∧
      ∀ r ∈ O ∩ Ioi d, hit x A r = e)
    {c : ℝ} (hc : c ∈ O) (he : x '' (O ∩ Ioi c) ⊆ D)
    {𝓐 : Set (Set (Point C.n))} (hp : 𝓐 ∈ Blocks.Part univ)
    (hfin : 𝓐.Finite) (hdef : ∀ A ∈ 𝓐, C.S.DefSet A)
    {a : ℝ} (ha : a ∈ O) {Ω : Set (Point C.n)} (hs : Ω ⊆ C.U)
    (hΩ : O ∩ Ioi a ⊆ O ∩ x ⁻¹' Ω) :
    ∃ b ∈ O ∩ Ioi a, ∃ A ∈ 𝓐, x '' (O ∩ Ioi b) ⊆ A ∩ (Ω ∩ D) := by
  classical
  have htest (A : 𝓐) : ∃ d ∈ O, ∃ e : ℕ, (e = 0 ∨ e = 1) ∧
      ∀ r ∈ O ∩ Ioi d, hit x (A.val ∩ C.U) r = e :=
    hi _ inter_subset_right
      (Test.conj (P := (· ∈ A.val)) (Q := (· ∈ C.U)) (hdef _ A.property) C.hU.2)
  choose d hd e _ hhit using htest
  let inst := hfin.fintype
  obtain ⟨A₀,h₀,_⟩ := (hp.2 (x a) (mem_univ _)).exists
  obtain ⟨S,_,hmax⟩ := Finset.univ.exists_max_image d
    ⟨⟨A₀,h₀⟩,Finset.mem_univ _⟩
  have hm {u v : ℝ} (hu : u ∈ O) (hv : v ∈ O) : max u v ∈ O := by
    rcases max_choice u v with h | h <;> rwa [h]
  have ho : IsOpen O := by
    rw [C.oriented_eq hz]
    exact isOpen_interior.preimage (continuous_const.mul continuous_id)
  obtain ⟨b,hb,hb'⟩ := Clock.later ho (hm ha (hm hc (hd S)))
  obtain ⟨hab,h⟩ := max_lt_iff.mp hb'
  obtain ⟨hcb,hSb⟩ := max_lt_iff.mp h
  obtain ⟨A,hA,hAb⟩ := (hp.2 (x b) (mem_univ _)).exists
  let A' : 𝓐 := ⟨A,hA⟩
  have hdb := (hmax A' (Finset.mem_univ _)).trans_lt hSb
  have heq : e A' = 1 := by
    rw [← hhit A' b ⟨hb,hdb⟩]
    exact indicator_of_mem (show x b ∈ A'.val ∩ C.U from
      ⟨hAb,hs (hΩ ⟨hb,hab⟩).2⟩) _
  refine ⟨b,⟨hb,hab⟩,A,hA,?_⟩
  rintro _ ⟨r,⟨hr,hbr⟩,rfl⟩
  refine ⟨?_,(hΩ ⟨hr,hab.trans hbr⟩).2,he ⟨r,⟨hr,hcb.trans hbr⟩,rfl⟩⟩
  by_contra hn
  have he' := (hhit A' r ⟨hr,hdb.trans hbr⟩).trans heq
  rw [hit,indicator_of_notMem (show x r ∉ A'.val ∩ C.U from fun h ↦ hn h.1)] at he'
  exact Nat.zero_ne_one he'

#print axioms variation_cutoff

/-- Corollary 8.5(i) (nri:variation). On the
resulting convex tail within a single part, take the signs from 8.4(ii). -/
theorem variation_signs (hclock : ClocksStatement) {q : ℕ+} {Ω : Set (Point C.n)}
    (hs : Ω ⊆ C.U) (hd : C.S.DefSet Ω) {f : Point C.n → Point q} (hf : C.S.DefMap Ω f)
    (hz : z ∈ C.Z) {a : ℝ} (ha : a ∈ O) (hΩ : O ∩ Ioi a ⊆ O ∩ x ⁻¹' Ω) :
    ∃ b ∈ O ∩ Ioi a, SignedMonotone (f ∘ x) (O ∩ Ioi b) := by
  obtain ⟨_,hi,⟨hD,hY⟩,c,hc,he⟩ := hclock C z hz
  obtain ⟨𝓐,hp,hfin,hdef,hpiece⟩ := variation_partition C hz hd hf hD hY
  obtain ⟨b,hb,A,hA,hsub⟩ := variation_cutoff C hz hi hc he hp hfin hdef ha hs hΩ
  refine ⟨b,hb,hpiece A hA _ ?_ ((C.oriented_convex hz).inter (convex_Ioi _))
    (hsub.trans inter_subset_left)⟩
  exact fun r hr ↦ ⟨hr.1,(hsub (mem_image_of_mem _ hr)).2⟩

#print axioms variation_signs

end DefinableGradient.Observations
