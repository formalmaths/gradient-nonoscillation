module

public import DefinableGradient.RowsWitness

/-! # Pairing the selected point with its observation -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

variable {S : OMinimal} {m n q : ℕ} {U : Set (Point m)} {Z : Set (Point n)}
  {D : Set (Point m × Point n)} {f : Point m × Point n → Point q}
  {θ : Point m × Point n → ℝ}

/-- Lemma 3.10 (lem:rows), the vector w above a base and a positive parameter. -/
def pair (f : Point m × Point n → Point q) (v : Point (m + 1) → Point n)
    (x : Point (m + 1)) := concatenate (v x) (f (fstCoord m 1 x, v x))

/-- Lemma 3.10 (lem:rows), boundedness and definability of the actual paired map. -/
theorem pair_data (hn : 0 < n) (hb : Bornology.IsBounded Z)
    (hd : U ×ˢ Z ⊆ D) (hf : DefPairMap S D f) (hfb : Bornology.IsBounded (f '' (U ×ˢ Z)))
    {A : Set (Point m)} (ha : A ⊆ U) {v : Point (m + 1) → Point n}
    (hv : S.DefMap (strip A) v) (hz : MapsTo v (strip A) Z) :
    Bornology.IsBounded (pair f v '' strip A) ∧ S.DefMap (strip A) (pair f v) := by
  have hx (x) (h : x ∈ strip A) : (fstCoord m 1 x,v x) ∈ U ×ˢ Z := ⟨ha h.1,hz h⟩
  constructor
  · obtain ⟨K,hK⟩ := hb.exists_norm_le
    obtain ⟨L,hL⟩ := hfb.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (K^2 + L^2),?_⟩
    rintro _ ⟨x,hs,rfl⟩
    rw [Real.le_sqrt (norm_nonneg _) (by positivity),pair,Fourth.norm_cat]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hK _ (hz hs)) _)
      (pow_le_pow_left₀ (norm_nonneg _) (hL _ (mem_image_of_mem f (hx x hs))) _)
  let w := second (m + 1) (n + q)
  have h₁ : Tuple (fun t ↦ fstCoord n q (last (m + 1) (n + q) t)) :=
    fun i ↦ w (i.castAdd q)
  have h₂ : Tuple (fun t ↦ last n q (last (m + 1) (n + q) t)) := fun i ↦ w (i.natAdd n)
  have hk := Nat.add_pos_left (Nat.succ_pos m) (n + q)
  have hv' := graph hv hk (Nat.succ_pos m) (first _ _) h₁
  have hf' := graph (packed_def hf) hk (Nat.add_pos_right _ hn)
    (((first m 1).lift (n + q)).cat h₁) h₂
  apply map_of_test
  apply iff_test (hv'.conj hf')
  intro t
  simp only [packed,mem_preimage,joint,Function.comp_apply,unpack_cat]
  constructor
  · rintro ⟨⟨hu,he⟩,_,he'⟩
    rw [he] at he'
    refine ⟨hu,?_⟩
    exact (split_coords (n := n) (m := q) _).symm.trans (by rw [he,he']; rfl)
  · rintro ⟨hu,he⟩
    rw [he,pair,fstCoord_concat,last_concat]
    exact ⟨⟨hu,rfl⟩,hd (hx _ hu),rfl⟩

#print axioms pair
#print axioms pair_data

end DefinableGradient.NormalChart.Rows
