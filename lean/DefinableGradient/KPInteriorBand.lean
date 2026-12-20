module

public import DefinableGradient.KPFamily
public import DefinableGradient.KPInteriorHeight
public import DefinableGradient.CoverBandLift
public import DefinableGradient.GraphLift

/-! # Orthogonal changes of base coordinates and open bands -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace DefinableGradient.KP
open Cover OMinimal Formula Minimum

variable {m r : ℕ} {S : OMinimal} {E W : Set (Point m)}
  {C : ℝ≥0} {f g : Point m → ℝ} {a b : Bool}

/-- Lemma 2.37 (pre:cover), external KP input. The inverse coordinate
change restores a standard L-regular presentation after rotation. -/
theorem Piece.rotate (h : Piece S E) (R : Point m ≃ₗᵢ[ℝ] Point m) :
    Piece S (R '' E) := by
  obtain ⟨hd,hn,U,C,r,hs⟩ := h
  refine ⟨rotate_defSet hd R,hn.image _,R.symm.trans U,C,r,?_⟩
  simpa only [image_image, LinearIsometryEquiv.trans_apply,
    Function.comp_def, R.symm_apply_apply] using hs

/-- Lemma 2.37 (pre:cover), external KP input. Interpret the flags for
the two finite endpoints as one of the four possible interval types. -/
theorem interval_band (hf : a = true → Height C E f) (hg : b = true → Height C E g)
    (hlt : a = true → b = true → ∀ x ∈ E, f x < g x) :
    Band C E (fun x ↦ {t : ℝ | (a = true → f x < t) ∧ (b = true → t < g x)}) := by
  cases a <;> cases b
  · simpa using Band.full (C := C) (E := E)
  · simpa [Iio] using Band.below (hg rfl)
  · simpa [Ioi] using Band.above (hf rfl)
  · simpa [Ioo] using Band.between (hf rfl) (hg rfl) (hlt rfl rfl)

/-- Lemma 2.37 (pre:cover), external KP input. Lift a base rotation
without changing the height coordinate. -/
theorem rotate_band_eq (R : Point m ≃ₗᵢ[ℝ] Point m) :
    GraphLift.base_rotation R 1 '' band E a b f g =
      band (R '' E) a b (f ∘ R.symm) (g ∘ R.symm) := by
  have he (x : Point m) (t : ℝ) : GraphLift.base_rotation R 1
      (concatenate x (singletonCoord t)) = concatenate (R x) (singletonCoord t) := by
    change concatenate (R (fstCoord m 1 (concatenate x (singletonCoord t))))
      (last m 1 (concatenate x (singletonCoord t))) = _
    rw [fstCoord_concat,last_concat]
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,t,hf,hg,rfl⟩,rfl⟩
    refine ⟨R x,mem_image_of_mem R hx,t,?_,?_,he x t⟩
    · simpa only [Function.comp_apply, R.symm_apply_apply] using hf
    · simpa only [Function.comp_apply, R.symm_apply_apply] using hg
  · rintro ⟨_,⟨x,hx,rfl⟩,t,hf,hg,rfl⟩
    simp only [Function.comp_apply, R.symm_apply_apply] at hf hg
    exact ⟨_,⟨x,hx,t,hf,hg,rfl⟩,he x t⟩

/-- Lemma 2.37 (pre:cover), external KP input. Every regular base
piece with bounded endpoints yields one regular band. -/
theorem Piece.band_lift (hm : 0 < m) (hp : Piece S E)
    (hf : S.DefScalar univ f) (hg : S.DefScalar univ g)
    (hcf : a = true → Height C E f) (hcg : b = true → Height C E g)
    (hlt : a = true → b = true → ∀ x ∈ E, f x < g x) :
    Piece S (band E a b f g) := by
  obtain ⟨hd,⟨x,hx⟩,R,B,r,hs⟩ := hp
  have hn : ∃ t : ℝ, (a = true → f x < t) ∧ (b = true → t < g x) := by
    cases a <;> cases b
    · exact ⟨0,by simp⟩
    · obtain ⟨t,ht⟩ := exists_lt (g x)
      exact ⟨t,by simp [ht]⟩
    · obtain ⟨t,ht⟩ := exists_gt (f x)
      exact ⟨t,by simp [ht]⟩
    · obtain ⟨t,ht⟩ := exists_between (hlt rfl rfl x hx)
      exact ⟨t,by simp [ht]⟩
  obtain ⟨t,ht,ht'⟩ := hn
  refine ⟨band_def hm hd a b hf hg,⟨_,x,hx,t,ht,ht',rfl⟩,
    GraphLift.base_rotation R 1, max B C, r + 1, ?_⟩
  rw [rotate_band_eq]
  have hi := interval_band (fun ha ↦ (hcf ha).rotate R)
    (fun hb ↦ (hcg hb).rotate R) (by
      rintro ha hb _ ⟨y,hy,rfl⟩
      simpa only [Function.comp_apply,R.symm_apply_apply] using hlt ha hb y hy)
  convert Standard.band (hs.enlarge (le_max_left B C)) (hi.enlarge (le_max_right B C)) using 1
  ext z
  simp only [band, mem_ofPred_eq, and_assoc]

#print axioms Piece.rotate
#print axioms interval_band
#print axioms rotate_band_eq
#print axioms Piece.band_lift

end DefinableGradient.KP
