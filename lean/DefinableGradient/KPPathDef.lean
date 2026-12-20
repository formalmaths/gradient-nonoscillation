module

public import DefinableGradient.KPCells
public import DefinableGradient.KPLength
public import DefinableGradient.KPLift

/-! # Definability and the chain rule for lifted paths in Lemma 2.37 -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient.KP
open OMinimal Formula Minimum

variable {S : OMinimal} {m : ℕ} {E : Set (Point m)} {α : ℝ → Point m}
  {g : ℝ → ℝ} {f : Point m → ℝ} {C : ℝ≥0}
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => singletonCoord '' (Icc (0 : ℝ) 1)

/-- Lemma 2.37 (pre:cover). Pair the two definable coordinates. -/
theorem append_def (hα : S.DefMap J (fun x ↦ α (x 0)))
    (hg : S.DefScalar J (fun x ↦ g (x 0))) :
    S.DefMap J (fun x ↦ concatenate (α (x 0)) (singletonCoord (g (x 0)))) := by
  have hk : 0 < 1 + (m + 1) := by omega
  let y := last 1 (m + 1)
  have hy : Tuple y := second 1 (m + 1)
  have hu : Tuple (fun z ↦ fstCoord m 1 (y z)) := fun i ↦ hy (i.castAdd 1)
  have hv : Tuple (fun z ↦ last m 1 (y z)) := fun i ↦ hy (i.natAdd m)
  apply map_of_test
  apply iff_test ((Formula.graph hα hk one_pos (first 1 _) hu).conj
    (Formula.graph hg hk one_pos (first 1 _) hv))
  intro z
  constructor
  · rintro ⟨⟨ha,ha'⟩,_,hg'⟩
    refine ⟨ha, ?_⟩
    exact (split_coords (n := m) (m := 1) (y z)).symm.trans (congrArg₂ concatenate ha' hg')
  · rintro ⟨ha,he⟩
    change y z = _ at he
    exact ⟨⟨ha, by rw [he, fstCoord_concat]⟩, ha, by rw [he, last_concat]; rfl⟩

/-- Lemma 2.37 (pre:cover). Restrict the definable graph of the height
to a definable path, also over the point base. -/
theorem height_def (hα : S.DefMap J (fun x ↦ α (x 0))) (ha : MapsTo α I E)
    (hf : S.DefScalar E f) :
    S.DefScalar J (fun x ↦ (f ∘ α) (x 0)) := by
  have hk : 0 < 1 + 1 := by decide
  apply scalar_of_test
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · apply iff_test (((first 1 1).mem hk one_pos (S.domain hα)).conj
      ((second 1 1 0).eq (Formula.const (f 0)) S))
    intro z
    simp only [Function.comp_apply, Subsingleton.elim (α _) 0]
  have hl : 0 < 1 + 1 + m := by omega
  have hu := (first 1 1).lift m
  have hv := second (1 + 1) m
  apply iff_test (exists_point hk hm (P := fun z a ↦
    (fstCoord 1 1 z ∈ J ∧ a = α (fstCoord 1 1 z 0)) ∧ a ∈ E ∧ last 1 1 z 0 = f a)
    ((Formula.graph hα hl one_pos hu hv).conj (scalar hf hl hm hv ((second 1 1 0).lift m))))
  intro z
  constructor
  · rintro ⟨_,⟨hz,rfl⟩,_,he⟩
    exact ⟨hz,he⟩
  · rintro ⟨hz,he⟩
    refine ⟨_,⟨hz,rfl⟩,ha ?_,he⟩
    obtain ⟨t,ht,ht'⟩ := hz
    rw [← ht']
    exact ht

/-- Lemma 2.37 (pre:cover), eq:graph-slope. Apply the relative
differential to the velocity at an interior time. -/
theorem slope (hf : Height C E f) (ha : MapsTo α I E) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hα : DifferentiableAt ℝ α t) :
    |deriv (f ∘ α) t| ≤ C * ‖deriv α t‖ := by
  obtain ⟨D,hD,hC⟩ := hf.2 _ (ha (Ioo_subset_Icc_self ht))
  have hc : HasDerivAt (f ∘ α) (D (deriv α t)) t :=
    hD.comp_hasDerivAt t hα.hasDerivAt (by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu using ha hu)
  rw [hc.deriv, ← Real.norm_eq_abs]
  exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

#print axioms append_def
#print axioms height_def
#print axioms slope

end DefinableGradient.KP
