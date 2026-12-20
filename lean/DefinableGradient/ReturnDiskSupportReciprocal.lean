module

public import DefinableGradient.ReturnDiskSupportImages
public import DefinableGradient.NoReturnScalars

/-! # The reciprocal graph on the selected level images -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

variable (C : Comparison) {V : Set (Point C.m)} {r : ℕ}
  {μ : Point C.m × ℝ → ℝ} {e : Fin r → Point C.m × ℝ → ℝ}
  {D : Fin r → Set (Point C.m × ℝ)}
local notation "T₀" => Ioo (0 : ℝ) 1

/-- Lemma 6.5 (lem:return-work, eq:return-h). Definability of the
reciprocal on a definable subset of the restricted levels. The equation
also encodes the total inverse at zero. -/
theorem reciprocal_def (hv : V ∈ C.T)
    (hμ : Cap.DefGraph C.S (C.E ∩ (V ×ˢ univ)) (singletonCoord ∘ μ))
    {P : Set (Point C.m × ℝ)} (hp : DefProduct C.S P) (hs : P ⊆ C.E ∩ (V ×ˢ univ)) :
    C.S.DefScalar (Cap.pair '' P) (fun x ↦ (C.a (readPair x).1 * μ (readPair x))⁻¹) := by
  have hm : C.S.DefScalar (Cap.pair '' P) (μ ∘ readPair) :=
    C.S.defMap_subset (Nat.succ_pos _) one_pos (graph_iff.mp hμ) hp (image_mono hs)
  have hbase : MapsTo (fstCoord C.m 1) (Cap.pair '' P) C.U := by
    rintro _ ⟨z,hz,rfl⟩
    rw [Cap.pair,fstCoord_concat]
    exact (C.family.members _ hv).1 (hs hz).2.1
  have ha : C.S.DefScalar (Cap.pair '' P) (fun x ↦ C.a (readPair x).1) :=
    RankAux.compose_def C.m.pos (base_projection C.toProfile hp) C.width.2.2 hbase
  apply Barrier.NoReturn.combine ha hm
    (fun u v t ↦ (u * v = 0 ∧ t = 0) ∨ u * v * t = 1)
    (fun u v t ↦ (((u.mul v).eq (Formula.const 0) C.S).conj
      (t.eq (Formula.const 0) C.S)).disj (((u.mul v).mul t).eq (Formula.const 1) C.S))
  intro x _ t
  simp only [Function.comp_apply]
  constructor
  · rintro (⟨h,rfl⟩ | h)
    · rw [h,_root_.inv_zero]
    · exact eq_inv_of_mul_eq_one_right h
  rintro rfl
  by_cases h : C.a (readPair x).1 * μ (readPair x) = 0
  · exact Or.inl ⟨h,by rw [h,_root_.inv_zero]⟩
  · exact Or.inr (mul_inv_cancel₀ h)

#print axioms reciprocal_def

end DefinableGradient.Return.DiskWork
