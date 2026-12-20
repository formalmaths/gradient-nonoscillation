module

public import DefinableGradient.ReturnHeightGraphRows

/-! # Comparisons on each row and its derivative values -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Height
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands
open WithLp Central

variable {S : OMinimal} {m d : ℕ} {Q : Set (Point d)} {f g : Point d → ℝ}

/-- Lemma 6.6 (nri:height, eq:height-retain). Impose a conjunction of
polynomial comparisons on two definable scalar values on Q. -/
theorem comparison_test (hd : 0 < d) (hf : S.DefScalar Q f) (hg : S.DefScalar Q g)
    (P : ℝ → ℝ → Prop)
    (hp : ∀ {n : ℕ} {u v : Point n → ℝ}, Term u → Term v → Test S (fun z ↦ P (u z) (v z))) :
    Test S (fun x ↦ x ∈ Q ∧ P (f x) (g x)) := by
  have h : Test S (fun x ↦ ∃ w : Point 2, (x ∈ Q ∧ w 0 = f x) ∧
      (x ∈ Q ∧ w 1 = g x) ∧ P (w 0) (w 1)) := by
    apply exists_point hd (by decide)
    have hn := Nat.add_pos_left hd 2
    exact (scalar hf hn hd (first _ _) (second _ 2 0)).conj
      ((scalar hg hn hd (first _ _) (second _ 2 1)).conj (hp (second _ 2 0) (second _ 2 1)))
  apply iff_test h
  intro x
  exact ⟨fun ⟨w,⟨hx,hf⟩,⟨_,hg⟩,h⟩ ↦ ⟨hx,by rwa [hf,hg] at h⟩,
    fun ⟨hx,h⟩ ↦ ⟨toLp 2 ![f x,g x],⟨hx,rfl⟩,⟨hx,rfl⟩,h⟩⟩

/-- Lemma 6.6 (nri:height, eq:height-projection). Reexpress the
three-coordinate domain membership as a formula in the packed space. -/
theorem encoded_iff {A : Set ((Point m × ℝ) × ℝ)} {x : Point (m + 1 + 1)} :
    x ∈ (tripleSplit m).symm '' A ↔ tripleSplit m x ∈ A := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  · exact fun hx ↦ ⟨_,hx,(tripleSplit m).symm_apply_apply x⟩

/-- Lemma 6.6 (nri:height, eq:height-projection). Test a packed
definable subset of the three blocks on arbitrary polynomial inputs. -/
theorem triple_test {A : Set ((Point m × ℝ) × ℝ)}
    (hd : S.DefSet ((tripleSplit m).symm '' A)) (hn : 0 < d)
    {y : Point d → Point m} {v s : Point d → ℝ} (hy : Tuple y) (hv : Term v) (hs : Term s) :
    Test S (fun x ↦ ((y x,v x),s x) ∈ A) := by
  apply iff_test (((hy.cat hv.single).cat hs.single).mem hn (Nat.succ_pos _) hd)
  intro x
  change (tripleSplit m).symm ((y x,v x),s x) ∈ (tripleSplit m).symm '' A ↔ _
  exact (tripleSplit m).symm.injective.mem_set_image

#print axioms comparison_test
#print axioms encoded_iff
#print axioms triple_test

end DefinableGradient.Return.Height
