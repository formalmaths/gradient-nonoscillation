module

public import DefinableGradient.KPGraphCell

/-! # L-regularity of a sheet with bounded coordinate derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient.KP
open OMinimal Formula Minimum Cover

variable {S : OMinimal} {n m : ℕ} {C : ℝ≥0} {W : Set (Point m)}

/-- Lemma 2.37 (pre:cover), external KP input. Complete the ordered
projection to a permutation, then rotate just its first block. -/
theorem block_axes (hm : m ≤ n) (i : Fin m ↪ Fin n) (R : Point m ≃ₗᵢ[ℝ] Point m) :
    ∃ P : Point n ≃ₗᵢ[ℝ] Point n,
      (∀ z : Point n, ∀ a : Fin m, P z (a.castLE hm) = R (select i z) a) ∧
      ∀ b : Fin n, m ≤ b.val → ∃ c : Fin n, ∀ z : Point n, P z b = z c := by
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective i i.injective
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hmn
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castAdd l)
    i (Fin.castAdd_injective m l) i.injective
  let Q : Point (m+l) ≃ₗᵢ[ℝ] Point (m+l) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm
  have he (z : Point (m+l)) : fstCoord m l (Q z) = select i z := by
    ext a
    change z (σ (a.castAdd l)) = z (i a)
    rw [hσ]
  refine ⟨Q.trans (GraphLift.base_rotation R l), ?_, ?_⟩
  · intro z a
    rw [← he]
    exact Fin.append_left (R (fstCoord m l (Q z))).ofLp (last m l (Q z)).ofLp a
  intro b
  cases b using Fin.addCases with
  | left a => exact fun h ↦ (a.isLt.not_ge h).elim
  | right a =>
    intro _
    exact ⟨σ (a.natAdd m), fun z ↦
      Fin.append_right (R (fstCoord m l (Q z))).ofLp (last m l (Q z)).ofLp a⟩

/-- Lemma 2.37 (pre:cover), external KP input. Lift a nonempty
regular base along a section whose coordinate differentials are bounded. -/
theorem Piece.section (hw : Piece S W) (i : Fin m ↪ Fin n) (F : Point m → Point n)
    (hd : S.DefSet (F '' W)) (he : ∀ x ∈ W, select i (F x) = x)
    (hf : ∀ c, Height C W (fun x ↦ F x c)) : Piece S (F '' W) := by
  obtain ⟨_,hn,R,B,r,hs⟩ := hw
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective i i.injective
  obtain ⟨P,hp,ht⟩ := block_axes hmn i R
  refine ⟨hd,hn.image _,P,max B C,r,?_⟩
  let Y := P ∘ F ∘ R.symm
  have hy : Y '' (R '' W) = P '' (F '' W) := by
    simp only [Y,image_image,Function.comp_def,R.symm_apply_apply]
  rw [← hy]
  apply (hs.enlarge (le_max_left B C)).stack hmn
  · rintro _ ⟨x,hx,rfl⟩ a
    simp only [Y,Function.comp_apply,R.symm_apply_apply,hp,he x hx]
  intro b hb
  obtain ⟨c,hc⟩ := ht b hb
  change Height _ _ (fun u ↦ P (F (R.symm u)) b)
  simp only [hc]
  exact ((hf c).rotate R).enlarge (le_max_right B C)

#print axioms block_axes
#print axioms Piece.section

end DefinableGradient.KP
