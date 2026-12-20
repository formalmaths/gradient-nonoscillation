module

public import DefinableGradient.ReturnCentralGraphPartial

/-! # Substitution of the implicit solution into definable graphs -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Central
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WithLp
variable {S : OMinimal} {m k : ℕ} {P D : Set (Point m × ℝ)} {ρ γ : ℝ}
  {H χ : (Point m × ℝ) × ℝ → ℝ} {e μ : Point m × ℝ → ℝ}
  {E U : Set (Point m)} {a : Point m → ℝ} {σ : Point m × ℝ → Point k}
local notation "A₀" => rootDomain P D ρ H e
local notation "T₀" => (Ioo (0 : ℝ) ρ)

variable {A : Set ((Point m × ℝ) × ℝ)}

/-- Lemma 6.4 (nri:central, eq:central-partials). Substitute the implicit
solution for the last coordinate of a definable map of three blocks. -/
theorem height_subst {V : Set ((Point m × ℝ) × ℝ)} {K : (Point m × ℝ) × ℝ → Point k}
    (hχ : DefHeight S A (singletonCoord ∘ χ)) (hK : DefHeight S V K)
    (hm : ∀ z ∈ A, (z.1, χ z) ∈ V) :
    DefHeight S A (fun z ↦ K (z.1, χ z)) := by
  let T := tripleSplit m
  let Q := T.symm '' A
  have hx : S.DefScalar Q (χ ∘ T) := height_iff.mp hχ
  have hd := S.domain (height_iff.mp hχ)
  have hp : S.DefMap Q (fstCoord (m+1) 1) := by
    let l := m+1+1
    have hn := Nat.add_pos_left (Nat.succ_pos (m+1)) (m+1)
    have hu : Tuple (fun i ↦ fstCoord (m+1) 1 (fstCoord l (m+1) i)) :=
      fun j ↦ first l (m+1) (j.castAdd 1)
    apply map_of_test
    exact ((first _ _).mem hn (Nat.succ_pos _) hd).conj ((second _ _).eq hu S)
  let F := fun x ↦ concatenate (fstCoord (m+1) 1 x) (singletonCoord (χ (T x)))
  have hF : S.DefMap Q F := WorkOrder.binary_map (Nat.succ_pos _) (Nat.succ_pos _) one_pos
    hp hx concatenate (fun u v ↦ u.cat v)
  have he (x) : T (F x) = ((T x).1,χ (T x)) := by
    change (readPair (fstCoord (m+1) 1 (F x)),last (m+1) 1 (F x) 0) = _
    simp only [F,fstCoord_concat,last_concat]
    rfl
  have hv : MapsTo F Q (T.symm '' V) := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨T (F (T.symm z)),?_,T.symm_apply_apply _⟩
    rw [he,T.apply_symm_apply]
    exact hm _ hz
  have hg := RankAux.compose_def (Nat.succ_pos _) hF (height_iff.mp hK) hv
  apply height_iff.mpr
  have h : ((K ∘ T) ∘ F) = (fun z ↦ K (z.1, χ z)) ∘ T := by
    funext x
    exact congrArg K (he x)
  rw [← h]
  exact hg

/-- Lemma 6.4 (nri:central, eq:central-tests). Pull back a two-block
map in (y,v) to the three-block domain in (y,R,v). -/
theorem pull_label {V : Set (Point m × ℝ)} {K : Point m × ℝ → Point k}
    (hχ : DefHeight S A (singletonCoord ∘ χ)) (hK : Cap.DefGraph S V K)
    (hm : ∀ z ∈ A, (z.1.1, z.2) ∈ V) :
    DefHeight S A (fun z ↦ K (z.1.1, z.2)) := by
  let T := tripleSplit m
  let Q := T.symm '' A
  let F := fun x ↦ Cap.pair ((T x).1.1,(T x).2)
  have hd := S.domain (height_iff.mp hχ)
  have hF : S.DefMap Q F := by
    let l := m+1+1
    have hn := Nat.add_pos_left (Nat.succ_pos (m+1)) (m+1)
    have hy : Tuple (fun x ↦ (T (fstCoord l (m+1) x)).1.1) :=
      fun i ↦ first l (m+1) ((i.castAdd 1).castAdd 1)
    have ht : Term (fun x ↦ (T (fstCoord l (m+1) x)).2) :=
      first l (m+1) ((0 : Fin 1).natAdd (m+1))
    apply map_of_test
    exact ((first _ _).mem hn (Nat.succ_pos _) hd).conj ((second _ _).eq (hy.cat ht.single) S)
  have hv : MapsTo F Q (Cap.pair '' V) := by
    rintro _ ⟨z,hz,rfl⟩
    simp only [F,T.apply_symm_apply]
    exact mem_image_of_mem _ (hm _ hz)
  have hg := RankAux.compose_def (Nat.succ_pos _) hF (graph_iff.mp hK) hv
  apply height_iff.mpr
  have he : ((K ∘ readPair) ∘ F) = (fun z ↦ K (z.1.1, z.2)) ∘ T := by
    funext x
    exact congrArg K (read_pair _)
  rw [← he]
  exact hg

#print axioms height_subst
#print axioms pull_label

end DefinableGradient.Return.Central
