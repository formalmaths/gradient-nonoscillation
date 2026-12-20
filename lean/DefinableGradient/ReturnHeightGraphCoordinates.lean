module

public import DefinableGradient.ReturnHeightGraphMetric

/-! # Coordinates on the full closed radial interval -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Height
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands
open WithLp Central

variable (C : Width) {q : ℕ} {W : Set (Point C.m)} {O : Set (Point C.m × ℝ)}
  {b τ l ρ : ℝ} {φ : (Point C.m × ℝ) × ℝ → Point q}
local notation "T₀" => (Ioo (0 : ℝ) ρ)
local notation "A₀" => (Set.prod (Set.prod W radialRange) T₀)
local notation "X₀" => (tripleSplit C.m)
local notation "Q₀" => (Set.image (ContinuousLinearEquiv.symm X₀) A₀)
local notation "d₀" => (C.m + 1 + 1)

/-- Lemma 6.6 (nri:height, eq:height-projection). The entire product
domain, with both endpoints of the radial interval included. -/
theorem parameter_def (hw : W ∈ C.family) :
    C.S.DefSet Q₀ := by
  have hn := Nat.succ_pos (C.m+1)
  have hy : Tuple (fun x ↦ (X₀ x).1.1) := fun i ↦ coord ((i.castAdd 1).castAdd 1)
  have hv : Term (fun x ↦ (X₀ x).1.2) := coord (((0 : Fin 1).natAdd C.m).castAdd 1)
  have hs : Term (fun x ↦ (X₀ x).2) := coord ((0 : Fin 1).natAdd (C.m+1))
  have h := ((hy.mem hn C.positiveDim hw.2.1).conj (hv.inSet C.S
    (show Convex ℝ radialRange from convex_Icc _ _))).conj (hs.inSet C.S (convex_Ioo 0 ρ))
  apply iff_test (Q := fun x ↦ x ∈ Q₀) h
  intro x
  change X₀ x ∈ A₀ ↔ _
  constructor
  · exact fun hx ↦ ⟨_,hx,(X₀).symm_apply_apply _⟩
  · rintro ⟨z,hz,rfl⟩
    rwa [(X₀).apply_symm_apply]

/-- Lemma 6.6 (nri:height, eq:height-projection). The base projection,
the width and the scaled radial coordinate on this domain. -/
theorem parameter_maps (hw : W ∈ C.family) :
    C.S.DefMap Q₀ (fun x ↦ (X₀ x).1.1) ∧ MapsTo (fun x ↦ (X₀ x).1.1) Q₀ C.U ∧
    C.S.DefScalar Q₀ (fun x ↦ C.a (X₀ x).1.1) ∧
    C.S.DefScalar Q₀ (fun x ↦ (X₀ x).1.2 * C.a (X₀ x).1.1) := by
  have hd := parameter_def C (ρ := ρ) hw
  have hy : C.S.DefMap Q₀ (fun x ↦ (X₀ x).1.1) := by
    have ht : Tuple (fun x ↦ (X₀ (fstCoord d₀ C.m x)).1.1) :=
      fun i ↦ first d₀ C.m ((i.castAdd 1).castAdd 1)
    apply map_of_test
    exact ((first _ _).mem (Nat.add_pos_left (Nat.succ_pos _) _) (Nat.succ_pos _) hd).conj
      ((second _ _).eq ht C.S)
  have hm : MapsTo (fun x ↦ (X₀ x).1.1) Q₀ C.U := by
    rintro _ ⟨z,hz,rfl⟩
    simp only [(X₀).apply_symm_apply]
    exact hw.1 hz.1.1
  have hv : C.S.DefScalar Q₀ (fun x ↦ (X₀ x).1.2) := by
    apply scalar_of_test
    exact ((first _ _).mem (Nat.succ_pos _) (Nat.succ_pos _) hd).conj
      ((second _ _ 0).eq (first _ _ (((0 : Fin 1).natAdd C.m).castAdd 1)) C.S)
  have ha : C.S.DefScalar Q₀ (fun x ↦ C.a (X₀ x).1.1) :=
    RankAux.compose_def C.positiveDim hy C.width.2.2 hm
  exact ⟨hy,hm,ha,Barrier.NoReturn.mul_def hv ha⟩

/-- Lemma 6.6 (nri:height, eq:height-regular). Compose a graph on
the physical cylinder with (ξ,v,s) ↦ (ξ,v a(ξ),s). -/
theorem physical_pull {k : ℕ} {f : (Point C.m × ℝ) × ℝ → Point k}
    (hw : W ∈ C.family) (hy : MapsTo (physical C) (W ×ˢ radialRange) O)
    (hd : DefHeight C.S (O ×ˢ T₀) f) :
    DefHeight C.S A₀ (fun z ↦ f (physical C z.1,z.2)) := by
  obtain ⟨hx,_,_,ha⟩ := parameter_maps C (ρ := ρ) hw
  have hs : C.S.DefScalar Q₀ (fun x ↦ (X₀ x).2) := by
    apply scalar_of_test
    exact ((first _ _).mem (Nat.succ_pos _) (Nat.succ_pos _) (parameter_def C (ρ := ρ) hw)).conj
      ((second _ _ 0).eq (first _ _ ((0 : Fin 1).natAdd (C.m+1))) C.S)
  have h := WorkOrder.binary_map (Nat.succ_pos _) C.positiveDim one_pos hx ha
    concatenate (fun u v ↦ u.cat v)
  let Y := fun z : (Point C.m × ℝ) × ℝ ↦ (physical C z.1,z.2)
  let F := fun x ↦ (X₀).symm (Y (X₀ x))
  have hg : C.S.DefMap Q₀ F :=
    WorkOrder.binary_map (Nat.succ_pos _) (Nat.succ_pos _) one_pos h hs
      concatenate (fun u v ↦ u.cat v)
  have hm : MapsTo F Q₀ ((X₀).symm '' (O ×ˢ T₀)) := by
    rintro _ ⟨z,hz,rfl⟩
    simp only [F,(X₀).apply_symm_apply]
    exact mem_image_of_mem _ (show Y z ∈ O ×ˢ T₀ from ⟨hy hz.1,hz.2⟩)
  have hf := RankAux.compose_def (Nat.succ_pos _) hg (height_iff.mp hd) hm
  apply height_iff.mpr
  have he : ((f ∘ X₀) ∘ F) = (fun z ↦ f (physical C z.1,z.2)) ∘ X₀ := by
    funext x
    exact congrArg f ((X₀).apply_symm_apply _)
  rw [← he]
  exact hf

#print axioms parameter_def
#print axioms parameter_maps
#print axioms physical_pull

end DefinableGradient.Return.Height
