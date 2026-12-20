module

public import DefinableGradient.JetDet

/-! # Definability of the unique-root parameter family -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable (C : Disk)

/-- Lemma 3.15(i) (lem:disk-jet, eq:disk:parameter). Test every
possible root in U, including the equality to the chosen u. -/
theorem singleton_test {n : ℕ} {y p u : Point n → Point C.m} {r : Point n → ℝ}
    {z : Point n → Point C.k} (hn : 0 < n) (hy : Tuple y) (hr : Term r) (hp : Tuple p)
    (hz : Tuple z) (hu : Tuple u) :
    Test C.S (fun x ↦ ∀ v : Point C.m,
      (((y x, r x, p x, z x, v) ∈ C.𝓥 ∧ 0 = C.𝓡 (y x, r x, p x, z x, v)) ∧
        ‖v - y x‖ ^ 2 < r x ^ 2) ↔ v = u x) := by
  apply all_points hn C.positiveDim
  have h₀ : Tuple (fun _ : Point (n + C.m) ↦ (0 : Point C.m)) := fun _ ↦ Formula.const 0
  have h₁ := residual_test C (Nat.add_pos_left hn _) (hy.lift C.m) (hr.lift C.m)
    (hp.lift C.m) (hz.lift C.m) (second n C.m) h₀
  have h₂ := ((second n C.m).sub (hy.lift C.m)).sq.lt (hr.lift C.m).sq C.S
  have h₃ := (second n C.m).eq (hu.lift C.m) C.S
  exact iff_test ((both (h₁.conj h₂) h₃).conj (both h₃ (h₁.conj h₂)))
    (fun _ ↦ ⟨fun h ↦ ⟨h.1,h.2⟩,fun h ↦ ⟨h.mp,h.mpr⟩⟩)

/-- Lemma 3.15(i) (lem:disk-jet), the determinant and the singleton
root set define 𝓐 together on the original domain. -/
theorem parameter_test :
    Test C.S (fun x : Point (size C) ↦ decode x ∈ parameters C) := by
  have hn : 0 < size C := Nat.add_pos_left C.positiveDim _
  obtain ⟨hy,hr,hp,hz,hu⟩ := blocks (m := C.m) (k := C.k.val) (Formula.identity (size C))
  apply iff_test ((simple_test C).conj (singleton_test C hn hy hr hp hz hu))
  intro x
  generalize decode x = ν
  rcases ν with ⟨y,r,p,z,u⟩
  simp only [parameters,mem_ofPred_eq,and_assoc]
  refine and_congr_right fun hx ↦ and_congr_right fun _ ↦ ?_
  rw [C.jetDomain] at hx
  have h₁ : y ∈ C.U := hx.1
  have h₂ : 0 < r := hx.2.1
  rw [Set.ext_iff]
  apply forall_congr'
  intro v
  simp only [C.jetDomain,mem_prod,mem_Ioi,mem_univ,h₁,h₂,true_and,roots,mem_ofPred_eq,
    mem_singleton_iff,sq_lt_sq₀ (norm_nonneg _) h₂.le]
  rw [eq_comm (a := (0 : Point C.m)),and_comm (b := ‖v - y‖ < r)]

/-- Lemma 3.15(i) (lem:disk-jet), pass a test on decoded jets to the
precise image encoding in the proposition. -/
theorem image_def {A : Set (Jet C.m C.k)}
    (ht : Test C.S (fun x ↦ decode x ∈ A)) : C.S.DefSet (jetVector '' A) := by
  apply iff_test ht
  intro x
  exact ⟨fun hx ↦ ⟨_,hx,jet_decode x⟩,by rintro ⟨ν,hν,rfl⟩; rwa [decode_jet]⟩

#print axioms singleton_test
#print axioms parameter_test
#print axioms image_def

end DefinableGradient.NormalChart.ProfileJet
