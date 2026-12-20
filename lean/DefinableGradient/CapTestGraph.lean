module

public import DefinableGradient.CapObserveOriginal

/-! # Definable differentiable section and endpoint energies -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Decision
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)

open Polar

/-- Lemma 5.10 (lem:cap-tests, eq:cap-section-test). Substitute the
definable interior label into F on its actual open cylinder. -/
theorem graph_data {G} (hG : G ∈ B.graphs) :
    ContDiffOn ℝ 1 G B.O ∧ B.C.S.DefScalar B.O G := by
  rcases hG with ⟨i,hi,rfl⟩|⟨r,hr,rfl⟩
  · obtain ⟨hc,hm,hd⟩ := B.sections i hi
    have ho := ((polar_tests_original B.C).1.members _ B.base.1).2
    refine ⟨(B.regular.1.of_le (by norm_num)).comp
      (contDiffOn_id.prodMk hc) (fun _ h ↦ ⟨h,hm h⟩),?_⟩
    have h := (Cap.Endpoint.packed (j := ℓ) (l := 1) ho B.regular.2.1).2
    have hf : B.C.S.DefScalar (Cap.Endpoint.tube (j := ℓ) B.O B.radius)
        (B.F ∘ readPair) := h
    let y := fstCoord μ 1
    have ht : Test B.C.S (fun w : Point (μ + 1) ↦ ∃ a : ℝ,
        (y w ∈ B.O ∧ a = B.α i (y w)) ∧
        concatenate (y w) (singletonCoord a) ∈ Cap.Endpoint.tube (j := ℓ) B.O B.radius ∧
        last μ 1 w 0 = (B.F ∘ readPair) (concatenate (y w) (singletonCoord a))) := by
      apply exists_real (Nat.succ_pos _)
      exact (scalar hd (Nat.succ_pos _) (Nat.succ_pos _) ((first μ 1).lift _) (second _ 1 0)).conj
        (scalar hf (Nat.succ_pos _) (Nat.succ_pos _)
          (((first μ 1).lift 1).cat (second _ 1 0).single) ((second μ 1 0).lift _))
    apply scalar_of_test
    apply iff_test ht
    intro w
    have he (a) : readPair (concatenate (y w) (singletonCoord a)) = (y w,a) :=
      read_pair (y w,a)
    constructor
    · rintro ⟨_,⟨hw,rfl⟩,_,he'⟩
      rw [Function.comp_apply,he] at he'
      exact ⟨hw,he'⟩
    · rintro ⟨hw,he'⟩
      exact ⟨_,⟨hw,rfl⟩,(Cap.Endpoint.over (j := ℓ)).mpr ⟨hw,hm hw⟩,by
        rw [Function.comp_apply,he]; exact he'⟩
  · exact ⟨(B.ends r hr).1.of_le (by norm_num),(B.ends r hr).2.1⟩

#print axioms graph_data

end DefinableGradient.Bands.Decision
