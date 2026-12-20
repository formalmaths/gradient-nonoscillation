module

public import DefinableGradient.CapTestRate
public import DefinableGradient.CapTestEndpoint

/-! # The contact tests on every actual energy fiber -/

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

variable {n : ℕ} {y : Point n → Point (B.C.m + 1)} {z : Point n → Point B.C.k}
    {t : Point n → ℝ}

/-- Lemma 5.10(i) (lem:cap-tests). The actual cap directions at the
graph energy. No closure occurs in these fibers. -/
theorem fiber_test {G} (hg : G ∈ B.graphs) (hn : 0 < n) (hy : Tuple y) (hz : Tuple z) :
    Test B.C.S (fun i ↦ y i ∈ B.O ∧ z i ∈ B.fiber G (y i)) := by
  have hp : (B.center,B.radius) ∈ B.parameters := ⟨B.unit,B.size⟩
  let D := Atlas.cap_level B.toCapData hp
  have ht : Test B.C.S (fun i ↦ ∃ a : ℝ, (y i ∈ B.O ∧ a = G (y i)) ∧
      (y i,z i) ∈ D.DK ∧ B.L.f (y i,z i) = a) := by
    apply exists_real hn
    exact (scalar (graph_data B hg).2 (Nat.succ_pos _) (Nat.succ_pos _) (hy.lift _)
      (second _ 1 0)).conj
      (level_test D (Nat.succ_pos _) (hy.lift _) (hz.lift _) (second _ 1 0))
  apply iff_test ht
  intro i
  constructor
  · rintro ⟨_,⟨hi,rfl⟩,hd,he⟩
    exact ⟨hi,⟨hd.2.2,hd.1,hd.2.2.1⟩,he⟩
  · rintro ⟨hi,⟨hc,hd⟩,he⟩
    exact ⟨_,⟨hi,rfl⟩,⟨hd.1,hd.1.1,hc⟩,he⟩

/-- Lemma 5.10(i) (lem:cap-tests, eq:cap-section-test). Strict
comparison for every actual direction on an interior graph. -/
theorem section_test {i} (hi : i ∈ B.I) : B.C.S.DefSet (B.X i) := by
  have hg : B.energyGraph i ∈ B.graphs := Or.inl ⟨i,hi,rfl⟩
  have hm := Nat.succ_pos B.C.m
  have ho : Test B.C.S (fun b ↦ b ∈ B.O) := ((polar_tests_original B.C).1.members _ B.base.1).2
  have h : Test B.C.S (fun b ↦ ∀ w, (b ∈ B.O ∧ w ∈ B.fiber (B.energyGraph i) b) →
      b ∈ B.O ∧ w ∈ B.dirs b ∧
      B.rate b w < fderiv ℝ (B.energyGraph i) b (B.L.Y (b,w))) := by
    apply all_points hm B.C.k.pos
    have hn := Nat.add_pos_left hm κ
    exact both (fiber_test B hg hn (first _ _) (second _ _))
      (crossing_test B hg hn (first _ _) (second _ _))
  apply iff_test (ho.conj h)
  intro b
  exact ⟨fun h ↦ ⟨h.1,fun w hw ↦ (h.2 w ⟨h.1,hw⟩).2.2⟩,
    fun h ↦ ⟨h.1,fun w hw ↦ ⟨h.1,hw.2.1.2,h.2 w hw.2⟩⟩⟩

/-- Lemma 5.10(i) (lem:cap-tests, eq:cap-end-test). The mass
threshold is an antecedent of the strict comparison. -/
theorem end_test {r} (hr : r ∈ ({0,B.radius} : Set ℝ)) : B.C.S.DefSet (B.endTest r) := by
  have hg : B.E r ∈ B.graphs := Or.inr ⟨r,hr,rfl⟩
  have hm := Nat.succ_pos B.C.m
  have ho : Test B.C.S (fun b ↦ b ∈ B.O \ B.infEnd r) :=
    B.C.S.difference ((polar_tests_original B.C).1.members _ B.base.1).2 (infinite_def B hr)
  have h : Test B.C.S (fun b ↦ ∀ w, (b ∈ B.O ∧ w ∈ B.fiber (B.E r) b) →
      ((b ∈ B.O \ B.infEnd r ∧ w ∈ B.dirs b) ∧ B.mEnd r b ≤ B.mass b w) →
      b ∈ B.O ∧ w ∈ B.dirs b ∧ B.rate b w < fderiv ℝ (B.E r) b (B.L.Y (b,w))) := by
    apply all_points hm B.C.k.pos
    have hn := Nat.add_pos_left hm κ
    exact both (fiber_test B hg hn (first _ _) (second _ _))
      (both (threshold_test B hr hn (first _ _) (second _ _))
        (crossing_test B hg hn (first _ _) (second _ _)))
  apply iff_test (ho.conj h)
  intro b
  exact ⟨fun h ↦ ⟨h.1,fun w hw he ↦ (h.2 w ⟨h.1.1,hw⟩ ⟨⟨h.1,hw.1.2⟩,he⟩).2.2⟩,
    fun h ↦ ⟨h.1,fun w hw he ↦ ⟨h.1.1,hw.2.1.2,h.2 w hw.2 he.2⟩⟩⟩

#print axioms fiber_test
#print axioms section_test
#print axioms end_test

end DefinableGradient.Bands.Decision
