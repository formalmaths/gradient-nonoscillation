module

public import DefinableGradient.CapTestGraph
public import DefinableGradient.SphereFieldPolar

/-! # Comparing a physical energy rate with a graph rate -/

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

/-- Lemma 5.10(i) (lem:cap-tests, eq:cap-rate). Test a prescribed
velocity block at a point on the sphere. -/
theorem velocity_test {k : ℕ} {v : Point n → Point k}
    {f : Point μ × Point κ → Point k} (hf : OnProduct B.C.S (sphere B.C) f)
    (hn : 0 < n) (hy : Tuple y) (hz : Tuple z) (hv : Tuple v) :
    Test B.C.S (fun i ↦ z i ∈ B.dirs (y i) ∧ v i = f (y i,z i)) := by
  have hd : DefPairMap B.C.S (sphere B.C) f := hf
  have h := graph (Rows.packed_def hd) hn (Nat.add_pos_right _ B.C.k.pos) (hy.cat hz) hv
  apply iff_test h
  intro i
  simp only [Rows.packed,Rows.joint,mem_preimage,Function.comp_apply,unpack_cat]
  exact Iff.rfl

/-- Lemma 5.10(i) (lem:cap-tests, eq:cap-rate). Evaluate both
derivative blocks on the supplied velocity and compare with DG Y. -/
theorem crossing_test {G} (hg : G ∈ B.graphs)
    (hn : 0 < n) (hy : Tuple y) (hz : Tuple z) :
    Test B.C.S (fun i ↦ y i ∈ B.O ∧ z i ∈ B.dirs (y i) ∧
      B.rate (y i) (z i) < fderiv ℝ G (y i) (B.L.Y (y i,z i))) := by
  obtain ⟨hc,hd⟩ := graph_data B hg
  have hgrad := gradient_def B.C.S (n := ℓ) B.base.2.1 hc hd
  have ht : Test B.C.S (fun i ↦ ∃ u : Point μ, ∃ v : Point κ, ∃ g : Point μ,
      (z i ∈ B.dirs (y i) ∧ u = B.L.Y (y i,z i)) ∧
      (z i ∈ B.dirs (y i) ∧ v = B.L.Z (y i,z i)) ∧
      (y i ∈ B.O ∧ g = gradient G (y i)) ∧
      z i ∈ B.dirs (y i) ∧
      ⟪B.L.q (y i,z i),u⟫ + ⟪B.L.p (y i,z i),v⟫ < ⟪g,u⟫) := by
    apply exists_point hn (Nat.succ_pos _)
    apply exists_point (Nat.add_pos_left hn _) B.C.k.pos
    apply exists_point (Nat.add_pos_right _ B.C.k.pos) (Nat.succ_pos _)
    have hm := Nat.add_pos_right (n + (μ) + κ) (Nat.succ_pos B.C.m)
    have ha := ((hy.lift (μ)).lift κ).lift (μ)
    have hb := ((hz.lift (μ)).lift κ).lift (μ)
    have hu := ((second n μ).lift κ).lift (μ)
    have hv := (second (n + (μ)) κ).lift (μ)
    have hw := second (n + (μ) + κ) μ
    apply Test.conj (velocity_test B (Polar.Comparison.Y_def B.C B.L) hm ha hb hu)
    apply Test.conj (velocity_test B (Polar.Comparison.Z_def B.C B.L) hm ha hb hv)
    apply Test.conj (graph hgrad hm (Nat.succ_pos _) ha hw)
    let u := fun i ↦ last n μ (fstCoord _ κ (fstCoord _ (μ) i))
    let v := fun i ↦ last (n + (μ)) κ (fstCoord _ (μ) i)
    apply Control.with_blocks B (P := fun i q p ↦
      ⟪q,u i⟫ + ⟪p,v i⟫ < ⟪last (n + (μ) + κ) μ i,u i⟫) hm ha hb
    intro d q p hq hp
    exact ((ProfileJet.inner_term hq (hu.lift d)).add
      (ProfileJet.inner_term hp (hv.lift d))).lt ((ProfileJet.inner_term hw hu).lift d) B.C.S
  apply iff_test ht
  intro i
  rw [← inner_gradient_left]
  constructor
  · rintro ⟨_,_,_,⟨_,rfl⟩,⟨_,rfl⟩,⟨hy',rfl⟩,hz',he⟩
    exact ⟨hy',hz',he⟩
  · exact fun h ↦ ⟨_,_,_,⟨h.2.1,rfl⟩,⟨h.2.1,rfl⟩,⟨h.1,rfl⟩,h.2⟩

#print axioms velocity_test
#print axioms crossing_test

end DefinableGradient.Bands.Decision
