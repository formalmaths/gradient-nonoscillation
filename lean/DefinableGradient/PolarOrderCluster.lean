module

public import DefinableGradient.PolarOrderWork

/-! # The compact cluster set of the polar labels -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.ExteriorOrder
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {O : Set (Point (C.m + 1))} {s t : ℝ}

open Levels
variable {E : Set (Point (C.m + 1))} {θ : Point (C.m + 1) × ℝ → ℝ} {u : ℝ}

variable {r : ℕ} {π μ : Fin r → Point (C.m + 1) × ℝ → ℝ}
    {w : Point (C.m + 1) × ℝ → ℝ} {d : Fin r → ℝ → ℝ}

/-- Theorem 4.8 (nri:polar). The last coordinate stays zero,
even when the stack contains no bands. -/
def labels (π : Fin r → Point (C.m + 1) × ℝ → ℝ) (t : ℝ) : Point (r + 1) :=
  WithLp.toLp 2 (Fin.snoc (fun i ↦ π i (C.Q t,C.energy t)) 0)

/-- Theorem 4.8 (nri:polar), the first r coordinates of ζ. -/
theorem label (i : Fin r) (b : ℝ) :
    labels C π b i.castSucc = π i (C.Q b,C.energy b) := by
  change Fin.snoc (α := fun _ : Fin (r+1) ↦ ℝ)
        (fun j ↦ π j (C.Q b,C.energy b)) (0 : ℝ) i.castSucc = _
  rw [Fin.snoc_castSucc]

/-- Theorem 4.8 (nri:polar). The closed cube containing ζ. -/
def cube (r : ℕ) := {x : Point (r + 1) | ∀ i, x i ∈ Icc (0 : ℝ) 1}

/-- Theorem 4.8 (nri:polar). Compactness of the product of intervals. -/
theorem compact_cube (r : ℕ) : IsCompact (cube r) := by
  have h : IsCompact (Set.pi (univ : Set (Fin (r+1))) (fun _ ↦ Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have he : cube r = WithLp.toLp 2 '' (Set.pi (univ : Set (Fin (r+1)))
      (fun _ ↦ Icc (0 : ℝ) 1)) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp,fun i _ ↦ hx i,rfl⟩,by
      rintro ⟨y,hy,rfl⟩ i
      exact hy i (mem_univ _)⟩
  rw [he]
  exact h.image (PiLp.continuous_toLp 2 (fun _ ↦ ℝ))

/-- Theorem 4.8 (nri:polar). The cluster set Γ on ℒ. -/
def cluster (E : Set (Point (C.m + 1))) (ζ : ℝ → Point (r + 1)) :=
  ⋂ B : C.exterior, closure (ζ '' (B.val ∩ times C E))

/-- Theorem 4.8 (nri:polar). Apply 2.31 on the time filter from
4.3. Every open set meeting Γ has recurrent inverse image. -/
theorem cluster_data (hE : E ∈ family C)
    (hp : ∀ i, MapsTo (π i) (E ×ˢ univ) (Icc 0 1)) :
    let ζ := labels C π
    let Γ := cluster C E ζ
    times C E ∈ C.exterior ∧ MapsTo ζ (times C E) (cube r) ∧
      Γ.Nonempty ∧ Γ ⊆ cube r ∧ ∀ V, IsOpen V → (Γ ∩ V).Nonempty →
        Recurrent C.J C.exterior (times C E ∩ ζ ⁻¹' V) := by
  have ht : times C E ∈ C.exterior := hE.1.2.2
  have hm : MapsTo (labels C π) (times C E) (cube r) := by
    intro t hb i
    induction i using Fin.lastCases with
    | last =>
      change Fin.snoc (α := fun _ : Fin (r+1) ↦ ℝ)
        (fun j ↦ π j (C.Q t,C.energy t)) (0 : ℝ) (Fin.last r) ∈ Icc 0 1
      rw [Fin.snoc_last]
      exact ⟨le_rfl,zero_le_one⟩
    | cast i =>
      rw [label]
      exact hp i ⟨hb.2,mem_univ _⟩
  have hk := compact_cube r
  obtain ⟨hn,_,hr,_⟩ := compact_filter (q := ⟨r+1,Nat.succ_pos _⟩)
    (exterior_original C).1.1 ht (labels C π) (hk.isBounded.subset hm.image_subset)
    (cluster C E (labels C π)) rfl
  refine ⟨ht,hm,hn,?_,hr⟩
  intro x hx
  exact closure_minimal ((image_mono inter_subset_right).trans hm.image_subset)
    hk.isClosed (mem_iInter.mp hx ⟨_,ht⟩)

#print axioms labels
#print axioms label
#print axioms cube
#print axioms compact_cube
#print axioms cluster
#print axioms cluster_data

end DefinableGradient.Polar.ExteriorOrder
