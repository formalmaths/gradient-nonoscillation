module

public import DefinableGradient.ReturnExclusionEndLimits
public import DefinableGradient.ReturnExclusionEndLabels

/-! # Endpoint functions on an open member of the polar family -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion.End
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable {m k l n : ℕ}
local notation "δ" => (1 + (k + (m + k)))

variable (D : CapData)
local notation "μ" => (D.C.m + 1)
local notation "κ" => D.C.k.val
local notation "N₀" => (1 + (κ + (μ + κ)))
local notation "I₀" => (Ioo 0 D.radius)
local notation "J₀" => ({0, D.radius} : Set ℝ)
variable {O : Set (Point (D.C.m + 1))}

/-- Proposition 6.8 (prop:return, eq:return-band-end).
Apply Lemma 5.3 at both endpoints and intersect the permitted open
sets. Restriction to a further open member preserves both limits. -/
theorem extension (hO : O ∈ D.C.polarFamily) (ho : IsOpen O)
    {G : Point μ × ℝ → Point N₀} (hc : ContDiffOn ℝ 1 G (O ×ˢ I₀))
    (hb : Bornology.IsBounded (G '' (O ×ˢ I₀))) (hd : Cap.DefGraph D.C.S (O ×ˢ I₀) G) :
    ∃ W ∈ D.C.polarFamily, IsOpen W ∧ W ⊆ O ∧
      ∀ U ∈ D.C.polarFamily, IsOpen U → U ⊆ W →
      ∃ L : ℝ → Point μ → Point N₀, ∀ r ∈ J₀,
        D.C.S.DefMap U (L r) ∧ ContDiffOn ℝ 2 (L r) U ∧
        ∀ y ∈ U, Tendsto (fun t ↦ ‖G t - L r y‖) (𝓝[U ×ˢ I₀] (y, r)) (𝓝 0) ∧
          Tendsto (fun s ↦ ‖fderiv ℝ (fun x ↦ G (x, s)) y - fderiv ℝ (L r) y‖)
            (𝓝[I₀] r) (𝓝 0) := by
  have ht := (polar_tests_original D.C).1
  have hf := Levels.WorkPrimitive.restricted ht hO ho
  have hn : 0 < N₀ := Nat.add_pos_left one_pos _
  have h (r) (hr : r ∈ J₀) :=
    Cap.cap_extension_original D.C.S ⟨μ,Nat.succ_pos _⟩ ⟨N₀,hn⟩ O ho hf.base D.radius
      D.size.1 r (by simpa only [mem_insert_iff,mem_singleton_iff] using hr) G hc hb hd
  choose! V hs hop hv L hl hL he htend using h
  have hvf (r) (hr : r ∈ J₀) : V r ∈ D.C.polarFamily :=
    ((hf.choice (V r) (hs r hr) (hv r hr)).resolve_right
      (fun hh ↦ (he r hr).ne (hf.full _ hh))).1
  have hlo : 0 ∈ J₀ := by simp
  have hhi : D.radius ∈ J₀ := by simp
  refine ⟨V 0 ∩ V D.radius,ht.inter_mem (hvf _ hlo) (hvf _ hhi),
    (hop _ hlo).inter (hop _ hhi),inter_subset_left.trans (hs _ hlo),?_⟩
  intro U hU _ hu
  refine ⟨L,?_⟩
  intro r hr
  have hr' : r = 0 ∨ r = D.radius := by simpa only [mem_insert_iff,mem_singleton_iff] using hr
  have hsub : U ⊆ V r := by
    rcases hr' with rfl|rfl
    · exact hu.trans inter_subset_left
    · exact hu.trans inter_subset_right
  exact ⟨D.C.S.defMap_subset (Nat.succ_pos _) hn (hl r hr) (ht.members _ hU).2 hsub,
    (hL r hr).mono hsub,fun y hy ↦
    ⟨(htend r hr y (hsub hy)).1.mono_left
      (nhdsWithin_mono _ (prod_mono (hsub.trans (hs r hr)) (Subset.refl _))),
      (htend r hr y (hsub hy)).2⟩⟩

/-- Proposition 6.8 (prop:return, eq:return-trace-components,
Setting 5.5). Split the decoded vectors and evaluate their squared
metric norm. Positive definiteness gives nonnegativity. -/
theorem decode_data (hs : O ⊆ smallDomain D.C)
    (H : ℝ → Point μ → Point (μ + κ)) :
    ∃ (v : ℝ → Point μ → Point μ) (p : ℝ → Point μ → Point κ)
      (a : ℝ → Point μ → ℝ), ∀ r ∈ J₀, ∀ y ∈ O,
      concatenate (v r y) (p r y) = decode (H r y) ∧
      0 ≤ a r y ∧ a r y = D.cost y (v r y) (p r y) := by
  let v := fun r y ↦ fstCoord μ κ (decode (H r y))
  let p := fun r y ↦ last μ κ (decode (H r y))
  refine ⟨v,p,fun r y ↦ D.cost y (v r y) (p r y),fun r _ y hy ↦
    ⟨split_coords _,add_nonneg ?_ ?_,rfl⟩⟩
  · have hg := ((Comparison.metric_bounds D.C D.L).1 y (hs hy).1).2
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    exact hg.posSemidef.dotProduct_mulVec_nonneg _
  · rw [_root_.zpow_neg,zpow_ofNat]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)

#print axioms extension
#print axioms decode_data

end DefinableGradient.Polar.Exclusion.End
