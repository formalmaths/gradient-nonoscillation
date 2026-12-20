module

public import DefinableGradient.ChartInverse
public import DefinableGradient.GraphLift
import Mathlib.Tactic.Linarith

/-! # The tube of admissible visits for the normal transfer -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal

open Time
variable {𝓢 : OMinimal} {m : ℕ} {p k : ℕ+} {H : ℝ}
  {δ : Point m → ℝ} {U : Set (Point m)} {h : Point m → Point k}
  {N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ}
  {P : Point m → Point (m + k.val)} {S : Point m → Mat (m + k.val)}
  {Φ : Point m × Point k → Point (m + k.val)}
  {V : Set (Point (m + k.val))} {Y : Point (m + k.val) → Point m × Point k}
variable {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m} {w n : ℝ → Point k}
  {x : ℝ → Point (m + k.val)}

/-- Lemma 2.47 (nri:s2:chart), the tube used in eq:chart:application. -/
def visitsTube (U : Set (Point m)) (h : Point m → Point k) (δ : Point m → ℝ) (τ : ℝ) :=
  joint '' {p : Point m × Point k | p.1 ∈ U ∧ ‖p.2 - h p.1‖ < τ * δ p.1}

theorem tube_mem {τ : ℝ} (z : Point (m + k.val)) :
    z ∈ visitsTube U h δ τ ↔ (unpack m k.val z).1 ∈ U ∧
      ‖(unpack m k.val z).2 - h (unpack m k.val z).1‖ < τ * δ (unpack m k.val z).1 := by
  constructor
  · rintro ⟨⟨u,v⟩,hx,rfl⟩
    rw [joint,unpack_cat]
    exact hx
  · exact fun hz ↦ ⟨_,hz,cat_unpack z⟩

theorem ChartBounds.tube_data (hc : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (hd : 𝓢.DefScalar univ δ) (hδ : ∀ u v, |δ u - δ v| ≤ ‖u - v‖)
    (hU : U = {u | 0 < δ u}) (τ : ℝ) :
    IsOpen (visitsTube U h δ τ) ∧ 𝓢.DefSet (visitsTube U h δ τ) ∧
      visitsTube U h δ τ ⊆ Set.image2 concatenate U univ := by
  have ho := open_U hδ hU
  refine ⟨?_,?_,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨hu,hw⟩ := (tube_mem z).mp hz
    have hf := (unpack m k.val).continuous.continuousAt (x := z)
    let B := fun y ↦ (unpack m k.val y).1
    have hh : ContinuousAt (h ∘ B) z :=
      (hc.regularH.continuousOn.continuousAt (ho.mem_nhds hu)).comp (f := B) hf.fst
    have hrad : ContinuousAt (fun y ↦ τ * δ (B y)) z :=
      continuousAt_const.mul ((continuous_delta hδ).continuousAt.comp (f := B) hf.fst)
    have he : ∀ᶠ y in 𝓝 z, ‖(unpack m k.val y).2 - h (B y)‖ < τ * δ (B y) :=
      (hf.snd.sub hh).norm.eventually_lt hrad hw
    filter_upwards [hf.fst.preimage_mem_nhds (ho.mem_nhds hu),he] with x hx hy
    exact (tube_mem x).mpr ⟨hx,hy⟩
  · have he := InverseGraph.tube_test hd hU τ hc.definableH (Nat.add_pos_right m k.pos)
      (first m k.val) (second m k.val)
    have hset : visitsTube U h δ τ = {z : Point (m + k.val) |
        fstCoord m k.val z ∈ U ∧ ‖last m k.val z - h (fstCoord m k.val z)‖ <
          τ * δ (fstCoord m k.val z)} := Set.ext fun z ↦ tube_mem z
    rw [hset]
    exact he
  · rintro _ ⟨⟨u,v⟩,⟨hu,_⟩,rfl⟩
    exact ⟨u,hu,v,mem_univ _,rfl⟩

/-- Lemma 2.47 (nri:s2:chart), the exact visit set in part (i). -/
theorem ChartBounds.visits (hc : ChartBounds 𝓢 m p k H δ U h N P S Φ) (τ : ℝ)
    (hx : ∀ t ∈ J, ∃ y : Point k, x t = concatenate (b t) y)
    (he : ∀ t ∈ J ∩ b ⁻¹' U, x t = P (b t) + concatenate (0 : Point m) (w t)) :
    J ∩ x ⁻¹' (visitsTube U h δ τ) =
      (J ∩ b ⁻¹' U) ∩ {t ∈ J | ‖w t‖ < τ * δ (b t)} := by
  have hiff (t : ℝ) (ht : t ∈ J ∩ b ⁻¹' U) :
      x t ∈ visitsTube U h δ τ ↔ ‖w t‖ < τ * δ (b t) := by
    rw [tube_mem, he t ht, hc.graph _ ht.2, GraphLift.cat_add, add_zero, unpack_cat]
    simp only [add_sub_cancel_left,show b t ∈ U from ht.2,true_and]
  ext t
  constructor
  · rintro ⟨hj,ht⟩
    have hb := ((tube_mem (x t)).mp ht).1
    obtain ⟨y,hy⟩ := hx t hj
    rw [hy,unpack_cat] at hb
    exact ⟨⟨hj,hb⟩,hj,(hiff t ⟨hj,hb⟩).mp ht⟩
  · exact fun ht ↦ ⟨ht.1.1,(hiff t ht.1).mpr ht.2.2⟩

/-- Lemma 2.47 (nri:s2:chart), projection of the inverse branch and zero test. -/
theorem ChartBounds.visit_zero (hc : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    {u : Point m} (hu : u ∈ U) {z : Point (m + k.val)} {w : Point k}
    (he : z = P u + concatenate (0 : Point m) w)
    (hy : (Y z).1 ∈ U) (hr : Φ (Y z) = z)
    (hb : ‖joint (Y z) - concatenate u (0 : Point k)‖ ≤ 2 * H * ‖w‖) :
    (Y z).2 = 0 ↔ w = 0 := by
  constructor
  · intro hz
    have hh := hc.chart (Y z).1 hy (Y z).2
    rw [Prod.mk.eta, hr, hz, map_zero, add_zero] at hh
    replace hh := he.symm.trans hh
    rw [hc.graph u hu, hc.graph _ hy,
      GraphLift.cat_add, add_zero] at hh
    have h1 := congrArg (unpack m k.val) hh
    rw [unpack_cat,unpack_cat] at h1
    have h2 := congrArg Prod.fst h1
    change u = (Y z).1 at h2
    have h3 : h u + w = h (Y z).1 := congrArg Prod.snd h1
    rw [← h2] at h3
    exact add_eq_left.mp h3
  · intro hz
    rw [hz,norm_zero,mul_zero] at hb
    have hq := congrArg (unpack m k.val) (sub_eq_zero.mp (norm_le_zero_iff.mp hb))
    rw [joint,unpack_cat,unpack_cat] at hq
    exact congrArg Prod.snd hq

#print axioms tube_mem
#print axioms ChartBounds.tube_data
#print axioms ChartBounds.visits
#print axioms ChartBounds.visit_zero
end DefinableGradient.NormalChart
