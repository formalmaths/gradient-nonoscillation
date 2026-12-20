module

public import DefinableGradient.CapRangePath

/-! # Lemma 5.2, separation of the components of the attained range -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar ScalarCounts WithLp Components

/-- Lemma 5.2 (lem:cap-components). Use the same runs and their end
flags throughout the chosen base. The midpoints separate the runs,
so the component index is constant on every eligible interval. -/
theorem components_original : ComponentsStatement := by
  intro D
  obtain ⟨O,hO,hop,hs,q,h,hd,hh,ho,hc⟩ := cells D
  obtain ⟨l,s,t,σ,τ,hst,hgap,hu⟩ := blocks D hO hs ho hc
  let I := fun i x ↦ runImage (h (s i) x) (h (t i) x) (σ i) (τ i)
  let M := fun i j x ↦ (h (t i) x + h (s j) x) / 2
  let γ := fun i : Fin (l-1) ↦ M ⟨i.val,by omega⟩ ⟨i.val+1,by omega⟩
  have he (x) (hx : x ∈ O) (i) :
      h (s i) x < h (t i) x ∨ h (s i) x = h (t i) x ∧ σ i = true ∧ τ i = true := by
    rcases hst i with hlt|⟨he,hσ,hτ⟩
    · exact Or.inl (ho x hx hlt)
    exact Or.inr ⟨by rw [he],hσ,hτ⟩
  have hg (x) (hx : x ∈ O) (i j) (hij : i < j) :
      h (t i) x < h (s j) x ∨ h (t i) x = h (s j) x ∧ τ i = false ∧ σ j = false := by
    rcases hgap i j hij with hlt|⟨he,hτ,hσ⟩
    · exact Or.inl (ho x hx hlt)
    exact Or.inr ⟨by rw [he],hτ,hσ⟩
  have hM (i j) : D.C.S.DefScalar O (M i j) ∧ ContinuousOn (M i j) O :=
    ⟨midpoint_def (scalar_on_base (hd (t i)) hO.2.1) (scalar_on_base (hd (s j)) hO.2.1),
      ((hh (t i)).add (hh (s j))).div_const _⟩
  have hsep (i j : Fin l) (hij : j.val = i.val + 1) (x) (hx : x ∈ O) :
      M i j x ∉ D.energies D.cap x ∧ ∀ k r, r ∈ I k x →
        (k ≤ i → r < M i j x) ∧ (i < k → M i j x < r) := by
    have hr (k r) (hk : r ∈ I k x) := separator (a := fun k ↦ h (s k) x)
      (b := fun k ↦ h (t k) x) (he x hx) (hg x hx) hij hk
    refine ⟨?_,hr⟩
    rw [hu x hx,mem_iUnion]
    rintro ⟨k,hk⟩
    rcases le_or_gt k i with hki|hik
    · exact (lt_irrefl _) ((hr k _ hk).1 hki)
    · exact (lt_irrefl _) ((hr k _ hk).2 hik)
  obtain ⟨hα,ha⟩ := endpoint_array D hO hd hh s
  obtain ⟨hθ,ht⟩ := endpoint_array D hO hd hh t
  refine ⟨O,hO,hop,hs,l,_,_,σ,τ,I,γ,hα,hθ,ha,ht,fun i ↦ (hM _ _).2,hu,?_,?_,?_⟩
  · intro x hx i
    have hi := edges (he x hx i)
    exact ⟨hi.1,hi.2.1,rfl⟩
  · intro i x hx
    let a : Fin l := ⟨i.val,by omega⟩
    let b : Fin l := ⟨i.val+1,by omega⟩
    have hle : h (t a) x ≤ h (s b) x :=
      (hg x hx a b (Nat.lt_succ_self i.val)).elim le_of_lt (fun h ↦ h.1.le)
    exact ⟨hle,rfl,(hsep a b rfl x hx).1⟩
  exact single_run D I hu fun i j hij ↦ ⟨M i j,(hM i j).2,hsep i j hij⟩

#check @components_original
#print axioms components_original

end DefinableGradient.Bands
