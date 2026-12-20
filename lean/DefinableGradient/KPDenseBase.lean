module

public import DefinableGradient.KPRestricted
public import DefinableGradient.KPInterior
public import DefinableGradient.KPLine

/-! # Dense L-regular subfamilies and their lifts -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient.KP
open OMinimal Formula Minimum Cover

variable {m n : ℕ} {S : OMinimal} {E : Set (Point n)} {V : Set (Point m)}
    {i : Fin m ↪ Fin n} {K : ℝ} {F : Point m → Point n}

/-- Lemma 2.37 (pre:cover), external KP input. Subdivide an open
base up to a set without interior, keeping all pieces inside the base. -/
theorem base_dense (hm : 0 < m) (hd : S.DefSet V) (ho : IsOpen V) :
    DensePieces (Piece S) V := by
  induction m,hm using Nat.le_induction with
  | base => exact line_dense S V hd ho
  | succ m hm ih => exact interior_dense S m hm V hd ho fun _ hd' ho' ↦ ih hd' ho'

/-- Lemma 2.37 (pre:cover), external KP input. A controlled graph over
an open set has the required differential bound in every component. -/
theorem sheet_height (hk : 0 ≤ K) (ho : IsOpen V)
    (hs : V ⊆ select i '' controlled K i (sheet E i F))
    (hf : ∀ a, ContDiffOn ℝ 1 (fun x ↦ F x a) V) :
    ∀ a, Height ⟨K,hk⟩ V (fun x ↦ F x a) := by
  intro a
  apply Height.of_open_local ho (hf a)
  intro x hx
  obtain ⟨z,⟨hz,r,hr,h⟩,rfl⟩ := hs hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (select i z) hr),
    self_mem_nhdsWithin] with y hy hyV
  obtain ⟨w,hw,rfl⟩ := hs hyV
  rw [hw.1.2,hz.2]
  refine le_trans ?_ (show ‖w - z‖ ≤ K * ‖select i w - select i z‖ from ?_)
  · rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (w - z) a
  · rw [← map_sub]
    exact h w hw.1 (by rwa [map_sub,← dist_eq_norm])

/-- Lemma 2.37 (pre:cover), external KP input. On one sheet take the
interior of the base of the controlled part and lift a dense family
of regular cells. That family meets every open subgraph of bounded slope. -/
theorem lift_controlled (hm : 0 < m) (hk : 0 ≤ K) (hd : S.DefSet E)
    (hv : S.DefSet V) (ho : IsOpen V)
    (hf : ∀ a, S.DefScalar univ (fun x ↦ F x a) ∧ ContDiffOn ℝ 1 (fun x ↦ F x a) V)
    (i : Fin m ↪ Fin n) :
    ∃ T : Set (Set (Point n)), T.Finite ∧ (∀ W ∈ T, W ⊆ E ∧ Piece S W) ∧
      ∀ D : Set (Point m), D ⊆ V → IsOpen D → D.Nonempty →
      MapsTo F D E → (∀ x ∈ D, select i (F x) = x) →
      (∀ x ∈ D, ∀ y ∈ D, ‖F x - F y‖ ≤ K * ‖x - y‖) →
      ∃ x ∈ D, F x ∈ ⋃₀ T := by
  let A := sheet E i F
  let B := select i '' controlled K i A
  let U := V ∩ interior B
  have hn := (i ⟨0,hm⟩).pos
  have ha : S.DefSet A := sheet_def hm hd fun a ↦ (hf a).1
  have hb : S.DefSet B := Boundary.coord_def S (controlled_def hn ha hk) i
  have hu : S.DefSet U := (show Test S (fun x ↦ x ∈ V) from hv).conj
    (show Test S (fun x ↦ x ∈ interior B) from S.interior_def hb)
  have hop : IsOpen U := ho.inter isOpen_interior
  have hsub : U ⊆ B := inter_subset_right.trans interior_subset
  have hht := sheet_height hk hop hsub (fun a ↦ (hf a).2.mono inter_subset_left)
  have hA : U ⊆ select i '' A := hsub.trans (image_mono (fun _ h ↦ h.1))
  obtain ⟨P,hp,hw,hc⟩ := base_dense hm hu hop
  refine ⟨(fun W ↦ F '' W) '' P,hp.image _,?_,?_⟩
  · rintro _ ⟨W,hW,rfl⟩
    obtain ⟨hs,hw'⟩ := hw _ hW
    have hs' := hs.trans hA
    have hsF (x) (hx : x ∈ W) : F x ∈ E ∧ select i (F x) = x := by
      obtain ⟨z,hz,rfl⟩ := hs' hx
      rw [hz.2]
      exact ⟨hz.1,rfl⟩
    exact ⟨image_subset_iff.mpr fun _ hx ↦ (hsF _ hx).1,
      hw'.section i F (sheet_image hm ha hw'.1 hs') (fun _ hx ↦ (hsF _ hx).2)
        (fun a ↦ (hht a).restrict hs)⟩
  intro D hD hdo hne hmap hs hbound
  have hdb : D ⊆ B := by
    intro x hx
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hdo x hx
    refine ⟨F x,⟨⟨hmap hx,by rw [hs x hx]⟩,r,hr,?_⟩,hs x hx⟩
    intro w hw hit
    rw [map_sub,hs x hx] at hit ⊢
    have hh := hbound _ (hball (show select i w ∈ Metric.ball x r by
      rwa [Metric.mem_ball,dist_eq_norm])) _ hx
    rwa [hw.2] at hh
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,W,hW,hyW⟩ := mem_closure_iff.mp
    (hc (show x ∈ U from ⟨hD hx,interior_maximal hdb hdo hx⟩)) D hdo hx
  exact ⟨y,hy,_,mem_image_of_mem _ hW,mem_image_of_mem _ hyW⟩

#print axioms base_dense
#print axioms sheet_height
#print axioms lift_controlled

end DefinableGradient.KP
