module

public import DefinableGradient.WorkOrderSpeed

/-! # The integrated work inequality on the selected base -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {V W : Set (Point C.m)} {r : ℕ} {M : ℝ}
    {e f v : Fin r → Point C.m × ℝ → ℝ} {d : Fin r → ℝ → ℝ}
variable {s t x : ℝ} {γ : ℝ → Point C.m × Point C.k}

variable {k : ℕ} {g : Fin k → Point C.m → ℝ} {τ : Fin k → Point C.m → Point C.k}
    {α β : Fin r → Point C.m → ℝ} {σ : Fin r → Point C.m × ℝ → Point C.k}
    {q : ℕ+} {l : Point C.m → Point q} {B R : ℝ}

set_option maxHeartbeats 900000 in
-- The three velocity bounds require elaboration through the inherited profile fields.
/-- Theorem 3.32 (nri:tilted:order, clause xiv). Apply the clipped
integral estimate to the actual trajectory. Use the active identity
at each interior band point, and the graph identity almost everywhere
on the finite union of exceptional time sets. -/
theorem trajectory_cost (hv : V ∈ C.T) (hs : V ⊆ C.V) (hM : 1 ≤ M)
    (hp : ∀ y ∈ C.V, Pieces {E | (y, E) ∈ C.E} (fun i ↦ α i y) (fun i ↦ β i y) (fun j ↦ g j y))
    (hb : ∀ y ∈ C.V, ∀ i, StrictMonoOn (fun t ↦ e i (y, t)) (Ioo 0 1) ∧
      BijOn (fun t ↦ e i (y, t)) (Ioo 0 1) (Ioo (α i y) (β i y)))
    (ha : ∀ i, ContinuousOn (α i) C.V ∧ ContinuousOn (β i) C.V)
    (he : ∀ i, ContDiffOn ℝ 2 (e i) (C.V ×ˢ Ioo 0 1))
    (hc : ∀ i, ∀ y ∈ C.V, ∀ v ∈ Ioo 0 1, (y, e i (y, v)) ∈ C.levelsV ∧
      ‖deriv (fun t ↦ σ i (y, t)) v‖ ≤ M ∧ Chain C.toProfile (e i) (σ i) y v (e i (y, v)))
    (hg : ∀ j, ContDiffOn ℝ 2 (g j) C.V)
    (ht : ∀ j, ∀ y ∈ C.V, ∀ E, E = g j y → gradient (g j) y = C.qstar (y, E) +
      C.a y • toEuclideanLin (jacobian (τ j) y)ᵀ (C.Astar (y, E)))
    (hj : ∀ y ∈ C.V, ∀ c, ∀ v ∈ Ioo (0 : ℝ) 1,
      ‖fderiv ℝ C.ψ y c‖ + ∑ i, ‖fderiv ℝ (τ i) y c‖ +
        ∑ i, ‖fderiv ℝ (fun x ↦ σ i (x, v)) y c‖ ≤ ‖fderiv ℝ C.j y c‖)
    (hf : ∀ i, Density C.S C.V M (kernel C (e i)))
    (ho : IsOpen V) (hl : ContDiffOn ℝ 2 l V)
    (hi : ∀ i, ∀ y ∈ V, ∀ c, IntervalIntegrable
      (fun v ↦ |fderiv ℝ (fun a ↦ kernel C (e i) (a, v)) y c|) volume 0 1)
    (hlast : ∀ y ∈ V, ∀ c,
      ‖fderiv ℝ C.j y c‖ + ∑ i,
        (∫ v in (0 : ℝ)..1, |fderiv ℝ (fun a ↦ kernel C (e i) (a, v)) y c|) ≤
        ‖fderiv ℝ l y c‖)
    (hR : 1 ≤ R) (hB : 1 ≤ B)
    (hwork : ∀ z ∈ C.visits V,
      C.Q z ≥ 7 * C.sq z ^ 2 / 16 - B * C.a z.1 * C.p z * C.sq z ∧
      C.a z.1 * ‖C.Z z‖ ≤ 2 * C.sq z + C.L * C.a z.1 * C.p z ∧
      C.Q z ≥ C.μ (z.1, C.H z) * (C.sq z / 8 - R * C.a z.1 * ‖fderiv ℝ C.j z.1 (C.Y z)‖))
    (hst : s < t) (hγ : ProfileTrajectory C.DK C.Y C.Z V s t γ) :
    let w := work (fun i ↦ kernel C (e i)) (fun i ↦ label (α i) (β i) (e i))
    w ((γ t).1, C.H (γ t)) - w ((γ s).1, C.H (γ s)) ≤
      -(1 / 16) * (∫ x in s..t, ‖deriv (Prod.snd ∘ γ) x‖) +
        (R + 16 * (B + 1) + C.L + 3) * (∫ x in s..t, ‖deriv (l ∘ Prod.fst ∘ γ) x‖) := by
  intro w
  let ξ := fun i x ↦ label (α i) (β i) (e i) ((γ x).1, C.H (γ x))
  have hy : MapsTo (Prod.fst ∘ γ) (Icc s t) V := fun _ h ↦ (hγ.2.2.1 h).1
  have hξ (i) := active_smooth C C.mem.2 hs hγ (ha i).1 (ha i).2 (he i)
    (fun y h ↦ hb y h i) (fun y h v hv' ↦ by
      obtain ⟨hm,hd,hch⟩ := hc i y h v hv'
      exact (positive C h hm hch hd).1)
  obtain ⟨hcover,hone,hdis⟩ := path_partition C hv hs hγ hp hb
  have hspeed := fun x hx ↦ path_speed C hs hγ hj ho hl
    (f := fun i ↦ kernel C (e i)) hlast (x := x) hx
  refine recovered (ξ := ξ) hst hM hR hB C.constant C.mem.2 hf hγ.2.1.fst
    (hy.mono_right hs) (speed_integrable hst hγ.2.1.snd)
    (speed_integrable hst ((hl.of_le (by norm_num)).comp hγ.2.1.fst hy))
    (fun _ ↦ norm_nonneg _) ?_ (exceptional_measurable C hs hγ hg)
    hcover hone hdis ?_ ?_ ?_
  · intro i
    exact ⟨(hξ i).1,fun x hx ↦ (label_active (hb _ (hs (hy hx)) i).2 _).1,(hξ i).2⟩
  · exact fun x hx ↦ ⟨fun i ↦ hi i _ (hy (Ioo_subset_Icc_self hx)) _,
      (hspeed x hx).2.2.2.2⟩
  · intro x hx i hix
    have hx' := Ioo_subset_Icc_self hx
    have hz := path_visits C hv hγ hx'
    have hz' := visit_mono C C.mem.1 hs hz
    have hy' : (γ x).1 ∈ C.V := hs (hy hx')
    obtain ⟨hm,hd,hch⟩ := hc i _ hy' _ hix
    have hu := (positive C hy' hm hch hd).2.2.2.2
    have hk := (kernel_bounds C hy' hm hch hd).2.2.1
    have hlocal := active_local C hs hγ (he i) (fun y h ↦ hb y h i) hx hix
    have hdif : DifferentiableAt ℝ (ξ i) x :=
      ((hξ i).2 x hx' hix |>.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero
    have hid := active_identity C hγ hx hz' (he i) hdif hix hlocal hch
    have hE : C.H (γ x) = e i ((γ x).1, ξ i x) := hlocal.self_of_nhds
    rw [hk,mul_assoc,hE] at hid
    obtain ⟨_,hzv,hq⟩ := hwork _ hz
    rw [hE] at hq
    obtain ⟨h₁,h₂,_,h₃,_⟩ := hspeed x hx
    have ha' := C.width.2.1 _ ((C.family.members _ C.mem.1).1 hy')
    have H := active_cost C ha' hR hu.2.2 hu.1 (h₃ i _ hix) h₁ h₂ hid hq hzv
    rw [(velocities C hγ hx).2.1.deriv]
    exact H.1.trans H.2
  · filter_upwards [ae_all_iff.mpr (fun j ↦ graph_rate C hv hs hγ (hg j) (ht j))]
      with x hxg hx hT
    obtain ⟨j,_,hj'⟩ := mem_iUnion.mp hT
    have hz := path_visits C hv hγ (Ioo_subset_Icc_self hx)
    have hz' := visit_mono C C.mem.1 hs hz
    have ha' := C.width.2.1 _ (WorkSquare.actual C hz' rfl).2.2.1
    have hh := hspeed x hx
    obtain ⟨hq,hzv,_⟩ := hwork _ hz
    rw [(velocities C hγ hx).2.1.deriv]
    exact (graph_bound C ha' hB (C.square _ hz' _ rfl).1
      (WorkSquare.bounds C hz' rfl).2.2.2 (hh.2.2.1 j) hh.1 (hxg j hx hj') hq hzv).2

#print axioms trajectory_cost

end DefinableGradient.Levels.WorkOrder
