module

public import DefinableGradient.EnergyBandsChain

/-! # Construct the energy coordinate and prove the sharp profile speed bound -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.EnergyBands
open Matrix OMinimal Formula Minimum NormalChart BandCells

variable (C : Profile) {V : Set (Point C.m)} {a c : Point C.m → ℝ}
  {l u : Point C.m → Point C.k} {ε : Point C.k} {B : Set (Point C.m × ℝ)}

set_option maxHeartbeats 600000 in
-- Elaborating the inverse and both derivative bounds together exceeds 200000 heartbeats.
/-- Lemma 3.25 (lem:bands, eq:band-increasing through eq:band-speed).
Construct the coordinate on an entire band with its strict derivative,
exact inverse property and speed bound. -/
theorem solve (ho : IsOpen V) (hv : C.S.DefSet V)
    (ha : ∀ y ∈ V, a y < c y) (hε : ∀ j, IsSign (ε j))
    (hl : ContDiffOn ℝ 2 l V ∧ C.S.DefMap V l) (hu : ContDiffOn ℝ 2 u V ∧ C.S.DefMap V u)
    (hs : B ⊆ C.E) (hB : IsOpen B) (hd : C.S.DefSet (Cap.pair '' B))
    (hb : B = {z | z.1 ∈ V ∧ z.2 ∈ Ioo (a z.1) (c z.1)}) (hf : ContDiffOn ℝ 2 C.f B)
    (hend : ∀ y ∈ V, let w := fun t ↦ C.σ (y, t)
      (∀ E ∈ Ioo (a y) (c y), ⟪ε, deriv w E⟫ = ∑ j, |deriv (fun x ↦ w x j) E|) ∧
      Tendsto (fun x ↦ ‖w x - l y‖) (𝓝[>] (a y)) (𝓝 0) ∧
      Tendsto (fun x ↦ ‖w x - u y‖) (𝓝[<] (c y)) (𝓝 0)) :
    let D := V ×ˢ Ioo (0 : ℝ) 1
    ∃ e : Point C.m × ℝ → ℝ, ContDiffOn ℝ 2 e D ∧ Cap.DefGraph C.S D (singletonCoord ∘ e) ∧
      (∀ z ∈ D, (z.1, e z) ∈ B) ∧
      (∀ y ∈ V, StrictMonoOn (fun t ↦ e (y, t)) (Ioo 0 1) ∧
        BijOn (fun t ↦ e (y, t)) (Ioo 0 1) (Ioo (a y) (c y))) ∧
      ∀ y ∈ V, ∀ v ∈ Ioo (0 : ℝ) 1, 0 < deriv (fun t ↦ e (y, t)) v ∧
        ‖deriv (fun t ↦ C.σ (y, e (y, t))) v‖ ≤ C.k.val * Metric.diam C.K := by
  let D := V ×ˢ Ioo (0 : ℝ) 1
  let g := height C ε l
  let L := span C ε l u
  have hbase (z) (hz : z ∈ B) : z.1 ∈ V := by rw [hb] at hz; exact hz.1
  have hmem (y) (hy : y ∈ V) (t) (ht : t ∈ Ioo (a y) (c y)) : (y,t) ∈ B := by
    rw [hb]
    exact ⟨hy,ht⟩
  obtain ⟨hgc,hgd,hLc,hLd⟩ := signed_maps C ε hs hd hbase hf hl.1 hl.2 hu.1 hu.2
  have hraw (y) (hy : y ∈ V) (E) (hE : E ∈ Ioo (a y) (c y)) :=
    increasing C l hs hB hd hf (hmem y hy E hE) ((hend y hy).1 E hE)
  have hpos (y) (hy : y ∈ V) (E) (hE : E ∈ Ioo (a y) (c y)) :
      0 < deriv (fun t ↦ g (y,t)) E := by
    obtain ⟨⟨hp,hb⟩,he⟩ := hraw y hy E hE
    exact hp.trans_le (hb.trans_eq he)
  have hval (y) (hy : y ∈ V) := height_range C hε (ha y hy)
    (fun E hE ↦ hs (hmem y hy E hE))
    (hgc.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (hmem y hy))
    (hpos y hy) (hend y hy).2.1 (hend y hy).2.2
  have hL (y) (hy : y ∈ V) : 0 < L y := (hval y hy).2.2.1
  have hr := fun y hy ↦ (hval y hy).2.2.2.2
  obtain ⟨e,hm,he⟩ := coordinate (g := g) hb hL (fun y hy ↦ (hr y hy).2)
  have hi (z) (hz : z ∈ D) : e z ∈ Ioo (a z.1) (c z.1) := by
    have h := hm z hz
    rw [hb] at h
    exact h.2
  have hpe (z) (hz : z ∈ D) := hpos z.1 hz.1 (e z) (hi z hz)
  have hD : IsOpen D := ho.prod isOpen_Ioo
  have hc := implicit_height hB hD hgc (hLc.comp contDiffOn_fst (fun _ hz ↦ hz.1)) hm he hpe
  have hdef := inverse_def C.m.pos hv hLd hgd hm he
  refine ⟨e,hc,hdef,hm,coordinate_order hb hL hr hm he,?_⟩
  intro y hy v hv
  have hz : (y,v) ∈ D := ⟨hy,hv⟩
  have heq := fun z hz ↦ (he z hz _ (hm z hz)).mpr rfl
  obtain ⟨hder,hp⟩ := coordinate_derivative hB hgc hc hm heq hy hv (hL y hy) (hpe _ hz)
  have he' : DifferentiableAt ℝ (fun t ↦ e (y,t)) v :=
    ((hc.contDiffAt (hD.mem_nhds hz)).differentiableAt (by norm_num)).comp _
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have h := hraw y hy _ (hi _ hz)
  exact ⟨hp,(speed C (g := g) hB hs hf (hm _ hz) he' hp hder (hpe _ hz)
    (h.1.2.trans_eq h.2)).trans (hval y hy).2.2.2.1⟩

#print axioms solve

end DefinableGradient.Levels.EnergyBands
