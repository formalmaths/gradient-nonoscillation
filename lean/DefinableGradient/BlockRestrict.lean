module

public import DefinableGradient.BlockRegion
public import DefinableGradient.Quantifiers

/-! # Restriction to the smaller graph in the proof of Theorem 2.22 -/

@[expose] public section
noncomputable section
open Set

namespace DefinableGradient.BlockRanks.ReducedChart
open Formula Minimum OMinimal NormalChart Time

variable (C : ReducedChart)

/-- Theorem 2.22 (eq:return-restricted), restrict the tube over the smaller base. -/
def T' := C.chart.T ∩ (C.W ×ˢ univ)

/-- Theorem 2.22 (eq:return-restricted), image of the restricted tube. -/
def V' := C.chart.Φ '' C.T'

/-- Theorem 2.22 (eq:return-restricted), tube inclusion. -/
theorem sub_T' : C.T' ⊆ C.chart.T := inter_subset_left

/-- Theorem 2.22 (eq:return-restricted), image inclusion. -/
theorem sub_V' : C.V' ⊆ C.chart.V := by
  rintro _ ⟨z, hz, rfl⟩
  exact C.chart.inverse.1 hz.1

/-- Theorem 2.22 (eq:return-restricted), the chart on the restricted tube. -/
theorem chart' :
    ContDiffOn ℝ 1 C.chart.Φ C.T' ∧ ContDiffOn ℝ 1 C.chart.invΦ C.V' ∧
    MapsTo C.chart.Φ C.T' C.V' ∧ MapsTo C.chart.invΦ C.V' C.T' ∧
    LeftInvOn C.chart.invΦ C.chart.Φ C.T' ∧ RightInvOn C.chart.invΦ C.chart.Φ C.V' := by
  obtain ⟨_, _, hl, hr, hc⟩ := C.chart.inverse
  have h13 : (1 : WithTop ℕ∞) ≤ ((3 : ℕ+).val : WithTop ℕ∞) := by
    change (1 : WithTop ℕ∞) ≤ ((3 : ℕ) : WithTop ℕ∞)
    norm_num
  refine ⟨(C.chart.chart.2.mono C.sub_T').of_le h13, (hc.mono C.sub_V').of_le h13,
    mapsTo_image _ _, ?_, hl.mono C.sub_T', hr.mono C.sub_V'⟩
  rintro _ ⟨z, hz, rfl⟩
  rwa [hl hz.1]

/-- Theorem 2.22 (eq:return-restricted), a membership test allowing either
source or target dimension to be zero. -/
theorem tuple_mem {k m : ℕ} {S : OMinimal} {u : Point k → Point m} {E : Set (Point m)}
    (hu : Tuple u) (he : S.DefSet E) : Test S (fun z ↦ u z ∈ E) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact S.all_zero _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases (S.defSet_zero E).mp he with rfl | rfl
    · simpa using (Test.true_test S k).neg
    · simpa using Test.true_test S k
  exact hu.mem hk hm he

#print axioms T'
#print axioms V'
#print axioms sub_T'
#print axioms sub_V'
#print axioms chart'
#print axioms tuple_mem


/-- Theorem 2.22 (eq:return-restricted), restriction of any map defined on the base. -/
theorem restrict_map {n : ℕ} {γ : Point C.m → Point n} (hg : C.S.DefMap C.chart.U γ) :
    C.S.DefMap C.W γ := by
  have h : Test C.S (fun z ↦ z ∈ (fun u ↦ concatenate u (γ u)) '' C.chart.U) := hg
  apply iff_test (Q := fun z ↦ z ∈ (fun u ↦ concatenate u (γ u)) '' C.W)
    (h.conj (tuple_mem (first C.m n) C.def_W))
  intro z
  constructor
  · rintro ⟨⟨u, _, rfl⟩, hu⟩
    exact ⟨u, by rwa [fstCoord_concat] at hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu.1, rfl⟩, by rwa [fstCoord_concat]⟩

/-- Theorem 2.22 (eq:return-restricted), openness of the restricted tube. -/
theorem open_T' : IsOpen C.T' :=
  C.chart.domains.2.2.1.inter (C.open_W.prod isOpen_univ)

/-- Theorem 2.22 (eq:return-restricted), definability of the restricted tube. -/
theorem def_T' :
    C.S.DefSet ((fun z : Point C.m × Point C.k ↦ concatenate z.1 z.2) '' C.T') := by
  let cat := fun z : Point C.m × Point C.k ↦ concatenate z.1 z.2
  have h : Test C.S (fun z ↦ z ∈ cat '' C.chart.T) := C.chart.domains.2.2.2.2.1
  apply iff_test (Q := fun z ↦ z ∈ cat '' C.T')
    (h.conj (tuple_mem (first C.m C.k) C.def_W))
  intro z
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hw⟩
    simp only [cat, fstCoord_concat] at hw
    exact ⟨u, ⟨hu, hw, trivial⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu.1, rfl⟩, by simp only [cat, fstCoord_concat]; exact hu.2.1⟩

/-- Theorem 2.22 (eq:return-restricted), graph of the restricted chart. -/
theorem def_chart' : C.S.DefSet ((fun z : Point C.m × Point C.k ↦
    concatenate (concatenate z.1 z.2) (C.chart.Φ z)) '' C.T') := by
  let graph := fun z : Point C.m × Point C.k ↦ concatenate (concatenate z.1 z.2) (C.chart.Φ z)
  let d := dim C.m C.k
  have h : Test C.S (fun z ↦ z ∈ graph '' C.chart.T) := C.chart.chart.1
  apply iff_test (Q := fun z ↦ z ∈ graph '' C.T')
    (h.conj (tuple_mem ((first C.m C.k).lift d) C.def_W))
  intro z
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hw⟩
    simp only [graph, fstCoord_concat] at hw
    exact ⟨u, ⟨hu, hw, trivial⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu.1, rfl⟩, by simp only [graph, fstCoord_concat]; exact hu.2.1⟩

/-- Theorem 2.22 (eq:return-restricted), image via the continuous inverse. -/
theorem open_V' : IsOpen C.V' := by
  have he : C.V' = C.chart.V ∩ C.chart.invΦ ⁻¹' C.T' := by
    ext y
    constructor
    · exact fun hy ↦ ⟨C.sub_V' hy, C.chart'.2.2.2.1 hy⟩
    · exact fun hy ↦ ⟨_, hy.2, C.chart.inverse.2.2.2.1 hy.1⟩
  rw [he]
  exact C.chart.inverse.2.2.2.2.continuousOn.isOpen_inter_preimage
    C.chart.domains.2.2.2.2.2.1 C.open_T'

/-- Theorem 2.22 (eq:return-restricted), project the restricted chart's graph. -/
theorem def_V' : C.S.DefSet C.V' := by
  let d := dim C.m C.k
  let G := (fun z : Point C.m × Point C.k ↦
    concatenate (concatenate z.1 z.2) (C.chart.Φ z)) '' C.T'
  have hg : Test C.S (fun y : Point d ↦ ∃ u : Point d, concatenate u y ∈ G) :=
    exists_point d.property d.property (P := fun y u ↦ concatenate u y ∈ G)
      (tuple_mem ((second d d).cat (first d d)) C.def_chart')
  apply iff_test (Q := fun y ↦ y ∈ C.V') hg
  intro y
  constructor
  · rintro ⟨u, z, hz, he⟩
    have he' := congrArg (last d d) he
    simp only [last_concat] at he'
    exact ⟨z, hz, (last_concat (concatenate z.1 z.2) (C.chart.Φ z)).symm.trans he'⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, z, hz, rfl⟩

/-- Theorem 2.22 (eq:return-restricted), the smaller collar lies in the new tube. -/
theorem collar' (u : Point C.m) (hu : u ∈ C.W) (v : Point C.k)
    (hv : ‖v‖ < C.chart.η * C.Δ u) : (u, v) ∈ C.T' :=
  ⟨C.chart.collar _ hu.1 v (hv.trans_le (mul_le_mul_of_nonneg_left
    (C.distance u hu).2 C.chart.bounds.2.1.le)), hu, trivial⟩

/-- Theorem 2.22 (eq:return-restricted), all tube requirements in Setting 2.50. -/
theorem tube' : C.T' ⊆ C.W ×ˢ univ ∧ IsOpen C.T' ∧
    C.S.DefSet ((fun z : Point C.m × Point C.k ↦ concatenate z.1 z.2) '' C.T') ∧
    C.W ×ˢ {0} ⊆ C.T' := by
  refine ⟨inter_subset_right, C.open_T', C.def_T', ?_⟩
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  change v = 0 at hv
  subst v
  apply C.collar' u hu
  rw [norm_zero]
  exact mul_pos C.chart.bounds.2.1 (C.distance u hu).1.1

#print axioms restrict_map
#print axioms open_T'
#print axioms def_T'
#print axioms def_chart'
#print axioms open_V'
#print axioms def_V'
#print axioms collar'
#print axioms tube'


/-- Theorem 2.22 (eq:return-restricted), restrict all time data to the visits
to the smaller chart, using the limit from eq:return-origin. -/
theorem restrict_failure {D : Set ℝ} {B : ℝ → Point C.m} {n : ℝ → Point C.k}
    (hD : D ∈ C.chart.𝓓)
    (he : D = C.J ∩ (C.chart.R ∘ C.x) ⁻¹' C.chart.V)
    (hc : ContDiffOn ℝ 1 (fun t ↦ (B t, n t)) D)
    (hm : MapsTo (fun t ↦ (B t, n t)) D C.chart.T)
    (hi : ∀ t ∈ D, (B t, n t) = C.chart.invΦ (C.chart.R (C.x t)))
    (hb : CompleteOpenType C.S C.J C.chart.𝓓 D B)
    (hcl : Clearance C.S C.chart.𝓓 D B (fun t ↦ ‖n t‖))
    (hv : HasLimit C.chart.𝓓 D (fun t ↦ concatenate (B t) (n t)) 0)
    (hz : {t ∈ D | n t = 0} ∉ C.chart.𝓓)
    (hn : NoLimitingDirection C.chart.𝓓 D n)
    (hp : HasLimit C.chart.𝓓 D (C.chart.P ∘ B) 0) :
    ∃ D' ∈ C.chart.𝓓,
      D' = C.J ∩ (C.chart.R ∘ C.x) ⁻¹' C.V' ∧
      (∀ t ∈ D', (B t, n t) ∈ C.T' ∧ (B t, n t) = C.chart.invΦ (C.chart.R (C.x t))) ∧
      ContinuousOn n D' ∧ CompleteOpenType C.S C.J C.chart.𝓓 D' B ∧
      Clearance C.S C.chart.𝓓 D' B (fun t ↦ ‖n t‖) ∧
      HasLimit C.chart.𝓓 D' (fun t ↦ concatenate (B t) (n t)) 0 ∧
      D' ∩ n ⁻¹' {0} ∉ C.chart.𝓓 ∧ NoLimitingDirection C.chart.𝓓 D' n ∧
      HasLimit C.chart.𝓓 D' (C.chart.P ∘ B) 0 := by
  let D' := D ∩ B ⁻¹' C.W
  have ft := C.chart.maximal.toIsTimeFilter
  have hsub : D' ⊆ D := inter_subset_left
  have hj : D ⊆ C.J := ft.domain hD
  have hD' : D' ∈ C.chart.𝓓 := by
    apply ft.upward (hp _ (half_pos C.flow.hε.1)) _ (hsub.trans hj)
    rintro t ⟨ht, hl⟩
    rw [sub_zero] at hl
    exact ⟨ht, (C.chart.domains.2.2.2.1 (hm ht)).1, hl⟩
  have hcoord : ∀ t ∈ D', (B t, n t) ∈ C.T' ∧
      (B t, n t) = C.chart.invΦ (C.chart.R (C.x t)) :=
    fun t ht ↦ ⟨⟨hm ht.1, ht.2, trivial⟩, hi t ht.1⟩
  have he' : D' = C.J ∩ (C.chart.R ∘ C.x) ⁻¹' C.V' := by
    ext t
    constructor
    · intro ht
      have hV := (show t ∈ C.J ∩ (C.chart.R ∘ C.x) ⁻¹' C.chart.V from he ▸ hsub ht).2
      refine ⟨hj ht.1, (B t, n t), (hcoord t ht).1, ?_⟩
      rw [(hcoord t ht).2]
      exact C.chart.inverse.2.2.2.1 hV
    · rintro ⟨ht, ht'⟩
      have hd : t ∈ D := by rw [he]; exact ⟨ht, C.sub_V' ht'⟩
      have hv' : (B t, n t) ∈ C.T' := by
        rw [hi t hd]
        exact C.chart'.2.2.2.1 ht'
      exact ⟨hd, hv'.2.1⟩
  have restrict (E : Set ℝ) (hE : D ∩ E ∈ C.chart.𝓓) : D' ∩ E ∈ C.chart.𝓓 :=
    ft.upward (ft.inter hD' hE) (fun _ ht ↦ ⟨ht.1, ht.2.2⟩)
      (inter_subset_left.trans (ft.domain hD'))
  have outside (E : Set ℝ) (hE : C.J \ (D ∩ E) ∈ C.chart.𝓓) :
      C.J \ (D' ∩ E) ∈ C.chart.𝓓 :=
    ft.upward hE (fun _ ht ↦ ⟨ht.1, fun hx ↦ ht.2 ⟨hsub hx.1, hx.2⟩⟩) (fun _ ht ↦ ht.1)
  refine ⟨D', hD', he', hcoord, hc.continuousOn.snd.mono hsub, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E hE
    obtain ⟨hd, hsmall⟩ := hb E hE
    exact ⟨hd.imp (restrict _) (outside _), fun he ↦ outside _ (hsmall he)⟩
  · intro W hw ε hε
    exact restrict {t | ‖n t‖ < ε * Metric.infDist (B t) W} (hcl W hw ε hε)
  · intro ε hε
    exact restrict {t | ‖concatenate (B t) (n t) - 0‖ < ε} (hv ε hε)
  · intro hz'
    exact hz (ft.upward hz' (fun _ ht ↦ ⟨hsub ht.1, ht.2⟩) (fun _ ht ↦ hj ht.1))
  · rintro ⟨e, he, he'⟩
    apply hn
    refine ⟨e, he, fun ε hε ↦ ?_⟩
    obtain ⟨G, hG, hs, hg⟩ := he' ε hε
    exact ⟨G, hG, hs.trans hsub, hg⟩
  · intro ε hε
    exact restrict {t | ‖(C.chart.P ∘ B) t - 0‖ < ε} (hp ε hε)

#print axioms restrict_failure

end DefinableGradient.BlockRanks.ReducedChart
