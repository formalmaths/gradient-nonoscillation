module

public import DefinableGradient.ClusterDef

/-! # Approximate minimization of gradient norm on a noncompact level -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cluster
open Formula Minimum OMinimal
variable {S : OMinimal} {n : ℕ+} {k : ℕ} {D : Set (Point n)} {G : Point n → ℝ} {ℓ : ℝ}

/-- Lemma 7.2 (lem:open-cluster). The scalar graph of m on A. -/
theorem m_def (hg : S.DefScalar D G) (hd : S.DefMap D (gradient G)) (ℓ : ℝ) :
    S.DefScalar (singletonCoord '' A D G ℓ) (fun t ↦ m D G ℓ (t 0)) := by
  apply scalar_of_test
  apply iff_test (m_test hg hd ℓ (Nat.add_pos_left one_pos 1) (first 1 1 0) (second 1 1 0))
  intro w
  apply and_congr_left
  intro _
  constructor
  · intro h
    exact ⟨_, h, PiLp.ext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl⟩
  · rintro ⟨u, hu, he⟩
    rw [← he]
    exact hu

/-- Lemma 7.2 (lem:open-cluster). Use the full domain at offsets outside A. -/
def candidates (D : Set (Point n)) (G : Point n → ℝ) (ℓ u : ℝ) :=
  {y ∈ D | u ∈ A D G ℓ → y ∈ E D G ℓ u ∧ ‖gradient G y‖ < m D G ℓ u + u}

theorem candidate_exists (hne : D.Nonempty) (ℓ u : ℝ) :
    (candidates D G ℓ u).Nonempty := by
  by_cases ha : u ∈ A D G ℓ
  · have hn : (norms D G ℓ u).Nonempty := ha.2.image _
    have hlt : sInf (norms D G ℓ u) < m D G ℓ u + u := lt_add_of_pos_right _ ha.1.1
    obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := exists_lt_of_csInf_lt hn hlt
    exact ⟨y, hy.1, fun _ ↦ ⟨hy, hy'⟩⟩
  · obtain ⟨y, hy⟩ := hne
    exact ⟨y, hy, fun h ↦ (ha h).elim⟩

theorem comparison_test (hg : S.DefScalar D G) (hd : S.DefMap D (gradient G)) (ℓ : ℝ)
    (hk : 0 < k) {u : Point k → ℝ} {y : Point k → Point n} (hu : Term u) (hy : Tuple y) :
    Test S (fun w ↦ u w ∈ A D G ℓ ∧ y w ∈ D ∧ ‖gradient G (y w)‖ < m D G ℓ (u w) + u w) := by
  let P := fun w (a r : ℝ) ↦ (u w ∈ A D G ℓ ∧ a = m D G ℓ (u w)) ∧
    (y w ∈ D ∧ r = ‖gradient G (y w)‖) ∧ r < a + u w
  have h : Test S (fun w ↦ ∃ a r, P w a r) := by
    apply exists_real hk
    apply exists_real (Nat.succ_pos _)
    have hu' := (hu.lift 1).lift 1
    have ha := (second k 1 0).lift 1
    have hr := second (k + 1) 1 0
    exact (m_test hg hd ℓ (Nat.succ_pos _) hu' ha).conj
      ((norm_test hd (Nat.succ_pos _) ((hy.lift 1).lift 1) hr).conj (hr.lt (ha.add hu') S))
  apply iff_test h
  intro w
  constructor
  · rintro ⟨_, _, ⟨ha, rfl⟩, ⟨hy', rfl⟩, ht⟩
    exact ⟨ha, hy', ht⟩
  · rintro ⟨ha, hy', ht⟩
    exact ⟨_, _, ⟨ha, rfl⟩, ⟨hy', rfl⟩, ht⟩

theorem candidates_def (hD : S.DefSet D) (hg : S.DefScalar D G)
    (hd : S.DefMap D (gradient G)) (ℓ : ℝ) : Family S (candidates D G ℓ) := by
  intro k hk u y hu hy
  apply iff_test ((hy.mem hk n.pos hD).conj (both (A_test hg ℓ hk hu)
    ((level_family hg ℓ hk hu hy).conj (comparison_test hg hd ℓ hk hu hy))))
  intro w
  exact ⟨fun h ↦ ⟨h.1, fun ha ↦ ⟨(h.2 ha).1, (h.2 ha).2.2.2⟩⟩,
    fun h ↦ ⟨h.1, fun ha ↦ ⟨(h.2 ha).1, ha, h.1, (h.2 ha).2⟩⟩⟩

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-selection. -/
theorem selection (ho : IsOpen D) (hne : D.Nonempty) (hb : Bornology.IsBounded D)
    (hD : S.DefSet D) (hc : ContDiffOn ℝ 1 G D) (hg : S.DefScalar D G) (ℓ : ℝ) :
    ∃ σ : ℝ → Point n, MapsTo σ (Ioo 0 1) D ∧ Bornology.IsBounded (σ '' Ioo 0 1) ∧
      S.DefMap (singletonCoord '' Ioo (0 : ℝ) 1) (fun z ↦ σ (z 0)) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, ∀ x ∈ D, G x = ℓ + u →
        G (σ u) = ℓ + u ∧ ‖gradient G (σ u)‖ < ‖gradient G x‖ + u := by
  have hd := gradient_def S ho hc hg
  have hp : Family S (candidates D G ℓ) := candidates_def hD hg hd ℓ
  obtain ⟨σ, hs, hσ⟩ := hp.select n.pos (convex_Ioo 0 1)
    (fun u _ ↦ candidate_exists hne ℓ u) (fun _ _ ↦ hb.subset (fun _ hy ↦ hy.1))
  have hm : MapsTo σ (Ioo 0 1) D := fun _ hu ↦ (hs _ hu).1
  refine ⟨σ, hm, hb.subset hm.image_subset, hσ, ?_⟩
  intro u hu x hx he
  have he' : x ∈ E D G ℓ u := ⟨hx, he⟩
  have ha : u ∈ A D G ℓ := ⟨hu, x, he'⟩
  obtain ⟨hy, hlt⟩ := (hs u hu).2 ha
  exact ⟨hy.2, hlt.trans_le (add_le_add_left ((norms_glb ha).1 (mem_image_of_mem _ he')) _)⟩

#print axioms m_def
#print axioms candidate_exists
#print axioms candidates_def
#print axioms selection

end DefinableGradient.Cluster
