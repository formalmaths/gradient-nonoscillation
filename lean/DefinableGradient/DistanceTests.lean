module

public import DefinableGradient.ProfileDefinitions

/-! # Definability of the distance comparisons in §§2.2 and 3.1 -/

@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient.OMinimal

variable {m : ℕ} (S : OMinimal)

/-- Definition 1.4(ii) (definition:o-minimal-structure), negation of a test. -/
theorem complement {V : Set (Point m)} (hV : S.DefSet V) : S.DefSet Vᶜ := by
  by_cases hm : 0 < m
  · have hu : univ ∈ S.sets m hm := by
      simpa using S.polynomial hm 0 univ convex_univ
    have he : univ \ V = Vᶜ := by ext; simp
    rw [← he]
    exact (S.defSet_pos hm _).mpr (S.boolean hm hu ((S.defSet_pos hm V).mp hV)).2.2
  · obtain rfl : m = 0 := by omega
    exact S.all_zero _

/-- Definition 1.4(ii) (definition:o-minimal-structure). -/
theorem difference {V W : Set (Point m)} (hV : S.DefSet V) (hW : S.DefSet W) :
    S.DefSet (V \ W) := by
  by_cases hm : 0 < m
  · rw [S.defSet_pos hm] at *
    exact (S.boolean hm hV hW).2.2
  · obtain rfl : m = 0 := by omega
    exact S.all_zero _

/-- Lemmas 3.2 and 3.5 (lem:access, lem:family), a squared-distance sublevel
on the product of a set of centers and radii with a set W. -/
theorem distance_test {G : Set (Point (m + 1))} {W : Set (Point m)}
    (hG : S.DefSet G) (hW : S.DefSet W) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ z ∈ G, 0 ≤ z (Fin.natAdd m (0 : Fin 1))) :
    S.DefSet {z ∈ G | ∀ w ∈ W, z (Fin.natAdd m (0 : Fin 1)) <
      c * dist (fstCoord m 1 z) w} := by
  by_cases hm : 0 < m
  swap
  · obtain rfl : m = 0 := by omega
    rcases W.eq_empty_or_nonempty with h | h
    · simpa [h] using hG
    · have he : ∀ u v : Point 0, dist u v = 0 := fun u v ↦ by
        rw [Subsingleton.elim u v, dist_self]
      have hem : S.DefSet (∅ : Set (Point (0 + 1))) := by
        rw [← (show G \ G = ∅ from Set.sdiff_self)]
        exact S.difference hG hG
      convert hem using 1
      ext z
      simpa [h.eq_univ, he] using (hpos z)
  let r := Fin.natAdd m (0 : Fin 1)
  let p : MvPolynomial (Fin (m + 1 + m)) ℝ :=
    MvPolynomial.C (c ^ 2) *
      (∑ i : Fin m, (MvPolynomial.X ((i.castAdd 1).castAdd m) -
        MvPolynomial.X (i.natAdd (m + 1))) ^ 2) - MvPolynomial.X (r.castAdd m) ^ 2
  let P := {y : Point (m + 1 + m) | MvPolynomial.eval y.ofLp p ∈ Iic 0}
  have hp (z : Point (m + 1)) (hz : z ∈ G) (w : Point m) :
      concatenate z w ∈ P ↔ c * dist (fstCoord m 1 z) w ≤ z r := by
    change MvPolynomial.eval (Fin.append z.ofLp w.ofLp) p ≤ 0 ↔ _
    rw [← sq_le_sq₀ (mul_nonneg hc.le dist_nonneg) (hpos z hz), mul_pow,
      dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp [p, map_sum, Fin.append_left, Fin.append_right, fstCoord, r]
  let T := Set.image2 concatenate G W
  have hn : 0 < m + 1 + m := by omega
  have hT : T ∈ S.sets _ hn := S.product (Nat.succ_pos m) hm
    ((S.defSet_pos _ _).mp hG) ((S.defSet_pos _ _).mp hW)
  have hP : P ∈ S.sets _ hn := S.polynomial hn p (Iic 0) (convex_Iic 0)
  have hbad : S.DefSet (T ∩ P) := (S.defSet_pos hn _).mpr (S.boolean hn hT hP).1
  have hd := S.difference hG (S.project (n := m + 1) (m := m) hbad)
  convert hd using 1
  ext z
  constructor
  · rintro ⟨hz, hall⟩
    refine ⟨hz, ?_⟩
    rintro ⟨y, ⟨hy, hpy⟩, hyz⟩
    obtain ⟨x, hx, w, hw, rfl⟩ := mem_image2.mp hy
    rw [fstCoord_concat] at hyz
    subst x
    exact (hall w hw).not_ge ((hp z hz w).mp hpy)
  · rintro ⟨hz, hnz⟩
    refine ⟨hz, fun w hw ↦ lt_of_not_ge fun hle ↦ hnz ?_⟩
    exact ⟨_, ⟨mem_image2.mpr ⟨z, hz, w, hw, rfl⟩, (hp z hz w).mpr hle⟩,
      fstCoord_concat z w⟩

/-- Lemma 3.5 (lem:family). A point lies in the interior precisely when a
positive closed ball about it avoids the complement. -/
theorem interior_def {V : Set (Point m)} (hV : S.DefSet V) : S.DefSet (interior V) := by
  let r := Fin.natAdd m (0 : Fin 1)
  let G := {z : Point (m + 1) | 0 < z r}
  have hG : S.DefSet G := by
    rw [S.defSet_pos (Nat.succ_pos m)]
    simpa [G] using S.polynomial (Nat.succ_pos m) (MvPolynomial.X r)
      (Ioi 0) (convex_Ioi 0)
  have h := S.distance_test hG (S.complement hV) 1 one_pos (fun _ hx ↦ le_of_lt hx)
  have hp := S.project (n := m) (m := 1) h
  convert hp using 1
  ext x
  rw [mem_interior_iff_mem_nhds, Metric.nhds_basis_closedBall.mem_iff]
  constructor
  · rintro ⟨δ, hδ, hd⟩
    have he : concatenate x (singletonCoord δ) r = δ :=
      Fin.append_right x.ofLp (singletonCoord δ).ofLp (0 : Fin 1)
    refine ⟨concatenate x (singletonCoord δ), ⟨lt_of_lt_of_eq hδ he.symm, ?_⟩, fstCoord_concat _ _⟩
    intro w hw
    rw [fstCoord_concat, one_mul, dist_comm, show concatenate x (singletonCoord δ) r = δ from he]
    exact lt_of_not_ge fun hle ↦ hw (hd (Metric.mem_closedBall.mpr hle))
  · rintro ⟨z, ⟨hz, hw⟩, rfl⟩
    refine ⟨z r, hz, ?_⟩
    intro w ht
    by_contra hn
    have hlt := hw w hn
    rw [one_mul, dist_comm] at hlt
    exact hlt.not_ge (Metric.mem_closedBall.mp ht)

#print axioms complement
#print axioms difference
#print axioms distance_test
#print axioms interior_def
end DefinableGradient.OMinimal
