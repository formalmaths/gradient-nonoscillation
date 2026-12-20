module

public import DefinableGradient.Minimum
import Mathlib.Tactic.Linarith

/-!
# Definable Lipschitz extension

Lemma 2.35. We describe the graph by strict sublevels of coordinatewise infima.
-/

@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient
open OMinimal Minimum
variable {n q d m : ℕ} {S : OMinimal}

/-- Definition 1.4 (definition:o-minimal-structure), restricted existential
quantification over a definable set, used in Lemma 2.35 (lem:graph-extension). -/
theorem Minimum.Test.exists_mem (hd : 0 < d) (hm : 0 < m)
    {E : Set (Point m)} (hE : S.DefSet E)
    {P : Point (d + m) → Prop} (hp : Test S P) :
    Test S (fun x : Point d ↦ ∃ u ∈ E, P (concatenate x u)) := by
  have hu : univ ∈ S.sets d hd := by simpa using S.polynomial hd 0 univ convex_univ
  have h : S.DefSet (Set.image2 concatenate (univ : Set (Point d)) E) :=
    (S.defSet_pos _ _).mpr (S.product hd hm hu ((S.defSet_pos hm _).mp hE))
  have h' : Test S (fun z ↦ z ∈ Set.image2 concatenate (univ : Set (Point d)) E) := h
  have hr := S.project (n := d) (m := m) (h'.conj hp)
  unfold Test
  convert hr using 1
  ext x
  constructor
  · rintro ⟨u, hu, hp⟩
    exact ⟨_, ⟨mem_image2.mpr ⟨x, trivial, u, hu, rfl⟩, hp⟩, fstCoord_concat x u⟩
  · rintro ⟨z, ⟨hz, hp⟩, rfl⟩
    obtain ⟨x, _, u, hu, rfl⟩ := mem_image2.mp hz
    rw [fstCoord_concat]
    exact ⟨u, hu, hp⟩

namespace Extension

/-- Lemma 2.35 (lem:graph-extension), the polynomial comparison in the
existential description of eq:extension-sublevel. -/
theorem sublevel (S : OMinimal) (hq : 0 < q) (E : Set (Point n)) (f : Point n → Point q)
    (hf : S.DefMap E f) (L : ℝ) (hl : 0 < L) (i : Fin q) :
    Test S (fun z : Point (n + q + 1) ↦ ∃ u ∈ E,
      f u i + L * dist (fstCoord n (q + 1) z) u < z (Fin.natAdd (n + q) (0 : Fin 1))) := by
  let r := Fin.natAdd (n + q) (0 : Fin 1)
  let a := r.castAdd (n + q)
  let b := (i.natAdd n).natAdd (n + q + 1)
  let p : MvPolynomial (Fin (n + q + 1 + (n + q))) ℝ :=
    MvPolynomial.C (L ^ 2) * (∑ j : Fin n,
      (MvPolynomial.X ((j.castAdd (q + 1)).castAdd (n + q)) -
      MvPolynomial.X ((j.castAdd q).natAdd (n + q + 1))) ^ 2) -
        (MvPolynomial.X a - MvPolynomial.X b) ^ 2
  let G := (fun u ↦ concatenate u (f u)) '' E
  have hg : S.DefSet G := hf
  have hp : Test S (fun z ↦ MvPolynomial.eval z.ofLp p < 0) := by
    apply (S.defSet_pos (by omega) _).mpr
    exact S.polynomial _ p (Iio 0) (convex_Iio 0)
  let P := fun z : Point (n + q + 1 + (n + q)) ↦ z b < z a ∧ MvPolynomial.eval z.ofLp p < 0
  have hP : Test S P := (Test.cmp S b a).1.conj hp
  have he (z : Point (n + q + 1)) (u : Point n) :
      P (concatenate z (concatenate u (f u))) ↔
        f u i + L * dist (fstCoord n (q + 1) z) u < z r := by
    let w := concatenate z (concatenate u (f u))
    have ha : w a = z r := Fin.append_left _ _ r
    have hb : w b = f u i := (Fin.append_right _ _ _).trans (Fin.append_right _ _ i)
    have heval : MvPolynomial.eval w.ofLp p =
        (L * dist (fstCoord n (q + 1) z) u) ^ 2 - (z r - f u i) ^ 2 := by
      rw [mul_pow, dist_eq_norm, EuclideanSpace.norm_sq_eq]
      simp [p, w, a, b, map_sum, concatenate, Fin.append_left, Fin.append_right, fstCoord]
    change w b < w a ∧ MvPolynomial.eval w.ofLp p < 0 ↔ _
    rw [ha, hb, heval, sub_neg]
    have hn : 0 ≤ L * dist (fstCoord n (q + 1) z) u := mul_nonneg hl.le dist_nonneg
    constructor
    · rintro ⟨h, h'⟩
      have := (sq_lt_sq₀ hn (sub_nonneg.mpr h.le)).mp h'
      linarith
    · intro h
      have ht : f u i < z r := by linarith
      exact ⟨ht, (sq_lt_sq₀ hn (sub_nonneg.mpr ht.le)).mpr (by linarith)⟩
  have hsub := Test.exists_mem (Nat.succ_pos (n + q)) (by omega) hg hP
  unfold Test at hsub ⊢
  convert hsub using 1
  ext z
  constructor
  · rintro ⟨u, hu, hv⟩
    exact ⟨_, mem_image_of_mem _ hu, (he z u).mpr hv⟩
  · rintro ⟨w, ⟨u, hu, rfl⟩, hw⟩
    exact ⟨u, hu, (he z u).mp hw⟩

/-- Lemma 2.35 (lem:graph-extension). Equal real numbers are characterized
by identical strict upper cuts. Quantify over the extra real coordinate. -/
theorem cuts (S : OMinimal) (hq : 0 < q) (H : Point n → Point q)
    (ht : ∀ i, Test S (fun z : Point (n + q + 1) ↦
      H (fstCoord n (q + 1) z) i < z (Fin.natAdd (n + q) (0 : Fin 1)))) :
    S.DefMap univ H := by
  let r := Fin.natAdd (n + q) (0 : Fin 1)
  let a := fun i : Fin q ↦ (i.natAdd n).castAdd 1
  have hall : Test S (fun x : Point (n + q) ↦
      ∀ i, x (i.natAdd n) = H (fstCoord n q x) i) := by
    apply Test.all
    intro i
    have hu : S.DefSet (univ : Set (Point 1)) := by
      apply (S.defSet_pos one_pos _).mpr
      simpa using S.polynomial one_pos 0 univ convex_univ
    let P := fun z : Point (n + q + 1) ↦ z (a i) < z r
    let Q := fun z : Point (n + q + 1) ↦ H (fstCoord n (q + 1) z) i < z r
    have hp : Test S P := (Test.cmp S (a i) r).1
    have hq' : Test S Q := ht i
    have hbad := (hp.conj hq'.neg).disj (hp.neg.conj hq')
    have hn := (Test.exists_mem (by omega : 0 < n + q) one_pos hu hbad).neg
    unfold Test at hn ⊢
    convert hn using 1
    ext x
    have hp' (w : Point 1) : P (concatenate x w) ↔ x (i.natAdd n) < w 0 := by
      simp [P, concatenate, a, r]
    have hq'' (w : Point 1) : Q (concatenate x w) ↔ H (fstCoord n q x) i < w 0 := by
      have he : fstCoord n (q + 1) (concatenate (n := n + q) x w) = fstCoord n q x := by
        ext j
        exact Fin.append_left _ _ (j.castAdd q)
      unfold Q
      rw [he]
      simp [concatenate, r]
    simp only [mem_ofPred_eq, hp', hq'', mem_univ, true_and]
    constructor
    · intro he
      simp [he]
    · intro h
      rcases lt_trichotomy (x (i.natAdd n)) (H (fstCoord n q x) i) with hlt | he | hgt
      · exact False.elim (h ⟨singletonCoord _, Or.inl ⟨hlt, lt_irrefl _⟩⟩)
      · exact he
      · exact False.elim (h ⟨singletonCoord _, Or.inr ⟨lt_irrefl _, hgt⟩⟩)
  unfold DefMap
  unfold Test at hall
  convert hall using 1
  ext x
  constructor
  · rintro ⟨u, _, rfl⟩
    simp [concatenate, fstCoord]
  · intro h
    refine ⟨fstCoord n q x, trivial, ?_⟩
    ext j
    induction j using Fin.addCases with
    | left i => exact Fin.append_left _ _ i
    | right i => exact (Fin.append_right _ _ i).trans (h i).symm

/-- Lemma 2.35 (lem:graph-extension), sum the squared coordinate bounds. -/
theorem combine {v w : Point q} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, |v i - w i| ≤ c) : dist v w ≤ Real.sqrt q * c := by
  rw [← sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) hc), dist_eq_norm,
    EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _i : Fin q, c ^ 2 := Finset.sum_le_sum fun i _ ↦ by
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = _ := by simp

/-- Lemma 2.35 (lem:graph-extension). The infimum formula and the original
proof by strict sublevels, restriction and the coordinate Lipschitz bounds. -/
theorem graph_extension (S : OMinimal) (n : ℕ) (q : ℕ+) (E : Set (Point n)) (hne : E.Nonempty)
    (_hE : S.DefSet E) (f : Point n → Point q) (hf : S.DefMap E f)
    (hlip : ∃ K, LipschitzOnWith K f E) :
    ∃ H : Point n → Point q, S.DefMap univ H ∧ (∃ K, LipschitzWith K H) ∧ EqOn H f E := by
  obtain ⟨K, hk⟩ := hlip
  let L : ℝ := (K : ℝ) + 1
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨v, hv⟩ := hne
  let V (z : Point n) (i : Fin q) := (fun u ↦ f u i + L * dist z u) '' E
  have ne (z i) : (V z i).Nonempty := ⟨_, mem_image_of_mem _ hv⟩
  have coord (z) (hz : z ∈ E) (u) (hu : u ∈ E) (i : Fin q) :
      f z i - f u i ≤ L * dist z u := by
    calc
      _ ≤ |f z i - f u i| := le_abs_self _
      _ ≤ dist (f z) (f u) := by
        rw [dist_eq_norm, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (f z - f u) i
      _ ≤ K * dist z u := hk.dist_le_mul _ hz _ hu
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold L; linarith) dist_nonneg
  have lower (z i) : f v i - L * dist z v ∈ lowerBounds (V z i) := by
    rintro _ ⟨u, hu, rfl⟩
    have h := mul_le_mul_of_nonneg_left (dist_triangle v z u) hl.le
    rw [dist_comm v z] at h
    linarith [coord v hv u hu i]
  have hb (z i) : BddBelow (V z i) := ⟨_, lower z i⟩
  let H (z : Point n) : Point q := toLp 2 (fun i ↦ sInf (V z i))
  have ub (z i u) (hu : u ∈ E) : H z i ≤ f u i + L * dist z u :=
    csInf_le (hb z i) (mem_image_of_mem _ hu)
  have bounds (z i) :
      f v i - L * dist z v ≤ H z i ∧ H z i ≤ f v i + L * dist z v :=
    ⟨le_csInf (ne z i) (lower z i), ub z i v hv⟩
  have cut (z i c) : H z i < c ↔ ∃ u ∈ E, f u i + L * dist z u < c := by
    change sInf (V z i) < c ↔ _
    rw [csInf_lt_iff (hb z i) (ne z i)]
    simp [V]
  have hd : S.DefMap univ H := by
    apply cuts S q.property
    intro i
    convert sublevel S q.property E f hf L hl i using 1
    funext z
    exact propext (cut _ i _)
  have he : EqOn H f E := by
    intro z hz
    ext i
    refine le_antisymm (by simpa using ub z i z hz) (le_csInf (ne z i) ?_)
    rintro _ ⟨u, hu, rfl⟩
    linarith [coord z hz u hu i]
  have diff (z y i) : H z i - L * dist z y ≤ H y i := by
    apply le_csInf (ne y i)
    rintro _ ⟨u, hu, rfl⟩
    have h := mul_le_mul_of_nonneg_left (dist_triangle z y u) hl.le
    linarith [ub z i u hu]
  refine ⟨H, hd, ⟨⟨Real.sqrt q.val * L, mul_nonneg (Real.sqrt_nonneg _) hl.le⟩,
    lipschitzWith_iff_dist_le_mul.mpr ?_⟩, he⟩
  intro z y
  change dist (H z) (H y) ≤ Real.sqrt q.val * L * dist z y
  rw [mul_assoc]
  apply combine (mul_nonneg hl.le dist_nonneg)
  intro i
  have h := diff y z i
  rw [dist_comm] at h
  exact abs_le.mpr ⟨by linarith, by linarith [diff z y i]⟩

#print axioms Minimum.Test.exists_mem
#print axioms sublevel
#print axioms cuts
#print axioms combine
#print axioms graph_extension

end Extension
end DefinableGradient
