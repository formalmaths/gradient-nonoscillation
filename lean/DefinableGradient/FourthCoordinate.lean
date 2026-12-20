module

public import DefinableGradient.Minimum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# A fourth base coordinate in dimension six

Lemma 2.26 of the definable gradient preprint. The first three coordinates of
a four-vector form its base. Its last coordinate is the first normal coordinate.
-/

@[expose] public section
noncomputable section
open Set WithLp MvPolynomial
namespace DefinableGradient.Fourth
open Time Minimum OMinimal

/-- Lemma 2.26 (`lem:rank-two-reference`). The original base coordinates. -/
def base (z : Point 4) : Point 3 := toLp 2 ![z 0,z 1,z 2]

/-- Lemma 2.26 (`lem:rank-two-reference`). The two remaining normal coordinates. -/
def perp (v : Point 3) : Point 2 := toLp 2 ![v 1,v 2]

/-- Lemma 2.26 (`lem:rank-two-reference`). The domain E. -/
def domain (U : Set (Point 3)) : Set (Point 4) :=
  {z | base z ∈ U ∧ ‖base z‖ < 1 ∧ z 3 ∈ Ioo (-1 : ℝ) 1}

/-- Lemma 2.26 (`lem:rank-two-reference`). The new reference graph. -/
def gamma (h : Point 3 → Point 3) (l : Point 3 → ℝ) (p : Point 2) (z : Point 4) :
    Point 6 := concatenate z (perp (h (base z)) + l (base z) • p)

/-- Lemma 2.26, elementary affine coordinate test for the final two coordinates. -/
theorem affine (S : OMinimal) (i j : Fin 20) (r : ℝ) :
    Test S (fun z : Point 20 ↦ z i = z j + z 19 * r) := by
  let P : MvPolynomial (Fin 20) ℝ := X i - (X j + X 19 * C r)
  apply (S.defSet_pos (by decide : 0 < 20) _).mpr
  simpa [P, sub_eq_zero] using S.polynomial (by decide : 0 < 20) P {0} (convex_singleton 0)

/-- Lemma 2.26, predicate on (input, output, graph of h, graph of λ).
The two auxiliary graph points are eliminated by coordinate projection. -/
def checkGraph (p : Point 2) (z : Point 20) : Prop :=
  z 0 = z 10 ∧ z 1 = z 11 ∧ z 2 = z 12 ∧ z 0 = z 16 ∧ z 1 = z 17 ∧ z 2 = z 18 ∧
  (z 0)^2 + (z 1)^2 + (z 2)^2 < 1 ∧ z 3 ∈ Ioo (-1 : ℝ) 1 ∧
  z 4 = z 0 ∧ z 5 = z 1 ∧ z 6 = z 2 ∧ z 7 = z 3 ∧
  z 8 = z 14 + z 19 * p 0 ∧ z 9 = z 15 + z 19 * p 1

/-- Lemma 2.26, definability of the polynomial tests. -/
theorem checkGraph_def (S : OMinimal) (p : Point 2) : Test S (checkGraph p) := by
  have hn : 0 < 20 := by decide
  have h : Test S (fun z : Point 20 ↦ (z 0)^2 + (z 1)^2 + (z 2)^2 < 1) := by
    apply (S.defSet_pos hn _).mpr
    let P : MvPolynomial (Fin 20) ℝ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2
    simpa [P, map_add, map_pow] using S.polynomial hn P (Iio 1) (convex_Iio 1)
  have hy : Test S (fun z : Point 20 ↦ z 3 ∈ Ioo (-1 : ℝ) 1) := by
    apply (S.defSet_pos hn _).mpr
    simpa using S.polynomial hn (X 3) (Ioo (-1) 1) (convex_Ioo _ _)
  unfold checkGraph
  repeat' first
    | exact hy
    | apply Test.conj
    | exact (Test.cmp S _ _).2
    | exact h
    | exact affine S _ _ _

/-- Lemma 2.26, the coordinate tests decode the entire graph. -/
theorem checkGraph_iff (p : Point 2) (z : Point 4) (w : Point 6) (u t a : Point 3) (r : ℝ) :
    checkGraph p (concatenate (concatenate z w)
      (concatenate (concatenate u a) (concatenate t (singletonCoord r)))) ↔
    base z = u ∧ base z = t ∧ ‖base z‖ < 1 ∧ z 3 ∈ Ioo (-1 : ℝ) 1 ∧
      w = concatenate z (perp a + r • p) := by
  change (z 0 = u 0 ∧ z 1 = u 1 ∧ z 2 = u 2 ∧ z 0 = t 0 ∧ z 1 = t 1 ∧ z 2 = t 2 ∧
    (z 0)^2 + (z 1)^2 + (z 2)^2 < 1 ∧ z 3 ∈ Ioo (-1 : ℝ) 1 ∧
    w 0 = z 0 ∧ w 1 = z 1 ∧ w 2 = z 2 ∧ w 3 = z 3 ∧
    w 4 = a 1 + r * p 0 ∧ w 5 = a 2 + r * p 1) ↔ _
  have hn : ‖base z‖ < 1 ↔ (z 0)^2 + (z 1)^2 + (z 2)^2 < 1 := by
    rw [vector_norm_eq, Real.sqrt_lt' one_pos, Fin.sum_univ_three, one_pow]
    rfl
  rw [hn]
  constructor
  · rintro ⟨a₀,a₁,a₂,b₀,b₁,b₂,hx,hy,c₀,c₁,c₂,c₃,c₄,c₅⟩
    refine ⟨?_, ?_, hx, hy, ?_⟩
    · ext i
      fin_cases i
      · exact a₀
      · exact a₁
      · exact a₂
    · ext i
      fin_cases i
      · exact b₀
      · exact b₁
      · exact b₂
    · ext i
      fin_cases i
      · exact c₀
      · exact c₁
      · exact c₂
      · exact c₃
      · exact c₄
      · exact c₅
  · rintro ⟨rfl,rfl,hx,hy,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,hx,hy,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Lemma 2.26 (`lem:rank-two-reference`). Definability of the graph follows
by eliminating auxiliary points on the two given definable graphs. -/
theorem gamma_def (S : OMinimal) {U : Set (Point 3)} {h : Point 3 → Point 3}
    {l : Point 3 → ℝ} (hh : S.DefMap U h) (hl : S.DefScalar U l) (p : Point 2) :
    S.DefMap (domain U) (gamma h l p) := by
  let G := (fun u ↦ concatenate u (h u)) '' U
  let L := (fun u ↦ concatenate u (singletonCoord (l u))) '' U
  let W := Set.image2 concatenate G L
  let T := Set.image2 concatenate (univ : Set (Point 10)) W
  have hG : S.DefSet G := hh
  have hL : S.DefSet L := hl
  have hW : W ∈ S.sets 10 (by decide) :=
    S.product (by decide : 0 < 6) (by decide : 0 < 4)
      ((S.defSet_pos _ _).mp hG) ((S.defSet_pos _ _).mp hL)
  have hU : univ ∈ S.sets 10 (by decide) := by
    simpa using S.polynomial (by decide : 0 < 10) 0 univ convex_univ
  have hT : Test S (fun y ↦ y ∈ T) :=
    (S.defSet_pos (by decide : 0 < 20) _).mpr (S.product _ _ hU hW)
  let good := {y ∈ T | checkGraph p y}
  have hg : S.DefSet good := hT.conj (checkGraph_def S p)
  have he : (fun z ↦ concatenate z (gamma h l p z)) '' (domain U) =
      fstCoord 10 10 '' good := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      let Y := concatenate z (gamma h l p z)
      let u := base z
      let a := concatenate u (h u)
      let c := concatenate u (singletonCoord (l u))
      have ha : a ∈ G := ⟨u, hz.1, rfl⟩
      have hc : c ∈ L := ⟨u, hz.1, rfl⟩
      have hw : concatenate a c ∈ W := Set.mem_image2.mpr ⟨a,ha,c,hc,rfl⟩
      refine ⟨concatenate Y (concatenate a c), ⟨?_,?_⟩, fstCoord_concat _ _⟩
      · exact Set.mem_image2.mpr ⟨Y,mem_univ _,_,hw,rfl⟩
      · exact (checkGraph_iff p z _ u u (h u) (l u)).mpr
          ⟨rfl,rfl,hz.2.1,hz.2.2,rfl⟩
    · rintro ⟨y, ⟨ht,hy⟩,rfl⟩
      obtain ⟨Y,_,w,hw,rfl⟩ := Set.mem_image2.mp ht
      obtain ⟨a,⟨u,hu,rfl⟩,c,⟨t,_,rfl⟩,rfl⟩ := Set.mem_image2.mp hw
      let z : Point 4 := fstCoord 4 6 Y
      let v : Point 6 := toLp 2 (fun i : Fin 6 ↦ Y (i.natAdd 4))
      have hsplit : concatenate z v = Y := by
        ext i
        fin_cases i <;> rfl
      rw [← hsplit, checkGraph_iff] at hy
      obtain ⟨hzu,hzt,hn,hi,hv⟩ := hy
      subst u t
      rw [fstCoord_concat, ← hsplit, hv]
      exact ⟨z, ⟨hu,hn,hi⟩, rfl⟩
  unfold OMinimal.DefMap
  rw [he]
  exact S.project hg

/-- Lemma 2.26, squared norm in the product. -/
theorem norm_cat {n m} (x : Point n) (y : Point m) :
    ‖concatenate x y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [concatenate, Fin.append_left, Fin.append_right]

/-- Lemma 2.26, additivity of the coordinate splitting. -/
theorem cat_sub {n m} (x a : Point n) (y b : Point m) :
    concatenate x y - concatenate a b = concatenate (x - a) (y - b) := by
  ext i
  cases i using Fin.addCases <;> simp [concatenate, Fin.append_left, Fin.append_right]

/-- Lemma 2.26, the projection contracts the Euclidean norm. -/
theorem norm_first {n m} (x : Point n) (y : Point m) :
    ‖x‖ ≤ ‖concatenate x y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_cat]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Lemma 2.26, the two final coordinates contract the norm. -/
theorem norm_perp (u : Point 3) : ‖perp u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  change ‖u 1‖^2 + ‖u 2‖^2 ≤ _
  linarith [sq_nonneg ‖u 0‖]

/-- Lemma 2.26, boundedness of the explicit graph. -/
theorem gamma_bounded {U : Set (Point 3)} {h : Point 3 → Point 3} {l : Point 3 → ℝ}
    (hh : Bornology.IsBounded (h '' U)) (hl : Bornology.IsBounded (l '' U)) (p : Point 2) :
    Bornology.IsBounded (gamma h l p '' domain U) := by
  obtain ⟨A,hA⟩ := isBounded_iff_forall_norm_le.mp hh
  obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp hl
  refine isBounded_iff_forall_norm_le.mpr ⟨2 + (A + K * ‖p‖),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hz2 : ‖z‖ ≤ 2 := by
    have hsplit : ‖z‖^2 = ‖base z‖^2 + (z 3)^2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      rfl
    have hu := hz.2.1
    obtain ⟨hy,hy'⟩ := hz.2.2
    nlinarith [norm_nonneg (base z)]
  have hlast : ‖perp (h (base z)) + l (base z) • p‖ ≤ A + K * ‖p‖ := by
    refine (norm_add_le _ _).trans (add_le_add
      ((norm_perp _).trans (hA _ (mem_image_of_mem h hz.1))) ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hK _ (mem_image_of_mem l hz.1)) (norm_nonneg _)
  unfold gamma
  refine le_trans ?_ (add_le_add hz2 hlast)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_cat]
  nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg (perp (h (base z)) + l (base z) • p))]


/-- Lemma 2.26, the projection π is nonexpansive on all of ℝ⁶. -/
theorem projection (a b : Point 6) :
    dist (fstCoord 4 2 a) (fstCoord 4 2 b) ≤ dist a b := by
  let last : Point 6 → Point 2 := fun z ↦ toLp 2 ![z 4,z 5]
  have hsplit (z : Point 6) : concatenate (fstCoord 4 2 z) (last z) = z := by
    ext i
    fin_cases i <;> rfl
  rw [dist_eq_norm, dist_eq_norm]
  have h := norm_first (fstCoord 4 2 a - fstCoord 4 2 b) (last a - last b)
  rw [← cat_sub, hsplit, hsplit] at h
  exact h

/-- Lemma 2.26 (eq:fourth-remainder). The domain check and exact vector remainder. -/
theorem remainder {U : Set (Point 3)} {h : Point 3 → Point 3} {l : Point 3 → ℝ}
    (p : Point 2) {b v : Point 3} {q : Point 4} {x : Point 6}
    (hb : b ∈ U) (hx : ‖x‖ < 1) (he : x = concatenate b (h b + l b • v))
    (hq : q = concatenate b (singletonCoord (h b 0 + l b * v 0))) :
    q ∈ domain U ∧ x - gamma h l p q = concatenate (0 : Point 4) (l b • (perp v - p)) := by
  have hbase : base q = b := by
    rw [hq]
    ext i
    fin_cases i <;> rfl
  have hsplit : x = concatenate q (perp (h b) + l b • perp v) := by
    rw [he,hq]
    ext i
    fin_cases i <;> rfl
  have hproj : fstCoord 4 2 x = q := by rw [hsplit,fstCoord_concat]
  have hqn : ‖q‖ < 1 := by
    rw [← hproj]
    have h := projection x 0
    have hz : fstCoord 4 2 0 = 0 := rfl
    rw [hz, dist_zero_right, dist_zero_right] at h
    exact h.trans_lt hx
  constructor
  · unfold domain
    simp only [mem_ofPred_eq, hbase]
    refine ⟨hb, ?_, ?_⟩
    · rw [he] at hx
      exact (norm_first _ _).trans_lt hx
    · have h₃ := (PiLp.norm_apply_le q 3).trans_lt hqn
      rw [Real.norm_eq_abs,abs_lt] at h₃
      exact h₃
  · rw [hsplit, gamma, hbase, cat_sub, sub_self, add_sub_add_left_eq_sub, ← smul_sub]

/-- Lemma 2.26 (eq:fourth-small). Multiplication by the positive scale. -/
theorem small {J : Set ℝ} {𝓕 : Set (Set ℝ)} (h𝓕 : IsTimeFilter J 𝓕)
    {r ρ δ : ℝ → ℝ} (hr : ∀ t ∈ J, 0 < r t) (ho : LittleO 𝓕 J ρ δ)
    (η : ℝ) (hη : 0 < η) :
    {t ∈ J | r t * ρ t < η * r t * δ t} ∈ 𝓕 := by
  refine h𝓕.upward (ho.2.2 η hη) ?_ (fun _ ht ↦ ht.1)
  rintro t ⟨ht,h⟩
  refine ⟨ht,?_⟩
  calc
    r t * ρ t < r t * (η * δ t) :=
      mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt h) (hr t ht)
    _ = η * r t * δ t := by ring

/-- Lemma 2.26 (eq:fourth-limit-events). Bound the two events and deduce the limit. -/
theorem vanishing {J : Set ℝ} {𝓕 : Set (Set ℝ)} (h𝓕 : IsTimeFilter J 𝓕)
    {r ρ δ : ℝ → ℝ} (hr : ∀ t ∈ J, 0 < r t) (hρ : ∀ t ∈ J, 0 ≤ ρ t)
    (ho : LittleO 𝓕 J ρ δ) (hd : HasLimit 𝓕 J δ 0)
    (K₀ : ℝ) (hK₀ : ∀ t ∈ J, r t ≤ K₀) :
    HasLimit 𝓕 J (fun t ↦ r t * ρ t) 0 := by
  let K := max 1 K₀
  have hK : 0 < K := one_pos.trans_le (le_max_left _ _)
  intro ε hε
  have hI := h𝓕.inter (small h𝓕 hr ho 1 one_pos) (hd (ε / K) (div_pos hε hK))
  refine h𝓕.upward hI ?_ (fun _ ht ↦ ht.1)
  rintro t ⟨⟨ht,h⟩,_,h'⟩
  refine ⟨ht,?_⟩
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hr t ht).le (hρ t ht))]
  rw [sub_zero, Real.norm_eq_abs] at h'
  calc
    r t * ρ t < r t * δ t := by simpa only [one_mul] using h
    _ ≤ r t * |δ t| := mul_le_mul_of_nonneg_left (le_abs_self _) (hr t ht).le
    _ ≤ K * |δ t| :=
      mul_le_mul_of_nonneg_right ((hK₀ t ht).trans (le_max_right _ _)) (abs_nonneg _)
    _ < ε := by
      rw [mul_comm]
      exact (lt_div_iff₀ hK).mp h'

/-- Lemma 2.26 (lem:rank-two-reference). A fourth base coordinate in dimension six.
The time-filter structure includes the open interval hypotheses. The inverse
is specified on the image by the same inequality as in ReferenceData. -/
theorem rank_two_reference (S : OMinimal) (J : Set ℝ) (𝓕 : Set (Set ℝ))
    (h𝓕 : IsTimeFilter J 𝓕) (x : ℝ → Point 6) (hx : ∀ t ∈ J, ‖x t‖ < 1)
    (U : Set (Point 3)) (_hU : S.DefSet U) (E : Set (Point 4)) (hE : E = domain U)
    (h : Point 3 → Point 3) (l : Point 3 → ℝ) (hpos : ∀ u ∈ U, 0 < l u)
    (hhb : Bornology.IsBounded (h '' U)) (hlb : Bornology.IsBounded (l '' U))
    (hh : S.DefMap U h) (hl : S.DefScalar U l) (p₁ : ℝ) (p : Point 2)
    (b v : ℝ → Point 3) (hb : MapsTo b J U)
    (he : ∀ t ∈ J, x t = concatenate (b t) (h (b t) + l (b t) • v t))
    (δ ρ : ℝ → ℝ) (hρ : ∀ t ∈ J, 0 ≤ ρ t) (q : ℝ → Point 4)
    (_hδ : ∀ t ∈ J, δ t = v t 0 - p₁)
    (hρeq : ∀ t ∈ J, ρ t = ‖perp (v t) - p‖)
    (hq : ∀ t ∈ J, q t = concatenate (b t) (singletonCoord (h (b t) 0 + l (b t) * v t 0)))
    (hd : HasLimit 𝓕 J δ 0) (_hpd : {t ∈ J | 0 < δ t} ∈ 𝓕) (ho : LittleO 𝓕 J ρ δ)
    (hwall : ∀ D : Set (Point 4), IsWall S D → ∃ c : ℝ, 0 < c ∧
      {t ∈ J | c * l (b t) * δ t ≤ Metric.infDist (q t) D} ∈ 𝓕) :
    ∃ (γ : Point 4 → Point 6) (ξ : ℝ → ℝ),
      Bornology.IsBounded (γ '' E) ∧ InjOn γ E ∧ S.DefMap E γ ∧
      (∀ t ∈ J, 0 ≤ ξ t) ∧ MapsTo q J E ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ E, ∀ b ∈ E, dist a b ≤ C * dist (γ a) (γ b)) ∧
      (∀ t ∈ J, ‖x t - γ (q t)‖ = ξ t) ∧ HasLimit 𝓕 J ξ 0 ∧ Clearance S 𝓕 J q ξ := by
  subst E
  let r := fun t ↦ l (b t)
  let ξ := fun t ↦ r t * ρ t
  have hr (t : ℝ) (ht : t ∈ J) : 0 < r t := hpos _ (hb ht)
  have hξ (t : ℝ) (ht : t ∈ J) : 0 ≤ ξ t := mul_nonneg (hr t ht).le (hρ t ht)
  -- π is a left inverse for γ, and is 1-Lipschitz.
  have hπ (z : Point 4) : fstCoord 4 2 (gamma h l p z) = z := fstCoord_concat _ _
  have hi : InjOn (gamma h l p) (domain U) := by
    intro a _ b _ hab
    rw [← hπ a, hab, hπ]
  have hinv (a b : Point 4) : dist a b ≤ 1 * dist (gamma h l p a) (gamma h l p b) := by
    simpa only [hπ, one_mul] using projection (gamma h l p a) (gamma h l p b)
  -- Equations eq:fourth-coordinate and eq:fourth-remainder.
  have hrem (t : ℝ) (ht : t ∈ J) :=
    remainder (h := h) (l := l) p (hb ht) (hx t ht) (he t ht) (hq t ht)
  refine ⟨gamma h l p, ξ, gamma_bounded hhb hlb p, hi, gamma_def S hh hl p, hξ,
    fun t ht ↦ (hrem t ht).1, ⟨1,one_pos.le,fun a _ b _ ↦ hinv a b⟩, ?_, ?_, ?_⟩
  -- First prove the limit, then clearance, and finally the error equality.
  case refine_2 =>
    obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp hlb
    refine vanishing h𝓕 hr hρ ho hd K ?_
    intro t ht
    exact (le_abs_self _).trans (hK _ (mem_image_of_mem l (hb ht)))
  case refine_3 =>
    intro D hD ε hε
    obtain ⟨c,hc,hs⟩ := hwall D hD
    have hT := small h𝓕 hr ho (ε * c) (mul_pos hε hc)
    refine h𝓕.upward (h𝓕.inter hs hT) ?_ (fun _ ht ↦ ht.1)
    rintro t ⟨⟨ht,hs'⟩,_,ht'⟩
    refine ⟨ht,ht'.trans_le ?_⟩
    calc
      ε * c * r t * δ t = ε * (c * l (b t) * δ t) := by unfold r; ring
      _ ≤ ε * Metric.infDist (q t) D := mul_le_mul_of_nonneg_left hs' hε.le
  intro t ht
  rw [(hrem t ht).2]
  apply (sq_eq_sq₀ (norm_nonneg _) (hξ t ht)).mp
  rw [norm_cat, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, norm_smul]
  change (‖r t‖ * _) ^ 2 = (r t * ρ t)^2
  rw [Real.norm_of_nonneg (hr t ht).le, hρeq t ht]

#print axioms base
#print axioms perp
#print axioms domain
#print axioms gamma
#print axioms affine
#print axioms checkGraph
#print axioms checkGraph_def
#print axioms checkGraph_iff
#print axioms gamma_def
#print axioms norm_cat
#print axioms cat_sub
#print axioms norm_first
#print axioms norm_perp
#print axioms gamma_bounded
#print axioms projection
#print axioms remainder
#print axioms small
#print axioms vanishing
#print axioms rank_two_reference

end DefinableGradient.Fourth
