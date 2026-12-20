module

public import DefinableGradient.GraphChart
public import DefinableGradient.FrameTest

/-! # Definability of the specified inverse branch in Lemma 2.45 -/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator

namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal

variable {𝓢 : OMinimal} {m : ℕ} {p k : ℕ+} {H : ℝ}
  {δ : Point m → ℝ} {U : Set (Point m)} {h : Point m → Point k}
  {N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ}
  {P : Point m → Point (m + k.val)} {S : Point m → Mat (m + k.val)}
  {Φ : Point m × Point k → Point (m + k.val)}
  {V : Set (Point (m + k.val))} {Y : Point (m + k.val) → Point m × Point k}

namespace InverseGraph
variable {d n : ℕ}

/-- Lemma 2.45 (nri:s2:inverse), graph substitution also covers a zero-dimensional base. -/
theorem map_test (hk : 0 < d) (hn : 0 < n) {f : Point m → Point n} (hf : 𝓢.DefMap U f)
    {u : Point d → Point m} {v : Point d → Point n} (hu : Tuple u) (hv : Tuple v) :
    Test 𝓢 (fun t ↦ u t ∈ U ∧ v t = f (u t)) := by
  apply iff_test ((hu.cat hv).mem hk (Nat.add_pos_right _ hn) hf)
  intro t
  constructor
  · rintro ⟨x, hx, he⟩
    have h₁ := congrArg (fstCoord m n) he
    have h₂ := congrArg (last m n) he
    simp only [fstCoord_concat] at h₁
    simp only [last_concat] at h₂
    subst x
    exact ⟨hx, h₂.symm⟩
  · exact fun h ↦ ⟨u t, h.1, by rw [h.2]⟩

/-- Lemma 2.45 (nri:s2:inverse), norm comparison without a sign assumption on the radius. -/
theorem norm_lt_test {r : Point d → ℝ} {v : Point d → Point n}
    (hr : Term r) (hv : Tuple v) (T : OMinimal) :
    Test T (fun t ↦ ‖v t‖ < r t) := by
  apply iff_test (((Formula.const 0).lt hr T).conj (hv.sq.lt hr.sq T))
  intro t
  exact ⟨fun h ↦ (sq_lt_sq₀ (norm_nonneg _) h.1.le).mp h.2, fun h ↦
    ⟨(norm_nonneg _).trans_lt h, (sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h.le)).mpr h⟩⟩

/-- Lemma 2.45 (nri:s2:inverse), inequalities using multiples of δ. -/
theorem width_test (hd : 𝓢.DefScalar univ δ) (hU : U = {u | 0 < δ u}) (c : ℝ)
    (hk : 0 < d) {u : Point d → Point m} {v : Point d → Point n}
    (hu : Tuple u) (hv : Tuple v) :
    Test 𝓢 (fun t ↦ u t ∈ U ∧ ‖v t‖ < c * δ (u t)) := by
  have ht : Test 𝓢 (fun t ↦ ∃ s : ℝ, (u t ∈ univ ∧ singletonCoord s =
      (singletonCoord ∘ δ) (u t)) ∧ 0 < s ∧ ‖v t‖ < c * s) := by
    apply exists_real hk
    have hs := second d 1 0
    exact (map_test (Nat.succ_pos _) one_pos hd (hu.lift 1) hs.single).conj
      (((Formula.const 0).lt hs 𝓢).conj (norm_lt_test ((Formula.const c).mul hs) (hv.lift 1) 𝓢))
  apply iff_test ht
  intro t
  rw [hU]
  constructor
  · rintro ⟨s, ⟨_, he⟩, hp, hlt⟩
    have he' : s = δ (u t) := congrArg (fun x : Point 1 ↦ x 0) he
    subst s
    exact ⟨hp, hlt⟩
  · exact fun h ↦ ⟨δ (u t), ⟨mem_univ _, rfl⟩, h.1, h.2⟩

/-- Lemma 2.45 (nri:s2:inverse), definability of the tube in block coordinates. -/
theorem tube_test (hd : 𝓢.DefScalar univ δ) (hU : U = {u | 0 < δ u}) (τ : ℝ)
    (hh : 𝓢.DefMap U h) (hk : 0 < d) {u : Point d → Point m} {y : Point d → Point k}
    (hu : Tuple u) (hy : Tuple y) :
    Test 𝓢 (fun t ↦ u t ∈ U ∧ ‖y t - h (u t)‖ < τ * δ (u t)) := by
  have ht : Test 𝓢 (fun t ↦ ∃ v : Point k, (u t ∈ U ∧ v = h (u t)) ∧
      u t ∈ U ∧ ‖y t - v‖ < τ * δ (u t)) := by
    apply exists_point hk k.pos
    have hl := Nat.add_pos_left hk k.val
    exact (map_test hl k.pos hh (hu.lift k.val) (second _ _)).conj
      (width_test hd hU τ hl (hu.lift _) ((hy.lift k.val).sub (second d k.val)))
  apply iff_test ht
  intro t
  exact ⟨fun ⟨_, ⟨_, rfl⟩, h'⟩ ↦ h', fun h' ↦ ⟨_, ⟨h'.1, rfl⟩, h'⟩⟩

/-- Lemma 2.45 (nri:s2:inverse), definability of the chart equation on its domain. -/
theorem field_test (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ) (hk : 0 < d)
    {u : Point d → Point m} {v : Point d → Point k} {z : Point d → Point (m + k.val)}
    (hu : Tuple u) (hv : Tuple v) (hz : Tuple z) :
    Test 𝓢 (fun t ↦ u t ∈ U ∧ Φ (u t, v t) = z t) := by
  let n := m + k.val
  let j := n * k.val
  have hj : 0 < j := Nat.mul_pos (Nat.add_pos_right _ k.pos) k.pos
  have ht : Test 𝓢 (fun t ↦ ∃ a : Point k, (u t ∈ U ∧ a = h (u t)) ∧
      ∃ w : Point j, (u t ∈ U ∧ w = (flatten ∘ N) (u t)) ∧
        concatenate (u t) a = z t - Matrix.toEuclideanLin (unflat n k.val w) (v t)) := by
    apply exists_point hk k.pos
    have hk' := Nat.add_pos_left hk k.val
    have ha := second d k.val
    apply (map_test hk' k.pos hb.definableH (hu.lift k.val) ha).conj
    apply exists_point hk' hj
    have hw := second (d + k.val) j
    have hu' := (hu.lift k.val).lift j
    apply (map_test (Nat.add_pos_left hk' j) hj hb.definableN hu' hw).conj
    exact (hu'.cat (ha.lift j)).eq (((hz.lift k.val).lift j).sub
      (action_terms (a := n) (b := k.val) hw ((hv.lift k.val).lift j))) 𝓢
  apply iff_test ht
  intro t
  constructor
  · rintro ⟨_, ⟨hu', rfl⟩, _, ⟨_, rfl⟩, he⟩
    rw [Function.comp_apply, unflat_flatten, eq_sub_iff_add_eq] at he
    exact ⟨hu', by rw [hb.chart _ hu', hb.graph _ hu']; exact he⟩
  · rintro ⟨hu', he⟩
    refine ⟨_, ⟨hu', rfl⟩, _, ⟨hu', rfl⟩, ?_⟩
    rw [Function.comp_apply, unflat_flatten, eq_sub_iff_add_eq]
    rwa [hb.chart _ hu', hb.graph _ hu'] at he

/-- Lemma 2.45 (nri:s2:inverse), recover the two components of a point. -/
theorem joint_injective : Function.Injective (@joint m n) := by
  rintro ⟨u, v⟩ ⟨x, y⟩ he
  change concatenate u v = concatenate x y at he
  apply Prod.ext
  · simpa only [fstCoord_concat] using congrArg (fstCoord m n) he
  · simpa only [last_concat] using congrArg (last m n) he

/-- Lemma 2.45 (nri:s2:inverse), the tube and the branch give exactly the graph. -/
theorem branch_iff (a τ : ℝ) (hV : V = joint ''
    {p : Point m × Point k | p.1 ∈ U ∧ ‖p.2 - h p.1‖ < τ * δ p.1})
    (hY : ∀ u ∈ U, ∀ y : Point k, concatenate u y ∈ V → ∀ q : Point m × Point k,
      Y (concatenate u y) = q ↔ q.1 ∈ U ∧ ‖joint q - concatenate u (0 : Point k)‖ <
        a * δ u ∧ Φ q = concatenate u y)
    (u : Point m) (y : Point k) (b : Point m) (v : Point k) :
    (u ∈ U ∧ ‖y - h u‖ < τ * δ u) ∧
    (u ∈ U ∧ ‖concatenate b v - concatenate u (0 : Point k)‖ < a * δ u) ∧
    (b ∈ U ∧ Φ (b, v) = concatenate u y) ↔
    concatenate u y ∈ V ∧ concatenate b v = joint (Y (concatenate u y)) := by
  have mem : concatenate u y ∈ V ↔ u ∈ U ∧ ‖y - h u‖ < τ * δ u := by
    rw [hV]
    constructor
    · rintro ⟨q, hq, he⟩
      have he' : q = (u, y) := joint_injective he
      subst q
      exact hq
    · exact fun ht ↦ ⟨(u, y), ht, rfl⟩
  constructor
  · rintro ⟨ht, ⟨_, hw⟩, hb, he⟩
    have hz := mem.mpr ht
    exact ⟨hz, congrArg joint ((hY u ht.1 y hz (b, v)).mpr ⟨hb, hw, he⟩).symm⟩
  · rintro ⟨hz, he⟩
    have ht := mem.mp hz
    obtain ⟨hb, hw, hf⟩ := (hY u ht.1 y hz (b, v)).mp (joint_injective he.symm)
    exact ⟨ht, ⟨ht.1, hw⟩, hb, hf⟩

end InverseGraph
open InverseGraph

/-- Lemma 2.45 (nri:s2:inverse), eq:chart:branch. Once the branch is singled out
by the strict radius and chart equation, its graph is definable. -/
theorem ChartBounds.inverse_def (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (hd : 𝓢.DefScalar univ δ) (hU : U = {u | 0 < δ u}) (a τ : ℝ)
    (hV : V = joint '' {p : Point m × Point k | p.1 ∈ U ∧ ‖p.2 - h p.1‖ < τ * δ p.1})
    (hY : ∀ u ∈ U, ∀ y : Point k, concatenate u y ∈ V → ∀ q : Point m × Point k,
      Y (concatenate u y) = q ↔ q.1 ∈ U ∧ ‖joint q - concatenate u (0 : Point k)‖ <
        a * δ u ∧ Φ q = concatenate u y) : 𝓢.DefMap V (joint ∘ Y) := by
  let n := m + k.val
  let z := fstCoord n n
  let q := last n n
  let u := fun t ↦ fstCoord m k.val (z t)
  let y := fun t ↦ last m k.val (z t)
  let b := fun t ↦ fstCoord m k.val (q t)
  let v := fun t ↦ last m k.val (q t)
  have hk : 0 < n + n := Nat.add_pos_left (Nat.add_pos_right _ k.pos) _
  have hu : Tuple u := fun i ↦ first n n (i.castAdd k.val)
  have hy : Tuple y := fun i ↦ first n n (i.natAdd m)
  have hb' : Tuple b := fun i ↦ second n n (i.castAdd k.val)
  have hv' : Tuple v := fun i ↦ second n n (i.natAdd m)
  have zero : Tuple (fun _ : Point (n + n) ↦ (0 : Point k)) := fun _ ↦ Formula.const 0
  have ht := tube_test hd hU τ hb.definableH hk hu hy
  have hw := width_test hd hU a hk hu ((second n n).sub (hu.cat zero))
  have hf := field_test hb hk hb' hv' (first n n)
  apply map_of_test
  apply iff_test (ht.conj (hw.conj hf))
  intro t
  have hz : concatenate (u t) (y t) = z t := split_coords _
  have hq : concatenate (b t) (v t) = q t := split_coords _
  have he := branch_iff a τ hV hY (u t) (y t) (b t) (v t)
  rw [hz, hq] at he
  exact he

#print axioms InverseGraph.map_test
#print axioms InverseGraph.norm_lt_test
#print axioms InverseGraph.width_test
#print axioms InverseGraph.tube_test
#print axioms InverseGraph.field_test
#print axioms InverseGraph.joint_injective
#print axioms InverseGraph.branch_iff
#print axioms ChartBounds.inverse_def

end DefinableGradient.NormalChart
