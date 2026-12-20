module

public import DefinableGradient.Coercive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recovering the vectors from the band compactification -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Bands

variable {n m : ℕ}

/-- Lemma 5.6 (lem:cap-limits), exact squared norm. -/
theorem compact_sq (v : Point n) :
    ‖compactify v‖ ^ 2 = ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) := by
  rw [compactify, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt (by positivity), div_eq_mul_inv, mul_comm]

/-- Lemma 5.6 (lem:cap-limits), image inside the open unit ball. -/
theorem compact_lt (v : Point n) : ‖compactify v‖ < 1 := by
  have hs : ‖compactify v‖ ^ 2 < 1 := by
    rw [compact_sq, div_lt_iff₀ (by positivity)]
    linarith
  nlinarith

/-- Lemma 5.6 (lem:cap-limits), inverse of radial compactification. -/
theorem decode_compactify (v : Point n) : decode (compactify v) = v := by
  rw [decode, ite_eq_left (compact_lt v), compact_sq]
  have he : 1 - ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) = (1 + ‖v‖ ^ 2)⁻¹ := by
    field_simp
    ring
  rw [he, Real.sqrt_inv, inv_inv, compactify, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

/-- Lemma 5.6 (lem:cap-limits), extract both finite-dimensional blocks. -/
theorem recover_pair {α : Type*} {l : Filter α} {f : α → Point n} {g : α → Point m}
    {v : Point n} {w : Point m}
    (h : Tendsto (fun t ↦ concatenate (f t) (g t)) l (𝓝 (concatenate v w))) :
    Tendsto f l (𝓝 v) ∧ Tendsto g l (𝓝 w) := by
  let P : Point (n + m) → Point n := fun x ↦ toLp 2 (fun i : Fin n ↦ x (i.castAdd m))
  let Q : Point (n + m) → Point m := fun x ↦ toLp 2 (fun i : Fin m ↦ x (i.natAdd n))
  have hP : Continuous P := by unfold P; fun_prop
  have hQ : Continuous Q := by unfold Q; fun_prop
  have eP (x : Point n) (y : Point m) : P (concatenate x y) = x := by
    ext i
    exact Fin.append_left _ _ i
  have eQ (x : Point n) (y : Point m) : Q (concatenate x y) = y := by
    ext i
    exact Fin.append_right _ _ i
  constructor
  · simpa only [Function.comp_def, eP] using (hP.tendsto _).comp h
  · simpa only [Function.comp_def, eQ] using (hQ.tendsto _).comp h

variable (B : Band) {y : Point (B.C.m + 1)} (hy : y ∈ B.O)
  {r : ℝ} (hr : r ∈ ({0, B.radius} : Set ℝ))

include hy hr

/-- Lemma 5.6 (lem:cap-limits), the endpoint belongs to the closed ball. -/
theorem recover_bound : ‖B.hEnd r y‖ ≤ 1 := by
  have : (𝓝[B.O ×ˢ Ioo 0 B.radius] (y,r)).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_prod_eq, closure_Ioo B.size.1.ne]
    refine ⟨subset_closure hy, ?_⟩
    rcases hr with h | h
    · exact h.symm ▸ left_mem_Icc.mpr B.size.1.le
    · exact (mem_singleton_iff.mp h).symm ▸ right_mem_Icc.mpr B.size.1.le
  apply le_of_tendsto (B.limits y hy r hr).1.snd_nhds.snd_nhds.norm
  filter_upwards [self_mem_nhdsWithin] with t ht
  change ‖B.h t‖ ≤ 1
  rw [(B.selected t ht).2.2]
  exact (compact_lt _).le

/-- Lemma 5.6 (lem:cap-limits), norm one forces the cost to diverge. -/
theorem recover_infinite (hn : ‖B.hEnd r y‖ = 1) :
    Tendsto B.M (𝓝[B.O ×ˢ Ioo 0 B.radius] (y,r)) atTop := by
  have hlim := (B.limits y hy r hr).1.snd_nhds.snd_nhds.norm.pow 2
  apply tendsto_atTop.2
  intro b
  have hd := hlim.sub ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub hlim).const_mul (B.C.H * b))
  have he := hd.eventually_const_lt (u := 0) (by simp [hn])
  filter_upwards [self_mem_nhdsWithin, he] with t ht ht'
  let v := concatenate (B.V t) (B.P t)
  change 0 < ‖B.h t‖ ^ 2 - B.C.H * b * (1 - ‖B.h t‖ ^ 2) at ht'
  rw [(B.selected t ht).2.2, compact_sq] at ht'
  have hs : B.C.H * b < ‖v‖ ^ 2 := by
    change 0 < ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) - B.C.H * b * (1 - ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2)) at ht'
    field_simp at ht'
    linarith
  exact (le_of_mul_le_mul_left (hs.le.trans (band_coercive B t ht))
    (lt_of_lt_of_le zero_lt_one B.C.bounds.1))

/-- Lemma 5.6 (lem:cap-limits), continuity of the inverse on the open ball
gives both joint limits, with no restriction to vertical approaches. -/
theorem recover_finite (hn : ‖B.hEnd r y‖ < 1) :
    Tendsto B.V (𝓝[B.O ×ˢ Ioo 0 B.radius] (y,r)) (𝓝 (B.vEnd r y)) ∧
    Tendsto B.P (𝓝[B.O ×ˢ Ioo 0 B.radius] (y,r)) (𝓝 (B.pEnd r y)) := by
  apply recover_pair
  rw [(B.trace r hr y hy).1, decode, ite_eq_left hn]
  have hlim := (B.limits y hy r hr).1.snd_nhds.snd_nhds
  have hpos : 0 < 1 - ‖B.hEnd r y‖ ^ 2 := by nlinarith [norm_nonneg (B.hEnd r y)]
  have hs := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hlim.norm.pow 2)).sqrt
  refine ((hs.inv₀ (Real.sqrt_pos.2 hpos).ne').smul hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (Real.sqrt (1 - ‖B.h t‖ ^ 2))⁻¹ • B.h t = concatenate (B.V t) (B.P t)
  rw [(B.selected t ht).2.2]
  simpa only [decode, ite_eq_left (compact_lt _)] using
    decode_compactify (concatenate (B.V t) (B.P t))

#print axioms compact_sq
#print axioms compact_lt
#print axioms decode_compactify
#print axioms recover_pair
#print axioms recover_bound
#print axioms recover_infinite
#print axioms recover_finite

end DefinableGradient.Bands
