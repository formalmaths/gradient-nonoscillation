module

public import DefinableGradient.WorkOrderPolynomial

/-! # Definability of the positive quotient and vertical derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable {m b k n : ℕ} {S : OMinimal} {D : Set (Point m)}

open Choice EnergyBands

/-- Theorem 3.32 (nri:tilted:order, eq:work-kernel).
The positive quotient is uniquely characterized by its sign and
the squared equation, so no definability of an integral is needed. -/
theorem quotient_def (hm : 0 < m) {g h : Point m → ℝ}
    (hg : S.DefScalar D g) (hh : S.DefScalar D (fun x ↦ h x ^ 2))
    (hp : ∀ x ∈ D, 0 < g x ∧ 0 < h x) :
    S.DefScalar D (fun x ↦ g x / h x) := by
  let x := fstCoord m 1
  let t := fun z ↦ last m 1 z 0
  have ht : Test S (fun z ↦ ∃ u v : ℝ, (x z ∈ D ∧ u = g (x z)) ∧
      (x z ∈ D ∧ v = h (x z) ^ 2) ∧ 0 ≤ t z ∧ t z ^ 2 * v = u ^ 2) := by
    apply exists_real (Nat.succ_pos _)
    apply exists_real (Nat.succ_pos _)
    have hx := ((first m 1).lift 1).lift 1
    have hr := ((second m 1 0).lift 1).lift 1
    have hu := (second (m+1) 1 0).lift 1
    have hv := second (m+1+1) 1 0
    exact (scalar hg (Nat.succ_pos _) hm hx hu).conj
      ((scalar hh (Nat.succ_pos _) hm hx hv).conj
      (((Formula.const 0).le hr S).conj ((hr.sq.mul hv).eq hu.sq S)))
  apply scalar_of_test
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨_,_,⟨hx,rfl⟩,⟨_,rfl⟩,hn,he⟩
    obtain ⟨ha,hb⟩ := hp _ hx
    rw [← mul_pow] at he
    exact ⟨hx,(eq_div_iff hb.ne').mpr
      ((sq_eq_sq₀ (mul_nonneg hn hb.le) ha.le).mp he)⟩
  · rintro ⟨hx,he⟩
    obtain ⟨ha,hb⟩ := hp _ hx
    exact ⟨_,_,⟨hx,rfl⟩,⟨hx,rfl⟩,(div_pos ha hb).le.trans he.ge,by
      rw [← mul_pow,(eq_div_iff hb.ne').mp he]⟩

/-- Theorem 3.32 (nri:tilted:order, eq:work-kernel).
Definability of the numerator on the original open band. -/
theorem numerator_def {V : Set (Point m)} {e : Point m × ℝ → ℝ}
    (ho : IsOpen V) (he : ContDiffOn ℝ 2 e (V ×ˢ Ioo 0 1))
    (hd : Cap.DefGraph S (V ×ˢ Ioo 0 1) (singletonCoord ∘ e)) :
    S.DefScalar (Cap.pair '' (V ×ˢ Ioo (0 : ℝ) 1))
      (fun z ↦ deriv (fun t ↦ e ((readPair z).1, t)) (readPair z).2) := by
  let D := V ×ˢ Ioo (0 : ℝ) 1
  let Q := Cap.pair '' D
  have hQ : Q = readPair ⁻¹' D := by
    ext z
    exact ⟨by rintro ⟨w,hw,rfl⟩; simpa only [mem_preimage,read_pair] using hw,
      fun h ↦ ⟨_,h,pair_read z⟩⟩
  have hc : ContDiff ℝ 1 (readPair (m := m)) := by
    have hl : ContDiff ℝ 1 (last m 1) := (unpack m 1).contDiff.snd
    exact (unpack m 1).contDiff.fst.prodMk (contDiff_euclidean.mp hl 0)
  have hop : IsOpen Q := hQ ▸ (ho.prod isOpen_Ioo).preimage hc.continuous
  have hf : ContDiffOn ℝ 1 (e ∘ readPair) Q :=
    (he.of_le (by norm_num)).comp hc.contDiffOn (fun _ h ↦ (show _ ∈ readPair ⁻¹' D by rwa [← hQ]))
  have hg : S.DefScalar Q (e ∘ readPair) := graph_iff.mp hd
  have hu := Unary.direction_def hop hg hf (concatenate (0 : Point m) (singletonCoord 1))
  unfold DefScalar DefMap at hu ⊢
  refine Eq.mp (congrArg S.DefSet (image_congr ?_)) hu
  rintro _ ⟨⟨y,t⟩,ht,rfl⟩
  have hx := (hf.contDiffAt (hop.mem_nhds (mem_image_of_mem Cap.pair ht))).differentiableAt
    one_ne_zero
  have hd' := Unary.vertical_direction (z := y) (s := t) hx
  have h (v : ℝ) : (e ∘ readPair) (concatenate y (singletonCoord v)) = e (y,v) :=
    congrArg e (read_pair (y,v))
  simp only [h] at hd'
  simp only [Function.comp_apply,Cap.pair,hd',fstCoord_concat,last_concat,readPair]
  rfl

#print axioms quotient_def
#print axioms numerator_def

end DefinableGradient.Levels.WorkOrder
