module

public import DefinableGradient.BandCellsFiber

/-! # An endpoint test using only the open interval -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {p m k n : ℕ+} {L : Set (Point p × Point m × ℝ)}
  {f : Point p × Point m × ℝ → Point n} {b : Point p × Point m × ℝ → Point k}

/-- Lemma 3.24 (lem:band-cells, eq:parameter-increments), test the
coordinate vector of b and a ball condition inside L. -/
theorem ball_test (hkn : k.val ≤ n.val)
    (hf : S.DefSet ((fun z ↦ concatenate (external z) (f z)) '' L))
    (hb : ∀ z ∈ L, ∀ i, b z i = f z (Fin.castLE hkn i))
    {d : ℕ} {t : Point d → Point p} {y : Point d → Point m} {x r : Point d → ℝ}
    {z : Point d → Point k} (hd : 0 < d) (ht : Tuple t) (hy : Tuple y)
    (hx : Term x) (hr : Term r) (hz : Tuple z) :
    Test S (fun i ↦ (t i, y i, x i) ∈ L ∧ dist (b (t i, y i, x i)) (z i) < r i) := by
  have h : Test S (fun i ↦ ∃ v : Point k, (∀ j : Fin k,
      (t i,y i,x i) ∈ L ∧ v j = b (t i,y i,x i) j) ∧
      0 < r i ∧ ‖v - z i‖ ^ 2 < (r i)^2) := by
    apply exists_point hd k.pos
    exact (Test.all _ fun j ↦ coord_test hkn hf hb j (Nat.add_pos_right _ k.pos)
      (ht.lift _) (hy.lift _) (hx.lift _) (second _ _ j)).conj
      (((Formula.const 0).lt (hr.lift _) S).conj
        (((second d k.val).sub (hz.lift _)).sq.lt (hr.lift _).sq S))
  apply iff_test h
  intro i
  constructor
  · rintro ⟨v,hv,hp,he⟩
    have h' : v = b (t i,y i,x i) := PiLp.ext fun j ↦ (hv j).2
    rw [h'] at he
    exact ⟨(hv ⟨0,k.pos⟩).1,by rw [dist_eq_norm]; exact (sq_lt_sq₀ (norm_nonneg _) hp.le).mp he⟩
  · rintro ⟨hi,he⟩
    have hp := dist_nonneg.trans_lt he
    rw [dist_eq_norm] at he
    exact ⟨_,fun _ ↦ ⟨hi,rfl⟩,hp,(sq_lt_sq₀ (norm_nonneg _) hp.le).mpr he⟩

/-- Lemma 3.24 (lem:band-cells, eq:parameter-increments), a limit
at either endpoint, using only values of b on the open band. -/
def traceAt (L : Set (Point p × Point m × ℝ)) (b : Point p × Point m × ℝ → Point k)
    (t : Point p) (y : Point m) (a c w : ℝ) (z : Point k) : Prop :=
  ∀ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : ℝ,
    x ∈ Ioo a c ∧ x - w ∈ Ioo (-δ) δ →
      (t,y,x) ∈ L ∧ dist (b (t,y,x)) z < r

/-- Lemma 3.24 (lem:band-cells, eq:parameter-increments), equivalence
of the test with convergence within the interval. -/
theorem trace_iff {t : Point p} {y : Point m} {a c : ℝ}
    (h : ∀ x ∈ Ioo a c, (t, y, x) ∈ L) (w : ℝ) (z : Point k) :
    traceAt L b t y a c w z ↔
      Tendsto (fun x ↦ b (t, y, x)) (𝓝[Ioo a c] w) (𝓝 z) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro hl r hr
    obtain ⟨δ,hδ,he⟩ := hl r hr
    refine ⟨δ,hδ,fun x hx hd ↦ (he x ⟨hx,?_⟩).2⟩
    rwa [Real.dist_eq,abs_lt] at hd
  · intro hl r hr
    obtain ⟨δ,hδ,he⟩ := hl r hr
    refine ⟨δ,hδ,fun x hx ↦ ⟨h x hx.1,he hx.1 ?_⟩⟩
    rw [Real.dist_eq,abs_lt]
    exact hx.2

#print axioms ball_test
#print axioms traceAt
#print axioms trace_iff

end DefinableGradient.Levels.BandCells
