module

public import DefinableGradient.ReturnCentralGraphUpsilon

/-! # The definable simultaneous smallness tests -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Central
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WithLp
variable {S : OMinimal} {m k : ℕ} {P D : Set (Point m × ℝ)} {ρ γ : ℝ}
  {H χ : (Point m × ℝ) × ℝ → ℝ} {e μ : Point m × ℝ → ℝ}
  {E U : Set (Point m)} {a : Point m → ℝ} {σ : Point m × ℝ → Point k}
local notation "A₀" => rootDomain P D ρ H e
local notation "T₀" => (Ioo (0 : ℝ) ρ)

/-- Lemma 6.4 (nri:central, eq:central-tests). The joint comparison
max(a μ, |π|) ≤ γ λ is a polynomial test on the four scalar graphs. -/
theorem simultaneous_def {d : ℕ} {Q : Set (Point d)} (hd : 0 < d)
    {b u p l : Point d → ℝ} (hb : S.DefScalar Q b) (hu : S.DefScalar Q u)
    (hp : S.DefScalar Q p) (hl : S.DefScalar Q l) (γ : ℝ) :
    S.DefSet {x ∈ Q | max (b x * u x) |p x| ≤ γ * l x} := by
  have h : Test S (fun x ↦ ∃ v : Point 4, (x ∈ Q ∧ v 0 = b x) ∧
      (x ∈ Q ∧ v 1 = u x) ∧ (x ∈ Q ∧ v 2 = p x) ∧ (x ∈ Q ∧ v 3 = l x) ∧
      v 0 * v 1 ≤ γ * v 3 ∧ 0 - γ * v 3 ≤ v 2 ∧ v 2 ≤ γ * v 3) := by
    apply exists_point hd (by decide)
    have hn := Nat.add_pos_left hd 4
    have x := first d 4
    have v := second d 4
    have t := (Formula.const γ).mul (v 3)
    exact (scalar hb hn hd x (v 0)).conj ((scalar hu hn hd x (v 1)).conj
      ((scalar hp hn hd x (v 2)).conj ((scalar hl hn hd x (v 3)).conj
        ((((v 0).mul (v 1)).le t S).conj
          ((((Formula.const 0).sub t).le (v 2) S).conj ((v 2).le t S))))))
  apply iff_test (Q := fun x ↦ x ∈ Q ∧ max (b x * u x) |p x| ≤ γ * l x) h
  intro x
  simp only [zero_sub,max_le_iff,abs_le]
  constructor
  · rintro ⟨v,⟨hx,hb⟩,⟨_,hu⟩,⟨_,hp⟩,⟨_,hl⟩,hc⟩
    exact ⟨hx,by rwa [hb,hu,hp,hl] at hc⟩
  · rintro ⟨hx,hc⟩
    exact ⟨toLp 2 ![b x,u x,p x,l x],⟨hx,rfl⟩,⟨hx,rfl⟩,⟨hx,rfl⟩,⟨hx,rfl⟩,hc⟩

/-- Lemma 6.4 (nri:central, eq:central-tests). Substitute the root into
the two height partials, pull back a and μ on their respective coordinates,
and impose both inequalities on precisely the root domain. -/
theorem testDomain_def (hm : 0 < m) (hs : D ⊆ E ×ˢ Ioo 0 1) (hu : E ⊆ U)
    (ha : S.DefScalar U a) (hμ : Cap.DefGraph S D (singletonCoord ∘ μ))
    (hP : IsOpen P) (hH : ContDiffOn ℝ 2 H (P ×ˢ T₀))
    (hd : DefHeight S (P ×ˢ T₀) (singletonCoord ∘ H))
    (hχ : DefHeight S A₀ (singletonCoord ∘ χ)) (ht : MapsTo χ A₀ T₀) (γ : ℝ) :
    S.DefSet ((fun z ↦ concatenate z.1 z.2) ''
      (regroup m ⁻¹' testDomain a μ γ A₀ H χ)) := by
  rw [regroup_set]
  let T := tripleSplit m
  let Q := T.symm '' A₀
  have hQ : S.DefSet Q := S.domain (height_iff.mp hχ)
  let y := fun x ↦ (T x).1.1
  have hy : S.DefMap Q y := by
    let l := m+1+1
    have hn := Nat.add_pos_left (Nat.succ_pos (m+1)) m
    have ht : Tuple (fun x ↦ y (fstCoord l m x)) :=
      fun i ↦ first l m ((i.castAdd 1).castAdd 1)
    apply map_of_test
    exact ((first _ _).mem hn (Nat.succ_pos _) hQ).conj ((second _ _).eq ht S)
  have hU : MapsTo y Q U := by
    rintro _ ⟨z,hz,rfl⟩
    simp only [y,T.apply_symm_apply]
    exact hu (hs hz.2.1).1
  have hb : S.DefScalar Q (a ∘ y) := RankAux.compose_def hm hy ha hU
  obtain ⟨hp,hl⟩ := height_partials hP hH hd
  have hx (z) (hz : z ∈ A₀) : (z.1,χ z) ∈ P ×ˢ T₀ := ⟨hz.1,ht hz⟩
  have h₁ := height_subst hχ hp hx
  have h₂ := height_subst hχ hl hx
  have h₃ := pull_label hχ hμ (fun _ hz ↦ hz.2.1)
  have h := simultaneous_def (Nat.succ_pos _) hb
    (u := fun x ↦ μ (y x,(T x).2)) (height_iff.mp h₃)
    (p := fun x ↦ deriv (fun r ↦ H ((y x,r),χ (T x))) (T x).1.2) (height_iff.mp h₁)
    (l := fun x ↦ deriv (fun t ↦ H ((T x).1,t)) (χ (T x))) (height_iff.mp h₂) γ
  refine Eq.mp (congrArg S.DefSet (Set.ext fun x ↦ ?_)) h
  have he (V) : x ∈ T.symm '' V ↔ T x ∈ V := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      rwa [T.apply_symm_apply]
    exact fun hx ↦ ⟨T x,hx,T.symm_apply_apply x⟩
  rw [he (testDomain a μ γ A₀ H χ)]
  exact and_congr_left' (he A₀)

#print axioms simultaneous_def
#print axioms testDomain_def

end DefinableGradient.Return.Central
