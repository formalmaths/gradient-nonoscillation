module

public import DefinableGradient.Bands
public import DefinableGradient.Return
public import DefinableGradient.DiskEstimates
public import DefinableGradient.Visits

/-!
# Exclusion of a returning excursion

Statements from Section 6. Products with a final scalar are concatenated
using Cap.pair for graph tests. Indices of finite lists are zero-based.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient
namespace Return
open NormalChart Time

/-- Lemmas 6.1 (lem:return-legs) and 6.5 (lem:return-work), equations
eq:legs-grid and eq:return-grid with spacing 1/8192. -/
def WorkGrid {m : ℕ} (S : OMinimal) (W : Set (Point m)) (w : Point m × ℝ → ℝ)
    (l : ℕ+) (α : Point l) (h : Point m → Point l) : Prop :=
  let Δ : ℝ := 1 / 8192
  let first : Fin l := ⟨0,l.pos⟩
  let last : Fin l := ⟨l.val-1, Nat.sub_lt l.pos Nat.one_pos⟩
  ContinuousOn h W ∧ S.DefMap W h ∧
  (∀ i j : Fin l, i.val + 1 = j.val → α j - α i ∈ Icc 0 Δ) ∧
  ∀ y ∈ W, ∀ i : Fin l, ∀ r : ℝ, |w (y,h y i) - α i| ≤ Δ ∧
    α first - Δ ≤ w (y,r) ∧ w (y,r) ≤ α last + Δ

/-- Lemma 6.1 (lem:return-legs), Energy separation on the two legs of an excursion.
Four time variables witness nonemptiness of the prescribed set of tests. -/
def ReturnLegsStatement : Prop :=
  ∀ C : Excursions.Data, ∀ a ∈ C.accessed, ∀ A ∈ C.baseFamily, ∀ W ∈ C.baseFamily,
  IsOpen A → IsOpen W → ContDiffOn ℝ 3 a A →
  Recurrent C.J C.𝓓 (C.J \ C.cut a (1 / 16)) →
  ∀ G ∈ C.𝓓, G ⊆ C.𝓙 ∩ C.B ⁻¹' A →
  ∀ u : ℝ → ℝ, (∀ t ∈ G, 0 ≤ u t ∧ u t = (a (C.B t))⁻¹ * C.ρ t) →
  let L := G ∩ u ⁻¹' Icc 0 1
  let H := G ∩ u ⁻¹' Icc (3 / 8) 1
  ∀ c : ℝ → Point C.m, ContinuousOn c L → MapsTo c L W →
  ∀ w : Point C.m × ℝ → ℝ, ContinuousOn w (W ×ˢ univ) →
  Bornology.IsBounded (w '' (W ×ˢ univ)) → (∀ y ∈ W, Monotone (fun E ↦ w (y,E))) →
  let work := fun t ↦ w (c t,C.energy t)
  (∀ s ∈ L, ∀ t ∈ L, s ≤ t → Icc s t ⊆ L →
    work t - work s ≤ 1 / 512 - (16 : ℝ)⁻¹ * Metric.diam (u '' Icc s t)) →
  ∀ (l : ℕ+) (α : Point l) (h : Point C.m → Point l), WorkGrid C.S W w l α h →
  ∃ E₁ E₂ : Point C.m → ℝ, ContinuousOn E₁ W ∧ ContinuousOn E₂ W ∧
    C.S.DefScalar W E₁ ∧ C.S.DefScalar W E₂ ∧
    (∀ y ∈ W, E₁ y < E₂ y ∧ 1 / 256 ≤ w (y,E₂ y) - w (y,E₁ y)) ∧
    ∀ D ∈ C.𝓓, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ t₃ ∈ L, ∃ t₄ ∈ L,
      t₁ < t₂ ∧ t₂ ≤ t₃ ∧ t₃ < t₄ ∧ Icc t₁ t₄ ⊆ G ∩ u ⁻¹' Ici (1 / 8) ∧
      u t₁ = 1 / 4 ∧ u t₄ = 1 / 4 ∧ u t₂ = 1 ∧ u t₃ = 1 ∧
      Icc t₁ t₂ ∪ Icc t₃ t₄ ⊆ L ∧ Icc t₁ t₄ ⊆ D ∧
      (∀ s ∈ Icc t₁ t₂ ∩ H, C.energy s < E₁ (c s)) ∧
      (∀ s ∈ Icc t₃ t₄ ∩ H, E₂ (c s) < C.energy s)

/-- Lemma 6.2 (nri:legs), One component of the attained energies on both legs.
The signs on the two legs are written as opposite strict inequalities. -/
def BothLegsStatement : Prop :=
  ∀ D : Bands.CapData, ∀ O ∈ D.C.polarFamily, ∀ W ∈ D.C.baseFamily, IsOpen O → IsOpen W →
  ∀ (l : ℕ) (I : Fin l → Point (D.C.m + 1) → Set ℝ),
  (∀ i, ∀ y ∈ O, Convex ℝ (I i y) ∧ I i y ⊆ D.energies D.cap y) →
  (∀ i, DefProduct D.C.S {p : Point (D.C.m + 1) × ℝ | p.1 ∈ O ∧ p.2 ∈ I i p.1}) →
  let J := (D.C.positiveTimes ∩ D.C.Q ⁻¹' O) ∩ D.C.ω ⁻¹' D.cap
  (∀ B ⊆ J, Convex ℝ B → B.Nonempty → ∃ i, ∀ t ∈ B, D.C.energy t ∈ I i (D.C.Q t)) →
  let H := Icc (1 / 2 : ℝ) 1
  ∀ ζ : Point D.C.m × ℝ → Point (D.C.m + 1), MapsTo ζ (W ×ˢ H) D.C.polarDomain →
  Cap.DefGraph D.C.S (W ×ˢ H) ζ →
  ∀ E₁ E₂ : Point D.C.m → ℝ, ContinuousOn E₁ W → ContinuousOn E₂ W →
  D.C.S.DefScalar W E₁ → D.C.S.DefScalar W E₂ → (∀ y ∈ W, E₁ y < E₂ y) →
  ∀ L ⊆ D.C.positiveTimes, ∀ (c : ℝ → Point D.C.m) (R : ℝ → ℝ),
  ContinuousOn c L → MapsTo c L W → ContinuousOn R L → MapsTo R L (Icc 0 1) →
  (∀ t ∈ L, R t ∈ H → D.C.Q t = ζ (c t,R t)) →
  (∀ V ∈ D.C.baseFamily, (L ∩ c ⁻¹' V) ∪ (D.C.J \ L) ∈ D.C.𝓓) →
  (∀ G ∈ D.C.𝓓, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ t₃ ∈ L, ∃ t₄ ∈ L,
    t₁ < t₂ ∧ t₂ ≤ t₃ ∧ t₃ < t₄ ∧ Icc t₁ t₄ ⊆ G ∩ J ∧
    max (R t₁) (R t₄) < 1 / 2 ∧ R t₂ = 1 ∧ R t₃ = 1 ∧
    Icc t₁ t₂ ⊆ L ∧ Icc t₃ t₄ ⊆ L ∧
    (∀ s ∈ Icc t₁ t₂ ∩ R ⁻¹' H, D.C.energy s < E₁ (c s)) ∧
    (∀ s ∈ Icc t₃ t₄ ∩ R ⁻¹' H, E₂ (c s) < D.C.energy s)) →
  ∃ i, ∃ W' ∈ D.C.baseFamily, IsOpen W' ∧ W' ⊆ W ∧ ∀ y ∈ W', ∀ v ∈ H,
    ζ (y,v) ∈ O ∧ Icc (E₁ y) (E₂ y) ⊆ I i (ζ (y,v)) ∧ I i (ζ (y,v)) ⊆ D.energies D.cap (ζ (y,v))

#print axioms WorkGrid
#print axioms ReturnLegsStatement
#print axioms BothLegsStatement


/-- Lemmas 6.4 (nri:central), 6.5 (lem:return-work) and 6.6 (nri:height).
Graph test in the two base blocks and the final height coordinate. -/
def DefHeight {m q : ℕ} (S : OMinimal) (D : Set ((Point m × ℝ) × ℝ))
    (f : (Point m × ℝ) × ℝ → Point q) : Prop :=
  S.DefSet ((fun x ↦ concatenate (concatenate (Cap.pair x.1) (singletonCoord x.2)) (f x)) '' D)

/-- Lemma 6.4 (nri:central), row in the first m+1 coordinates. -/
def heightGradient {m : ℕ} (F : (Point m × ℝ) × ℝ → ℝ) (w : Point m × ℝ) (s : ℝ) :=
  concatenate (gradient (fun u ↦ F ((u,w.2),s)) w.1) (singletonCoord (deriv
    (fun t ↦ F ((w.1,t),s)) w.2))

/-- Lemma 6.4 (nri:central), the vector obtained using the inverse product metric. -/
def liftedField {m : ℕ} (g : Point m → Mat m) (F : (Point m × ℝ) × ℝ → ℝ)
    (w : Point m × ℝ) (s : ℝ) :=
  Matrix.toEuclideanLin (diskDiag (g w.1)⁻¹ (1 : Mat 1)) (heightGradient F w s)

/-- Lemma 6.4 (nri:central), A small lifted gradient at an intermediate energy.
The three uniform hypotheses have distinct existential family members. -/
def CentralStatement : Prop :=
  ∀ C : Anchored, C.K = 1 → ∀ E ∈ C.family, IsOpen E → E ⊆ C.W →
  ∀ (l p : ℕ+) (ψ : Point C.m → Point l) (j : Point C.m → Point p),
  ContDiffOn ℝ 2 ψ E → Bornology.IsBounded (ψ '' E) → C.S.DefMap E ψ →
  ContDiffOn ℝ 2 j E → Bornology.IsBounded (j '' E) → C.S.DefMap E j →
  let U := E ×ˢ Ioo (0 : ℝ) 1
  ∀ D ⊆ U, IsOpen D → DefProduct C.S D →
  ∀ (e : Point C.m × ℝ → ℝ) (σ : Point C.m × ℝ → Point C.k),
  ContDiffOn ℝ 2 e U → Cap.DefGraph C.S U (singletonCoord ∘ e) →
  ContDiffOn ℝ 2 σ U → Cap.DefGraph C.S U σ → Bornology.IsBounded (σ '' U) →
  ∀ (q : Point C.m × ℝ → Point C.m) (A : Point C.m × ℝ → Point C.k)
    (μ : Point C.m × ℝ → ℝ), Cap.DefGraph C.S D q → Cap.DefGraph C.S D A →
  Cap.DefGraph C.S D (singletonCoord ∘ μ) →
  (∀ y v, (y,v) ∈ D → 0 < μ (y,v) ∧
    μ (y,v)^2 = ‖A (y,v)‖^2 +
      (C.a y)^2 * ‖fderiv ℝ j y (Matrix.toEuclideanLin (C.G y)⁻¹ (q (y,v)))‖^2 ∧
    gradient (fun u ↦ e (u,v)) y = q (y,v) + C.a y •
      Matrix.toEuclideanLin (jacobian (fun u ↦ σ (u,v)) y).transpose (A (y,v)) ∧
    ‖deriv (fun r ↦ σ (y,r)) v‖ ≤ 2 * (C.k.val : ℝ) ∧
    0 < deriv (fun r ↦ e (y,r)) v ∧
    deriv (fun r ↦ e (y,r)) v ≤ (1 + 2 * (C.k.val : ℝ)) * C.a y * μ (y,v)) →
  ∀ γ ∈ Ioo (0 : ℝ) 1, ∀ ρ κ K : ℝ, 0 < ρ → 0 < κ → 1 ≤ K →
  ∀ O ⊆ C.U ×ˢ Ioi (0 : ℝ), IsOpen O → DefProduct C.S O → ∀ B ⊆ O,
  ∀ (L : Point C.m × ℝ → Mat (C.m + 1)) (F : (Point C.m × ℝ) × ℝ → ℝ),
  let T := Ioo 0 ρ
  ContDiffOn ℝ 2 F (O ×ˢ T) → DefHeight C.S (O ×ˢ T) (singletonCoord ∘ F) →
  (∀ w ∈ O, ∀ s ∈ T, 0 < deriv (fun t ↦ F (w,t)) s) →
  let W := liftedField C.g F
  let P := (E ×ˢ C.I) ∩ C.ζ ⁻¹' O
  ∀ H : (Point C.m × ℝ) × ℝ → ℝ,
  (∀ p ∈ P, ∀ s ∈ T, H (p,s) = F (C.ζ p,s)) →
  let B' := (E ×ˢ Icc (1 / 2 : ℝ) 1) ∩ C.ζ ⁻¹' B
  (∀ ε ∈ Ioo (0 : ℝ) 1,
    (∃ V ∈ C.family, ∀ y ∈ E ∩ V, ∀ c, ‖fderiv ℝ ψ y c‖ ≤ ε * ‖fderiv ℝ j y c‖) ∧
    (∃ V ∈ C.family, ∀ y R, (y,R) ∈ B' ∩ (V ×ˢ C.I) → ∀ c t,
      LinearMap.det (fderiv ℝ C.ζ (y,R)).toLinearMap ≠ 0 ∧
      C.a y * R * ‖Matrix.toEuclideanLin (L (C.ζ (y,R))) (Cap.pair (fderiv ℝ C.ζ (y,R) (c,t)))‖ ≤
        κ * (C.a y)^2 * ((1+ε) * |t| + K * ‖fderiv ℝ ψ y c‖)) ∧
    (∃ V ∈ C.family, ∀ y R, (y,R) ∈ B' ∩ (V ×ˢ C.I) → ∀ s ∈ T, ∀ c t,
      Cap.pair (fderiv ℝ C.ζ (y,R) (c,t)) = -W (C.ζ (y,R)) s →
      max ((C.a y)⁻¹ * ‖c + Matrix.toEuclideanLin (C.G y)⁻¹
        (gradient (fun u ↦ H ((u,R),s)) y)‖)
        (((C.a y)^2)⁻¹ * |(C.a y)^2 * t + deriv (fun r ↦ H ((y,r),s)) R|) ≤
          K * ‖fderiv ℝ ψ y c‖ + ε * |t|)) →
  ∃ E' ∈ C.family, E' ⊆ E ∧ ∀ y R, (y,R) ∈ B' → ∀ v ∈ Ioo (0 : ℝ) 1, ∀ s ∈ T,
    y ∈ E' → (y,v) ∈ D → H ((y,R),s) = e (y,v) →
    max (C.a y * μ (y,v)) |deriv (fun r ↦ H ((y,r),s)) R| ≤
      γ * deriv (fun t ↦ H ((y,R),t)) s →
    C.a y * R * ‖Matrix.toEuclideanLin (L (C.ζ (y,R))) (W (C.ζ (y,R)) s)‖ ≤
      3 * κ * γ * deriv (fun t ↦ H ((y,R),t)) s

#print axioms DefHeight
#print axioms heightGradient
#print axioms liftedField
#print axioms CentralStatement


/-- Lemma 6.5 (lem:return-work), Work and radial derivatives on the unit disk.
The diameter concerns the scalar norm of u. The work function is continuous,
and definability is required of the density. -/
def ReturnWorkStatement : Prop :=
  ∀ C : Visits.DiskVisits, C.K = 1 → Visits.previous C.toWidth →
  ∀ (q : ℕ+) (κ γ : ℝ), 1 ≤ κ → γ ∈ Ioo (0 : ℝ) 1 →
  ∀ W ∈ C.family, IsOpen W → ∀ Z : Point C.m → Point q, ContDiffOn ℝ 1 Z W →
  Bornology.IsBounded (Z '' W) → C.S.DefMap W Z →
  ∀ O ⊆ W ×ˢ Ioi (0 : ℝ), IsOpen O → DefProduct C.S O →
  ∀ L : Point C.m × ℝ → Mat (C.m + 1), ContDiffOn ℝ 1 L O →
  Cap.DefGraph C.S O (Cap.matrixCoords ∘ L) →
  let u := fun x : Point C.m × ℝ ↦ (C.a x.1)⁻¹ * x.2
  let B := O ∩ u ⁻¹' Icc (3 / 5) (9 / 10)
  (∀ Y ∈ B, ∀ v : Point C.m × ℝ, ‖Matrix.toEuclideanLin (L Y) (Cap.pair v)‖ ≤
    κ * Y.2 * (‖fderiv ℝ Z Y.1 v.1‖ + |fderiv ℝ u Y v|)) →
  let rangeOn := fun A : Set (Point C.m) ↦
    {p : Point C.m × ℝ | p.1 ∈ A ∧ ∃ z ∈ C.Sdisk, (p.1,z) ∈ C.𝓞 ∧ C.H (p.1,z) = p.2}
  ∃ G ∈ C.family, IsOpen G ∧ ∃ w k : Point C.m × ℝ → ℝ,
    Bornology.IsBounded (w '' (G ×ˢ univ)) ∧ ContinuousOn w (G ×ˢ univ) ∧
    Cap.DefGraph C.S (G ×ˢ univ) (singletonCoord ∘ k) ∧
    (∀ y ∈ G, ∀ E : ℝ, 0 ≤ k (y,E)) ∧ G ⊆ C.W ∧
    (∀ y ∈ G, ∀ α τ : ℝ, α < τ → Integrable (fun E ↦ k (y,E)) ∧
      {E : ℝ | (y,E) ∈ rangeOn G ∧ k (y,E) = 0}.Finite ∧
      w (y,τ) - w (y,α) = ∫ E in α..τ, k (y,E)) ∧
    (∃ (l : ℕ+) (α : Point l) (h : Point C.m → Point l), WorkGrid C.S G w l α h) ∧
    (∃ D ∈ C.𝓓, D ∩ C.Ldisk ⊆ C.times ∩ C.y ⁻¹' G ∧
      ∀ s ∈ D ∩ C.Ldisk, ∀ t ∈ D ∩ C.Ldisk, s ≤ t → Icc s t ⊆ D ∩ C.Ldisk →
      w (C.y t,C.energyAt t) - w (C.y s,C.energyAt s) ≤ 1 / 512 -
        (16 : ℝ)⁻¹ * Metric.diam ((fun r ↦ ‖Visits.profile C.toWidth r‖) '' Icc s t)) ∧
    (∀ ρ : ℝ, 0 < ρ → ∀ F : (Point C.m × ℝ) × ℝ → ℝ,
      let T := Ioo 0 ρ
      ContDiffOn ℝ 2 F (O ×ˢ T) → DefHeight C.S (O ×ˢ T) (singletonCoord ∘ F) →
      (∀ Y ∈ O, ∀ s ∈ T, 0 < deriv (fun r ↦ F (Y,r)) s) →
      ∃ J ∈ C.family, J ⊆ G ∧ ∀ y ∈ J, ∀ R ∈ Icc (1 / 2 : ℝ) 1, ∀ Y ∈ B, ∀ s ∈ T,
        Y = C.ζ (y,R) → 1 ≤ γ * k (y,F (Y,s)) * deriv (fun r ↦ F (Y,r)) s →
        |fderiv ℝ (fun w ↦ F (w,s)) Y (deriv (fun r ↦ C.ζ (y,r)) R)| ≤
          γ * deriv (fun r ↦ F (Y,r)) s →
        Y.2 * ‖Matrix.toEuclideanLin (L Y) (liftedField C.g F Y s)‖ ≤
          3 * κ * γ * deriv (fun r ↦ F (Y,r)) s)

/-- Lemma 6.6 (nri:height), One height for all comparison rows.
Multiplicity is the extended cardinality of the finite-height fiber.
The measure is one-dimensional Lebesgue measure. -/
def HeightStatement : Prop :=
  ∀ C : Width, ∀ (q n : ℕ+) (b τ l ρ H : ℝ), b ∈ Ioc (0 : ℝ) 1 →
  0 < τ → 0 < l → 0 < ρ → 1 ≤ H →
  let D := Icc (3 / 5 : ℝ) (9 / 10)
  ∀ W ∈ C.family, IsOpen W → (∀ ξ ∈ W, ‖(C.g ξ)⁻¹‖ ≤ H) →
  ∀ O ⊆ C.U ×ˢ Ioi (0 : ℝ), IsOpen O → DefProduct C.S O →
  let y := fun x : Point C.m × ℝ ↦ (x.1,x.2 * C.a x.1)
  MapsTo y (W ×ˢ D) O →
  let dual := fun (ξ : Point C.m) (w : Point (C.m + 1)) ↦
    Real.sqrt ⟪w, Matrix.toEuclideanLin (diskDiag (C.g ξ)⁻¹ (1 : Mat 1)) w⟫
  let T := Ioo 0 ρ
  ∀ φ : (Point C.m × ℝ) × ℝ → Point q,
  ContDiffOn ℝ 1 φ (O ×ˢ T) → DefHeight C.S (O ×ˢ T) φ →
  let F := fun (i : Fin q) ξ v s ↦ φ (y (ξ,v),s) i
  (∀ i, ∀ ξ ∈ W, ∀ s ∈ T, ∀ a ∈ Ioo b (2*b),
    {v ∈ D | |F i ξ v s| = a ∧ deriv (fun r ↦ F i ξ r s) v ≠ 0}.encard ≤ n.val) →
  let reg := fun i ↦ {p : Point C.m × ℝ × ℝ |
    p.1 ∈ W ∧ p.2.1 ∈ D ∧ p.2.2 ∈ T ∧
    l ≤ |deriv (F i p.1 p.2.1) p.2.2| ∧
    p.2.1 * C.a p.1 * dual p.1 (heightGradient (fun x ↦ φ x i) (y (p.1,p.2.1)) p.2.2) ≤
      τ * |deriv (F i p.1 p.2.1) p.2.2|}
  let bad := fun ξ ↦ {v ∈ D | ∀ a ∈ Ioo b (2*b), ∃ i, ∃ s ∈ T,
    |F i ξ v s| = a ∧ (ξ,v,s) ∉ reg i}
  ∃ W' ∈ C.family, IsOpen W' ∧ W' ⊆ W ∧ ∀ ξ ∈ W',
    volume (bad ξ) ≤ ENNReal.ofReal (2 * (q.val : ℝ) * (l + 4 * n.val / τ) * ρ / b)

#print axioms ReturnWorkStatement
#print axioms HeightStatement

end Return
end DefinableGradient
