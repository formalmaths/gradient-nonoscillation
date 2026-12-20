module

public import DefinableGradient.Disk

/-!
# Statements on the disk chart, Lemmas 3.10–3.17

These propositions specify proof goals. Products use concatenation in Euclidean norm
estimates and graph tests. Derivatives of functions with product domains use the two
coordinate blocks of the derivative.
-/

@[expose] public section
noncomputable section
open Set WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace DefinableGradient
namespace NormalChart

/-- Lemma 3.10 (lem:rows), Selection of differential rows. -/
def DifferentialRowsStatement : Prop :=
  ∀ (S : OMinimal) (m n q : ℕ+) (U : Set (Point m)) (𝓣 : Set (Set (Point m))),
  CompleteOpenFamily (m := m) S U 𝓣 →
  ∀ Z : Set (Point n), Z.Nonempty → Bornology.IsBounded Z → S.DefSet Z →
  ∀ D : Set (Point m × Point n), D ⊆ U ×ˢ univ → IsOpen D →
  S.DefSet ((fun x ↦ concatenate x.1 x.2) '' D) → U ×ˢ Z ⊆ D →
  ∀ f : Point m × Point n → Point q, ContDiffOn ℝ 1 f D → DefPairMap S D f →
  Bornology.IsBounded (f '' (U ×ˢ Z)) →
  ∀ θ : Point m × Point n → ℝ, DefPairMap S (U ×ˢ Z) (singletonCoord ∘ θ) →
  (∀ y ∈ U, ∀ z ∈ Z, 1 ≤ θ (y,z) ∧ ‖fderiv ℝ (fun v ↦ f (y,v)) z‖ ≤ θ (y,z)) →
  ∃ V ∈ 𝓣, IsOpen V ∧ ∃ p : ℕ+, ∃ j : Point m → Point p,
    Bornology.IsBounded (j '' V) ∧ S.DefMap V j ∧ ContDiffOn ℝ 2 j V ∧
    ∀ y ∈ V, ∀ z ∈ Z, ∀ b, ‖fderiv ℝ (fun u ↦ f (u,z)) y b‖ ≤
      4 * m.val * Real.sqrt q.val * θ (y,z) * ‖fderiv ℝ j y b‖

/-- Lemma 3.11 (nri:freezing), derivative with the two column blocks in order. -/
def pairJac {m k d : ℕ} (f : Point m × Point k → Point d) (y : Point m) (z : Point k) :
    Matrix (Fin d) (Fin (m + k)) ℝ :=
  fun i ↦ Fin.append (jacobian (fun u ↦ f (u,z)) y i) (jacobian (fun v ↦ f (y,v)) z i)

/-- Lemma 3.11 (nri:freezing), diagonal matrix in the ordered Euclidean coordinates. -/
def diskDiag {m k : ℕ} (g : Mat m) (h : Mat k) : Mat (m + k) :=
  fun i j ↦ Matrix.fromBlocks g 0 0 h (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

/-- Lemma 3.11 (nri:freezing), Freezing the metric on the graph. -/
def FreezingStatement : Prop :=
  ∀ C : Normal, ContDiffOn ℝ 1 (C.M ∘ C.P) C.U →
  (∀ u ∈ C.U, C.m = 0 → C.P u = 0) →
  ∀ π₀ : Point C.k → Mat C.k, π₀ 0 = 0 →
  (∀ v, v ≠ 0 → π₀ v = 1 - ‖v‖ ^ (-2 : ℝ) • Matrix.vecMulVec v.ofLp v.ofLp) →
  let B := C.T ∩ C.Φ ⁻¹' Metric.ball 0 C.ε
  let E := fun u v ↦
    let P := pairJac C.Φ u v
    P.transpose * C.M (C.Φ (u,v)) * P - diskDiag (C.g u) (1 : Mat C.k)
  (∀ u ∈ C.U, E u 0 = 0) ∧
  (∀ u ∈ C.U, C.P u ≠ 0 → ‖fderiv ℝ (C.M ∘ C.P) u‖ ≤
    C.L * ‖C.P u‖ ^ ((C.β : ℝ) - 1) * ‖fderiv ℝ C.P u‖) ∧
  ∃ H : ℝ, 1 ≤ H ∧ ∀ u v, (u,v) ∈ B → ∀ b : Point C.m, ∀ q : Point C.k,
    ‖C.P u‖ ≤ C.ε / 2 → 0 < ‖u‖ + ‖v‖ → ‖v‖ * ‖fderiv ℝ C.N u‖ ≤ 1 →
    (0 < C.m → H * ‖v‖ ≤ ‖u‖) →
    ‖Matrix.toEuclideanLin (E u v) (concatenate b q)‖ ≤ H * ‖v‖ *
      (‖fderiv ℝ C.N u b‖ + ‖concatenate u (singletonCoord ‖v‖)‖ ^ ((C.β : ℝ)-1) *
        (‖b‖ + ‖q‖) + ‖fderiv ℝ C.N u‖ * ‖Matrix.toEuclideanLin (π₀ v) q‖)

/-- Lemma 3.13 (nri:glorder:dual), A change of base that fixes the unit boundary.
The twelve conclusions are stated in manuscript order. -/
def ChangeBaseStatement : Prop :=
  ∀ C : Disk, ∀ ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k,
  (∀ y ∈ C.U, ∀ u ∈ C.U, ∀ z, ι (y,z,u) = (y,C.a y,gradient C.a y,z,u)) →
  ∃ H : ℝ, 1 ≤ H ∧ ∃ W ∈ C.family, IsOpen W ∧
  ∃ (b : Point C.m × Point C.k → Point C.m)
    (θ : Point C.m × Point C.k → Point C.m × Point C.k)
    (Λ : Point C.m × Point C.k → Point (dim C.m C.k)),
    let A := W ×ˢ C.D
    (ContDiffOn ℝ 2 b A ∧ MapsTo b A C.U ∧ DefPairMap C.S A b) ∧
    (ContDiffOn ℝ 2 θ A ∧ MapsTo θ A C.T ∧
      DefPairMap C.S A (fun x ↦ concatenate (θ x).1 (θ x).2)) ∧
    (ContDiffOn ℝ 2 Λ A ∧ MapsTo Λ A C.V ∧ DefPairMap C.S A Λ) ∧
    (∀ y ∈ W, ∀ z ∈ C.D, {u ∈ C.U | ‖u-y‖ < C.a y ∧ C.𝓡 (ι (y,z,u)) = 0} = {b (y,z)}) ∧
    (∀ y ∈ W, ∀ z ∈ C.D, (C.Du (ι (y,z,b (y,z)))).det ≠ 0) ∧
    (∀ y ∈ W, ∀ z ∈ C.D, θ (y,z) = (b (y,z), C.a y • z) ∧ Λ (y,z) = C.Φ (θ (y,z))) ∧
    (InjOn θ A ∧ InjOn Λ A) ∧ (IsOpen (θ '' A) ∧ IsOpen (Λ '' A)) ∧
    (∃ i j, LeftInvOn i θ A ∧ LeftInvOn j Λ A ∧
      ContDiffOn ℝ 2 i (θ '' A) ∧ ContDiffOn ℝ 2 j (Λ '' A)) ∧
    (∀ y ∈ W, ‖C.G y‖ + ‖(C.G y)⁻¹‖ ≤ H) ∧
    (∀ y ∈ W, ∀ z ∈ C.D, b (y,z) = b (y,‖z‖ • C.e)) ∧
    (∀ y ∈ W, ∀ z ∈ C.D, (‖z‖ = 1 → b (y,z) = y) ∧
      SignType.sign (C.a y * ‖z‖ - C.a (b (y,z))) = SignType.sign (‖z‖ - 1)) ∧
    (∀ ε ∈ Ioo (0 : ℝ) 1, ∃ E ∈ C.family, E ⊆ W ∧ ∀ y ∈ E, ∀ z ∈ C.D,
      (C.a y)⁻¹ * (‖b (y,z) - y‖ + ‖fderiv ℝ (fun v ↦ b (y,v)) z‖) +
      ‖fderiv ℝ (fun u ↦ b (u,z)) y - 1‖ + |1 - C.a y * (C.a (b (y,z)))⁻¹| ≤ ε) ∧
    (∃ E ∈ C.family, ∀ u ∈ E, ∀ v, ‖v‖ ≤ C.K * C.a u → (u,v) ∈ θ '' A) ∧
    (∀ E ∈ C.family, ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ O ∈ C.family,
      ∀ y ∈ W, ∀ z ∈ C.D, ∀ u ∈ O, ∀ v, θ (y,z) = (u,v) →
        y ∈ E ∧ (C.a u)⁻¹ * ‖y-u‖ + ‖z - (C.a u)⁻¹ • v‖ ≤ ε)

#print axioms DifferentialRowsStatement
#print axioms pairJac
#print axioms diskDiag
#print axioms FreezingStatement
#print axioms ChangeBaseStatement


/-- Lemma 3.15 (lem:disk-jet). Concatenate the five parameter blocks. -/
def jetVector {m k : ℕ} (ν : Jet m k) : Point (m + (1 + (m + (k + m)))) :=
  concatenate ν.1 (concatenate (singletonCoord ν.2.1)
    (concatenate ν.2.2.1 (concatenate ν.2.2.2.1 ν.2.2.2.2)))

/-- Lemma 3.15 (lem:disk-jet), equation eq:disk:parameter-row.
The partial derivative in the first four slots uses a zero final direction. -/
def Disk.row (C : Disk) (ν : Jet C.m C.k) (S : Mat C.m)
    (c : Point C.m) (Z : Point C.k) : Jet C.m C.k :=
  let p := ν.2.2.1
  let t := ⟪p,c⟫
  let v := Matrix.toEuclideanLin S c
  (c,t,v,Z,-Matrix.toEuclideanLin (C.Du ν)⁻¹ (fderiv ℝ C.𝓡 ν (c,t,v,Z,0)))

/-- Lemma 3.15 (lem:disk-jet), Dependence of the profile on the width.
A derivative row is encoded by its values on the two blocks of basis vectors. -/
def DiskJetStatement : Prop :=
  ∀ C : Anchored,
  let A := {ν ∈ C.𝓥 | (C.Du ν).det ≠ 0 ∧
    {v ∈ C.U | ‖v - ν.1‖ < ν.2.1 ∧
      C.𝓡 (ν.1,ν.2.1,ν.2.2.1,ν.2.2.2.1,v) = 0} = {ν.2.2.2.2}}
  let Y := fun ν : Jet C.m C.k ↦ C.P ν.2.2.2.2 +
    ν.2.1 • Matrix.toEuclideanLin (C.N ν.2.2.2.2) ν.2.2.2.1
  let E := A ∩ Y ⁻¹' C.Ω
  let f := C.F ∘ Y
  let r := fun ν S c Z ↦ fderiv ℝ f ν (C.row ν S c Z)
  let a := fun ν S ↦ (toLp 2 fun i ↦ r ν S (EuclideanSpace.single i 1) 0 : Point C.m)
  let b := fun ν S ↦ (toLp 2 fun i ↦ r ν S 0 (EuclideanSpace.single i 1) : Point C.k)
  (C.S.DefSet (jetVector '' A) ∧ C.S.DefSet (jetVector '' E)) ∧
  C.S.DefSet (image2 (fun ν S ↦ concatenate (jetVector ν)
    (concatenate (flatten S) (concatenate (singletonCoord (f ν))
      (concatenate (a ν S) (b ν S))))) E univ) ∧
  (∀ y ∈ C.W, ∀ z ∈ C.D, C.ξ (y,z) ∈ A ∧ ((y,z) ∈ C.𝓞 ↔ C.ξ (y,z) ∈ E)) ∧
  (∀ w ∈ C.𝓞, ∀ S : Mat C.m, S = jacobian (gradient C.a) w.1 →
    C.H w = f (C.ξ w) ∧ ∀ c Z, fderiv ℝ C.H w (c,Z) = r (C.ξ w) S c Z)

/-- Lemma 3.16 (lem:disk-metric), Two estimates for the metric in the disk. -/
def DiskMetricStatement : Prop :=
  ∀ C : Anchored,
  let L := fun y ↦ diskDiag ((C.a y)⁻¹ • (1 : Mat C.m)) (((C.a y)^2)⁻¹ • (1 : Mat C.k))
  let G := fun y ↦ diskDiag (C.G y) ((C.a y)^2 • (1 : Mat C.k))
  let B := fun y z ↦
    let T := pairJac (fun w ↦ concatenate (C.θ w).1 (C.θ w).2) y z
    T.transpose * diskDiag (C.g (C.b (y,z))) (1 : Mat C.k) * T
  let M := fun y z ↦
    let T := pairJac C.Λ y z
    T.transpose * C.M (C.Λ (y,z)) * T
  ∃ l : ℕ+, ∃ κ : ℝ, 1 ≤ κ ∧ ∃ E ∈ C.family, IsOpen E ∧ ∃ j : Point C.m → Point l,
    Bornology.IsBounded (j '' E) ∧ C.S.DefMap E j ∧ ContDiffOn ℝ 2 j E ∧ E ⊆ C.W ∧
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ O ∈ C.family, O ⊆ E ∧
      ∀ y ∈ O, ∀ c : Point C.m, ∀ Z : Point C.k,
      (∀ z ∈ C.D, ‖Matrix.toEuclideanLin (L y * (B y z - G y)) (concatenate c Z)‖ ≤
        κ * ‖fderiv ℝ j y c‖ + ε * ‖Z‖) ∧
      (∀ z ∈ C.D, (y,z) ∈ C.𝓞 →
        ‖Matrix.toEuclideanLin (L y * (M y z - G y)) (concatenate c Z)‖ ≤
          κ * ‖fderiv ℝ j y c‖ + ε * ‖Z‖)

/-- Lemma 3.17 (lem:disk-rows), The physical field and the radial product field.
The radial determinant is that of the derivative as a real linear endomorphism. -/
def DiskRowsStatement : Prop :=
  ∀ C : Anchored, ∀ A : Point C.m × Point C.k → Point C.k,
  (∀ w ∈ C.𝓞, A w = (C.a w.1)⁻¹ • gradient (fun v ↦ C.H (w.1,v)) w.2) →
  ∃ l : ℕ+, ∃ κ : ℝ, 1 ≤ κ ∧ ∃ E ∈ C.family, IsOpen E ∧ ∃ j : Point C.m → Point l,
    Bornology.IsBounded (j '' E) ∧ C.S.DefMap E j ∧ ContDiffOn ℝ 2 j E ∧ E ⊆ C.W ∧
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ O ∈ C.family, O ⊆ E ∧
    ∀ y ∈ O, ∀ c : Point C.m,
    (∀ z ∈ C.D, ∀ Z, (y,z) ∈ C.𝓞 → fderiv ℝ C.Λ (y,z) (c,Z) = C.X (C.Λ (y,z)) →
      ‖c + Matrix.toEuclideanLin (C.G y)⁻¹ (gradient (fun u ↦ C.H (u,z)) y)‖ ≤
        ε * ‖A (y,z)‖ + κ * C.a y * ‖fderiv ℝ j y c‖ ∧
      ‖C.a y • Z + A (y,z)‖ ≤ ε * ‖A (y,z)‖ + κ * C.a y * ‖fderiv ℝ j y c‖) ∧
    (∀ R ∈ C.I, LinearMap.det (fderiv ℝ C.ζ (y,R)).toLinearMap ≠ 0) ∧
    (∀ R ∈ C.I, ∀ s : ℝ, ∀ P : Set (Point C.m × ℝ), P ⊆ C.U ×ˢ univ → IsOpen P →
      ∀ f : Point C.m × ℝ → ℝ, ContDiffOn ℝ 1 f P → C.ζ (y,R) ∈ P →
      let d := fderiv ℝ C.ζ (y,R) (c,s)
      let w := C.ζ (y,R)
      (Matrix.toEuclideanLin (C.g (C.b (y,R • C.e))) d.1,d.2) =
        (-gradient (fun u ↦ f (u,w.2)) w.1, -deriv (fun r ↦ f (w.1,r)) w.2) →
      ‖c + Matrix.toEuclideanLin (C.G y)⁻¹ (gradient (fun u ↦ f (C.ζ (u,R))) y)‖ ≤
        C.a y * (κ * ‖fderiv ℝ j y c‖ + ε * |s|) ∧
      |(C.a y)^2 * s + deriv (fun r ↦ f (C.ζ (y,r))) R| ≤
        (C.a y)^2 * (κ * ‖fderiv ℝ j y c‖ + ε * |s|))

#print axioms jetVector
#print axioms Disk.row
#print axioms DiskJetStatement
#print axioms DiskMetricStatement
#print axioms DiskRowsStatement

end NormalChart
end DefinableGradient
