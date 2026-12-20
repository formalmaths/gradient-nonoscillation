module

public import DefinableGradient.KPPaths

/-! # Paths in every constrained prefix of an L-regular cell -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient.KP
open OMinimal Formula Minimum

variable {S : OMinimal} {m r : ℕ} {E : Set (Point m)} {B : Point m → Set ℝ}
  {C : ℝ≥0}
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => singletonCoord '' (Icc (0 : ℝ) 1)

/-- Lemma 2.37 (pre:cover), π preceding a coordinate with zero-based index i. -/
def before (i : Fin m) (z : Point m) : Point i.val :=
  toLp 2 (fun t : Fin i.val ↦ z (t.castLE i.isLt.le))

/-- Lemma 2.37 (pre:cover), eq:graph-length and eq:graph-slope.
The image test retains the full pair in the projected cell, including
both prescribed endpoints. -/
def FullArc (S : OMinimal) (A M : ℝ) (E : Set (Point m)) (x y : Point m) (i : Fin m) : Prop :=
  ∃ (α : ℝ → Point i.val) (g : ℝ → ℝ),
    ContinuousOn α I ∧ ContinuousOn g I ∧
    S.DefMap J (fun t ↦ α (t 0)) ∧ S.DefScalar J (fun t ↦ g (t 0)) ∧
    S.DefMap J (fun t ↦ concatenate (α (t 0)) (singletonCoord (g (t 0)))) ∧
    α 0 = before i x ∧ α 1 = before i y ∧ g 0 = x i ∧ g 1 = y i ∧
    (∀ t ∈ I, ∃ w ∈ E, before i w = α t ∧ w i = g t) ∧
    eVariationOn α I < ⊤ ∧ (eVariationOn α I).toReal ≤ M * ‖before i (x - y)‖ ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ α t → DifferentiableAt ℝ g t →
      |deriv g t| ≤ A * ‖deriv α t‖

/-- Lemma 2.37 (pre:cover). Retain the fields needed for the invocation of 2.36. -/
theorem FullArc.short {x y : Point m} {i : Fin m} {A M : ℝ} (h : FullArc S A M E x y i) :
    Cover.ShortArc S A M x y i := by
  obtain ⟨α,g,hα,hg,hdα,hdg,_,_,_,h₀,h₁,_,hfin,hl,hs⟩ := h
  exact ⟨α,g,hα,hg,hdα,hdg,h₀,h₁,hfin,hl,hs⟩

/-- Lemma 2.37 (pre:cover). Prefixes are unaffected by appending one scalar. -/
theorem before_append (x : Point m) (u : ℝ) (i : Fin m) :
    before i.castSucc (concatenate x (singletonCoord u)) = before i x := by
  ext t
  exact Fin.append_left _ _ (t.castLE i.isLt.le)

/-- Lemma 2.37 (pre:cover). Transfer an earlier arc identically to the
same prefix of the new cell. -/
theorem FullArc.inherit {x y : Point m} {i : Fin m} {A M L : ℝ}
    (h : FullArc S A M E x y i) (hM : M ≤ L)
    {T : Set (Point (m + 1))} (ht : ∀ w ∈ E, ∃ t, concatenate w (singletonCoord t) ∈ T)
    (u v : ℝ) : FullArc S A L T (concatenate x (singletonCoord u))
      (concatenate y (singletonCoord v)) i.castSucc := by
  obtain ⟨α,g,hα,hg,hdα,hdg,hd,hx,hy,h₀,h₁,hm,hfin,hl,hs⟩ := h
  refine ⟨α,g,hα,hg,hdα,hdg,hd,hx.trans (before_append x u i).symm,
    hy.trans (before_append y v i).symm,h₀.trans (Fin.append_left _ _ i).symm,
    h₁.trans (Fin.append_left _ _ i).symm,?_,hfin,?_,hs⟩
  · intro t ht'
    obtain ⟨w,hw,hw₁,hw₂⟩ := hm t ht'
    obtain ⟨a,ha⟩ := ht w hw
    exact ⟨_,ha,(before_append w a i).trans hw₁,(Fin.append_left _ _ i).trans hw₂⟩
  · have he : before i.castSucc (concatenate x (singletonCoord u) -
        concatenate y (singletonCoord v)) = before i (x - y) := by
      ext t
      exact congrArg₂ (· - ·)
        (congrArg (fun w : Point i.val ↦ w t) (before_append x u i))
        (congrArg (fun w : Point i.val ↦ w t) (before_append y v i))
    rw [he]
    exact hl.trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))

/-- Lemma 2.37 (pre:cover). At a graph coordinate use KP Lemma 1.1
on its base, then the chain rule for the last component. -/
theorem Standard.graph_arc {f : Point m → ℝ} (hc : Standard C E r)
    (hf : Height C E f) (hd : S.DefScalar E f) {x y : Point m} (hx : x ∈ E) (hy : y ∈ E) :
    FullArc S (max 1 (C : ℝ)) (((C : ℝ) + 1) ^ (m + 1))
      ((fun z ↦ concatenate z (singletonCoord (f z))) '' E)
      (concatenate x (singletonCoord (f x))) (concatenate y (singletonCoord (f y)))
      (Fin.last m) := by
  obtain ⟨α,hdα,h₀,h₁,ha,hl⟩ := hc.path (S.domain hd) x hx y hy
  obtain ⟨hfin,hb⟩ := length_of_lipschitz hl
  have hdg := height_def hdα ha hd
  have he (z : Point m) (u : ℝ) :
      before (Fin.last m) (concatenate z (singletonCoord u)) = z := by
    ext t
    exact Fin.append_left _ _ t
  refine ⟨α,f ∘ α,hl.continuousOn,(height_lipschitz hf.2 ha hl).continuousOn,
    hdα,hdg,append_def hdα hdg,h₀.trans (he x _).symm,h₁.trans (he y _).symm,
    ?_,?_,?_,hfin,?_,?_⟩
  · exact (congrArg f h₀).trans (Fin.append_right _ (singletonCoord (f x)).ofLp 0).symm
  · exact (congrArg f h₁).trans (Fin.append_right _ (singletonCoord (f y)).ofLp 0).symm
  · intro t ht
    exact ⟨_,⟨_,ha ht,rfl⟩,he _ _,Fin.append_right _ (singletonCoord (f (α t))).ofLp 0⟩
  · have he' : before (Fin.last m) (concatenate x (singletonCoord (f x)) -
        concatenate y (singletonCoord (f y))) = x - y := by
      ext t
      exact congrArg₂ (· - ·) (congrArg (fun w : Point m ↦ w t) (he x (f x)))
        (congrArg (fun w : Point m ↦ w t) (he y (f y)))
    rw [he',norm_sub_rev]
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add, NNReal.coe_one, coe_nnNorm] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_add_of_nonneg_left C.coe_nonneg) (by omega)) (norm_nonneg _))
  · intro t ht hα _
    exact (slope hf ha ht hα).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

#print axioms before
#print axioms FullArc
#print axioms FullArc.short
#print axioms before_append
#print axioms FullArc.inherit
#print axioms Standard.graph_arc

end DefinableGradient.KP
