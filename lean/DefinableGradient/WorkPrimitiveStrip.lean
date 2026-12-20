module

public import DefinableGradient.WorkPrimitiveEndpoints

/-! # Strict increase of the limit yields a common strip -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {m : ℕ+} {U V : Set (Point m)} {T : Set (Set (Point m))}
  {M : ℝ} {f D : Point m × ℝ → ℝ}

/-- Lemma 3.29(v) (lem:work-primitive, eq:kernel-mass, it:primitive-strip).
Use θ = (d(t) - d(s))/4 and the uniform bound on component counts. -/
theorem strip (hM : 1 ≤ M) (hT : CompleteOpenFamily S U T)
    {W} (hw : W ∈ T) (hsu : W ⊆ V) (hf : Density S V M f)
    (hD : ∀ y ∈ V, ∀ t ∈ Icc 0 1, D (y, t) = primitive f y t)
    {d : ℝ → ℝ} (hu : ∀ ε : ℝ, 0 < ε → ∃ E ∈ T, E ⊆ V ∧
      ∀ y ∈ E, ∀ s ∈ Icc (0 : ℝ) 1, |D (y,s) - d s| ≤ ε)
    (s) (hs : s ∈ Icc (0 : ℝ) 1) (t) (ht : t ∈ Icc (0 : ℝ) 1)
    (hst : s < t) (hd : d s < d t) :
    ∃ l ∈ Ioo s t, ∃ h ∈ Ioo s t, ∃ θ : ℝ, 0 < θ ∧ ∃ E ∈ T, l < h ∧ E ⊆ W ∧
      ∀ y ∈ E, ∀ v ∈ Icc l h, θ ≤ f (y,v) := by
  let θ := (d t - d s)/4
  have hp : 0 < θ := by unfold θ; linarith
  let A := fun y ↦ {v ∈ Ioo s t | y ∈ W ∧ θ < f (y,v)}
  have ha : Cover.ScalarFamily S A :=
    superlevels m.pos hf (hT.members W hw).2 hsu hs.1 ht.2 θ
  obtain ⟨r,hr⟩ := components_uniform ha
  obtain ⟨F,hF,_,hh⟩ := hu θ hp
  let δ := θ / (2 * M * r.val)
  have hδ : 0 < δ := by
    have hm := zero_lt_one.trans_le hM
    have hn := r.pos
    unfold δ
    positivity
  have he (y) (hy : y ∈ W ∩ F) : ∃ a b, δ ≤ b - a ∧ Icc a b ⊆ A y := by
    have heq : (d t - d s) = 4 * θ := by unfold θ; ring
    have hl : 2 * θ ≤ D (y,t) - D (y,s) := by
      linarith [abs_le.mp (hh y hy.2 s hs),abs_le.mp (hh y hy.2 t ht)]
    have ha' : A y = {v ∈ Ioo s t | θ < f (y,v)} := by simp only [A,hy.1,true_and]
    have hm := mass_upper hf hD (hsu hy.1) hs ht hst hp hM
    rw [← ha'] at hm
    exact long_interval hm.1 (fun _ h ↦ h.1) hp hM (hr y).1 (hr y).2
      (by linarith [hm.2])
  obtain ⟨l,hl,h,h',E,hE,hlh,hsub,hi⟩ :=
    common_interval hT (hT.inter_mem hw hF) hs.1 ht.2 hδ ha (fun _ _ _ h ↦ h.1) he
  exact ⟨l,hl,h,h',θ,hp,E,hE,hlh,hsub.trans inter_subset_left,
    fun y hy _ hv ↦ (hi y hy hv).2.2.le⟩

#print axioms strip

end DefinableGradient.Levels.WorkPrimitive
