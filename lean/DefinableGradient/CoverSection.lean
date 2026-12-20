module

public import DefinableGradient.CoverSectionChoice
public import DefinableGradient.CoverRank
public import DefinableGradient.CoverLocal
public import DefinableGradient.FrameSmooth

/-! # Definable smooth sections over coordinate projections -/

@[expose] public section
noncomputable section
open Set WithLp Filter Topology
namespace DefinableGradient.Cover
open OMinimal Formula Minimum

variable {S : OMinimal} {m n : ℕ} {E : Set (Point n)}

/-- Lemma 2.37 (pre:cover), choose a section over the entire coordinate
projection, without a boundedness or closedness restriction on the set. -/
theorem projection_section (hm : 0 < m) (hn : 0 < n) (hd : S.DefSet E)
    (i : Fin m ↪ Fin n) :
    ∃ f : Point m → Point n, S.DefMap (select i '' E) f ∧ MapsTo f (select i '' E) E ∧
      ∀ x ∈ select i '' E, select i (f x) = x := by
  let P := fun u ↦ {x ∈ E | select i x = u}
  have hp : Fibers S P := by
    have hh : Tuple (fun z ↦ select i (last m n z)) := fun j ↦ second m n (i j)
    exact ((second m n).mem (Nat.add_pos_left hm _) hn hd).conj (hh.eq (first m n) S)
  have hne : ∀ u ∈ select i '' E, (P u).Nonempty := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  obtain ⟨f, hf, hs⟩ := hp.choice hm hn (Boundary.coord_def S hd i) hne
  exact ⟨f, hf, fun x hx ↦ (hs x hx).1, fun x hx ↦ (hs x hx).2⟩

#print axioms projection_section

/-- Lemma 2.37 (pre:cover), the section is smooth to any prescribed finite
order on a dense open subset of the projection's interior. -/
theorem generic_section (hm : 0 < m) (hn : 0 < n) (hd : S.DefSet E)
    (i : Fin m ↪ Fin n) (r : ℕ) :
    ∃ (V : Set (Point m)) (f : Point m → Point n),
      Generic.Good S (interior (select i '' E)) V ∧ S.DefMap V f ∧ ContDiffOn ℝ r f V ∧
      MapsTo f V E ∧ ∀ x ∈ V, select i (f x) = x := by
  obtain ⟨f, hf, ht, hs⟩ := projection_section hm hn hd i
  have hd' : S.DefSet (interior (select i '' E)) := S.interior_def (Boundary.coord_def S hd i)
  have hf' := S.defMap_subset hm hn hf hd' interior_subset
  obtain ⟨V, hV, hsm⟩ := NormalChart.FrameSmooth.smooth hm hn isOpen_interior hd' hf' r
  have hsub := hV.sub.trans interior_subset
  exact ⟨V, f, hV, S.defMap_subset hm hn hf hV.defSet hsub, hsm,
    fun _ hx ↦ ht (hsub hx), fun x hx ↦ hs x (hsub hx)⟩

#print axioms generic_section

/-- Lemma 2.37 (pre:cover), a definable nonempty open restriction on which
the projection has a continuously differentiable right inverse. -/
theorem section_on_ball {S : OMinimal} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {E : Set (Point n)} (hd : S.DefSet E) (i : Fin m ↪ Fin n)
    (hi : (interior (select i '' E)).Nonempty) :
    ∃ (V : Set (Point m)) (f : Point m → Point n),
      V.Nonempty ∧ IsOpen V ∧ S.DefSet V ∧ S.DefMap V f ∧ ContDiffOn ℝ 1 f V ∧
      MapsTo f V E ∧ ∀ x ∈ V, select i (f x) = x := by
  obtain ⟨W, f, hW, hf, hsm, ht, hs⟩ := generic_section hm hn hd i 1
  obtain ⟨a, ha⟩ := closure_nonempty_iff.mp (hi.mono hW.dense)
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.mp hW.op a ha
  have hb := S.defBall (n := ⟨m,hm⟩) a hr
  exact ⟨Metric.ball a r, f, ⟨a, Metric.mem_ball_self hr⟩, Metric.isOpen_ball, hb,
    S.defMap_subset hm hn hf hb hr', by simpa only [Nat.cast_one] using hsm.mono hr',
    fun _ hx ↦ ht (hr' hx), fun x hx ↦ hs x (hr' hx)⟩

#print axioms section_on_ball

/-- Lemma 2.37 (pre:cover), a section gives a regular patch of the same
dimension as the projected open set, by differentiating the section law. -/
theorem patch_of_projection (hm : 0 < m) (hn : 0 < n) (hd : S.DefSet E)
    (i : Fin m ↪ Fin n) (hi : (interior (select i '' E)).Nonempty) : Patch E m := by
  obtain ⟨V, f, hv, ho, _, _, hsm, ht, hs⟩ := section_on_ball hm hn hd i hi
  refine ⟨V, f, ho, hv, hsm, ht, ?_⟩
  intro x hx
  have hdf := ((hsm.contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have h : (select i ∘ f) =ᶠ[𝓝 x] id := by
    filter_upwards [ho.mem_nhds hx] with y hy using hs y hy
  have hleft : (select i).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ (Point m) := by
    rw [← ((select i).hasFDerivAt.comp x hdf).fderiv, h.fderiv_eq, fderiv_id]
  intro u v he
  have hh := congrArg (select i) he
  change (select i).comp (fderiv ℝ f x) u = (select i).comp (fderiv ℝ f x) v at hh
  rwa [hleft] at hh

#print axioms patch_of_projection

end DefinableGradient.Cover

