module

public import DefinableGradient.KPInteriorBand
public import DefinableGradient.CoverInduction

/-! # The open part of the single-set L-regular covering theorem -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace DefinableGradient.KP
open Cover OMinimal

variable {m : ℕ} {S : OMinimal} {E W : Set (Point m)}
  {U : Set (Point (m + 1))} {P : Set (Set (Point (m + 1)))}

/-- Lemma 2.37 (pre:cover), external KP input. The absent endpoint
requires no differential bound. Otherwise restrict an open-set bound. -/
theorem optional_height {a : Bool} {f : Point m → ℝ} (ho : IsOpen E)
    (hf : ContDiffOn ℝ 1 f E) (hs : W ⊆ E)
    (hl : a = true → ∃ K, 0 ≤ K ∧ LocalBound E f K) :
    ∃ C : ℝ≥0, a = true → Height C W f := by
  by_cases ha : a = true
  · obtain ⟨K,hK,h⟩ := hl ha
    exact ⟨⟨K,hK⟩, fun _ ↦ (Height.of_open_local (C := ⟨K,hK⟩) ho hf h).restrict hs⟩
  · exact ⟨0, fun ha' ↦ (ha ha').elim⟩

/-- Lemma 2.37 (pre:cover), external KP input. On a band in a transverse
direction refine the base at each finite boundary graph. This produces two
open-domain differential bounds before the induction on base dimension. -/
theorem dense_open_band (hm : 0 < m) (hp : P.Finite) (hsub : frontier U ⊆ ⋃₀ P)
    (ht : ∀ A ∈ P, S.DefSet A ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ A, LocalVertical A K z)
    {B : Set (Point (m + 1))} (hband : OpenBand S U B)
    (ih : ∀ W : Set (Point m), S.DefSet W → IsOpen W → DensePieces (Piece S) W) :
    DensePieces (Piece S) B := by
  obtain ⟨D,a,b,f,g,hdD,hoD,hf,hg,hcf,hcg,hfg,he,he',rfl⟩ := hband
  let Q := fun X ↦ Piece S (band X a b f g)
  have hbase : DensePieces Q D := by
    refine (bound_interiors hm hp hsub ht hdD hoD hf hcf.continuousOn he).bind ?_
    rintro X hx ⟨hdx,hox,hfx⟩
    refine (bound_interiors hm hp hsub ht hdx hox hg (hcg.continuousOn.mono hx)
      (a := b) (fun hb y hy ↦ he' hb y (hx hy))).bind ?_
    rintro Y hy ⟨hdy,hoy,hgy⟩
    obtain ⟨T,hT,hw,hc⟩ := ih Y hdy hoy
    refine ⟨T,hT,?_,hc⟩
    intro Z hz
    obtain ⟨hs,hpz⟩ := hw _ hz
    obtain ⟨K,hK⟩ := optional_height hox (hcf.mono hx) (hs.trans hy) hfx
    obtain ⟨L,hL⟩ := optional_height hoy (hcg.mono (hy.trans hx)) hs hgy
    refine ⟨hs, hpz.band_lift (C := max K L) hm hf hg ?_ ?_ ?_⟩
    · exact fun ha ↦ (hK ha).enlarge (le_max_left K L)
    · exact fun hb ↦ (hL hb).enlarge (le_max_right K L)
    · exact fun ha hb z h ↦ hfg ha hb z (hx (hy (hs h)))
  exact lift_band hbase hcf.continuousOn hcg.continuousOn (fun _ _ h ↦ h)

/-- Lemma 2.37 (pre:cover), external KP input. Transport both cell
presentations and the density assertion through an isometry. -/
theorem dense_piece_rotate (h : DensePieces (Piece S) E)
    (R : Point m ≃ₗᵢ[ℝ] Point m) : DensePieces (Piece S) (R '' E) := by
  obtain ⟨T,hT,hp,hc⟩ := h
  refine ⟨(fun W ↦ R '' W) '' T,hT.image _,?_,?_⟩
  · rintro _ ⟨W,hW,rfl⟩
    obtain ⟨hs,hw⟩ := hp W hW
    exact ⟨image_mono hs, hw.rotate R⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hR : R x ∈ closure (R '' ⋃₀ T) :=
      mem_closure_image R.continuous.continuousAt (hc hx)
    refine closure_mono ?_ hR
    rintro _ ⟨y,⟨W,hW,hy⟩,rfl⟩
    exact ⟨_, mem_image_of_mem _ hW, mem_image_of_mem _ hy⟩

/-- Lemma 2.37 (pre:cover), external KP input. First choose pieces
with a transverse direction, then rotate to make it the final axis.
Regularize the bands in these coordinates and undo the rotation. -/
theorem interior_dense (S : OMinimal) (m : ℕ) (hm : 0 < m) (U : Set (Point (m + 1)))
    (hd : S.DefSet U) (ho : IsOpen U)
    (ih : ∀ W : Set (Point m), S.DefSet W → IsOpen W → DensePieces (Piece S) W) :
    DensePieces (Piece S) U := by
  refine (directed_cover S _ (Nat.lt_succ_of_lt hm) U univ hd ho isOpen_univ univ_nonempty).bind ?_
  rintro W _ ⟨hdW,hoW,v,_,hv⟩
  obtain ⟨R,P,hp,hsub,ht⟩ := rotate_directed hv
  have hopen : IsOpen (R '' W) := R.toHomeomorph.isOpenMap _ hoW
  have hpieces : DensePieces (Piece S) (R '' W) :=
    (open_bands hm (rotate_defSet hdW R) hopen).bind
      (fun _ _ h ↦ dense_open_band hm hp hsub ht h ih)
  have he : R.symm '' (R '' W) = W := by rw [image_image]; simp
  exact he ▸ dense_piece_rotate hpieces R.symm

#print axioms optional_height
#print axioms dense_open_band
#print axioms dense_piece_rotate
#print axioms interior_dense

end DefinableGradient.KP
