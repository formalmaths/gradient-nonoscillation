module

public import DefinableGradient.RowsStack

/-! # The common smooth cell and the selected packet -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

variable {S : OMinimal} {m n q : ℕ+} {U V : Set (Point m)} {Z : Set (Point n)}
  {D : Set (Point m × Point n)} {f : Point m × Point n → Point q} {r : ℕ}
  {𝓣 : Set (Set (Point m))}

/-- Lemma 3.10 (lem:rows), the paired functions in the cell selection. -/
def item (f : Point m × Point n → Point q) (g : Point m → Point n) (y : Point m) :=
  concatenate (g y) (f (y, g y))

/-- Lemma 3.10 (lem:rows), the graph of a pair and its value under f. -/
theorem item_def (hd : U ×ˢ Z ⊆ D) (hf : DefPairMap S D f) (hs : V ⊆ U)
    {g : Point m → Point n} (hg : S.DefMap V g) (hz : MapsTo g V Z) :
    S.DefMap V (item f g) := by
  let d := n.val + q.val
  let x := last m.val d
  have h₁ : Tuple (fun t ↦ fstCoord n.val q.val (x t)) :=
    fun i ↦ second m.val d (i.castAdd q.val)
  have h₂ : Tuple (fun t ↦ last n.val q.val (x t)) := fun i ↦ second m.val d (i.natAdd n.val)
  have hk := Nat.add_pos_left m.pos d
  have hg' := graph hg hk m.pos (first _ _) h₁
  have hf' := graph (packed_def hf) hk (Nat.add_pos_left m.pos _)
    ((first m.val d).cat h₁) h₂
  apply map_of_test
  apply iff_test (hg'.conj hf')
  intro t
  simp only [packed,mem_preimage,joint,Function.comp_apply,unpack_cat]
  constructor
  · rintro ⟨⟨hu,he⟩,_,he'⟩
    rw [he] at he'
    exact ⟨hu,(split_coords (n := n.val) (m := q.val) (x t)).symm.trans
      (by rw [he,he']; rfl)⟩
  · rintro ⟨hu,he⟩
    change x t = _ at he
    rw [he,item,fstCoord_concat,last_concat]
    exact ⟨⟨hu,rfl⟩,hd ⟨hs hu,hz hu⟩,rfl⟩

/-- Lemma 3.10 (lem:rows), the exact packet j in dimension 1 + r(n+q). -/
def packetMap (f : Point m × Point n → Point q) (z : Fin r → Point m → Point n)
    (y : Point m) := stack (fun l ↦ item f (z l) y)

/-- Lemma 3.10 (lem:rows), the packet's range is bounded by the common
bounds on Z and f(U × Z), independently of continuity of the selectors. -/
theorem packet_bound (hb : Bornology.IsBounded Z)
    (hfb : Bornology.IsBounded (f '' (U ×ˢ Z))) (hs : V ⊆ U)
    {z : Fin r → Point m → Point n} (hz : ∀ l, MapsTo (z l) V Z) :
    Bornology.IsBounded (packetMap f z '' V) := by
  obtain ⟨K,hK⟩ := hb.exists_norm_le
  obtain ⟨L,hL⟩ := hfb.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (r * (Real.sqrt (K^2+L^2))^2),?_⟩
  rintro _ ⟨y,hy,rfl⟩
  apply stack_bound
  intro l
  rw [Real.le_sqrt (norm_nonneg _) (by positivity),item,Fourth.norm_cat]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hK _ (hz l hy)) _)
    (pow_le_pow_left₀ (norm_nonneg _) (hL _ (mem_image_of_mem f ⟨hs hy,hz l hy⟩)) _)

/-- Lemma 3.10 (lem:rows), choose the common C² cell for all the pairs
by encoding them in the displayed order. Projecting recovers both functions
on that cell, and the joint map is the required C² packet. -/
theorem packet_data (hT : CompleteOpenFamily (m := m) S U 𝓣) (hv : V ∈ 𝓣)
    (hb : Bornology.IsBounded Z) (hd : U ×ˢ Z ⊆ D) (hf : DefPairMap S D f)
    (hfb : Bornology.IsBounded (f '' (U ×ˢ Z))) {z : Fin r → Point m → Point n}
    (hz : ∀ l, S.DefMap V (z l) ∧ MapsTo (z l) V Z) :
    ∃ W ∈ 𝓣, W ⊆ V ∧ IsOpen W ∧ SmoothCell S W ∧
      (∀ l, S.DefMap W (z l) ∧ MapsTo (z l) W Z ∧ ContDiffOn ℝ 2 (z l) W ∧
        ContDiffOn ℝ 2 (fun u ↦ f (u, z l u)) W) ∧
      Packet (m := m) (p := length r (n.val + q.val)) S W (packetMap f z) ∧
      ContDiffOn ℝ 2 (packetMap f z) W := by
  obtain ⟨hs,hdef⟩ := hT.members _ hv
  have hp : S.DefMap V (packetMap f z) := stack_def m.pos hdef
    (fun l ↦ item_def hd hf hs (hz l).1 (hz l).2)
  obtain ⟨W,hw,hsub,hwd,hwo,hcell,hc⟩ :=
    smooth_cell hT hv (length r (n.val + q.val)).pos hp
  have hb' := packet_bound hb hfb hs (fun l ↦ (hz l).2)
  refine ⟨W,hw,hsub,hwo,hcell,?_,⟨hb'.subset (image_mono hsub),hc.of_le (by norm_num),
    S.defMap_subset m.pos (length r (n.val + q.val)).pos hp hwd hsub⟩,hc⟩
  intro l
  have h : ContDiffOn ℝ 2 (item f (z l)) W :=
    ((extract l).contDiff.comp_contDiffOn hc).congr
      (fun y _ ↦ (extract_stack (fun j ↦ item f (z j) y) l).symm)
  have hpair : ContDiffOn ℝ 2 (fun y ↦ (z l y,f (y, z l y))) W :=
    ((unpack n.val q.val).contDiff.comp_contDiffOn h).congr (fun _ _ ↦ (unpack_cat _ _).symm)
  exact ⟨S.defMap_subset m.pos n.pos (hz l).1 hwd hsub,
    fun _ hy ↦ (hz l).2 (hsub hy),hpair.fst,hpair.snd⟩

#print axioms item
#print axioms item_def
#print axioms packetMap
#print axioms packet_bound
#print axioms packet_data

end DefinableGradient.NormalChart.Rows
