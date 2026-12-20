module

public import DefinableGradient.EscapeOriginalPositive
public import DefinableGradient.EscapeOriginalAxis
public import DefinableGradient.EscapeOriginalSphere
public import DefinableGradient.EscapeOriginalCrossings
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # An oscillatory trajectory escaping in a rational metric -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear
local notation "act" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)

open Escape

/-- Proposition 9.6 (prop:metric). All ten conclusions, with the
prescribed rational denominator, derivative and convergence rates,
spherical length, simple crossings and positive reparametrization. -/
theorem escape_original : EscapeMetricStatement := by
  intro j e b h hdata m hm k l hkl A hA s hs d v hv M hM F G hfg c θ ht
  obtain ⟨rfl,he,hb,_⟩ := hdata
  rw [show b = B from funext hb] at hM
  rw [show e = E from funext he] at ht
  have hv' : ∀ x y, d (triple x y) =
      (1 + x ^ 2) * (1 + (1 + x ^ 2) ^ k.val * ‖y‖ ^ 2) ^ l.val ∧
      v (triple x y) = ((2 : ℝ) ^ l.val * x * (d (triple x y))⁻¹) • act A y := hv
  have hr := rational hv' hM
  obtain ⟨ha,hd⟩ := analytic hv' hM
  have hc := combined hs k.pos l.pos hm hkl hA hv' hd
  have hK : 0 < K k.val l.val := by unfold K; positivity
  have hbound (w) := (hc w).1
  obtain ⟨hΛ,hell⟩ := elliptic hK.le hM hbound
  have htrans := transfer hK.le hM hbound ha hd
  have hrate := rates k.val hK (fun w ↦ (hc w).2) htrans
  have haxis (x) (hx : x ∈ Ioi (1 : ℝ)) :=
    axis hs k.pos l.pos hA hv' hd (fun w ↦ (htrans w).2.1) x hx
  have hpath (t) (h : t ∈ Ioi (1 : ℝ)) := orbit hs k.pos hA hv' ht h
  have hder (t) (h : t ∈ Ioi (1 : ℝ)) := (hpath t h).2.2.2
  have hθ (t) (h : t ∈ Ioi (1 : ℝ)) := (ht t h).2
  have hF (x y) := (hfg x y).1
  have hG (x y) := (hfg x y).2
  have hreg := orbit_smooth hd hder
  obtain ⟨hflow,hescape⟩ := physical hF hM hθ hder
  refine ⟨hr,ha,⟨_,hΛ,hell⟩,hrate,fun x hx ↦
    (haxis x hx).2.2.trans (haxis x hx).1,hflow,hescape,?_,?_,
    positive hF hG hθ hreg hflow⟩
  · apply Escape.length k.val
    intro t h
    obtain ⟨_,h₁,h₂,h₃⟩ := sphere hs hA ht h (hpath t h).1 (hpath t h).2.1
    exact h₁.trans (h₂.trans h₃)
  · intro T h
    obtain ⟨_,t,ht',_,hc',_,hn⟩ := crossings hs k.pos ht h
    exact ⟨t,ht',hc',hn⟩

#check @escape_original
#print axioms escape_original

end DefinableGradient.Examples
