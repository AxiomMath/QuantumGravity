import QG.Oscillator.Sites
import QG.Oscillator.Words
import QG.Cutoffs.Counts

/-! The successive graphs and mixed columns on the actual finite laws. -/

noncomputable section
namespace QG.Oscillator
open ScalarModel Cutoffs Construction

variable {H : Hilbert} {g s n : ℕ} {hbar : ℝ} {hh : 0 < hbar}
    {B : Resolution g s} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)}
    {b : Series} {d : ℕ} {w : Wall} {q : SymbolPoly (g+s)} {r : H.E}
    {A : ScalarModel.Oscillator H hbar g s}

namespace FiniteModel
variable (h : FiniteModel hh B U b d w q r A) (hn : 0 < g+s)
include h hn

theorem smooth_mark (m : Mark n) {f : Sample n → H.E} (hf : SmoothFamily hh U f) :
    ∃ y : Sample n → H.E, SmoothFamily hh U y ∧
      ∀ z, Graph (action A.dyn z m) (f z) (y z) := by
  cases m with
  | energy => exact h.smooth_energy hf
  | heat i => exact h.smooth_insert hn (i,.heat) hf continuous_fst continuous_snd
  | disp i => exact h.smooth_insert hn (i,.displacement) hf continuous_fst continuous_snd
  | gen i => exact h.smooth_insert hn (i,.generator) hf continuous_fst continuous_snd
  | dir i =>
    obtain ⟨y,hs,hy⟩ := hf.field B (show Continuous (fun z : Sample n => (z.1 i).2.1) by fun_prop)
    refine ⟨y,hs,fun z => ?_⟩
    rw [action,h.field]
    exact hy z

private def run : Mixed n → {f : Sample n → H.E // SmoothFamily hh U f}
  | [] => ⟨_,h.smooth_vacuum hn⟩
  | m :: t =>
    let y := h.smooth_mark hn m (run t).property
    ⟨y.choose,y.choose_spec.1⟩

/-- Each word starts at the very same oriented ground and reuses the chosen suffix. -/
def values : Values H := fun _ l => (h.run hn l).val

theorem runs : Runs A.dyn (h.values hn) where
  start _ _ := rfl
  step _ m t z := (h.smooth_mark hn m (h.run hn t).property).choose_spec.2 z
  regular _ t _ _ := (h.run hn t).property.continuous.continuousOn

theorem smooth_terms (l : Terms n) : SmoothFamily hh U (combine (h.values hn) l) := by
  induction l with
  | nil => exact fun _ => ⟨fun _ => 0,continuous_const,fun _ =>
      Recognition.graphMem.mpr (Submodule.zero_mem _)⟩
  | cons a l ih =>
    rcases a with ⟨c,t⟩
    intro k
    obtain ⟨u,hu,h₁⟩ := (h.run hn t).property k
    obtain ⟨v,hv,h₂⟩ := ih k
    refine ⟨_, (hu.const_smul c).add hv, fun z => ?_⟩
    rw [combineCons]
    exact Recognition.graphMem.mpr ((numberOp hh U k).graph.add_mem
      ((numberOp hh U k).graph.smul_mem c (Recognition.graphMem.mp (h₁ z)))
      (Recognition.graphMem.mp (h₂ z)))

/-- Repeated increments and independent directions, in derivative order. -/
theorem mixed (l : Pattern n) (δ : List (Fin n)) :
    let y := combine (h.values hn) (derivatives hbar l δ)
    SmoothFamily hh U y ∧ ∀ z : Sample n, ColumnAt A.dyn l z.1 δ z.2 (y z) :=
  ⟨h.smooth_terms hn _,(h.runs hn).mixed (oscillatorHalfStep A) l δ⟩

end FiniteModel

variable {c : Constants} (p : Plan c) (ref : ∀ a, (p.H a).E) (L : InfiniteLaws p)

def finiteValues : FiniteValues (siteOperators p ref L).regulator :=
  fun a ⟨d,w⟩ => if hd : Even d then
    (siteOperators_model p ref L a d hd w).values (Nat.add_pos_left a.hg _)
  else fun _ _ _ => 0

theorem finiteValues_even (a : Site) (d : ℕ) (hd : Even d) (w : Wall) :
    finiteValues p ref L a (d,w) =
      (siteOperators_model p ref L a d hd w).values (Nat.add_pos_left a.hg _) := by
  unfold finiteValues
  exact dite_eq_left hd

theorem finiteRuns : FiniteRuns (siteOperators p ref L).regulator (finiteValues p ref L) := by
  intro a d hd _ w
  rw [finiteValues_even p ref L a d hd]
  exact (siteOperators_model p ref L a d hd w).runs (Nat.add_pos_left a.hg _)

theorem finiteColumns (a : Site) (d : ℕ) (hd : Even d) (w : Wall)
    (l : Pattern n) (δ : List (Fin n)) :
    let y := combine (finiteValues p ref L a (d,w)) (derivatives c.hbar l δ)
    SmoothFamily c.quantum (p.coordinates a) y ∧ ∀ z : Sample n,
      ColumnAt ((siteOperators p ref L).law a (some (d,w))).dyn l z.1 δ z.2 (y z) := by
  rw [finiteValues_even p ref L a d hd]
  exact (siteOperators_model p ref L a d hd w).mixed (Nat.add_pos_left a.hg _) _ _

end QG.Oscillator
