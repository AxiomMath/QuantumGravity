import QG.Scalar.Fields.SplitStress.LabSplitPair
import QG.Scalar.Fields.SplitStress.LabSplitAverage

/-! The finite cuts at any fixed positive width. The spatial metric and
the centre may vary independently before the proper-time average. -/

noncomputable section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Canonical.AppliedStress

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c}
  (V : Label → x.H.E) (T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E)
  (hV : Continuous V)
  (hT : ∀ v, Continuous (fun p : ℝ × Label × Label => T p.1 p.2.1 p.2.2 v))
  (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) {h : Mat3} (hh : h.PosDef)

/-- Average the symmetric, vacuum-subtracted pair of actual probes. -/
def labSplitCut (n : ℕ) (r : Space3) (i j : Index) : fifth x →ₗ[ℂ] x.H.E :=
  labSplitAverage (R := R) hρ (labSplitPoint V T R n i j)
    (labSplitPoint_continuousOn V T hV hT R n i j) hh r

theorem labSplitCut_smooth (n : ℕ) (i j : Index) (v : fifth x) :
    ContDiff ℝ ∞ (fun r => labSplitCut V T hV hT R hρ hh n r i j v) :=
  labSplitAverage_smooth (R := R) hρ (labSplitPoint V T R n i j)
    (labSplitPoint_continuousOn V T hV hT R n i j) hh v

/-- Applied continuity along any spatial frame curve, including histories
on closed strips. This precedes insertion of the moving waits. -/
theorem labSplitCut_continuous {I : Set ℝ} {g : Metric4}
    (hg : ∀ i j, ContinuousOn (fun p : Four => g p i j) {p | p.1 ∈ I})
    (hp : ∀ u : I, ∀ r : Space3, (spatialBlock (g (u.val,r))).PosDef)
    (r : Space3) (n : ℕ) (i j : Index) (v : fifth x) :
    Continuous (fun u : I => labSplitCut V T hV hT R hρ (hp u r) n r i j v) := by
  have hc : Continuous (fun u : I => spatialBlock (g (u.val,r))) :=
    continuous_pi fun k => continuous_pi fun l =>
      (hg k.succ l.succ).comp_continuous (continuous_subtype_val.prodMk continuous_const)
        (fun u => u.property)
  exact (labSplitAverage_continuousOn (R := R) hρ (labSplitPoint V T R n i j)
    (labSplitPoint_continuousOn V T hV hT R n i j) r v).comp_continuous hc (fun u => hp u r)

/-- The scalar test in the laboratory's finite-cut measurability condition. -/
theorem labSplitCut_measurable {I : Set ℝ} {g : Metric4}
    (hg : ∀ i j, ContinuousOn (fun p : Four => g p i j) {p | p.1 ∈ I})
    (hp : ∀ u : I, ∀ r : Space3, (spatialBlock (g (u.val,r))).PosDef)
    (r : Space3) (n : ℕ) (i j : Index) (v : fifth x) :
    Measurable (fun u : I => (⟪v.val, labSplitCut V T hV hT R hρ (hp u r) n r i j v⟫_ℂ).re) :=
  (Complex.continuous_re.comp (continuous_const.inner
    (labSplitCut_continuous V T hV hT R hρ hg hp r n i j v))).measurable

variable {Y : fifth x → ℝ → Label → x.H.E}
  (hPair : ∀ s z w (v u : fifth x), ⟪v.val, T s z w u⟫_ℂ = ⟪Y v s z, Y u s w⟫_ℂ)

include hPair

theorem labSplitCut_symmetric (n : ℕ) (r : Space3) (i j : Index) (v u : fifth x) :
    ⟪v.val, labSplitCut V T hV hT R hρ hh n r i j u⟫_ℂ =
      ⟪labSplitCut V T hV hT R hρ hh n r i j v, u.val⟫_ℂ :=
  labSplitAverage_symmetric (R := R) hρ (labSplitPoint V T R n i j)
    (labSplitPoint_continuousOn V T hV hT R n i j) hh
    (labSplitPoint_symmetric V T hPair R n i j h) r v u

/-- The two Gram tensors in the prescribed diagonal act on the original
offset input and vacuum, with the same test at each spatial point. -/
theorem labSplitCut_diagonal
    (hY : ∀ v s z, Graph (x.D.field z).operator (offset x s v.val) (Y v s z))
    (hVac : ∀ z, Graph (x.D.field z).operator x.o (V z))
    (r : Space3) (i j : Index) (v : fifth x) :
    ∃ F : ℕ → ℝ → Space3 → ℝ,
      (∀ n s a, let z := labSplitAxes c h (labSplitBump R n a)
        ∃ B D, bilinear x z (offset x s v.val) B ∧ bilinear x z x.o D ∧
          F n s a = frameRow (B - (‖v.val‖^2) • D) i j) ∧
      (∀ n, Integrable (fun p : ℝ × Space3 =>
        timeBump R ρ p.1 * labSplitSpace R ρ hρ r p.2 * F n p.1 p.2)) ∧
      ∀ n, ∫ s, timeBump R ρ s * ∫ a, labSplitSpace R ρ hρ r a * F n s a =
        (⟪v.val, labSplitCut V T hV hT R hρ hh n r i j v⟫_ℂ).re := by
  refine ⟨fun n s a => (⟪v.val, labSplitPoint V T R n i j h s a v⟫_ℂ).re,
    fun n s a => labSplitPoint_diagonal V T hPair hY hVac R n i j h s a v, ?_, ?_⟩
  · intro n
    exact labSplitAverage_diagonal_integrable (R := R) hρ (labSplitPoint V T R n i j)
      (labSplitPoint_continuousOn V T hV hT R n i j) hh r v
  · intro n
    exact labSplitAverage_diagonal (R := R) hρ (labSplitPoint V T R n i j)
      (labSplitPoint_continuousOn V T hV hT R n i j) hh r v

end QG.Scalar.Fields
