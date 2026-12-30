import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedExtract
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedBasis

/-! The physical clock-block analysis in the ordered old coordinates. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedAnalysis

open MovingCellInternal (Allowed complement)
open MovingDigitSupply (digits)
open GlobalTableSpectrum (floor)
open OccupiedStopped (StoppedRows CoefficientsMeasurable)
open OccupiedFourier (signedTransform mask)
open OccupiedExtract (coefficient)
open private cellEvent cellEvent_measurable from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReleaseFibre

/-- At one stored-frequency band, the two orientations share the
ordered multiplicity basis. The event keeps the actual label and η. -/
structure Axes (H : Hilbert) (μ : Measure Front.Fine) (a : Cell) where
  vector : Bool × Allowed (digits a.scaleIndex) → Lp H.E 2 (μ.prod (volume : Measure ℝ))
  ortho : Orthonormal ℂ vector
  support : ∀ i, ∀ᵐ e ∂μ.prod (volume : Measure ℝ), vector i e ≠ 0 → e ∈ cellEvent a
  total : ∀ d : Lp H.E 2 (μ.prod (volume : Measure ℝ)), (∀ᵐ e ∂μ.prod (volume : Measure ℝ),
    d e ≠ 0 → e ∈ cellEvent a) → d ∈ closure (Submodule.span ℂ (range vector) :
      Set (Lp H.E 2 (μ.prod (volume : Measure ℝ))))

def Axes.read {H : Hilbert} {μ : Measure Front.Fine} {a : Cell}
    (A : Axes H μ a) (side : Bool) :
    (complement (digits a.scaleIndex)).E →ₗᵢ[ℂ] Lp H.E 2 (μ.prod (volume : Measure ℝ)) :=
  OccupiedBasis.read A.vector A.ortho side

/-- Choose the axes only once for each dyad, time sign and mesh index. -/
abbrev Ordered (H : Hilbert) (μ : Measure Front.Fine) (n : ℕ) :=
  ∀ a : Cell, a.parity = false → floor n ≤ a.scaleIndex → a.band.Nonempty → Axes H μ a

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}
    (I : Canonical.BH.Inputs B)
    (common : ∀ R, (I.released.placement R).labelMeasure =
      (I.released.placement (r 0)).labelMeasure)
    {n : ℕ} (G : Ordered x.H (I.released.placement (r 0)).labelMeasure n)

/-- All release radii read the same axes on the one physical measure. -/
def bandAxes (R : ℝ) (a : Cell) (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) :
    Axes x.H (I.released.placement R).labelMeasure {a with parity := false} :=
  (common R).symm ▸ G {a with parity := false} rfl ha.1 ha.2

theorem finiteLabels [SFinite (I.released.placement (r 0)).labelMeasure]
    (R : ℝ) (he : (I.released.placement R).labelMeasure =
      (I.released.placement (r 0)).labelMeasure) :
    SFinite (I.released.placement R).labelMeasure :=
  he.symm ▸ inferInstanceAs (SFinite (I.released.placement (r 0)).labelMeasure)

theorem scale (hfloor : 5 * ((floor n : ℝ) + 1 / 2) ^ 4 ≤ r B.clock.s.floor)
    (a : Cell) (hj : B.clock.s.floor ≤ a.dyad) : floor n ≤ a.scaleIndex :=
  MovingMesh.scaleIndex_ge_of_radius _ _ (hfloor.trans
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj))

theorem positive (j : ℕ) : 0 < r j := by unfold r; positivity

variable [hfinite : ∀ j, SFinite (I.released.placement (r j)).labelMeasure]
    (b : Radius) (rows : StoppedRows I)
    (hm : ∀ j hj hr side, CoefficientsMeasurable I rows j hj hr side)

include hfinite

private def live (a : Cell) (hj : B.clock.s.floor ≤ a.dyad) (hr : 0 < r a.dyad)
    (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) :
    Between (B.clock.H a.dyad) (OccupiedSynthesis.E c n a) :=
  (coefficient I a.dyad ((bandAxes I common G (r a.dyad) a ha).read a.parity)
    b.b a (floor n)).comp (signedTransform I a.dyad rows hj hr (hm _ hj hr) a.positive)

/-- The signed stopped input, masked in the working window, screened
in travelling momentum and read by the parity adjoint. -/
def analyse (a : Cell) : Between (B.clock.H a.dyad) (OccupiedSynthesis.E c n a) :=
  if h : B.clock.s.floor ≤ a.dyad ∧ floor n ≤ a.scaleIndex ∧ a.band.Nonempty then
    live I common G b rows hm a h.1 (positive a.dyad) h.2
  else 0

private theorem analyse_live (a : Cell) (hj : B.clock.s.floor ≤ a.dyad) (hr : 0 < r a.dyad)
    (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) :
    analyse I common G b rows hm a = live I common G b rows hm a hj hr ha :=
  dite_eq_left (And.intro hj ha)

theorem analyse_apply (a : Cell) (hj : B.clock.s.floor ≤ a.dyad) (hr : 0 < r a.dyad)
    (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) (u : (B.clock.H a.dyad).E) :
    analyse I common G b rows hm a u =
      coefficient I a.dyad ((bandAxes I common G (r a.dyad) a ha).read a.parity)
        b.b a (floor n) (signedTransform I a.dyad rows hj hr (hm _ hj hr) a.positive u) :=
  DFunLike.congr_fun (analyse_live I common G b rows hm a hj hr ha) u

theorem fromLine (a : Cell) (v : (B.clock.H a.dyad).E) :
    analyse I common G b rows hm a (MovingOldAnalysis.lineProjection B.clock a v) =
      analyse I common G b rows hm a v := by
  unfold analyse
  split
  · rename_i h
    exact congrArg (coefficient I a.dyad ((bandAxes I common G (r a.dyad) a h.2).read a.parity)
        b.b a (floor n))
      (OccupiedFourier.signedTransform_project I rows a h.1 (positive _) (hm _ h.1 _) v)
  · simp only [zero_apply]

def weight (j : ℕ) (u : (B.clock.H j).E) (a : Cell) : ℝ :=
  ‖if ha : a.dyad = j then analyse I common G b rows hm a
    (cast (congrArg (fun k => (B.clock.H k).E) ha.symm) u) else 0‖

private theorem parity_budget (j : ℕ) (hj : B.clock.s.floor ≤ j) (hr : 0 < r j)
    (u : (B.clock.H j).E) (a : Cell) (h : a.dyad = j) :
    weight I common G b rows hm j u {a with parity := false} ^ 2 +
      weight I common G b rows hm j u {a with parity := true} ^ 2 ≤
      ‖mask I j a (signedTransform I j rows hj hr (hm _ hj hr) a.positive u)‖ ^ 2 := by
  subst j
  let v := signedTransform I a.dyad rows hj hr (hm _ hj hr) a.positive u
  simp only [weight, dite_true, cast_eq]
  by_cases ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty
  · let A := bandAxes I common G (r a.dyad) a ha
    rw [analyse_live I common G b rows hm {a with parity := false} hj hr ha,
        analyse_live I common G b rows hm {a with parity := true} hj hr ha]
    exact OccupiedExtract.parity I a.dyad (A.read false) b.b a (A.read true)
      (OccupiedBasis.read_orthogonal A.vector A.ortho) (floor n) v
  · have hz (p : Bool) : analyse I common G b rows hm {a with parity := p} u = 0 :=
      MovingInactiveRow.state_eq_zero (a := {a with parity := p}) x ha _
    rw [hz, hz, norm_zero, norm_zero]
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using sq_nonneg ‖mask I a.dyad a v‖

/-- The dyadic budget used in the square-root defect is paid by the
original clock block, including both time signs and both orientations. -/
theorem budget (j : ℕ) (u : (B.clock.H j).E) (s : Finset Cell) :
    ∑ a ∈ s, ‖if ha : a.dyad = j then analyse I common G b rows hm a
        (cast (congrArg (fun k => (B.clock.H k).E) ha.symm) u) else 0‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  by_cases hj : B.clock.s.floor ≤ j
  · have h := OccupiedBudget.budget I j rows hj (positive j) (hm _ hj _) u
      (weight I common G b rows hm j u)
      (parity_budget I common G b rows hm j hj (positive j) u) s
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) h
    intro a _
    by_cases ha : a.dyad = j
    · rw [ite_eq_left ha]
      rfl
    · simp only [ite_eq_right ha, dite_eq_right ha, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  · refine le_trans (le_of_eq (Finset.sum_eq_zero ?_)) (sq_nonneg _)
    intro a _
    by_cases ha : a.dyad = j
    · subst j
      have hz : analyse I common G b rows hm a = 0 :=
        dite_eq_right (fun h => hj h.1)
      simp only [dite_true, hz, zero_apply, norm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0)]
    · simp only [dite_eq_right ha, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

theorem high_budget (j : ℕ) (hj : B.clock.s.floor ≤ j) (hr : 0 < r j)
    (u : (B.clock.H j).E) (t : ℝ) (s : Finset Cell) :
    ∑ a ∈ s, (if a.dyad = j ∧ t + 1 ≤ a.mid then
      weight I common G b rows hm j u a ^ 2 else 0) ≤
      ‖OccupiedBudget.high I j t (signedTransform I j rows hj hr (hm _ hj hr) true u)‖ ^ 2 +
      ‖OccupiedBudget.high I j t (signedTransform I j rows hj hr (hm _ hj hr) false u)‖ ^ 2 :=
  OccupiedBudget.high_budget I j rows hj hr (hm _ hj hr) u (weight I common G b rows hm j u)
    (parity_budget I common G b rows hm j hj hr u) t s

end QG.Scalar.Binding.OccupiedAnalysis
