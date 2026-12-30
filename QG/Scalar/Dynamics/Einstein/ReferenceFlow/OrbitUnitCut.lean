import QG.Scalar.Fields.Newton.Cubic.HighOrbitCut
import QG.Scalar.Fields.Newton.Evolution.HighSolvedGrowth
import QG.Scalar.Fields.Newton.Evolution.HighSolvedMargin
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitUnitClamp
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitUnitEntry
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitUnitScreen

/-! The active unit-strength cut at a moving prefix of a signed solution. -/

noncomputable section

open Filter Set
open scoped BigOperators

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition QG.Spectral Radiation
open Witness QG.Approximation Scattering Canonical Fields
open Geometry.Dirichlet (freeSpace)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Laboratory (newtonGradient newtonPoint newtonSignedLabel newtonSignedValue newtonWindowCost NewtonKernelPair)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-- The clamped physical solution supplies the moving cut and its implementing
screen. The second label derivative is read on the original arc along the
whole signed prefix. -/
theorem orbit_unit_cut {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {U : UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (bnd : PhysicalRadialBounds S.low U) (hU : U.fit = S.fit)
    (hr : F.radial = RadialRegistration.factor S.core bnd)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows)
    (hPay : ∀ᶠ j in atTop, broadThinCost bits ℓ j ≤ |rate j|)
    (hThin : S.blocks.a ≤ broadThinCap c) (ha : S.blocks.a ≤ highFlightCap c)
    (hSlow : ∀ᶠ j in atTop, bits j ≤ j) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    {L : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {T : ℝ} {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    (hL : Tendsto L atTop atTop) (hx : BroadEntry c L (fun _ => 1) x)
    (hHigh : OrbitActiveRange c S.design.windows L x)
    (hCap : ∀ᶠ n in atTop, xNorm 0 (toEnergy c (x n))^2 ≤ 2)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hArc : ∀ᶠ n in atTop, ∃ hl : 0 < L n, HighSolvedArc S trial hl (B n) (x n) T (y n) (z n) (grad n))
    (hSmall : ∀ᶠ n in atTop, ∀ q, |q| ≤ T →
      xNorm 2 (y n q) ≤ min 1 (Real.sqrt (c.mass*S.blocks.a)/4))
    (hBound : ∀ m, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ q, |q| ≤ T → xNorm m (y n q) ≤ C)
    (hGrad : ∃ M ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ q, |q| ≤ T →
      X 2 (grad n (y n q)) ∧ xNorm 2 (grad n (y n q)) ≤ M ∧
      ∀ u ∈ Ioc (0 : ℝ) 1, normAmp ((Metric.ball (0 : Space3) u).indicator (grad n (y n q))) ≤
        M * Real.sqrt u)
    {t : ℝ} (ht : |t| < T) {s : ℕ → ℝ} (hs : ∀ n, s n ∈ uIcc 0 t) :
    ∃ (w : ℕ → Amp) (W : ℕ → Tangent), BroadEntry c L (fun _ => 1) w ∧
      (∀ᶠ n in atTop, w n = toAmp c (y n (s n))) ∧
      CutExpansion completedSectors c.hbar L
        (fun n => particleFlight (D.factors F p (RadialRegistration.operating S.core o))
          completedSectors (L n) (s n) (toEnergy c (x n)) (toEnergy c (w n))) W ∧
      OrbitUnitScreen S trial L B z s W := by
  obtain ⟨R, htR, hRT⟩ := exists_between ht
  have hR := (abs_nonneg t).trans htR.le
  have hInside {q : ℝ} (hq : q ∈ uIcc 0 t) : |q| < R := by
    have hZero : (0 : ℝ) ∈ Icc (-|t|) |t| := ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩
    exact (abs_le.mpr (uIcc_subset_Icc hZero (abs_le.mp le_rfl) hq)).trans_lt htR
  obtain ⟨clamped, hClamped⟩ := (hArc.mono fun _ ⟨_, h⟩ => orbit_unit_clamp S trial h hR hRT.le).choice
  have hPath : ∀ᶠ n in atTop, ∃ (r : ℝ) (V : ↥freeSpace → ℝ),
      solves r (grad n) (toEnergy c (x n)) (y n) T ∧ NewtonKernelPair V ∧
      (∀ {f : Amp}, Amplitude f → ∀ h : X 2 (toEnergy c f),
        V (trialStrongPoint h) = ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) ∧
      ∀ q, |q| ≤ T → X 2 (grad n (y n q)) ∧
        newtonPoint (grad n (y n q)) =
          newtonPoint (y n q) + newtonGradient V (newtonPoint (y n q)) := by
    filter_upwards [hArc] with n hn
    obtain ⟨hl, h⟩ := hn
    refine ⟨2, highBank S trial hl (B n), ⟨h.solution.1, ?_⟩, h.price.1, h.value, ?_⟩
    · intro q hq
      exact h.solution.2 q (Icc_subset_Icc (by linarith) (by linarith) hq)
    · intro q _
      exact ⟨(h.gradient q).1 2, (h.gradient q).2⟩
  have hEnergy := hArc.mono fun _ hn => hn.choose_spec.incident.2
  have hFloor := (high_orbit_floor hW hL hHigh).mono fun _ hn => hn.2
  obtain ⟨filled, hFilled, hEntry⟩ := orbit_unit_entry S trial windows hPay hThin hL hFloor hLive
    hPath hx hEnergy hSmall hBound hGrad hR hRT (hClamped.mono fun _ hn => hn.2.1)
  have hReady := hClamped.and hFilled
  have hAgree : ∀ᶠ n in atTop, ∀ q, |q| ≤ R → filled n q = y n q := by
    filter_upwards [hReady] with n hn q hq
    rw [hn.2]
    exact hn.1.1 q hq
  have hAgreeZ : ∀ᶠ n in atTop, ∀ q, |q| ≤ R → filled n q = z n q := by
    filter_upwards [hAgree, hArc] with n hn hArcN q hq
    obtain ⟨_, h⟩ := hArcN
    exact (hn q hq).trans (h.agree q (hq.trans hRT.le)).symm
  have hMargin := high_solved_margin S trial ha hWide hW hSlow hL hHigh hCap hLive hArc
  have hGap : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, ‖L n • flux (filled n q)‖ + 2*(L n)^(9/10:ℝ) ≤
      L n*xNorm 0 (filled n q)^2 + L n *
        (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c (filled n q)) (L n) i) := by
    filter_upwards [hAgreeZ, hMargin] with n hn hMarginN q hq
    rw [hn q (hInside hq).le]
    exact hMarginN q
  obtain ⟨_, Q, _, hSecond, V, _, hCut⟩ :=
    high_orbit_cut S trial D F p o bnd hU hr windows hRate hW hL hx hHigh (y := filled) hCap
      (hReady.mono fun _ ⟨⟨_, _, small, _, _, _, _⟩, he⟩ => by simpa only [he] using small)
      hLive hEntry
      (hReady.mono fun _ ⟨⟨_, _, _, labels, _, _, _⟩, he⟩ => by simpa only [he] using labels)
      (hReady.mono fun _ ⟨⟨_, _, _, _, continuous, _, _⟩, he⟩ => by simpa only [he] using continuous)
      (hReady.mono fun _ ⟨⟨_, _, _, _, _, start, _⟩, he⟩ => by simpa only [he] using start)
      (hReady.mono fun _ ⟨⟨_, _, _, _, _, _, equation⟩, he⟩ q hq => by
        rw [he]
        exact equation q (hInside hq)) hGap
  obtain ⟨hEndEntry, W, hEndCut, hScreen⟩ := hCut s hs
  refine ⟨fun n => toAmp c (filled n (s n)), W, hEndEntry, ?_, hEndCut,
    Q, fun n => V n 0 (s n), ?_, hScreen⟩
  · filter_upwards [hAgree] with n hn
    rw [hn (s n) (hInside (hs n)).le]
  · filter_upwards [hSecond, hAgreeZ] with n hSecondN hn q hq
    have hqt := uIcc_subset_uIcc_left (hs n) hq
    rw [← hn q (hInside hqt).le]
    exact hSecondN q hqt

end QG.Scalar.Dynamics.Einstein
