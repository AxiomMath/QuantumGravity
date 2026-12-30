import QG.Scalar.Fields.Newton.Readings.HighArcComparison
import QG.Scalar.Fields.Newton.Readings.HighArcPhase
import QG.Scalar.Fields.Newton.Readings.HighArcExit
import QG.Scalar.Fields.Newton.Readings.HighQuadraticFlow
import QG.Scalar.Fields.Newton.Readings.HighFreeQuadratic

/-! Signed waiting on the physical rows. The free-graph comparison and
the arbitrary-order correction have the same leading unitary. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering
open Scattering.RadialRegistration (base before)
open Canonical
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Dynamics.Einstein

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Constants}
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "CoreJ" => movingEnergyCore Jc
local notation "EndJ" => Module.End ℂ CoreJ
local notation "Auto" => Unitary completedHilbert completedHilbert

variable {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {σ : Comparison completedHilbert} {pack : Packets (before c σ)} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F) (hFlat : R₀.upper.fit.flat = S.fit.flat)
    {L b d₀ : ℕ → ℝ} {B : ℕ → Finset ℕ} {t : ℝ}
    {y D : ℕ → ℝ → Amp} {a : ℕ → Amp → ℝ} {U Q : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}
    (h : HighExpansion c (uIcc 0 t) L y (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i) a U Q)
    (hL : Tendsto L atTop atTop) (hBound : ∀ᶠ n in atTop, |b n| ≤ 1)
    (hb : Tendsto b atTop (𝓝 0))
    (hEntry : ∀ s : ℕ → ℝ, BroadEntry c L b (fun n => toAmp c (y n (s n))))
    (hy : ∀ᶠ n in atTop, ∀ s, SmoothEnergy (y n s) ∧ Amplitude (toAmp c (y n s)))
    (hd : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, HighArcAt c (L n) (y n) (a n) q (D n q))
    (hLive : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t,
      let d := L n * xNorm 0 (y n q)^2
      (L n)^(99/100:ℝ)/4 ≤ d ∧ 0 < d₀ n ∧ d ∈ Icc (31/32*d₀ n) (33/32*d₀ n) ∧
        HighLive (c.mass*S.blocks.a) (d₀ n) (B n))
    (hCover : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, HighRadialCover S R₀
      (L n) (y n q) (a n (toAmp c (y n q))) ε)
    (hGap : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, ‖L n • flux (y n q)‖ + 2*(L n)^(9/10:ℝ) ≤
      L n*xNorm 0 (y n q)^2 + L n*a n (toAmp c (y n q)))

    (hContinuous : ∀ᶠ n in atTop,
      Continuous (fun s => ampLp (toAmp c (y n s))) ∧
        ∀ p, Continuous (fun s => ampLp (weightAmp (labelWeight p) (toAmp c (y n s)))))

include R₀ hFlat h hL hEntry hy hd hLive hContinuous

section
include hCover

include hBound in

/-- One phase and two-date evolution for the entire signed interval,
including the joint-column errors at varying pairs of dates. -/
theorem high_arc_evolution_cover :
    ∃ (V : ℕ → ℝ → ℝ → Auto) (θ : ℕ → ℝ → ℝ),
      BroadJointFlow Jc L t (-1/c.hbar) (fun n s => highFreeEnergy c + Q n s) V ∧
      (∀ᶠ n in atTop, θ n 0 = 0) ∧
      let W (n : ℕ) (s : ℝ) : Auto := pulseRadialWait (x := before c σ) F (-(L n*s)*c.hbar)
      let Z (n : ℕ) := broadArcFlow c (L n) (y n) (θ n) (W n)
      BroadComparison (base c) L (fun n => Z n 0 t) (fun n => V n 0 t) ∧
        BroadVariation Jc L t Z V := by
  let phase (n : ℕ) (θ : ℝ → ℝ) :=
    BroadColourPhase c (L n) t (y n)
      (fun q => highVelocity c (L n) (y n q) (D n q))
      (fun q => highAction c (L n) (y n q) (a n (toAmp c (y n q)))) θ
  have hPhase : ∀ᶠ n in atTop, ∃ θ, phase n θ := by
    filter_upwards [hy,hContinuous,h.continuous,h.regular,h.arc_line hd] with n hs hc ha hr hD
    exact high_arc_phase c (L n) t hs hc.1 hc.2 ha hr hD
      (fun s p => (hEntry (fun _ => s)).input.weighted n p)
  choose! θ hθ using fun n (hn : ∃ θ, phase n θ) => hn
  have hθ := hPhase.mono hθ
  obtain ⟨V,hV,hF⟩ := ((high_free_quadratic c hL _).add h.forms hL).flow hL
  obtain ⟨hPrice,hVariation⟩ := high_arc_comparison_cover S trial R₀ hFlat h hL hBound hEntry hy hd hLive
    hCover (θ := θ) hθ hV hF
  exact ⟨V,θ,hV,hθ.mono (fun _ hn => hn.1),hPrice,hVariation⟩

include hb in
/-- Integrate on the signed Hamilton orbit, retaining the phase on the
leading quadratic evolution. The last implication is the vacuum use of
the same joint expansion, once the tangent has been identified. -/
theorem high_arc_transfer_cover :
    let frame (n : ℕ) (s : ℝ) : Auto :=
      pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) s)
    let physical (n : ℕ) : Auto :=
      ((frame n 0).trans (pulseRadialWait (x := before c σ) F (L n*t))).trans (frame n t).symm
    ∃ V : ℕ → ℝ → ℝ → Auto, BroadJointFlow Jc L t (-1/c.hbar)
      (fun n s => highFreeEnergy c + Q n s) V ∧
      ∃ θ : ℕ → ℝ, BroadComparison (base c) L physical (fun n => broadPhased (V n 0 t) (θ n)) ∧
        ForwardExpansion Jc L physical (fun n => broadPhased (V n 0 t) (θ n)) ∧
        (FittedTangentAt completedSectors (fun n => V n 0 t) atTop →
          BroadVacuumTransfer (base c) completedSectors L (fun n => broadLabel c (L n) (y n) 0)
            (fun n => broadLabel c (L n) (y n) t) (fun n => pulseRadialWait (x := before c σ) F (L n*t))) := by
  intro frame physical
  obtain ⟨V,θ,hV,hZero,hPrice,hVariation⟩ :=
    high_arc_evolution_cover S trial R₀ hFlat h hL
      (hb.abs.eventually_le_const (by simp)) hEntry hy hd hLive hCover hContinuous
  refine ⟨V,hV,fun n => θ n t,?_⟩
  exact high_arc_exit F (y := y) (θ := θ) hL hZero hV hPrice hVariation

end

include hGap

include hBound in
theorem high_arc_evolution :
    ∃ (V : ℕ → ℝ → ℝ → Auto) (θ : ℕ → ℝ → ℝ),
      BroadJointFlow Jc L t (-1/c.hbar) (fun n s => highFreeEnergy c + Q n s) V ∧
      (∀ᶠ n in atTop, θ n 0 = 0) ∧
      let W (n : ℕ) (s : ℝ) : Auto := pulseRadialWait (x := before c σ) F (-(L n*s)*c.hbar)
      let Z (n : ℕ) := broadArcFlow c (L n) (y n) (θ n) (W n)
      BroadComparison (base c) L (fun n => Z n 0 t) (fun n => V n 0 t) ∧
        BroadVariation Jc L t Z V :=
  high_arc_evolution_cover S trial R₀ hFlat h hL hBound hEntry hy hd hLive
    (fun _ _ => hGap.mono fun _ hn q hq => Or.inl (hn q hq)) hContinuous

include hb in
theorem high_arc_transfer :
    let frame (n : ℕ) (s : ℝ) : Auto :=
      pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) s)
    let physical (n : ℕ) : Auto :=
      ((frame n 0).trans (pulseRadialWait (x := before c σ) F (L n*t))).trans (frame n t).symm
    ∃ V : ℕ → ℝ → ℝ → Auto, BroadJointFlow Jc L t (-1/c.hbar)
      (fun n s => highFreeEnergy c + Q n s) V ∧
      ∃ θ : ℕ → ℝ, BroadComparison (base c) L physical (fun n => broadPhased (V n 0 t) (θ n)) ∧
        ForwardExpansion Jc L physical (fun n => broadPhased (V n 0 t) (θ n)) ∧
        (FittedTangentAt completedSectors (fun n => V n 0 t) atTop →
          BroadVacuumTransfer (base c) completedSectors L (fun n => broadLabel c (L n) (y n) 0)
            (fun n => broadLabel c (L n) (y n) t) (fun n => pulseRadialWait (x := before c σ) F (L n*t))) :=
  high_arc_transfer_cover S trial R₀ hFlat h hL hb hEntry hy hd hLive
    (fun _ _ => hGap.mono fun _ hn q hq => Or.inl (hn q hq)) hContinuous

end QG.Scalar.Fields
