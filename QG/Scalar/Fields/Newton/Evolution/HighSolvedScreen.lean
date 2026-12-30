import QG.Scalar.Fields.Newton.Evolution.HighSolvedGrowth
import QG.Scalar.Fields.Newton.Readings.HighScreenControl
import QG.Scalar.Fields.Newton.Readings.HighScreenConvergence

/-! The actual Hessian and all four of its physical derivatives
control the signed fluctuation on every prefix of the solved arc. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (lower_X xNorm_nonneg)
open QG.Spectral QG.Scalar.Dynamics.Radiation
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Geometry (AmpCore amplitudePoint TangentBound)
open private high_live_energy_tendsto from QG.Scalar.Fields.Newton.Evolution.HighLiveCurve

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

local notation "J[" c "]" => completedSectors.jointEnergy (Constants.hbar c) 1
local notation "EndJ[" c "]" => Module.End ℂ (movingEnergyCore J[c])
local notation "Auto" => Unitary completedHilbert completedHilbert

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)

include ha hWide hAngular

/-- The symmetrizer estimate is uniform in the signed exit date and
the evolution implementing the quadratic coefficient. The direct
comparison uses the X₁ residual of the polarized variation against
the actual Hamiltonian of the incident bank. -/
theorem high_solved_screen :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {hL : 0 < L} {B : Finset ℕ} {x : Amp} {τ : ℝ} {y z : ℝ → Amp} {grad : Amp → Amp},
      HighSolvedArc S trial hL B x τ y z grad →
      L^(99/100:ℝ) ≤ L*xNorm 0 (toEnergy c x)^2 →
      HighLive (c.mass*S.blocks.a) (L*xNorm 0 (toEnergy c x)^2) B →
      (1 + (τ+1))*xNorm 6 (toEnergy c x) ≤ δ →
      ∀ {t : ℝ}, |t| ≤ τ → ∀ {Q : ℝ → EndJ[c]} {V : Auto},
      (∀ s ∈ uIcc 0 t, HighSecond c (toAmp c (z s))
        (fun f => ∑ i ∈ B, newtonSignedValue S.design trial.stages f L i) (Q s)) →
      ∀ H : HighScreenFlow c t (fun s => highFreeEnergy c + Q s) V,
        let ε := C*xNorm 6 (toEnergy c x)
        (‖H.T.symm.toContinuousLinearMap‖ ≤ 2 ∧ |H.p t - t| ≤ ε * |t| ∧
          ∀ v, ∀ hv : AmpCore c v,
            ‖H.T.symm (amplitudePoint hv.2) - amplitudePoint hv.2‖ ≤
              |t| * 2 * (|-1/c.hbar| * Real.sqrt c.hbar * (8 * ε * xNorm 1 v))) ∧
        QG.Scalar.Dynamics.Einstein.OrbitScreenTest c t
        (fun s => highPhaseSymmetrizer (highBank S trial hL B) (newtonPoint (y s))) H.tangent := by
  obtain ⟨C,δ,hC,hδ,hGrowth⟩ := high_solved_growth S trial ha hWide hAngular (m := 6) le_rfl
  refine ⟨C,δ,hC,hδ,?_⟩
  filter_upwards [hGrowth] with L hGrowthL
  intro hL B x τ y z grad h hClock hLive hSmall t ht Q V hSecond H ε
  have hτ := (abs_nonneg _).trans ht
  have hSub := uIcc_subset_Icc (abs_le.mp (abs_zero.le.trans hτ)) (abs_le.mp ht)
  have hs {s : ℝ} (h : s ∈ uIcc 0 t) : |s| ≤ τ := abs_le.mpr (hSub h)
  have hEnd := lt_add_one τ
  obtain ⟨hSize,hTime,hBound⟩ := hGrowthL h hτ hClock hLive hSmall
  have hε : 0 ≤ ε := mul_nonneg hC.le (xNorm_nonneg _ _)
  have hShort : 4 * |t| * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) hε).trans hTime
  refine H.control (a := fun f => ∑ i ∈ B, newtonSignedValue S.design trial.stages f L i)
    h.price.1 h.price.2.1 h.invariant h.value h.solution (ht.trans_lt hEnd) ?_ ?_
    hε hSize hShort (fun s hS => (hBound s hS).2.2.1)
    (fun s hS => (hBound s ((hs hS).trans hEnd.le)).2.2.2.1)
    (fun s hS => (hBound s ((hs hS).trans hEnd.le)).2.2.2.2)
  · intro s hS
    rw [← h.agree s (hs hS)]
    exact (h.labels s).2
  · intro s hS
    rw [← h.agree s (hs hS)]
    exact hSecond s hS

/-- The annular small-input limit and the fixed-date tangent follow
from the same estimate, for either sign of the clock. -/
theorem high_solved_convergence {L s : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {τ : ℝ} {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    (hL : Tendsto L atTop atTop)
    (hSmall : Tendsto (fun n => xNorm 6 (toEnergy c (x n))) atTop (𝓝 0))
    (hClock : ∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ L n*xNorm 0 (toEnergy c (x n))^2)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hArc : ∀ᶠ n in atTop, ∃ hl : 0 < L n,
      HighSolvedArc S trial hl (B n) (x n) τ (y n) (z n) (grad n))
    (hs : ∀ᶠ n in atTop, |s n| ≤ τ) {Q : ℕ → ℝ → EndJ[c]}
    (hSecond : ∀ᶠ n in atTop, ∀ r ∈ uIcc 0 (s n), HighSecond c (toAmp c (z n r))
      (fun f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) (Q n r))
    {V : ℕ → Auto} {W : ℕ → Tangent}
    (hScreen : ∀ᶠ n in atTop, ∃ H : HighScreenFlow c (s n)
      (fun r => highFreeEnergy c + Q n r) (V n), W n = H.tangent) :
    (∀ᶠ n in atTop, TangentBound 2 (W n)) ∧
    (∀ v, Annular v → Tendsto (fun n => normAmp ((W n).direct v - freeFlight (s n) v))
      atTop (𝓝 0)) ∧
    ∀ {t : ℝ}, Tendsto s atTop (𝓝 t) → FittedTangentAt completedSectors V atTop := by
  obtain ⟨C,δ,hC,hδ,hBound⟩ := high_solved_screen S trial ha hWide hAngular
  let ε n := C*xNorm 6 (toEnergy c (x n))
  have hPrice : Tendsto (fun n => ε n * |s n|) atTop (𝓝 0) := by
    have hε (n : ℕ) : 0 ≤ ε n := mul_nonneg hC.le (xNorm_nonneg _ _)
    refine squeeze_zero' (.of_forall fun n => mul_nonneg (hε n) (abs_nonneg _))
      (hs.mono fun n hn => mul_le_mul_of_nonneg_left hn (hε n)) ?_
    simpa only [mul_zero,zero_mul] using (hSmall.const_mul C).mul_const τ
  have hFit := (hSmall.const_mul (1+(τ+1))).eventually_le_const
    (by simpa only [mul_zero] using hδ : (1+(τ+1))*0 < δ)
  refine high_screen_convergence (A := fun n r => highFreeEnergy c + Q n r) hPrice ?_
  filter_upwards [hL.eventually hBound,hArc,hClock,hLive,hFit,hs,hSecond,hScreen]
    with n hN hn hc hB hδ' hs' hQ hw
  obtain ⟨hl,h⟩ := hn
  obtain ⟨H,he⟩ := hw
  exact ⟨H,he,(hN h hc hB hδ' hs' hQ H).1⟩

end QG.Scalar.Fields
