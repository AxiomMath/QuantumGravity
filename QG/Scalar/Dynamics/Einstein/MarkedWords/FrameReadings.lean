import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleTransfer
import QG.Scalar.Dynamics.Einstein.Fluctuations.RapidReading
import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedPlacement
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedOscillator
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedCharge
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedFamilies

/-! The two energy readings use different displacements. Their
spatial charges agree in the limit, and the calibrated displacement
tends to the physical centre. Both comparisons start at the same cut. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields Radiation Recognition
open QG.Scalar.Geometry (lower_X)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X x_sub)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {F : Factors x}
  {w : Field x} {e : Canonical.Background x}

theorem FittedCentre.amplitude_close {L : ℕ → ℝ} {y z : ℕ → Amp}
    (hy : FittedCentre c L y) (hz : ∀ n, X 6 (z n))
    (h : Tendsto (fun n => xNorm 6 (y n - z n)) atTop (𝓝 0)) :
    Tendsto (fun n => normAmp (y n - z n)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => Real.sqrt_nonneg _) _ h
  intro n
  obtain ⟨hLow, hSize⟩ := lower_X (n := 2) (by decide) (x_sub (hy.smooth n 6) (hz n))
  exact (amplitude_norm_of_X hLow).2.trans hSize

theorem energy_bound_in_ball (e : Canonical.Background x) {y : Amp}
    (hy : inBall e.radius y) : |e.E y| ≤ e.bound * e.radius := by
  have hBound := zero_le_one.trans e.positive.2.2.2.1
  exact (le_add_of_nonneg_right (show 0 ≤ xNorm 2 (e.grad y) from Real.sqrt_nonneg _)).trans
    ((e.analytic _ hy).2.1.trans (mul_le_mul_of_nonneg_left hy.2.le hBound))

/-- `sp:II:dy:transport-energy` and calibrated. This is a test of the changes of frame on a
controlled cut column. The closure under the signed prefix and the choice of input column
are separate consequences. -/
def FrameReadings (w : Field x) (F : Factors x) (S : Sectors x.H)
    (L : ℕ → ℝ) (y z : ℕ → Amp) (a : ℕ → ℝ) : Prop :=
  ∃ (p grad r : ℕ → Amp) (fitted : ℕ → ℝ),
    Tendsto (fun n => flux (p n) - flux (r n)) atTop (𝓝 0) ∧
    Tendsto (fun n => fitted n - a n) atTop (𝓝 0) ∧
    (∀ n, X 2 (r n)) ∧ (∀ n, Amplitude (toAmp c (r n))) ∧
    (∃ D ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm 2 (r n) ≤ D * L n ^ (1/4 : ℝ)) ∧
    Tendsto (fun n => normAmp (r n - z n)) atTop (𝓝 0) ∧
    ∀ v, JointColumn (S.jointEnergy c.hbar 1) L v →
      let u (n : ℕ) := unplacedFrame w F (L n) (y n) (v n)
      (∃ A, subpower atTop L A 0 ∧ ∀ᶠ n in atTop,
        ParticleColumn F S (L n) 1 (p n) (grad n) (fitted n) (u n) (A n)) ∧
      JointColumn (S.jointEnergy c.hbar 1) L
        (fun n => (S.displacement (L n • toAmp c (r n))).symm
          ((x.F.scaling (L n)).symm (u n)))

theorem FrameReadings.rms {A : Shear c} {B : WhiteBasis} (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hJ : x.J x.o = x.o)
    (orders : QG.Scalar.Integration.RegisteredCutOrders x) (hAssigned : Assigned x F)
    (hBounds : Canonical.FactorBounds F) {J₀ : ℝ}
    (hProtect : Canonical.BH.protectedCentres w e J₀) (hLow : NewtonLowSquare F S J₀)
    {U : Set History} (hU : Canonical.GoodFamily e U)
    {L : ℕ → ℝ} {d h : ℕ → History} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n)
    (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n))
    (hy : FittedCentre c L y)
    (hClose : Tendsto (fun n => xNorm 6 (y n - Canonical.follow e (h n))) atTop (𝓝 0))
    (hCut : JointColumn (S.jointEnergy c.hbar 1) L
      (fun n => cutRun w (L n) (h n) (y n) x.o))
    (hRead : FrameReadings w F S L y (fun n => Canonical.follow e (h n))
      (fun n => e.E (Canonical.follow e (h n)))) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      let u := run w (L n) (h n) x.o
      let z := Canonical.follow e (h n)
      chargeRms x u (L n • (e.E z, flux z)) (L n * ε) ∧
        ScalarModel.rms x.F.energy u (L n * normAmp z ^ 2) (L n * ε) := by
  let z (n : ℕ) := Canonical.follow e (h n)
  let u (n : ℕ) := run w (L n) (h n) x.o
  have hz (n : ℕ) : Amplitude (z n) ∧ normAmp (z n) ≤ e.radius :=
    marked_follow_bound e hU _ (hd n) _ (hm n)
  have hu (n : ℕ) : ‖u n‖ = 1 :=
    ((run w (L n) (h n)).norm_map x.o).trans (vacuum_norm x)
  obtain ⟨p, grad, r, a, hFlux, ha, hr, hAmp, hBudget, hrLim, hFrames⟩ := hRead
  have hRecover (n : ℕ) :
      cutFrame w (L n) (y n) (cutRun w (L n) (h n) (y n) x.o) = u n := by
    change cutFrame w (L n) (y n) ((cutFrame w (L n) (y n)).symm
      (run w (L n) (h n) (cutEntry x (L n) x.o))) = _
    rw [LinearIsometryEquiv.apply_symm_apply, cutEntry_vacuum hJ (hp n)]
  let v (n : ℕ) := unplacedFrame w F (L n) (y n) (cutRun w (L n) (h n) (y n) x.o)
  have hv (n : ℕ) : ‖v n‖ = 1 := by
    rw [← hu n, ← hRecover]
    exact (LinearIsometryEquiv.norm_map _ _).trans (LinearIsometryEquiv.norm_map _ _).symm
  have hNear := cutFrame_placement w hAssigned hx hF hProtect hLow hU hL hp hd hm hy hClose hCut
  have hPoly := cutFrame_true_powers w hx hF orders hL hy.moments hCut
  have hPolyFree := cutFrame_free_powers w hx hF hAssigned hBounds hL hy.moments hCut
  simp only [hRecover] at hNear hPoly hPolyFree
  have hBound (n : ℕ) : |e.E (z n)| ≤ e.bound * e.radius := by
    obtain ⟨hs, he⟩ := mark_bound e hU (hd n) (hm n)
    obtain ⟨hl, hle⟩ := lower_X (n := 2) (by decide) (hs 6)
    exact energy_bound_in_ball e ⟨hl, (hle.trans he).trans_lt e.positive.2.2.2.2⟩
  obtain ⟨⟨A, hA, hParticle⟩, hOrd⟩ := hFrames _ hCut
  obtain ⟨T, hT, hCharge⟩ := charge_scaled_transfer F S hF L (fun _ => 1) A hL hA
    p grad a u v (fun _ => True) hPoly hNear (by
      filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hL.eventually_ge_atTop (1 + e.bound * e.radius),
        ha.abs.eventually_lt_const (show |(0:ℝ)| < 1 by norm_num), hParticle] with n hn hSize he hP _
      refine ⟨inv_le_one_of_one_le₀ hn, le_rfl, ?_, hP⟩
      have ht : |a n - e.E (z n)| < 1 := he
      have hAdd := abs_add_le (a n - e.E (z n)) (e.E (z n))
      rw [sub_add_cancel] at hAdd
      linarith only [hAdd, hSize, ht, hBound n])
  have hFluxLim : Tendsto (fun n => flux (p n) - flux (z n)) atTop (𝓝 0) := by
    have hrFlux := (moving_flux_difference
      (fun n => (amplitude_norm_of_X (hr n)).1) (fun n => (hz n).1) hrLim
      ⟨e.radius, Eventually.of_forall fun n => (hz n).2⟩).2
    simpa only [sub_add_sub_cancel, add_zero] using hFlux.add hrFlux
  have hFour := marked_charge_rms (x := x) L hL p z hFluxLim a (fun n => e.E (z n))
    ha u hu T hT (by simpa only [mul_one, true_implies] using hCharge)
  have hOsc := marked_oscillator_rms v hv e S hF hU L d h hL hp hd hm r hr hAmp hBudget hrLim hOrd
  have hFree := rms_of_rapid x.F.energy (freeOrbit x.F c.quantum).positive
    (a := fun n => normAmp (z n)^2) (u := u) (v := v) hL hPolyFree hNear
    ⟨e.radius^2, Eventually.of_forall fun n => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hz n).2 2⟩ hOsc
  intro ε hε
  exact (hFour ε hε).and (hFree ε hε)

end QG.Scalar.Dynamics.Einstein
