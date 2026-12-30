import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleTransfer
import QG.Scalar.Dynamics.Einstein.Opening.ColumnPrice
import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedCentre
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadClock

/-! A broad time band gives the raw comparison for a joint incident column. -/

noncomputable section
open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Radiation QG.Spectral
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn

set_option autoImplicit false

/-- The unit-radius broad time band supplies the particle-column comparison
with a subpower price on the fitted input. -/
theorem particle_column_of_broad_band {c : Constants} {x : Realized c}
    (f : Factors x) (S : Sectors x.H) {L : ℕ → ℝ} {p grad : ℕ → Amp} {a : ℕ → ℝ}
    {u : ℕ → x.H.E} {R : ℕ → Prop}
    (hL : Tendsto L atTop atTop) (hp : FittedCentre c L p)
    (hGrad : ∀ᶠ n in atTop, R n → X 2 (grad n))
    (hGradSize : subpower atTop L (fun n => xNorm 2 (grad n)) 0)
    (hJoint : JointColumn (S.fock c.hbar).energy L
      (fun n => (fittedFrame f S (L n) 1 (p n)).symm (u n)))
    (hBand : ∃ k : ℕ, ∀ᶠ n in atTop, R n → BroadTimeBand f S (L n) 1 (p n) (grad n) (a n) k) :
    ∃ A : ℕ → ℝ, subpower atTop L A 0 ∧ ∀ᶠ n in atTop, R n →
      ParticleColumn f S (L n) 1 (p n) (grad n) (a n) (u n) (A n) := by
  obtain ⟨k, hBand⟩ := hBand
  obtain ⟨P, hP, hGraph⟩ := hJoint.price hL (k + 1)
  let centreSize (n : ℕ) := normAmp (toAmp c (p n)) + xNorm 2 (p n)
  let size (n : ℕ) := |xNorm 2 (grad n)| + |centreSize n|
  let A (n : ℕ) := |size n| + |P n|
  refine ⟨A, subpower_zero_add hL (subpower_zero_add hL hGradSize (hp.size 2)) hP, ?_⟩
  have hEnergy : (S.fock c.hbar).energy.nonnegative := (S.energyScale c.quantum).nonnegative
  have hOneOrder : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hGrad, hGraph, hBand]
    with n hLn hGradN hGraphN hBandN hR
  let v := (fittedFrame f S (L n) 1 (p n)).symm (u n)
  obtain ⟨_, z, hz, hzn⟩ := hGraphN
  have hPrice : P n ≤ A n := (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hzA := hzn.trans hPrice
  obtain ⟨w₁, hw₁, hw₁N⟩ := powerMono hEnergy hOneOrder hz
  obtain ⟨wk, hwk, hwkN⟩ := powerMono hEnergy (Nat.cast_le.mpr (Nat.le_succ k)) hz
  have hv : ‖v‖ ≤ A n := (powerExpansive hEnergy (Nat.cast_nonneg (k + 1)) hz).trans hzA
  have hk : (S.fock c.hbar).energy.graphBound k v (A n) := ⟨wk, hwk, hwkN.trans hzA⟩
  refine ⟨hp.smooth n, hp.valid n, hGradN hR, ?_, ⟨w₁, hw₁, hw₁N.trans hzA⟩, ?_⟩
  · rw [mul_one, add_assoc]
    exact (add_le_add (le_abs_self _) (le_abs_self _)).trans
      ((le_abs_self (size n)).trans (le_add_of_nonneg_right (abs_nonneg _)))
  · have hRange : (1 : ℝ) ≤ L n ^ (41 / 100 : ℝ) := Real.one_le_rpow hLn (by norm_num)
    simpa only [one_pow, mul_one, one_mul] using
      hBandN hR (R := 1) le_rfl hRange hv (by simpa only [one_pow, mul_one] using hk)

end QG.Scalar.Dynamics.Einstein
