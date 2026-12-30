import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularWindowFree
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalAnnulus
import QG.Scalar.Scattering.UpperClock.Operators.CellReferencePacket

/-! A smooth cutoff in the scaled active count is exactly one on the
original upper energy cut, without restricting the inactive occupation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Classical

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.RadialDelay

/-- The scaled count allowed by the physical annulus on the energy cut. -/
def trialAnnularEnergyBudget (j : ℕ) (a : ℝ) : ℝ :=
  4*a / (Real.exp (-(j : ℝ)^4) / 2)

/-- A smooth count cutoff which leaves the entire physical energy cut intact. -/
def trialAnnularEnergyWindow (j : ℕ) (a y : ℝ) : ℝ :=
  Real.smoothTransition (1 + trialAnnularEnergyBudget j a - y)

theorem trialAnnularEnergyWindow_smooth (j : ℕ) (a : ℝ) :
    ContDiff ℝ ∞ (trialAnnularEnergyWindow j a) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem trialAnnularEnergyWindow_bound (j : ℕ) (a y : ℝ) :
    |trialAnnularEnergyWindow j a y| ≤ 1 := by
  rw [trialAnnularEnergyWindow, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem trialAnnularEnergyWindow_one (j : ℕ) {a y : ℝ} (hy : y ≤ trialAnnularEnergyBudget j a) :
    trialAnnularEnergyWindow j a y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem trialAnnularEnergyWindow_zero (j : ℕ) {a y : ℝ} (hy : trialAnnularEnergyBudget j a + 1 ≤ y) :
    trialAnnularEnergyWindow j a y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

variable {c : Constants} (x : Realized c) (j : ℕ) (a : ℝ) {r : ℝ} (hr : 0 < r)

local notation "P" => x.F.energy.P (Iic (c.mass * (4*a*r)))
local notation "W" => trialAnnularCountWindow x.F (trialPhysicalAnnulus_measurable c j r)
  (trialAnnularEnergyWindow j a) r

include hr in
/-- The auxiliary count window makes no change on the physical energy
subspace. The proof uses the lower energy of each active leg. -/
theorem trialAnnularEnergyWindow_energyCut : W * P = P := by
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hf := trialAnnularEnergyWindow_bound j a
  ext v : 1
  apply wave_extensionality x.F
  intro n
  let B : Set Four := Prod.fst ⁻¹' Iic (c.mass * (4*a*r))
  have he := x.F.particles B (measurable_fst measurableSet_Iic) n v
  have heq : P = x.F.charge.P B := x.F.totalEnergy _ measurableSet_Iic
  rw [← heq] at he
  filter_upwards [trialAnnularCountWindow_wave x.F (trialPhysicalAnnulus_measurable c j r)
    (trialAnnularEnergyWindow j a) r hf n (P v), he] with z hw hz
  change x.F.wave n (W (P v)) z = x.F.wave n (P v) z
  rw [hw]
  by_cases h : (freeTotal c.hbar z).1 ≤ c.mass * (4*a*r)
  · have hE : energy c z ≤ 4*a*r := (div_le_iff₀ hm).mpr (by simpa only [mul_comm] using h)
    have hy := (div_le_iff₀ (sq_pos_of_pos hr)).mpr (trialPhysicalAnnulus_activeCount c j hr z hE)
    rw [trialAnnularEnergyWindow_one j hy, Complex.ofReal_one, one_smul]
  · have hz' : x.F.wave n (P v) z = 0 := by
      change x.F.wave n (P v) z = (if (freeTotal c.hbar z).1 ≤ c.mass * (4*a*r)
        then x.F.wave n v z else 0) at hz
      simpa only [ite_eq_right h] using hz
    rw [hz', smul_zero]

include hr in
theorem trialAnnularEnergyCut_energyWindow : P * W = P := by
  have hP : IsSelfAdjoint P := x.F.energy.symm _ measurableSet_Iic
  have hW := trialAnnularCountWindow_selfAdjoint x.F (trialPhysicalAnnulus_measurable c j r)
    (trialAnnularEnergyWindow j a) r (trialAnnularEnergyWindow_bound j a)
  simpa only [star_mul, hP.star_eq, hW.star_eq] using
    congrArg star (trialAnnularEnergyWindow_energyCut x j a hr)

end QG.Scalar.Scattering
