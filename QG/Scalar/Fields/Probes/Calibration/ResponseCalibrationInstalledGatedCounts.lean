import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledCountResolution
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledSlicePrice

/-! The physical gate supplies the original-count cap, which stays in
force under the active and inactive spectator cuts. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition Canonical.RadialDelay
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private trialAnnularSectorEvent from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProjections

/-- Use the stated count allowance at the original stage and radius. -/
def responseCalibrationGateCountBox (c : Constants) (j : ℕ) (r : ℝ) :
    Finset (Index j → ℕ) :=
  responseCalibrationCountBox j ⌊allowance c j * r^2⌋₊

theorem responseCalibration_gateCountBox_cap (c : Constants) {j : ℕ} {r : ℝ}
    (hr : 1 ≤ r) {n : Index j → ℕ} (hn : n ∈ responseCalibrationGateCountBox c j r) (a : Index j) :
    ((n a + 5 : ℕ) : ℝ) ≤ ((allowance c j + 6) * r)^2 := by
  have hA := allowance_nonneg c j
  have hA' : 0 ≤ allowance c j * r^2 := mul_nonneg hA (sq_nonneg r)
  have hN : n a ≤ ⌊allowance c j * r^2⌋₊ := (responseCalibration_mem_countBox n).mp hn a
  have hN' : (n a : ℝ) ≤ allowance c j * r^2 :=
    (by exact_mod_cast hN : (n a : ℝ) ≤ (⌊allowance c j * r^2⌋₊ : ℝ)).trans
      (Nat.floor_le hA')
  have hR : 1 ≤ r^2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hr 2
  have hM : allowance c j + 5 ≤ (allowance c j + 6)^2 := by
    nlinarith [sq_nonneg (allowance c j)]
  rw [Nat.cast_add, Nat.cast_ofNat, mul_pow]
  calc
    (n a : ℝ) + 5 ≤ allowance c j * r^2 + 5 * r^2 := by linarith
    _ = (allowance c j + 5) * r^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hM (sq_nonneg r)

/-- The gated vector has an exact finite sharp-count expansion, without
any restriction on its total occupation outside the active band. -/
theorem responseCalibration_gated_countPiece_sum {c : Constants} (x : Realized c)
    (W : Windows) (start cap : ℝ) (d : ℕ) (hl : Late c W d) (v : x.H.E) :
    let r := (2 : ℝ)^d
    let j := W.stage r
    let S := fockCoordinates x.F
    let w := gated x W start cap d v
    (∑ n ∈ responseCalibrationGateCountBox c j r, responseCalibrationCountPiece S n w) = w := by
  intro r j S w
  apply responseCalibration_countPiece_sum
  intro m
  have hW := trialAnnularCountWindow_wave x.F (unitBand_measurable j) (countSwitch c j)
    r (countSwitch_le c j) m w
  rw [show trialAnnularCountWindow x.F (unitBand_measurable j) (countSwitch c j) r w = w
    from gated_countSwitch x W start cap d hl v] at hW
  filter_upwards [hW] with k hk hOut
  change x.F.wave m w k = 0
  by_contra h
  have hBound : ((trialActiveLegs (unitBand j) k).card : ℝ) / r^2 ≤ allowance c j := by
    by_contra! hAbove
    exact h (hk.trans (by
      rw [countSwitch_zero c j _ hAbove, Complex.ofReal_zero, zero_smul]))
  apply hOut
  apply (responseCalibration_mem_countBox _).mpr
  intro a
  have hSub : trialActiveLegs (annulus a) k ⊆ trialActiveLegs (unitBand j) k := by
    intro i hi
    simp only [trialActiveLegs, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact annulus_subset_unitBand a hi
  have hCard := Finset.card_le_card hSub
  exact hCard.trans (Nat.le_floor ((div_le_iff₀ (by dsimp [r]; positivity)).mp hBound))

/-- The spectator cut and the joint annular singleton cut commute
as multiplication operators on the original waves. -/
theorem responseCalibration_annularProjection_countPiece {c : Constants} (x : Realized c)
    {j : ℕ} (p q : ℕ) (n : Index j → ℕ) (v : x.H.E) :
    let C := trialAnnularProjection x.F (unitBand_measurable j) p q
    let Q := responseCalibrationCountPiece (fockCoordinates x.F) n
    C (Q v) = Q (C v) := by
  intro C Q
  apply wave_extensionality x.F
  intro m
  let S := fockCoordinates x.F
  let A := responseCalibrationJointCounts j
  filter_upwards [A.spectral_event S {n} (measurableSet_singleton _) m v,
    A.spectral_event S {n} (measurableSet_singleton _) m (C v),
    trialAnnularProjection_wave x.F (unitBand_measurable j) p q m v,
    trialAnnularProjection_wave x.F (unitBand_measurable j) p q m (Q v)]
    with k hQ hQC hC hCQ
  change x.F.wave m (Q v) k = _ at hQ
  change x.F.wave m (Q (C v)) k = _ at hQC
  change S.wave m (C v) k = _ at hC
  change x.F.wave m (C (Q v)) k = _ at hCQ
  rw [hCQ, hQC]
  by_cases hk : k ∈ trialAnnularSectorEvent (unitBand j) p q m
  · rw [indicator_of_mem hk, hQ, hC, indicator_of_mem hk]
    rfl
  · rw [indicator_of_notMem hk, hC, indicator_of_notMem hk]
    split <;> rfl

end QG.Scalar.Scattering.ParticleCalibration
