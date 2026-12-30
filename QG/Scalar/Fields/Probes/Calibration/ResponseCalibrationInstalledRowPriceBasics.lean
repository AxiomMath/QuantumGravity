import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationShiftCountPrice
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledShiftSupport
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFixedShiftRow

/-! Convert the measured middle estimate into the original endpoint row price. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition FittedTaylorWickSymmetry
open private middleIndex_radius from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFixedShiftSupport
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds

local notation "inN[" ε "]" => Fintype.card (TrialPositiveSlots ε) + 1
local notation "outN[" ε "]" => Fintype.card (TrialNegativeSlots ε) + 1
local notation "slots[" ε "]" => responseCalibrationInstalledSlots ε
local notation "tripleRadii[" B "]" => (radius ∘ B.2.2)
local notation "slotRadii[" B "]" => responseCalibrationFiveScales (radius B.2.1) tripleRadii[B]
local notation "Annuli[" B "]" => ResponseCalibrationFiveAnnuli (radius B.2.1) tripleRadii[B]
local notation "slotAnnulus[" B "]" => responseCalibrationFiveAnnulus (radius B.2.1) tripleRadii[B]

/-- The original divided amplitude of one indexed annulus. -/
def responseCalibrationOriginalAmplitude {j : ℕ} (a : Index j) (r : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (radius a * n) / r

/-- The unmarked seven-slot price on one original endpoint count vector. -/
def responseCalibrationOriginalRowMain {j : ℕ} (B : Assignment j) (u : Fin 3) (r : ℝ)
    (n : Index j → ℕ) : ℝ :=
  let X (a : Index j) := responseCalibrationOriginalAmplitude a r (n a)
  min 1 (radius B.1)⁻¹ * X B.1 ^ 2 *
    (min 1 (radius B.2.1)⁻¹ * X B.2.1 ^ 2) *
    (Real.sqrt (radius (B.2.2 u)) * ∏ i : Fin 3, X (B.2.2 i))

/-- One mark acts on exactly one of the seven incident slots. -/
def responseCalibrationOriginalRowMark (c : Constants) {j : ℕ} (B : Assignment j) (ε : Fin 3 → Bool)
    (place : Option ResponseCalibrationSevenSlots) : ℝ :=
  ∏ i, responseCalibrationMarkCost c
    (responseCalibrationSevenScale (radius B.1) (radius B.2.1) tripleRadii[B] i)
    (responseCalibrationPositionMark slots[ε] place i)

private theorem calibration_radius_injective (j : ℕ) : Function.Injective (@radius j) := by
  intro a b h
  apply Fin.ext
  exact pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    (mul_right_cancel₀ (width_pos j).ne' ((div_eq_div_iff (width_pos j).ne' (width_pos j).ne').mp h))

private theorem annulus_index_exists {j : ℕ} (B : Assignment j) (a : Annuli[B]) :
    ∃ i : Index j, radius i = a.val := by
  obtain ⟨i, _, h⟩ := Finset.mem_image.mp a.property
  exact ⟨responseCalibrationMiddleIndex B i, (middleIndex_radius B i).trans h⟩

private def annulusIndex {j : ℕ} (B : Assignment j) (a : Annuli[B]) : Index j :=
  (annulus_index_exists B a).choose

private theorem annulusIndex_radius {j : ℕ} (B : Assignment j) (a : Annuli[B]) :
    radius (annulusIndex B a) = a.val :=
  (annulus_index_exists B a).choose_spec

private theorem annulusIndex_slot {j : ℕ} (B : Assignment j) (i : Fin 5) :
    annulusIndex B (slotAnnulus[B] i) = responseCalibrationMiddleIndex B i := by
  apply calibration_radius_injective j
  rw [annulusIndex_radius, middleIndex_radius]
  rfl

private def postCount {j : ℕ} (B : Assignment j) (n : Index j → ℕ) (a : Annuli[B]) : ℕ :=
  n (annulusIndex B a) - if a.val = radius B.1 then 1 else 0

private theorem postCount_sharp {j : ℕ} (B : Assignment j) {H : Hilbert}
    (S : Sectors H) (n : Index j → ℕ) (x : H.E)
    (hx : responseCalibrationSharp S n x) (hn : 0 < n B.1) (a : Annuli[B]) :
    let A := responseCalibrationBand a.val
    let hA : MeasurableSet A := measurableSet_Ico.preimage measurable_norm
    ((relativeEntry_countBandNumber A hA).spectral S).P
      {((postCount B n a + if a.val = radius B.1 then 1 else 0 : ℕ) : ℝ)} x = x := by
  intro A hA
  have hBand : annulus (annulusIndex B a) = A :=
    congrArg responseCalibrationBand (annulusIndex_radius B a)
  have h := hx (annulusIndex B a)
  let C (U : {s : Set Space3 // MeasurableSet s}) :=
    ((relativeEntry_countBandNumber U.val U.property).spectral S).P {(n (annulusIndex B a) : ℝ)}
  have he : C ⟨annulus (annulusIndex B a), annulus_measurable _⟩ = C ⟨A, hA⟩ :=
    congrArg C (Subtype.ext hBand)
  change C ⟨annulus (annulusIndex B a), annulus_measurable _⟩ x = x at h
  rw [he] at h
  have hCount : postCount B n a + (if a.val = radius B.1 then 1 else 0) =
      n (annulusIndex B a) := by
    unfold postCount
    by_cases he : a.val = radius B.1
    · have hi : annulusIndex B a = B.1 :=
        calibration_radius_injective j ((annulusIndex_radius B a).trans he)
      rw [ite_eq_left he, hi]
      omega
    · simp only [ite_eq_right he, Nat.sub_zero, Nat.add_zero]
  simpa only [hCount] using h

private theorem exterior_product_le {n nx ny : ℕ} {r M : ℝ} (hr : 1 ≤ r) (hM : 0 ≤ M)
    (hx : (nx : ℝ) ≤ (M*r)^2) (hy : (ny : ℝ) ≤ (M*r)^2)
    (hnx : nx ≤ n+5) (hny : ny ≤ n+5) :
    let z (k : ℕ) := Real.sqrt (k : ℝ) / r
    z nx * z ny ≤ M^2 ∧ z nx * z ny ≤ z n ^ 2 + 5/r := by
  intro z
  have hr' := zero_lt_one.trans_le hr
  have h₀ (k : ℕ) : 0 ≤ z k := div_nonneg (Real.sqrt_nonneg _) hr'.le
  have hCap {k : ℕ} (h : (k : ℝ) ≤ (M*r)^2) : z k ≤ M :=
    (div_le_iff₀ hr').2 ((Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (mul_nonneg hM hr'.le)))
  refine ⟨by simpa only [pow_two] using mul_le_mul (hCap hx) (hCap hy) (h₀ ny) hM, ?_⟩
  have hs (k : ℕ) : z k ^ 2 = (k : ℝ) / r^2 := by
    unfold z
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hd : (5 : ℝ)/r^2 ≤ 5/r := div_le_div_of_nonneg_left (by norm_num) hr'
    (by nlinarith only [mul_nonneg hr'.le (sub_nonneg.mpr hr)])
  have hb (k : ℕ) (hk : k ≤ n+5) : z k ^ 2 ≤ z n ^ 2 + 5/r := by
    calc
      _ = (k : ℝ)/r^2 := hs k
      _ ≤ ((n : ℝ)+5)/r^2 := div_le_div_of_nonneg_right (by exact_mod_cast hk) (sq_nonneg _)
      _ = z n ^ 2 + 5/r^2 := by rw [hs, add_div]
      _ ≤ _ := add_le_add_right hd _
  nlinarith only [hb nx hnx, hb ny hny, sq_nonneg (z nx - z ny)]

private theorem installedAnnularMass_normalized_le (c : Constants) {j : ℕ}
    (B : Assignment j) {r : ℝ} (hr : 0 < r) (D : ℝ)
    {H : Hilbert} (S : Sectors H) (m k n : ℕ) (x : H.E) :
    let a := radius B.1
    let q := min 1 a⁻¹ * a
    Real.sqrt (installedPositionAnnularMass c B r D S m k n x) ≤
      (Real.sqrt (2 * c.hbar * q) * (Real.sqrt (n : ℝ) / r)) * ‖x‖ := by
  intro a q
  have ha : 0 ≤ a := (radius_pos B.1).le
  have hq : 0 ≤ q := mul_nonneg (le_min zero_le_one (inv_nonneg.mpr ha)) ha
  have hFactor : min 1 a⁻¹ * (a * n / r^2) = q * ((n : ℝ)/r^2) := by unfold q; ring
  refine (installedPositionAnnularMass_divided_le c B (r := r) D S m k n x).trans_eq ?_
  rw [hFactor, Real.sqrt_mul hq, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hr.le,
    Real.sqrt_mul (mul_nonneg (by norm_num) c.quantum.le)]
  ring

private theorem originalRowMain_factor {j : ℕ} (B : Assignment j) (u : Fin 3) (r : ℝ)
    (n : Index j → ℕ) :
    responseCalibrationOriginalRowMain B u r n =
      ((min 1 (radius B.1)⁻¹ * radius B.1) * (Real.sqrt (n B.1 : ℝ) / r)^2) *
      (min 1 (radius B.2.1)⁻¹ * Real.sqrt (radius (B.2.2 u))) *
      ∏ i : Fin 5, responseCalibrationOriginalAmplitude (responseCalibrationMiddleIndex B i) r
        (n (responseCalibrationMiddleIndex B i)) := by
  let X (i : Index j) := responseCalibrationOriginalAmplitude i r (n i)
  have hProd : (∏ i : Fin 5, X (responseCalibrationMiddleIndex B i)) =
      X B.2.1 * (X B.2.1 * ∏ i : Fin 3, X (B.2.2 i)) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    rfl
  have hX : X B.1 = Real.sqrt (radius B.1) * (Real.sqrt (n B.1 : ℝ)/r) := by
    unfold X responseCalibrationOriginalAmplitude
    rw [Real.sqrt_mul (radius_pos B.1).le, mul_div_assoc]
  unfold responseCalibrationOriginalRowMain
  change min 1 (radius B.1)⁻¹ * X B.1^2 * (min 1 (radius B.2.1)⁻¹ * X B.2.1^2) *
      (Real.sqrt (radius (B.2.2 u)) * ∏ i : Fin 3, X (B.2.2 i)) = _
  rw [hProd, hX, mul_pow, Real.sq_sqrt (radius_pos B.1).le]
  ring

private theorem originalRowMark_factor (c : Constants) {j : ℕ} (B : Assignment j)
    (ε : Fin 3 → Bool) (place : Option ResponseCalibrationSevenSlots) :
    responseCalibrationOriginalRowMark c B ε place =
      (responseCalibrationMarkCost c (radius B.1) (responseCalibrationPositionMark slots[ε] place (.inl 1)) *
       responseCalibrationMarkCost c (radius B.1) (responseCalibrationPositionMark slots[ε] place (.inl 0))) *
      ∏ i : Fin 5, responseCalibrationMarkCost c (slotRadii[B] i)
        (responseCalibrationPositionMark slots[ε] place (.inr i)) := by
  rw [responseCalibrationOriginalRowMark, Fintype.prod_sum_type]
  congr 1
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, responseCalibrationSevenScale, Sum.elim_inl, mul_one]
  exact mul_comm _ _

end QG.Scalar.Scattering.ParticleCalibration
