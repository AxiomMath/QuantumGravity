import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateReferenceMesh
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGatePreparation

/-! A strict full Fourier chart budget on the energy gate. -/

noncomputable section

open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
  NativeAperture NativeAntiWickCoherent NativeMeshInputSymbol
open QG.Canonical.ClockMargins (referencePath)
open private compactScale_pos compactScale_fourier_loss
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh
open private fixedAnnulusRate_nonneg taperedDilatedEnergy_energy_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsEnergyMargin
open private taperedDilatedEnergy from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh
open private regularEnergyPrepared_native_reference_bounds
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyGatePreparation

set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096

private theorem regularEnergyGate_budget {b Q H E N M ε : ℝ}
    {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hb : 1 ≤ b) (hQ : 0 ≤ Q) (hH : 1 ≤ H) (hE : 0 ≤ E) (hE' : E ≤ Q / b)
    (hN : 0 ≤ N) (hε : 0 < ε)
    (hPaid : (Real.sqrt H * H ^ (6 : ℕ)) *
      ((2 * 4 ^ (6 : ℕ) + regularEnergyPreparedFixedAnnulusRate D 6 * (Q + 2 * N)) * Q +
        (2 * 4 ^ (6 : ℕ)) * (2 * M)) / ε < b) :
    (Real.sqrt H * H ^ (6 : ℕ)) *
      ((2 * 4 ^ (6 : ℕ) + regularEnergyPreparedFixedAnnulusRate D 6 * (E + 2 * N)) * E +
        (2 * 4 ^ (6 : ℕ)) * ((2 / b) * M)) < ε := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hH' : 0 ≤ H := zero_le_one.trans hH
  have hA := fixedAnnulusRate_nonneg D 6
  have hEq : E ≤ Q := hE'.trans (div_le_self hQ hb)
  have hCap := ((div_lt_iff₀ hε).1 hPaid).trans_eq (mul_comm b ε)
  refine lt_of_le_of_lt ?_ ((div_lt_iff₀ hb').2 hCap)
  · let B := Real.sqrt H * H ^ (6 : ℕ)
    let K : ℝ := 2 * 4 ^ (6 : ℕ)
    let A := regularEnergyPreparedFixedAnnulusRate D 6
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have hK : 0 ≤ K := by norm_num [K]
    change B * ((K + A * (E + 2 * N)) * E + K * ((2 / b) * M)) ≤
      B * ((K + A * (Q + 2 * N)) * Q + K * (2 * M)) / b
    calc
      _ ≤ B * ((K + A * (Q + 2 * N)) * (Q / b) + K * ((2 / b) * M)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hEq le_rfl) hA))
          hE' hE (add_nonneg hK (mul_nonneg hA (by positivity)))) le_rfl) hB
      _ = _ := by ring

private theorem native_mesh_coefficient_error {s : Schedule} {j : ℕ} (S : Stage s j)
    (hModes : S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes)
    {σ : ℝ} (hWidth : s.band j ^ (8 : ℕ) * (6 * σ) * (S.modes.d : ℝ) ≤ 1)
    {p q : Coeff S} (hp : dist p q ≤ 6 * σ) :
    X 6 (toEnergy units (amplitude S p - amplitude S q)) ∧
      xNorm 6 (toEnergy units (amplitude S p - amplitude S q)) ≤
        (3 ^ (6 : ℕ) * (2 * Real.sqrt units.hbar)) / s.band j := by
  obtain ⟨hP, hP'⟩ := nativeStage_coefficient_energy_le (m := 6) S hModes p q
  refine ⟨hP, hP'.trans ?_⟩
  let b := s.band j
  have hb : 0 < b := (s.slow s.band (by simp)).2.2 j
  let C := 3 ^ (6 : ℕ) * (2 * Real.sqrt units.hbar)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hSmall : (S.modes.d : ℝ) * dist p q ≤ 1 / b ^ (8 : ℕ) := by
    apply (le_div_iff₀ (pow_pos hb 8)).2
    calc
      _ ≤ ((S.modes.d : ℝ) * (6 * σ)) * b ^ (8 : ℕ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) (pow_nonneg hb.le _)
      _ = b ^ (8 : ℕ) * (6 * σ) * (S.modes.d : ℝ) := by ring
      _ ≤ 1 := hWidth
  exact (mul_le_mul_of_nonneg_left hSmall (mul_nonneg hC (pow_nonneg hb.le 7))).trans_eq (by
    change (C * b ^ (7 : ℕ)) * (1 / b ^ (8 : ℕ)) = C / b
    field_simp)

/-- The native Fourier preparation budget is fixed before the dyadic
starts. It applies to the common clock whenever its bandwidth pays the
fixed price, including both paths on the full fitted energy gate. -/
theorem exists_regularEnergyGatePreparationBudget {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (k : ℕ) (H : ℕ → ℝ) (hH : ∀ n, 1 ≤ H n) (hGate : RegularEnergyGateChartBounds a k H)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ M : ℕ → ℝ, (∀ n, 0 ≤ M n) ∧ ∃ V : ℕ → ℝ, (∀ n, 0 ≤ V n) ∧
      ∀ (s : Schedule)
      (_hStep : ∀ j, s.m (j + 1) ≤ s.m j + 1)
      (_hHeight : ∀ j, s.h j ≤ max 100 (s.m j : ℝ))
      (_hPaid : ∀ᶠ j in atTop, V (s.m j) ≤ 2 * s.band j),
      ∀ {lo hi : ℕ → ℝ} (D : ∀ j, RegularEnergyAnnularCubic units (lo j) (hi j)),
        (∀ j, 0 < lo j) → (∀ j, lo j ≤ hi j) →
        (∀ᶠ j in atTop, regularEnergyPreparedFixedAnnulusRate (D j) 6 ≤ Real.sqrt (s.band j)) →
      ∀ (F : FittedPath s a) (T : ∀ j, Stage s j)
        (_hInstalled : ∀ᶠ j in atTop, (T j).modes = (nativeRadialMeshSpeciesCoordinates s j).modes ∧
          (T j).project = nativeRadialPhysicalProject s j),
      ∃ j₀ : ℕ, ∀ (i : Bool), ∀ᶠ R in atTop,
        ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ j ≥ j₀,
          R * e₀ (F.z i R t) ∈ tsupport (s.χ j) →
          let n := s.m j
          let E := (a.ref i).evolution
          let τ := E.launch 8 + t
          let L := R / r j
          τ ∈ regularEnergyActivationDates a (n + k) i ∧ L ∈ Icc (H n)⁻¹ (H n) ∧ L⁻¹ ∈ Icc (H n)⁻¹ (H n) ∧
          ∀ (f : Bool) (x : Space3), ‖x‖ ≤ s.band j →
          ∀ {σ : ℝ}, s.band j ^ (8 : ℕ) * (6 * σ) * ((T j).modes.d : ℝ) ≤ 1 →
          let z := DS.translate x (native R j (regularHeatScheduledPath (referencePath a) F.z f i R t))
          ∀ q : Coeff (T j), dist q (projectCoefficients (T j) (label (T j).modes z)) ≤ 6 * σ →
            xNorm 6 (DS.translate (-(L⁻¹ • x)) (dilatedEnergy L⁻¹
              (regularEnergyInverseShearPrepare (T j) (regularEnergyAnnularInverse (D j))
                (amplitude (T j) q))) - E.y τ) < ε n ∧
            normAmp (toEnergy units (weightedAmp (amplitude (T j) q) fun ξ => (T j).taper ‖ξ‖)) ≤ M n := by
  obtain ⟨K, hK, hMesh⟩ := exists_regularEnergyGate_reference_mesh a k H hH 6 1 (by decide)
  choose M hM hRef using fun n i m => continuation_compact_xNorm_bound (a.ref i).evolution
    (show IsCompact (regularEnergyActivationDates a (n + k) i) from isCompact_Icc) m
  let U (n m : ℕ) := (Real.sqrt (H n) * (H n) ^ m) * max (M n false m) (M n true m)
  let G (n : ℕ) := (2 * 4 ^ (6 : ℕ)) * (Real.sqrt (H n) * (H n) ^ (6 : ℕ))
  let Q (n : ℕ) := 3 ^ (6 : ℕ) * (2 * Real.sqrt units.hbar) + K n + G n
  let Z (n : ℕ) := (Real.sqrt (H n) * (H n) ^ (6 : ℕ)) *
    ((2 * 4 ^ (6 : ℕ) + (Q n + 2 * U n 6)) * Q n +
      (2 * 4 ^ (6 : ℕ)) * (2 * U n 7))
  let cap (n : ℕ) := 2 * (Q n + U n 6)
  let V (n : ℕ) := 2 * max (H n) ((Z n / ε n + 1) ^ 2)
  have hH₀ n : 0 ≤ H n := zero_le_one.trans (hH n)
  have hU n m : 0 ≤ U n m := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (hH₀ n) _))
    ((hM n false m).trans (le_max_left _ _))
  have hG n : 0 ≤ G n := by dsimp only [G]; positivity
  have hQ n : 0 ≤ Q n := add_nonneg (add_nonneg (by positivity) (hK n)) (hG n)
  have hZ n : 0 ≤ Z n := by
    have := hH₀ n
    have := hQ n
    have := hU n 6
    have := hU n 7
    dsimp only [Z]
    positivity
  have hCap n : 0 ≤ cap n := mul_nonneg (by norm_num) (add_nonneg (hQ n) (hU n 6))
  have hV n : 0 ≤ V n := mul_nonneg (by norm_num) ((hH₀ n).trans (le_max_left _ _))
  refine ⟨cap, hCap, V, hV, ?_⟩
  intro s hStep hHeight hPaid lo hi D hlo hhi hAnnulus F T hInstalled
  have hSlow := (s.slow s.band (by simp)).2.1 (1 / 2) (by norm_num)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    ((hPaid.and ((hMesh s).and hAnnulus)).and (hInstalled.and hSlow))
  refine ⟨j₀, fun i => ?_⟩
  filter_upwards [hGate s hStep hHeight F i, fittedPath_native_projected_energy_error_of_pos F i 6 1,
    eventually_gt_atTop (0 : ℝ)] with R hDates hFit hR t ht j hj hEnergy n E τ L
  obtain ⟨hDate, hL, hLi⟩ := hDates t ht j hEnergy
  obtain ⟨⟨hPay, hMesh, hInversePay⟩, ⟨hModes, hProject⟩, hBand⟩ := hj₀ j hj
  let b := s.band j
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hb : 1 ≤ b := by
    dsimp only [b]
    linarith [s.aperture j, Real.log_nonneg hr]
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hMax : max (H n) ((Z n / ε n + 1) ^ 2) ≤ b := by
    change 2 * max (H n) ((Z n / ε n + 1) ^ 2) ≤ 2 * b at hPay
    linarith only [hPay]
  have hRoot : 1 ≤ Real.sqrt b := Real.one_le_sqrt.mpr hb
  have hSmall : b ≤ Real.sqrt (r j) := by
    rw [abs_of_nonneg hb'.le] at hBand
    simpa only [Real.sqrt_eq_rpow, zero_add] using hBand
  have hbR : b ≤ R := by
    have hProd : b * H n ≤ r j := calc
      _ ≤ Real.sqrt (r j) * Real.sqrt (r j) :=
        mul_le_mul hSmall ((le_max_left _ _).trans (hMax.trans hSmall)) (hH₀ n) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (zero_le_one.trans hr)
    have hLow := (le_div_iff₀ (zero_lt_one.trans_le hr)).1 hL.1
    change (H n)⁻¹ * r j ≤ R at hLow
    have hMul := mul_le_mul_of_nonneg_right hLow (hH₀ n)
    rw [mul_assoc, mul_comm (r j) (H n), ← mul_assoc,
      inv_mul_cancel₀ (zero_lt_one.trans_le (hH n)).ne', one_mul] at hMul
    exact le_of_mul_le_mul_right (hProd.trans hMul) (zero_lt_one.trans_le (hH n))
  refine ⟨hDate, hL, hLi, ?_⟩
  intro f x hx σ hWidth z q hq
  let w := DS.translate x (native R j (referencePath a i t))
  have hRefX := hMesh n i τ hDate R hL x hx
  rw [← hProject] at hRefX
  obtain ⟨hfX, hfNorm⟩ := hFit t ht j x
  have hFN : xNorm 6 (toEnergy units
      ((T j).project (DS.translate x (native R j (F.z i R t))) - (T j).project w)) ≤ G n / b := by
    rw [hProject]
    refine hfNorm.trans ?_
    change (2 * 4 ^ (6 : ℕ)) * (Real.sqrt L * (max 1 L⁻¹) ^ (6 : ℕ)) * (R ^ 1)⁻¹ ≤ _
    rw [pow_one, div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (compactScale_fourier_loss (hH n) hL 6) (by norm_num))
      (inv_anti₀ hb' hbR) (inv_nonneg.mpr hR.le) (hG n)
  have hFitZ : X 6 (toEnergy units ((T j).project z - (T j).project w)) ∧
      xNorm 6 (toEnergy units ((T j).project z - (T j).project w)) ≤ G n / b := by
    cases f
    · have he : z = w := rfl
      rw [he, sub_self, show toEnergy units (0 : Amp) = 0 by funext k; simp [toEnergy, weightedAmp], xNorm_zero]
      exact ⟨x_zero 6, div_nonneg (hG n) hb'.le⟩
    · exact ⟨by simpa only [hProject, z, regularHeatScheduledPath, ite_true] using hfX, hFN⟩
  obtain ⟨hPX, hPN⟩ := native_mesh_coefficient_error (T j) hModes hWidth hq
  have hqEq : amplitude (T j) (projectCoefficients (T j) (label (T j).modes z)) = (T j).project z := rfl
  rw [hqEq] at hPX hPN
  let v := amplitude (T j) q
  have hSub : toEnergy units (v - w) =
      (toEnergy units (v - (T j).project z) + toEnergy units ((T j).project z - (T j).project w)) +
        toEnergy units ((T j).project w - w) := by
    funext ξ c
    simp only [toEnergy, weightedAmp, Pi.add_apply, Pi.sub_apply, smul_sub]
    abel
  have hX : X 6 (toEnergy units (v - w)) := hSub ▸ x_add (x_add hPX hFitZ.1) hRefX.1
  have hEN : xNorm 6 (toEnergy units (v - w)) ≤ Q n / b := by
    rw [hSub]
    refine (xNorm_add_le (x_add hPX hFitZ.1) hRefX.1).trans ?_
    exact (add_le_add ((xNorm_add_le hPX hFitZ.1).trans (add_le_add hPN hFitZ.2))
      (by simpa only [pow_one] using hRefX.2)).trans_eq (by dsimp only [Q]; ring)
  have hRef' (m : ℕ) : (Real.sqrt (H n) * (H n) ^ m) * xNorm m (E.y τ) ≤ U n m := by
    exact mul_le_mul_of_nonneg_left ((hRef n i m τ hDate).trans (by cases i <;> simp))
      (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (hH₀ n) _))
  have hTaperBound : normAmp (toEnergy units (weightedAmp v fun ξ => (T j).taper ‖ξ‖)) ≤ cap n := by
    obtain ⟨_, hw, hwNorm⟩ := regularEnergyPrepared_native_reference_bounds E τ R j hR (hH n) x hL
    have hSum : toEnergy units (v - w) + toEnergy units w = toEnergy units v := by
      funext ξ c
      simp only [toEnergy, weightedAmp, Pi.add_apply, Pi.sub_apply, smul_sub, sub_add_cancel]
    have hvX : X 6 (toEnergy units v) := hSum ▸ x_add hX (hw 6)
    have hvBound : xNorm 6 (toEnergy units v) ≤ Q n + U n 6 := by
      rw [← hSum]
      exact (xNorm_add_le hX (hw 6)).trans (add_le_add
        (hEN.trans (div_le_self (hQ n) hb)) ((hwNorm 6).trans (hRef' 6)))
    have hTaper := (taperedDilatedEnergy_energy_le (T j) (L := 1) (by norm_num)
      (lower_X (show (0 : ℕ) ≤ 6 by decide) hvX).1).2
    have hOne : taperedDilatedEnergy (T j) 1 v =
        toEnergy units (weightedAmp v fun ξ => (T j).taper ‖ξ‖) := by
      funext ξ c
      simp [taperedDilatedEnergy, dilatedEnergy]
    rw [hOne, xNorm_zero_eq_normAmp, pow_zero, mul_one] at hTaper
    exact hTaper.trans (mul_le_mul_of_nonneg_left
      (((lower_X (show (0 : ℕ) ≤ 6 by decide) hvX).2).trans hvBound) (by norm_num))
  refine ⟨(regularEnergyPrepared_gate_recentered_energy_error E τ R hR (T j) (hH n) hL
    (D j) (hlo j) (hhi j) x (amplitude_valid (T j) q) hX).trans_lt ?_, hTaperBound⟩
  refine lt_of_le_of_lt ?_ (regularEnergyGate_budget (M := U n 7) (D j) hb (hQ n) (hH n)
    (xNorm_nonneg _ _) hEN (hU n 6) (hε n) ?_)
  · have hRate := fixedAnnulusRate_nonneg (D j) 6
    let A := Real.sqrt (H n) * H n ^ (6 : ℕ)
    let K₆ : ℝ := 2 * 4 ^ (6 : ℕ)
    let D₆ := regularEnergyPreparedFixedAnnulusRate (D j) 6
    let error := xNorm 6 (toEnergy units (v - w))
    have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (hH₀ n) _)
    have hK₆ : 0 ≤ K₆ := by norm_num [K₆]
    change A * ((K₆ + D₆ * (error + 2 * (A * xNorm 6 (E.y τ)))) * error +
      K₆ * ((2 / b) * ((Real.sqrt (H n) * H n ^ (7 : ℕ)) * xNorm 7 (E.y τ)))) ≤
      A * ((K₆ + D₆ * (error + 2 * U n 6)) * error + K₆ * ((2 / b) * U n 7))
    apply mul_le_mul_of_nonneg_left _ hA
    refine add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hRef' 6) (by norm_num))) hRate)) (xNorm_nonneg _ _)) ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hRef' 7) (by positivity)) hK₆
  · let A := Real.sqrt (H n) * H n ^ (6 : ℕ)
    let K₆ : ℝ := 2 * 4 ^ (6 : ℕ)
    let D₆ := regularEnergyPreparedFixedAnnulusRate (D j) 6
    have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (hH₀ n) _)
    have hK₆ : 0 ≤ K₆ := by norm_num [K₆]
    have hRate : D₆ ≤ Real.sqrt b := hInversePay
    have hQ' : 0 ≤ Q n + 2 * U n 6 :=
      add_nonneg (hQ n) (mul_nonneg (by norm_num) (hU n 6))
    have hU' : 0 ≤ K₆ * (2 * U n 7) :=
      mul_nonneg hK₆ (mul_nonneg (by norm_num) (hU n 7))
    have hOuter : A * ((K₆ + D₆ * (Q n + 2 * U n 6)) * Q n + K₆ * (2 * U n 7)) ≤
        Z n * Real.sqrt b := by
      change A * ((K₆ + D₆ * (Q n + 2 * U n 6)) * Q n + K₆ * (2 * U n 7)) ≤
        (A * ((K₆ + (Q n + 2 * U n 6)) * Q n + K₆ * (2 * U n 7))) * Real.sqrt b
      calc
        _ ≤ A * ((K₆ * Real.sqrt b + D₆ * (Q n + 2 * U n 6)) * Q n +
            K₆ * (2 * U n 7) * Real.sqrt b) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_right (add_le_add (le_mul_of_one_le_right hK₆ hRoot) le_rfl)
              (hQ n)) (le_mul_of_one_le_right hU' hRoot)) hA
        _ ≤ A * ((K₆ * Real.sqrt b + Real.sqrt b * (Q n + 2 * U n 6)) * Q n +
            K₆ * (2 * U n 7) * Real.sqrt b) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right hRate hQ')) (hQ n)) le_rfl) hA
        _ = _ := by ring
    have hSquare := (le_max_right _ _).trans hMax
    have hNonneg : 0 ≤ Z n / ε n + 1 :=
      add_nonneg (div_nonneg (hZ n) (hε n).le) zero_le_one
    have hLess : Z n / ε n < Real.sqrt b := by
      have h := (Real.le_sqrt hNonneg hb'.le).2 hSquare
      linarith only [h]
    change A * ((K₆ + D₆ * (Q n + 2 * U n 6)) * Q n + K₆ * (2 * U n 7)) / ε n < b
    calc
      _ ≤ Z n * Real.sqrt b / ε n := div_le_div_of_nonneg_right hOuter (hε n).le
      _ = Z n / ε n * Real.sqrt b := by ring
      _ < Real.sqrt b * Real.sqrt b :=
        mul_lt_mul_of_pos_right hLess (Real.sqrt_pos.2 hb')
      _ = b := Real.mul_self_sqrt hb'.le

end QG.Scalar.Fields
