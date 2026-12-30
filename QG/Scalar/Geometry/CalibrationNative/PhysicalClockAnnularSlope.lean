import QG.Scalar.Geometry.CalibrationNative.PhysicalClockProbeEnergy
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockSlopeScale
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockActivationEnergy

/-! Bounds for the native-to-physical clock slope without an occupation premise. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Fields
open QG.Scalar.Geometry.NativeProbeRegularity
open QG.Scalar.Integration (ScheduleInputs)
open private smooth_amplitude from QG.Scalar.Geometry.CalibrationNative.NativePreparedScalarCurrent
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)

set_option synthInstance.maxSize 2048

/-- The same dyadic gate bounds the forward dilation by the inverse
energy floor and the inverse dilation by twice the physical energy. -/
theorem clock_ratio_of_support {s : Schedule} {R : ℝ} (hR : 0 < R)
    {j : ℕ} {y : Amp} (hs : R * e₀ y ∈ tsupport (s.χ j)) {b : ℝ}
    (hb : 0 < b) (hy : b ≤ e₀ y) :
    R / r j ≤ 2 / b ∧ (R / r j)⁻¹ ≤ 2 * e₀ y := by
  have hr : 0 < r j := by unfold r; positivity
  have hL : 0 < R / r j := div_pos hR hr
  obtain ⟨hLower, hUpper⟩ := (s.support j).2.1 hs
  have hMass : (R / r j) * e₀ y ≤ 2 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hr).2 hUpper
  have hMass' : 1 ≤ (2 * e₀ y) * (R / r j) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hr).2
    nlinarith only [hLower]
  constructor
  · apply (le_div_iff₀ hb).2
    exact (mul_le_mul_of_nonneg_left hy hL.le).trans hMass
  · exact (inv_le_iff_one_le_mul₀ hL).2 (by simpa only [mul_comm] using hMass')

/-- A low-frequency test at any polynomial order used by the occupation
argument stays below every fixed positive native clearance, uniformly
over all contributing stages and dates in the moving activation slab. -/
theorem fittedPath_native_low_cut_le {J : ℝ} {a : QG.Canonical.BH.Pair J} {s : Schedule}
    (P : FittedPath s a)
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 0 j
      (r j ^ ScheduleInputs.exponent (s.m j))) {b : ℝ} (hb : 0 < b) (q : ℕ) :
    ∀ i : Bool, ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      ∀ j, R * e₀ (P.z i R t) ∈ tsupport (s.χ j) →
      (((R ^ (q+3))⁻¹)^2 / units.hbar) / (R / r j) ≤ b := by
  intro i
  obtain ⟨f, hf, hFloor⟩ := launchCentres_clock_energy_floor P
  filter_upwards [hFloor, fittedPath_activation_xNorm_le P 0 hCost i,
    eventually_ge_atTop (max 1 (162 / (units.hbar * b)))] with R hFloor hAmp hR t ht j hj
  have hR₁ : 1 ≤ R := (le_max_left _ _).trans hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have hy : f ≤ e₀ (P.z i R t) := (hFloor _ ⟨i,t,ht,Or.inl rfl⟩).2.2
  have hRatio := (clock_ratio_of_support hR₀ hj hf hy).2
  have hEnergy : e₀ (P.z i R t) ≤ 81 * R^2 := by
    have h := hAmp t ht
    rw [xNorm_zero_eq_normAmp] at h
    unfold e₀
    nlinarith only [pow_le_pow_left₀ (by unfold normAmp; positivity) h 2]
  have hPow : R^3 ≤ R^(q+3) := pow_right_mono₀ hR₁ (by omega)
  have hInv : ((R ^ (q+3))⁻¹)^2 ≤ (R^3)⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (pow_nonneg hR₀.le _))
      (inv_anti₀ (pow_pos hR₀ _) hPow) 2
  have hB : (162 / (units.hbar * b)) ≤ R ^ (4 : ℕ) :=
    ((le_max_right _ _).trans hR).trans (le_self_pow₀ hR₁ (by decide))
  have hQ : 162 / (units.hbar * R^4) ≤ b := by
    apply (div_le_iff₀ (mul_pos units.quantum (pow_pos hR₀ 4))).2
    have h := (div_le_iff₀ (mul_pos units.quantum hb)).mp hB
    linarith only [h, show R^4 * (units.hbar * b) = b * (units.hbar * R^4) by ring]
  rw [div_eq_mul_inv _ (R / r j)]
  calc
    _ ≤ ((R^3)⁻¹^2 / units.hbar) * (162 * R^2) :=
      mul_le_mul (div_le_div_of_nonneg_right hInv units.quantum.le)
        (hRatio.trans (by linarith only [hEnergy]))
        (inv_nonneg.mpr (div_nonneg hR₀.le (by unfold r; positivity)))
        (div_nonneg (sq_nonneg _) units.quantum.le)
    _ = 162 / (units.hbar * R^4) := by field_simp
    _ ≤ b := hQ

/-- On a contributing dyad the physical retained slope costs the local
derivative coefficient divided by the normalization floor, multiplied
by the fourth power of the energy norm. The exact annular probe measure
and the original free derivative are preserved. -/
theorem native_low_residual_to_physical_of_probe_energy {s : Schedule} {j : ℕ}
    (S : Stage s j) (F : Fits) {R : ℝ} (hR : 0 < R) {y v : Amp}
    (hyA : Amplitude (toAmp units y)) (hv : Amplitude v)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hLow : ∀ k : Space3, ρ ≤ ‖k‖ → v k = 0)
    (hTap : ρ / (R / r j) ≤ s.band j / 2)
    {b : ℝ} (hb : 0 < b) (hFloor : b ≤ e₀ y) (hj : R * e₀ y ∈ tsupport (s.χ j))
    {K C D d : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 < D) :
    let L := R / r j
    let u := toEnergy units v
    let w (τ : ℝ) := native R j y + τ • native R j u
    HasDerivAt (fun τ : ℝ => F.energy j (w τ)) d 0 →
    |d - deriv (regularEnergyNativeFree S ∘ w) 0| ≤
      (C * (Real.sqrt (units.hbar * (4 * (ρ / L))) * normAmp (native R j u))) / D *
      (∫ x : Space3, probePower S.probe (DS.translate x (native R j y))^2) →
    (∫ x : Space3, probePower S.probe (DS.translate x (native R j y))^2) ≤
      K * L^2 * normAmp y^4 →
    ∃ g : ℝ, HasDerivAt (fun τ : ℝ => (r j / R) * F.energy j (native R j (y + τ • u))) g 0 ∧
      |g - 2 * (pairAmp y u).re| ≤
        (2 * C / D * K * ((2 / b) * Real.sqrt (2 / b)) * normAmp y^4) *
          Real.sqrt (units.hbar * ρ) * normAmp v := by
  intro L u w hd hLocal hProbe
  have hL : 0 < L := div_pos hR (by unfold r; positivity)
  let Z := Real.sqrt (units.hbar * (4 * (ρ / L))) * normAmp (native R j u)
  let P := C / D * K * L^2 * normAmp y^4
  have hZ : 0 ≤ Z := by dsimp [Z, normAmp]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hBound : |d - deriv (regularEnergyNativeFree S ∘ w) 0| ≤ P * Z := by
    refine hLocal.trans ((mul_le_mul_of_nonneg_left hProbe (by change 0 ≤ C * Z / D; positivity)).trans_eq ?_)
    change C * Z / D * (K * L^2 * normAmp y^4) = _
    dsimp [P]
    ring
  obtain ⟨g, hg, hgB⟩ :=
    native_low_residual_to_physical S F hR hyA hv hρ hLow hTap hd hBound
  refine ⟨g, hg, hgB.trans ?_⟩
  have hr := (clock_ratio_of_support hR hj hb hFloor).1
  have hScale : L * Real.sqrt L ≤ (2 / b) * Real.sqrt (2 / b) :=
    mul_le_mul hr (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _) (by positivity)
  have hEq : 2 * P / Real.sqrt L =
      (2 * C / D * K * (L * Real.sqrt L) * normAmp y^4) := by
    have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
    have hh := Real.sq_sqrt hL.le
    dsimp [P]
    rw [show L^2 = L * (Real.sqrt L)^2 by rw [hh, pow_two]]
    field_simp
  rw [hEq]
  gcongr
  exact Real.sqrt_nonneg _

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
