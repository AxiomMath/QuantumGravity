import QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshComplement

/-! The compact-reference complement with a fixed higher installed moment. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate FourierTransform InnerProductSpace ENNReal Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule r units)
open QG.Scalar.Geometry QG.Scalar.Laboratory
open private gateRatio_pos gateNative_amplitude gateNative_energy gateNative_scalar
  gateTranslated_scalar gateScalarEnergy_eq gateNative_infrared_of_pointwise
  gateCompact_native_infrared_envelope from QG.Scalar.Fields.Energy.Traces.RegularEnergyGateReferenceMesh
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private amplitude_congr xWeight_congr from QG.Scalar.Geometry.Spacetime.Restart
open private energy_translate from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeMeshEnergy

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

local instance physicalTraceComplementMomentSolid : IsFiniteMeasure solid :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

local instance physicalTraceComplementMomentPeriod : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Sum the fixed-order placed moments of the original radial coefficient series. -/
def physicalTrace_nativeWindowMoment (s : Schedule) (j order : ℕ)
    (z : Amp) (i : Fin (nativeRadialMeshWindows s j).count) (u : RadialMeshIndex) : ℝ :=
  let W := nativeRadialMeshWindows s j
  letI : Fact (0 < W.period) := ⟨W.period_pos⟩
  (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) u : ℝ) ^ (2 * order) *
    ‖radialMeshCoefficient W.period (W.left i) (fun k => W.window i k • z k sc) u‖ ^ 2

/-- Quantitative supply in the literal log/angular coefficient series,
uniform in the compact date and dilation ranges and in placed translates. -/
def PhysicalTraceCompactWindowMoments (A : Continuation g J) (I : Set ℝ)
    (H C : ℝ) (order growth : ℕ) : Prop :=
  ∀ (s : Schedule) (j : ℕ), ∀ t ∈ I, ∀ R : ℝ, R / r j ∈ Icc H⁻¹ H →
    ∀ a : Space3, ‖a‖ ≤ s.band j →
      let M := physicalTrace_nativeWindowMoment s j order (DS.translate a (native R j (A.y t)))
      (∀ i, Summable (M i)) ∧ Real.sqrt (∑ i, ∑' u, M i u) ≤ C * s.band j ^ growth

/-- Native scalar Fourier-Lebesgue L² error on every active dyad after a
single late-stage threshold, supplied by the higher installed moment
and the original order-`p` Fourier energy. -/
private theorem physicalTrace_compact_native_projection_of_moment (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) {H : ℝ} (hH : 1 ≤ H)
    {p order growth : ℕ} (hp : p + growth ≤ 32 * order)
    {C₁ B : ℝ} (hC₁ : 0 ≤ C₁) (hB : 0 ≤ B)
    (hM : PhysicalTraceCompactWindowMoments A I H C₁ order growth)
    (hX : ∀ t ∈ I, xNorm p (A.y t) ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ (s : Schedule) (j : ℕ),
      (1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j ≤ 2 / s.band j ^ p →
      ∀ t ∈ I, ∀ (R : ℝ), R / r j ∈ Icc H⁻¹ H →
      ∀ a : Space3, ‖a‖ ≤ s.band j →
        let z := DS.translate a (native R j (A.y t))
        lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤
          C / s.band j ^ p := by
  obtain ⟨C₀, hC₀, hE⟩ := gateCompact_native_infrared_envelope A hI hH
  let C₂ := 3 * C₀ * Real.sqrt (∫ x, shellMajorant 0 x ^ 2)
  let C₃ := Real.sqrt H * H ^ p * B / Real.sqrt units.hbar
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; positivity
  refine ⟨2 * C₂ + C₃ + C₁, by positivity, fun s j hIR t ht R hR a ha => ?_⟩
  let z := DS.translate a (native R j (A.y t))
  let b := s.band j
  have hb : 1 ≤ b := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hz : Amplitude z := amplitude_translated (gateNative_amplitude A t R j (gateRatio_pos hH hR)) a
  obtain ⟨hSum, hMom⟩ := hM s j t ht R hR a ha
  have hLow := gateNative_infrared_of_pointwise A t R s j (gateRatio_pos hH hR) hC₀
    (by
      filter_upwards [hE t ht R j hR] with k hk hkn _
      exact (hk hkn).trans (div_le_div_of_nonneg_right
        (by nlinarith [mul_nonneg hC₀ (abs_nonneg (Real.log ‖k‖))]) (Real.sqrt_nonneg _))) a
  have hLow' := hLow.trans (mul_le_mul_of_nonneg_left hIR hC₂)
  have hEnergy := gateNative_energy A t R j p hH hR
  have hScalarEnergy := gateScalarEnergy_eq (gateNative_scalar A t R j (gateRatio_pos hH hR))
  have hXS : X p (toEnergy units (scalar (native R j (A.y t)))) :=
    (amplitude_congr (xWeight_congr hScalarEnergy)).mpr hEnergy.1
  have hHigh := (scalar_translated_high_tail_le hb p hXS a).trans
    (div_le_div_of_nonneg_right
      ((xNorm_eq_of_ae p hScalarEnergy).le.trans
        (hEnergy.2.trans (mul_le_mul_of_nonneg_left (hX t ht) (by positivity))))
      (by positivity))
  have hError := nativeRadialPhysicalProject_scalar_error_of_moment order z hz hb₀ hSum
  refine hError.trans ?_
  have hTrunc : C₁ * b ^ growth / b ^ (32 * order) ≤ C₁ / b ^ p := by
    calc
      _ ≤ C₁ * b ^ growth / b ^ (p + growth) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hb hp)
      _ = _ := by rw [pow_add]; field_simp
  calc
    _ ≤ C₂ * (2 / b ^ p) + (Real.sqrt H * H ^ p * B) / (Real.sqrt units.hbar * b ^ p) +
        C₁ / b ^ p :=
      add_le_add (add_le_add hLow' hHigh)
        ((div_le_div_of_nonneg_right hMom (by positivity)).trans hTrunc)
    _ = _ := by
      dsimp only [C₃, b]
      rw [← mul_div_assoc, mul_comm C₂ 2, ← div_div, ← add_div, ← add_div]

/-- Uniform reference projection in the full Fourier energy norm over
a compact continuation date set and a fixed compact interval of positive
dilations. The stage and translation use the installed native mesh. -/
private theorem physicalTrace_compact_native_reference_of_moment (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) {H : ℝ} (hH : 1 ≤ H)
    (m q : ℕ) {order growth : ℕ} (hp : (m + 1 + q) + growth ≤ 32 * order)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hM : PhysicalTraceCompactWindowMoments A I H C₁ order growth) :
    ∃ C ≥ (0 : ℝ), ∀ (s : Schedule) (j : ℕ),
      (1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j ≤ 2 / s.band j ^ (m + 1 + q) →
      ∀ t ∈ I, ∀ (R : ℝ), R / r j ∈ Icc H⁻¹ H → ∀ a : Space3, ‖a‖ ≤ s.band j →
      let z := DS.translate a (native R j (A.y t))
      let e := nativeRadialPhysicalProject s j z - z
      X m (toEnergy units e) ∧ xNorm m (toEnergy units e) ≤ C / s.band j ^ q := by
  obtain ⟨D₀, hD₀, hXD⟩ := continuation_compact_xNorm_bound A hI (m + 1 + q)
  obtain ⟨K, hK, hMesh⟩ :=
    physicalTrace_compact_native_projection_of_moment A hI hH hp hC₁ hD₀ hM hXD
  obtain ⟨B, hB, hBnd⟩ := continuation_compact_xNorm_bound A hI (m + q)
  let M := 3 ^ m * (2 * Real.sqrt units.hbar)
  let D := Real.sqrt H * H ^ (m + q)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨M * K + D * B, add_nonneg (mul_nonneg hM hK) (mul_nonneg hD hB), ?_⟩
  intro s j hIR t ht R hL a ha z e
  have hb : 1 ≤ s.band j := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  let b := s.band j
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hL₀ := gateRatio_pos hH hL
  have hz := amplitude_translated (gateNative_amplitude A t R j hL₀) a
  have hs := gateTranslated_scalar (gateNative_scalar A t R j hL₀) a
  have hAmp : normAmp e ≤ K / b ^ (m + 1 + q) := by
    change normAmp (nativeRadialPhysicalProject s j z - z) ≤ _
    rw [regularEnergyPrepared_native_meshError_scalar s j hz hs]
    exact hMesh s j hIR t ht R hL a ha
  have hNat := gateNative_energy A t R j (m + q) hH hL
  have hZ : X (m + q) (toEnergy units z) := by
    change X (m + q) (toEnergy units (DS.translate a (native R j (A.y t))))
    rw [energy_translate]
    exact X_translate hNat.1 a
  have hNorm : xNorm (m + q) (toEnergy units z) ≤ D * B := by
    change xNorm (m + q) (toEnergy units (DS.translate a (native R j (A.y t)))) ≤ _
    rw [energy_translate, xNorm_translate]
    exact hNat.2.trans (mul_le_mul_of_nonneg_left (hBnd t ht) hD)
  obtain ⟨hErrX, hErr⟩ := nativeRadialPhysicalProject_reference_energy_le s j m q hz hZ
  refine ⟨hErrX, hErr.trans ?_⟩
  change M * b ^ (m + 1) * normAmp e + (2 * b)⁻¹ ^ q * xNorm (m + q) (toEnergy units z) ≤
    (M * K + D * B) / b ^ q
  have hInv : (2 * b)⁻¹ ≤ b⁻¹ :=
    inv_anti₀ hb₀ (le_mul_of_one_le_left hb₀.le (by norm_num))
  calc
    _ ≤ M * b ^ (m + 1) * (K / b ^ (m + 1 + q)) + b⁻¹ ^ q * (D * B) :=
      add_le_add (mul_le_mul_of_nonneg_left hAmp (mul_nonneg hM (pow_nonneg hb₀.le _)))
        (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr (mul_nonneg (by norm_num) hb₀.le)) hInv q)
          hNorm (xNorm_nonneg _ _) (pow_nonneg (inv_nonneg.mpr hb₀.le) _))
    _ = _ := by
      rw [pow_add, inv_pow, add_div]
      field_simp [hb₀.ne']
      ring

/-- A fixed higher moment of the original coefficient series yields the
full high-band complementary price on the compact native continuation.
Here the loss (m+1) is the passage to the Fourier energy norm. -/
theorem physicalTrace_compact_native_complement_of_moment
    (A : Continuation g J) {I : Set ℝ} (hI : IsCompact I) {H : ℝ} (hH : 1 ≤ H)
    (m q : ℕ) {order growth : ℕ} (hp : (m + 1 + q) + growth ≤ 32 * order)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hMom : PhysicalTraceCompactWindowMoments A I H C₁ order growth) :
    ∃ C ≥ (0 : ℝ), ∀ s : Schedule, ∀ᶠ j in atTop, ∀ t ∈ I, ∀ (R : ℝ),
      R / r j ∈ Icc H⁻¹ H → ∀ a : Space3, ‖a‖ ≤ s.band j →
        let z := DS.translate a (native R j (A.y t))
        let e := registeredTrace_highBand (s.band j) z - nativeRadialPhysicalProject s j z
        X m (toEnergy units e) ∧ xNorm m (toEnergy units e) ≤ C / s.band j ^ q := by
  obtain ⟨C, hC, hMesh⟩ := physicalTrace_compact_native_reference_of_moment A hI hH m q hp hC₁ hMom
  refine ⟨C, hC, fun s => ?_⟩
  filter_upwards [radial_mesh_infrared_rate s (m + 1 + q),
    (s.slow s.band (by simp)).1.eventually_ge_atTop (2 : ℝ)]
    with j hIR hBand t ht R hRatio a ha z e
  obtain ⟨hX, hE⟩ := hMesh s j hIR t ht R hRatio a ha
  obtain ⟨hV, hLe⟩ := physicalTrace_native_complement_le s j m z hBand hX
  exact ⟨hV, hLe.trans hE⟩

end QG.Scalar.Fields
