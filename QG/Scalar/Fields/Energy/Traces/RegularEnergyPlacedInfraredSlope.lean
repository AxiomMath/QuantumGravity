import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearScheduledNumerator
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockRetainedEnergy

/-! The selected phase chart controls the infrared slope of the placed
inverse-shear numerator in the original native variables. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol
  QG.Canonical.BH.RegularFlow QG.Scalar.Geometry
  QG.Scalar.Geometry.Dirichlet QG.Scalar.Geometry.NativeCoefficientPlacedCover
open ScalarModel.BH (Schedule units)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)

open private compactScale_pos compactScale_inv compactScale_fourier_loss compactScale_sqrt_four
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh

open private regularEnergyInverseShear_recentered_action
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearScheduledNumerator
open private translate_affine lowEnergy_project_affine
  from QG.Scalar.Geometry.CalibrationNative.NativeLowFittedEnergy
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private stageTapered_smoothEnergy smooth_amplitude
  from QG.Scalar.Geometry.CalibrationNative.NativePreparedScalarCurrent

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- A low native ray has the literal placed numerator's ordinary derivative.
The physical inverse dilation and recentering transport its tangent to the
selected phase chart, with a stage-independent square-root frequency gain
in order six. A budget for that chart's first derivative suffices on both
free sectors. -/
theorem regularEnergyInverseShear_recentered_low_numerator_hasDerivAt_on_compact_scales
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Continuation g J) (t : ℝ)
    {s : Schedule} {j : ℕ} (S : Stage s j)
    (hInstalled : ∀ u, Amplitude u → S.project u = nativeRadialPhysicalProject s j u)
    {lo hi L : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    {K : ℝ} (hK : 1 ≤ K) (hL : L⁻¹ ∈ Icc K⁻¹ K)
    {z v : Amp} (hz : Amplitude z) (hv : Amplitude v)
    {ρ : ℝ} (hρ₁ : ρ ≤ 1) (hρ : 4 * ρ < lo)
    (hLow : ∀ k : Space3, ρ < ‖k‖ → v k = 0)
    (x a : Space3) (F : Amp → ℝ) {ε C : ℝ} {H : Phase → ℝ}
    (hSelected : ∀ Y : Amp, SmoothEnergy Y → xNorm 6 (Y - A.y t) < ε →
      H (coordinates 6 Y - coordinates 6 (A.y t)) = Energy.action units Y 0 (A.solve t Y))
    (T : Phase →L[ℝ] ℝ) (hC : ‖T‖ ≤ C) :
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
    let q (τ : ℝ) := S.project (DS.translate x (z + τ • v))
    let w := toEnergy units (weightedAmp (S.project (DS.translate x v)) fun k => S.taper ‖k‖)
    let Y (τ : ℝ) := DS.translate a (dilatedEnergy L⁻¹ (prepare (q τ)))
    let η := coordinates 6 (Y 0) - coordinates 6 (A.y t)
    let e := toEnergy units (weightedAmp (q 0) fun k => S.taper ‖k‖)
    xNorm 6 (Y 0 - A.y t) < ε →
    HasFDerivAt H T η →
    (∀ᶠ τ in 𝓝 (0 : ℝ), F (q τ) = Energy.action units (prepare (q τ)) 0
      (dilatedSolve L (fun U => shiftAuxFields a (A.solve t (DS.translate a U)))
        (prepare (q τ)))) →
    ∃ d : ℝ, HasDerivAt (fun τ => F (q τ)) d 0 ∧
      HasDerivAt (fun τ => F (q τ) - regularEnergyNativeFree S (q τ))
        (d - 2 * (pairAmp e w).re) 0 ∧
      |d| ≤ (K * (Real.sqrt K * K ^ (6 : ℕ)) * (Real.sqrt 17)^6 * C) *
        (Real.sqrt (units.hbar * (4 * ρ)) * normAmp v) ∧
      |d - 2 * (pairAmp e w).re| ≤
        (K * (Real.sqrt K * K ^ (6 : ℕ)) * (Real.sqrt 17)^6 * C + 2 * normAmp e) *
          (Real.sqrt (units.hbar * (4 * ρ)) * normAmp v) := by
  intro prepare q w Y η e hNear hH hF
  have hLinv : 0 < L⁻¹ := compactScale_pos hK hL
  have hLpos : 0 < L := inv_pos.mp hLinv
  have hLtop : L ≤ K := by simpa only [inv_inv] using (compactScale_inv hK hL).2
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans hC
  let u := S.project (DS.translate x v)
  let b := S.project (DS.translate x z)
  let place (f : Amp) := DS.translate a (dilatedEnergy L⁻¹ f)
  let W := place w
  let V := coordinates 6 W
  have hq (τ : ℝ) : q τ = b + τ • u := by
    dsimp only [q, b, u]
    rw [translate_affine, lowEnergy_project_affine S (amplitude_translated hz x)
      (amplitude_translated hv x)]
  have hq₀ : q 0 = b := by rw [hq, zero_smul, add_zero]
  have hQ : ∀ τ, Y τ = Y 0 + τ • W := by
    intro τ
    have hAff := regularEnergyPrepared_low_retained_affine S hInstalled D hz hv hρ hLow x τ
    change prepare (q τ) = prepare b + τ • w at hAff
    change place (prepare (q τ)) = place (prepare (q 0)) + τ • place w
    rw [hAff, hq₀]
    funext k i
    simp only [place, DS.translate, dilatedEnergy, Pi.smul_apply, Pi.add_apply, Complex.real_smul,
      smul_eq_mul]
    ring
  have hY₀ : SmoothEnergy (Y 0) := by
    have hy : SmoothEnergy (prepare b) :=
      stageTapered_smoothEnergy S (amplitude_sub (stage_project_amplitude S _)
        (regularEnergyAnnularShift_valid D b))
    intro m
    change X m (place (prepare (q 0)))
    rw [hq₀]
    exact X_translate (dilatedEnergy_X_of_pos hLinv (hy m)).1 a
  have hw : SmoothEnergy w := stageTapered_smoothEnergy S (stage_project_amplitude S _)
  have hW : SmoothEnergy W := fun m => X_translate (dilatedEnergy_X_of_pos hLinv (hw m)).1 a
  have hY (τ : ℝ) : SmoothEnergy (Y τ) := by
    rw [hQ τ]
    exact fun m => x_add (hY₀ m) (x_smul τ (hW m))
  let ηRay (τ : ℝ) := coordinates 6 (Y τ) - coordinates 6 (A.y t)
  have hη (τ : ℝ) : ηRay τ = η + τ • V := by
    rw [show ηRay τ = coordinates 6 (Y τ) - coordinates 6 (A.y t) from rfl, hQ,
      coordinates_add (hY₀ 6) (x_smul τ (hW 6)), coordinates_smul τ (hW 6)]
    change _ = (coordinates 6 (Y 0) - coordinates 6 (A.y t)) + τ • coordinates 6 W
    abel
  have hηD : HasDerivAt ηRay V 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).smul_const V).const_add η)
    exact (by simpa only [one_smul] using h : HasDerivAt (fun τ : ℝ => η + τ • V) V 0)
      |>.congr_of_eventuallyEq (.of_forall hη)
  have hXNorm (τ : ℝ) : phaseXTwo (ηRay τ) = xNorm 6 (Y τ - A.y t) := by
    have hy := (A.lift t).2.1 6
    unfold ηRay phaseXTwo
    rw [← coordinates_sub (hY τ 6) hy, ← xNorm_sq (x_sub (hY τ 6) hy),
      Real.sqrt_sq (xNorm_nonneg _ _)]
  have hNear' : ∀ᶠ τ in 𝓝 (0 : ℝ), xNorm 6 (Y τ - A.y t) < ε := by
    simp_rw [← hXNorm]
    exact (phaseXTwo_continuous.continuousAt.comp hηD.continuousAt).eventually_lt_const
      ((hXNorm 0).trans_lt hNear)
  let d := L * T V
  have hd : HasDerivAt (fun τ => F (q τ)) d 0 := by
    refine ((hH.comp_hasDerivAt_of_eq 0 hηD rfl).const_mul L).congr_of_eventuallyEq ?_
    filter_upwards [hNear', hF] with τ hτ hFτ
    change F (q τ) = L * H (ηRay τ)
    rw [show H (ηRay τ) = Energy.action units (Y τ) 0 (A.solve t (Y τ)) from hSelected _ (hY τ) hτ]
    exact hFτ.trans (regularEnergyInverseShear_recentered_action S D hLpos A t a (q τ))
  have he : SmoothEnergy e := stageTapered_smoothEnergy S (stage_project_amplitude S _)
  have hFree : HasDerivAt (fun τ => regularEnergyNativeFree S (q τ)) (2 * (pairAmp e w).re) 0 := by
    have hBase : SmoothEnergy (toEnergy units (weightedAmp b fun k => S.taper ‖k‖)) := by
      simpa only [e, hq₀] using he
    have h := regularEnergyNativeFree_hasDerivAt_affine S (smooth_amplitude hBase) (smooth_amplitude hw)
    rw [show toEnergy units (weightedAmp b fun k => S.taper ‖k‖) = e by simp only [e, hq₀]] at h
    exact h.congr_of_eventuallyEq (.of_forall fun τ => congrArg (regularEnergyNativeFree S) (hq τ))
  let Q := Real.sqrt (units.hbar * (4 * ρ)) * normAmp v
  have hQ₀ : 0 ≤ Q := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hWprice : ‖V‖ ≤ ((Real.sqrt K * K ^ (6 : ℕ)) * (Real.sqrt 17)^6) * Q := by
    have h := (stage_retained_energy_xNorm_low S hInstalled hv hρ₁ hLow x 6).2
    have hX : xNorm 6 w ≤ (Real.sqrt 17)^6 * Q := by
      simpa only [Q, mul_assoc] using h
    calc
      ‖V‖ ≤ xNorm 6 W := coordinates_norm_le_xNorm (hW 6)
      _ = xNorm 6 (dilatedEnergy L⁻¹ w) := xNorm_translate _ _ _
      _ ≤ ((Real.sqrt K * K ^ (6 : ℕ))) * xNorm 6 w :=
        (dilatedEnergy_X_of_pos hLinv (hw 6)).2.trans
          (mul_le_mul_of_nonneg_right (compactScale_fourier_loss hK hL 6) (xNorm_nonneg _ _))
      _ ≤ ((Real.sqrt K * K ^ (6 : ℕ))) * ((Real.sqrt 17)^6 * Q) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
      _ = _ := by ring
  have hDprice : |d| ≤ (K * (Real.sqrt K * K ^ (6 : ℕ)) * (Real.sqrt 17)^6 * C) * Q := by
    have hT : |T V| ≤ C * (((Real.sqrt K * K ^ (6 : ℕ)) * (Real.sqrt 17)^6) * Q) := by
      rw [← Real.norm_eq_abs]
      exact (T.le_opNorm V).trans (mul_le_mul hC hWprice (norm_nonneg _) hC₀)
    dsimp only [d]
    rw [abs_mul, abs_of_pos hLpos]
    calc
      _ ≤ L * (C * (((Real.sqrt K * K ^ (6 : ℕ)) * (Real.sqrt 17)^6) * Q)) :=
        mul_le_mul_of_nonneg_left hT hLpos.le
      _ ≤ K * (C * (((Real.sqrt K * K ^ (6 : ℕ)) * (Real.sqrt 17)^6) * Q)) :=
        mul_le_mul_of_nonneg_right hLtop (by positivity)
      _ = _ := by ring
  have hwPrice : normAmp w ≤ Q := by
    simpa only [Q, xNorm_zero_eq_normAmp, pow_zero, one_mul] using
      (stage_retained_energy_xNorm_low S hInstalled hv hρ₁ hLow x 0).2
  have hPair : |(pairAmp e w).re| ≤ normAmp e * Q :=
    ((Complex.abs_re_le_norm _).trans (pair_bound (smooth_amplitude he) (smooth_amplitude hw))).trans
      (mul_le_mul_of_nonneg_left hwPrice (Real.sqrt_nonneg _))
  refine ⟨d, hd, hd.sub hFree, hDprice, ?_⟩
  calc
    _ ≤ |d| + |2 * (pairAmp e w).re| := abs_sub _ _
    _ ≤ _ := by
      have hAbs : |2 * (pairAmp e w).re| = 2 * |(pairAmp e w).re| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      rw [hAbs, add_mul, mul_assoc (2 : ℝ)]
      exact add_le_add hDprice (mul_le_mul_of_nonneg_left hPair (by norm_num))

theorem regularEnergyInverseShear_recentered_low_numerator_hasDerivAt
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Continuation g J) (t : ℝ)
    {s : Schedule} {j : ℕ} (S : Stage s j)
    (hInstalled : ∀ u, Amplitude u → S.project u = nativeRadialPhysicalProject s j u)
    {lo hi L : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hL : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4)
    {z v : Amp} (hz : Amplitude z) (hv : Amplitude v)
    {ρ : ℝ} (hρ₁ : ρ ≤ 1) (hρ : 4 * ρ < lo)
    (hLow : ∀ k : Space3, ρ < ‖k‖ → v k = 0)
    (x a : Space3) (F : Amp → ℝ) {ε C : ℝ} {H : Phase → ℝ}
    (hSelected : ∀ Y : Amp, SmoothEnergy Y → xNorm 6 (Y - A.y t) < ε →
      H (coordinates 6 Y - coordinates 6 (A.y t)) = Energy.action units Y 0 (A.solve t Y))
    (T : Phase →L[ℝ] ℝ) (hC : ‖T‖ ≤ C) :
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
    let q (τ : ℝ) := S.project (DS.translate x (z + τ • v))
    let w := toEnergy units (weightedAmp (S.project (DS.translate x v)) fun k => S.taper ‖k‖)
    let Y (τ : ℝ) := DS.translate a (dilatedEnergy L⁻¹ (prepare (q τ)))
    let η := coordinates 6 (Y 0) - coordinates 6 (A.y t)
    let e := toEnergy units (weightedAmp (q 0) fun k => S.taper ‖k‖)
    xNorm 6 (Y 0 - A.y t) < ε →
    HasFDerivAt H T η →
    (∀ᶠ τ in 𝓝 (0 : ℝ), F (q τ) = Energy.action units (prepare (q τ)) 0
      (dilatedSolve L (fun U => shiftAuxFields a (A.solve t (DS.translate a U)))
        (prepare (q τ)))) →
    ∃ d : ℝ, HasDerivAt (fun τ => F (q τ)) d 0 ∧
      HasDerivAt (fun τ => F (q τ) - regularEnergyNativeFree S (q τ))
        (d - 2 * (pairAmp e w).re) 0 ∧
      |d| ≤ (8 * 4 ^ (6 : ℕ) * (Real.sqrt 17)^6 * C) *
        (Real.sqrt (units.hbar * (4 * ρ)) * normAmp v) ∧
      |d - 2 * (pairAmp e w).re| ≤
        (8 * 4 ^ (6 : ℕ) * (Real.sqrt 17)^6 * C + 2 * normAmp e) *
          (Real.sqrt (units.hbar * (4 * ρ)) * normAmp v) := by
  have hFour : (4 : ℝ) * (2 * 4 ^ (6 : ℕ)) = 8 * 4 ^ (6 : ℕ) := by ring
  simpa only [compactScale_sqrt_four, hFour] using
    regularEnergyInverseShear_recentered_low_numerator_hasDerivAt_on_compact_scales A t S hInstalled D (K := 4)
      (by norm_num) (by simpa only [one_div] using hL) hz hv hρ₁ hρ hLow x a F hSelected T hC

end QG.Scalar.Fields
