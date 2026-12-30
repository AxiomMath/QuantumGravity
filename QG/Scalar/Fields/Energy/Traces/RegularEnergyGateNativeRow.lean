import QG.Scalar.Fields.Energy.Traces.RegularEnergyIntegratedInfraredSlope
import QG.Scalar.Fields.Energy.Traces.RegularFittedLaunchValue
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockAnnularSlope

/-! The physical launch row on a contributing dyad. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
  NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol NativeCoefficientPlacedCover
open private amplitude_of_ae from QG.Scalar.Geometry.CalibrationNative.NativePlaneLocality
open private stage_cutoff_nonnegative from QG.Scalar.Geometry.Radial.Mesh.RadialProbeProfiles

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

/-- The same compact extension controls the energy and its infrared
derivative, in physical units on every contributing dyad. The value bound
uses the symbol only on translates of the input. The annular probe moment
uses the full Lebesgue integral and the physical fourth power. -/
theorem regularEnergyGate_native_launch_row
    {s : Schedule} {j : ℕ} (S : Stage s j) (b : Fits)
    (hMesh : ∀ u, Amplitude u → S.project u = nativeRadialPhysicalProject s j u)
    (F : Amp → ℝ) {R : ℝ} (hR : 0 < R) {y v : Amp}
    (hy : Amplitude y) (hyA : Amplitude (toAmp units y)) (hv : Amplitude v)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hLow : ∀ k : Space3, ρ ≤ ‖k‖ → v k = 0)
    {c : ℝ} (hc : 0 < c) (hFloor : c ≤ e₀ y)
    (hj : R * e₀ y ∈ tsupport (s.χ j))
    {U : Set (MeshSpace S.modes)} {a d H lower : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hl : 0 < lower)
    (B : MeshSpace S.modes → ℝ) (hB : ContDiff ℝ 1 B)
    {C K N : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hN : 0 ≤ N) :
    let L := R / r j
    let z := native R j y
    let u := native R j (toEnergy units v)
    let V := closure (projectCoefficients S '' {w ∈ U |
      S.edge < probePower S.probe (amplitude S (projectCoefficients S w))})
    let E := regularEnergyNativeFree S
    let M := N / (S.edge ^ 2 * lower)
    let Q := regularEnergyLocalQuotient S.probe S.cutoff F E
    ρ / L ≤ s.band j / 2 →
    (∀ i k, ‖k‖ ≤ 4 * (ρ / L) → S.probe i k = 0) →
    (∀ w ∈ cthickening d U, projectCoefficients S w ∈ cthickening a V →
      B w = Q (amplitude S (projectCoefficients S w))) →
    (∀ w, probePower S.probe (amplitude S (projectCoefficients S w)) ≤ S.edge → B w = 0) →
    (∀ p ∈ V, lower ≤ regularEnergyNormalization S.probe S.cutoff (amplitude S p)) →
    (∀ x : Space3, S.edge < probePower S.probe (S.project (DS.translate x z)) →
      x ∈ closedBall 0 H ∧ label S.modes (DS.translate x z) ∈ U) →
    ((fun τ : ℝ => b.energy j (z + τ • u)) =ᶠ[𝓝 0]
      fun τ => regularNativeEnergySymbol S.probe E Q S.project (z + τ • u)) →
    (∀ x, S.edge < probePower S.probe (S.project (DS.translate x z)) →
      |deriv (fun τ : ℝ => F (S.project (DS.translate x (z + τ • u))) -
        E (S.project (DS.translate x (z + τ • u)))) 0| ≤
          C * (Real.sqrt (units.hbar * (4 * (ρ / L))) * normAmp u)) →
    (∀ x : Space3, S.edge < probePower S.probe (S.project (DS.translate x z)) →
      |F (S.project (DS.translate x z)) - E (S.project (DS.translate x z))| ≤ N) →
    (∫ x : Space3, probePower S.probe (DS.translate x z)^2) ≤ K * L^2 * normAmp y^4 →
    ∃ g : ℝ, HasDerivAt (fun τ : ℝ =>
        (r j / R) * b.energy j (native R j (y + τ • toEnergy units v))) g 0 ∧
      |g - 2 * (pairAmp y (toEnergy units v)).re| ≤
        (2 * C / (S.edge ^ 2 * lower) * K * ((2 / c) * Real.sqrt (2 / c)) * normAmp y^4) *
          Real.sqrt (units.hbar * ρ) * normAmp v ∧
      |(r j / R) * b.energy j z - e₀ y| ≤ (1 + 2 * M * K) * e₀ y := by
  intro L z u V E M Q hTap hProbe hAgree hZero hAperture hBase hSigned hLocal hNumerator hMoment
  have hL : 0 < L := div_pos hR (by unfold r; positivity)
  have hz : Amplitude z := NativePlaneLocality.amplitude_native hR j hyA
  have huA := amplitude_of_ae hv (toAmp_toEnergy units v).symm
  have hu : Amplitude u := NativePlaneLocality.amplitude_native hR j huA
  have hSupport := (native_low_direction_support_norm hR j hv hLow).1
  have hSlope₀ : 0 ≤ C * (Real.sqrt (units.hbar * (4 * (ρ / L))) * normAmp u) := by
    unfold normAmp
    positivity
  obtain ⟨g, hg, hDerivative⟩ := regularEnergyCompact_integrated_retained_slope_le
    S b hMesh F hz ha hd hl B hB hAgree hZero hAperture hBase hu (div_nonneg hρ hL.le)
    hSupport hProbe hSigned hSlope₀ hLocal
  obtain ⟨g', hg', hSlope⟩ := native_low_residual_to_physical_of_probe_energy
    S b hR hyA hv hρ hLow hTap hc hFloor hj hK hC
    (mul_pos (sq_pos_of_pos S.edgePositive) hl) hg
    (by simpa only [Function.comp_def] using hDerivative) hMoment
  refine ⟨g', hg', hSlope, ?_⟩
  have hDen : 0 < S.edge ^ 2 * lower := mul_pos (sq_pos_of_pos S.edgePositive) hl
  have hM : 0 ≤ M := div_nonneg hN hDen.le
  have hValue (x : Space3) : |B (label S.modes (DS.translate x z))| ≤ M := by
    let w := label S.modes (DS.translate x z)
    let p := projectCoefficients S w
    let A := probePower S.probe (S.project (DS.translate x z))
    have hP : amplitude S p = S.project (DS.translate x z) := rfl
    change |B w| ≤ M
    by_cases hActive : S.edge < A
    · have hw := (hBase x hActive).2
      have hp : p ∈ V := subset_closure ⟨w, ⟨hw, hActive⟩, rfl⟩
      have hFloor := hAperture p hp
      let D := regularEnergyNormalization S.probe S.cutoff (S.project (DS.translate x z))
      have hD : lower ≤ D := by simpa only [hP] using hFloor
      have hUpper : S.cutoff A ≤ 1 := by
        have h := S.cutoffStep.2.2.1 (le_max_left A (2 * S.edge))
        rwa [S.cutoffStep.2.2.2.2 _ (le_max_right _ _)] at h
      have hAg := hAgree w (self_subset_cthickening (δ := d) U hw)
        (self_subset_cthickening (δ := a) V hp)
      rw [hAg, hP]
      change |S.cutoff (regularEnergyProbePower S.probe (S.project (DS.translate x z))) /
        (regularEnergyProbePower S.probe (S.project (DS.translate x z))) ^ 2 *
        ((F (S.project (DS.translate x z)) - E (S.project (DS.translate x z))) / D)| ≤ M
      rw [regularEnergyProbePower_eq_stage]
      change |S.cutoff A / A^2 * ((F (S.project (DS.translate x z)) -
        E (S.project (DS.translate x z))) / D)| ≤ M
      rw [← mul_div_mul_comm, abs_div, abs_mul, abs_of_nonneg (stage_cutoff_nonnegative S A),
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (hl.le.trans hD))]
      exact (div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) hUpper).trans
        (hNumerator x hActive)) (mul_nonneg (sq_nonneg _) (hl.le.trans hD))).trans
        (div_le_div_of_nonneg_left hN hDen
          (mul_le_mul (pow_le_pow_left₀ S.edgePositive.le hActive.le 2) hD hl.le (sq_nonneg _)))
    · have hOff : probePower S.probe (amplitude S p) ≤ S.edge := by
        rw [hP]
        exact le_of_not_gt hActive
      rw [hZero w hOff, abs_zero]
      exact hM
  let h (x : Space3) := probePower S.probe (DS.translate x z)^2
  have hWeight : Integrable h := NativeProbeRegularity.integrable_native_probe_square S hz
  have hLabel : Continuous (fun x : Space3 => label S.modes (DS.translate x z)) := by
    have hLine := (affine_label_contDiff S hz (n := 0) (v := fun _ => z) (fun _ => hz) 0).continuous
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Function.comp_def, id_eq] using
      hLine.comp ((continuous_const : Continuous (fun _ : Space3 => (0 : Fin 0 → ℝ))).prodMk continuous_id)
  have hInt : Integrable (fun x : Space3 => h x * B (label S.modes (DS.translate x z))) := by
    apply (hWeight.mul_const M).mono'
      (hWeight.aestronglyMeasurable.mul (hB.continuous.comp hLabel).aestronglyMeasurable)
    exact .of_forall fun x => by
      change ‖h x * B (label S.modes (DS.translate x z))‖ ≤ h x * M
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hValue x) (sq_nonneg _)
  have hEq : b.energy j z = E z + ∫ x : Space3, h x * B (label S.modes (DS.translate x z)) := by
    have hSigned₀ : b.energy j z = regularNativeEnergySymbol S.probe E Q S.project z := by
      simpa only [zero_smul, add_zero] using hSigned.eq_of_nhds
    have hSwap := (regularEnergyCompact_weighted_retained_ray_of_budget S hMesh F B hz hu
      hSupport hProbe hAgree hZero hBase 0 (by simp [ha.le, hd.le])).1
    rw [hSigned₀, regularNativeEnergySymbol]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun x => by simpa only [h, zero_smul, add_zero, regularEnergyProbePower_eq_stage] using
      (hSwap x).symm
  exact regularFitted_native_value_residual S b hR hy hyA hj B hM hK hValue hEq hInt hMoment

end QG.Scalar.Fields
