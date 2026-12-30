import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalCopyTrueMarker
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFourierRepresentative
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerCollar
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellInterior

/-! The normalized marker under the original common position restoration. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Scalar.Laboratory
open scoped Classical ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Microscopic.PhysicalCopyTrueMarker

open PhysicalFourierRepresentative
open PhysicalHardShellTranslation (positionWave_of_integrable positionWave_zero_of_ae
  restored_positionWave_zero)
open private toShell toShell_preserving from QG.Canonical.RadialDelay
open private cis_add from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingPairAffine
open private markerLength_pos from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerPhysical
open private marker_leg_norm_le from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerCollar

def momentumScale (c : Constants) {q : ℕ} (hq : 0 < q) : ℝ :=
  referenceScale q * (profileConstants c hq).length

private theorem momentumScale_pos (c : Constants) {q : ℕ} (hq : 0 < q) :
    0 < momentumScale c hq := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  unfold momentumScale referenceScale
  exact mul_pos (by positivity) (markerLength_pos _)

def positionConstants (c : Constants) {q : ℕ} (hq : 0 < q) : Constants :=
  rescaleLength c (momentumScale_pos c hq)

theorem positionRadiusScale (c : Constants) {q : ℕ} (hq : 0 < q) :
    radiusScale (positionConstants c hq) = dilation q / (2 * Real.pi * referenceScale q) := by
  have hc := markerLength_pos c
  have hd := dilation_pos hq
  have hA := momentumScale_pos c hq
  unfold radiusScale positionConstants
  rw [rescaleLength_length, momentumScale, profileLength]
  field_simp [hc.ne', hd.ne', Real.pi_ne_zero]

abbrev scalarSpin : Spins 3 := fun _ => sc

private abbrev Cartesian := OneDateMarkerCartesian

private theorem cartesian_dimension : Module.finrank ℝ Cartesian = 9 := by
  norm_num [Cartesian, OneDateMarkerCartesian, finrank_euclideanSpace]

private theorem coefficient_comoving (c : Constants) {q : ℕ} (hq : 0 < q)
    {τ : ℝ} (ha : 1 ≤ referenceScale q) (hρ : 0 < referenceRadius q τ)
    (hw : referenceRadius q τ < (20 * referenceScale q ^ (3 / 4 : ℝ))⁻¹)
    (k : Shell 3) :
    coefficient c hq τ k scalarSpin =
      Real.sqrt (momentumScale c hq ^ 9) •
        oneDateMarkerComoving ha hρ hw (momentumScale c hq • oneDateMarkerCartesianChart.symm k) := by
  let A := momentumScale c hq
  have hp := momentumScale_pos c hq
  have hP := oneDateMarkerComoving_eq_physical (profileConstants c hq)
    (zero_lt_one.trans_le ha) (referenceRadius q τ)
    (A • oneDateMarkerCartesianChart.symm k)
  change oneDateMarkerComoving ha hρ hw (A • oneDateMarkerCartesianChart.symm k) =
    (Real.sqrt (A⁻¹ ^ Module.finrank ℝ Cartesian) : ℂ) *
      coefficient c hq τ (A⁻¹ • oneDateMarkerCartesianChart
        (A • oneDateMarkerCartesianChart.symm k)) scalarSpin at hP
  have hArg : A⁻¹ • oneDateMarkerCartesianChart
      (A • oneDateMarkerCartesianChart.symm k) = k := by
    rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  rw [hArg, cartesian_dimension] at hP
  rw [hP, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (pow_nonneg hp.le _), ← mul_pow, mul_inv_cancel₀ hp.ne']
  simp

private theorem fourierInv_dilation {D : ℝ} (hD : 0 < D) (f : 𝓢(Cartesian, ℂ)) (p : Cartesian) :
    𝓕⁻ (fun x => Real.sqrt (D ^ 9) • f (D • x)) p =
      Real.sqrt (D⁻¹ ^ 9) • (𝓕⁻ f) (D⁻¹ • p) := by
  let I (x : Cartesian) := Complex.exp ((2 * Real.pi * ⟪x, D⁻¹ • p⟫_ℝ : ℝ) * Complex.I) • f x
  have hInt : 𝓕⁻ (fun x => Real.sqrt (D ^ 9) • f (D • x)) p =
      Real.sqrt (D ^ 9) • ∫ x, I (D • x) := by
    rw [Real.fourierInv_eq', ← integral_smul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      have hArg : ⟪D • x, D⁻¹ • p⟫_ℝ = ⟪x,p⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul]
      dsimp only [I]
      rw [hArg, smul_comm]
  rw [hInt, Measure.integral_comp_smul_of_nonneg volume I D (hR := hD.le), smul_smul,
    cartesian_dimension, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  congr 1
  rw [inv_pow, Real.sqrt_inv]
  field_simp [(pow_pos hD 9).ne', (Real.sqrt_pos.mpr (pow_pos hD 9)).ne']
  exact Real.sq_sqrt (pow_nonneg hD.le 9)

private theorem position_unshifted (c : Constants) {q : ℕ} (hq : 0 < q) {τ : ℝ}
    (ha : 1 ≤ referenceScale q) (hρ : 0 < referenceRadius q τ)
    (hw : referenceRadius q τ < (20 * referenceScale q ^ (3 / 4 : ℝ))⁻¹) :
    physicalPosition c (𝓕⁻ ((fun k => coefficient c hq τ k scalarSpin) ∘ toShell)) =
      physicalPosition (n := 3) (positionConstants c hq) (⇑(𝓕⁻ (oneDateMarkerComoving ha hρ hw) : 𝓢(Cartesian, ℂ))) := by
  let A := momentumScale c hq
  have hp := momentumScale_pos c hq
  let f := oneDateMarkerComoving ha hρ hw
  have hMom (p : Cartesian) : coefficient c hq τ (toShell p) scalarSpin =
      Real.sqrt (A ^ 9) • f (A • p) := by
    rw [coefficient_comoving c hq ha hρ hw]
    have h : oneDateMarkerCartesianChart.symm (toShell p) = p :=
      oneDateMarkerCartesianChart.symm_apply_apply p
    rw [h]
  have hPos : ∀ p : Cartesian, 𝓕⁻ ((fun k => coefficient c hq τ k scalarSpin) ∘ toShell) p =
      Real.sqrt (A⁻¹ ^ 9) • (𝓕⁻ f) (A⁻¹ • p) := fun p => by
    rw [show ((fun k => coefficient c hq τ k scalarSpin) ∘ toShell) =
      (fun p => Real.sqrt (A ^ 9) • f (A • p)) from funext hMom, fourierInv_dilation hp]
  funext y
  rw [physicalPosition, hPos, physicalPosition, smul_smul]
  have hr : radiusScale (positionConstants c hq) = A⁻¹ * radiusScale c := by
    unfold radiusScale positionConstants
    rw [rescaleLength_length]
    change (c.length / A) / (2 * Real.pi) = A⁻¹ * (c.length / (2 * Real.pi))
    simp only [div_eq_mul_inv]
    ring
  have hR : 0 ≤ radiusScale c := div_nonneg (markerLength_pos c).le (by positivity)
  rw [hr, Real.mul_rpow (inv_nonneg.mpr hp.le) hR]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hp.le)]
  · norm_num only [Nat.cast_ofNat]
    ring
  · rw [smul_smul]

private def shift (X : Space3) : Shell 3 := fun _ => X

private theorem shift_preserving (X : Space3) :
    MeasurePreserving (fun y : Shell 3 => y - shift X) volume volume :=
  by simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-shift X)

set_option maxHeartbeats 1000000 in
private theorem restored_position {c : Constants} (x : Realized c) {q : ℕ} (hq : 0 < q) {τ : ℝ}
    (ha : 1 ≤ referenceScale q) (hρ : 0 < referenceRadius q τ)
    (hw : referenceRadius q τ < (20 * referenceScale q ^ (3 / 4 : ℝ))⁻¹)
    {v : x.H.E} (hv : x.F.wave 3 v =ᵐ[volume] coefficient c hq τ)
    (X : Space3) (a : ℂ) (σ : Spins 3) :
    IdleLaw.positionWave c (fun k => x.F.wave 3 (restore x 0 X (a • v)) k σ)
      (if σ = scalarSpin then fun y => a * physicalPosition (n := 3) (positionConstants c hq)
        (⇑(𝓕⁻ (oneDateMarkerComoving ha hρ hw) : 𝓢(Cartesian, ℂ))) (y - shift X) else 0) := by
  let S : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hs := S.wave_smul 3 a v
  have hrest := PhysicalRecoilMomentum.restore_wave_momentum X (a • v) 3
  by_cases hσ : σ = scalarSpin
  · subst σ
    rw [ite_eq_left rfl]
    let u (k : Shell 3) := coefficient c hq τ k scalarSpin
    let f (k : Shell 3) := a * (cis (-⟪X, Body.momentum c k⟫_ℝ) * u k)
    have he : u = (fun k => Real.sqrt (momentumScale c hq ^ 9) •
        oneDateMarkerComoving ha hρ hw (momentumScale c hq • oneDateMarkerCartesianChart.symm k)) :=
      funext (coefficient_comoving c hq ha hρ hw)
    have hUcont : Continuous u := by
      rw [he]
      fun_prop
    have hUcomp : HasCompactSupport u := by
      rw [he]
      let E := oneDateMarkerCartesianChart.symm.toHomeomorph.trans
        (Homeomorph.smulOfNeZero (α := Cartesian) (momentumScale c hq)
          (momentumScale_pos c hq).ne')
      have hbase : HasCompactSupport (oneDateMarkerComoving ha hρ hw : Cartesian → ℂ) := by
        let E' := (Homeomorph.smulOfNeZero (α := Cartesian) (referenceScale q)⁻¹
          (inv_ne_zero (zero_lt_one.trans_le ha).ne')).trans oneDateMarkerCartesianChart.toHomeomorph
        have hReal : HasCompactSupport (oneDateMarkerWave (referenceScale q)
            (oneDateMarkerEnvelope (referenceRadius q τ)) ∘ E') :=
          (oneDateMarkerWave_compact (zero_lt_one.trans_le ha) _).comp_homeomorph E'
        exact (hReal.mul_left (f := fun _ =>
          Real.sqrt ((referenceScale q)⁻¹ ^ Module.finrank ℝ Cartesian))).comp_left Complex.ofReal_zero
      exact ((hbase.comp_homeomorph E).smul_left (f := fun _ => Real.sqrt (momentumScale c hq ^ 9)))
    have hfcont : Continuous f := by unfold f cis Body.momentum; fun_prop
    have hfcomp : HasCompactSupport f := (hUcomp.mul_left (f := fun k =>
      cis (-⟪X, Body.momentum c k⟫_ℝ))).mul_left (f := fun _ => a)
    refine positionWave_of_integrable (f := f) (hfcont.integrable_of_hasCompactSupport hfcomp)
      (hfcont.memLp_of_hasCompactSupport hfcomp) ?_ ?_ ?_
    · exact ((physicalPosition_memLp (positionConstants c hq)
        ((𝓕⁻ (oneDateMarkerComoving ha hρ hw)).memLp 2)).comp_measurePreserving
        (shift_preserving X)).const_smul a
    · filter_upwards [hv,hs,hrest] with k hk hks hkr
      have hκ := congrFun hks scalarSpin
      change x.F.wave 3 (a • v) k scalarSpin = a * x.F.wave 3 v k scalarSpin at hκ
      rw [hkr, hκ, hk]
      dsimp [f, u]
      ring
    · intro y
      rw [← position_unshifted c hq ha hρ hw, physicalPosition_integral]
      have harg (k : Shell 3) :
          c.length * ∑ j, ⟪k j,(y - shift X) j⟫_ℝ =
            c.length * (∑ j, ⟪k j,y j⟫_ℝ) + -⟪X, Body.momentum c k⟫_ℝ := by
        simp only [Pi.sub_apply, shift, inner_sub_right, Finset.sum_sub_distrib, Body.momentum,
          real_inner_smul_right, inner_sum]
        rw [show (∑ j : Fin 3, ⟪X,k j⟫_ℝ) = ∑ j, ⟪k j,X⟫_ℝ from
          Finset.sum_congr rfl (fun _ _ => real_inner_comm _ _)]
        ring
      have hterm (k : Shell 3) : cis (c.length * ∑ j, ⟪k j,y j⟫_ℝ) * f k =
          a * (cis (c.length * ∑ j, ⟪k j,(y-shift X) j⟫_ℝ) * u k) := by
        rw [harg, cis_add]
        unfold f
        ring
      simp_rw [hterm, integral_const_mul]
      dsimp [u, radiusScale]
      ring
  · rw [ite_eq_right hσ]
    apply positionWave_zero_of_ae
    filter_upwards [hv,hs,hrest] with k hk hks hkr
    have hκ := congrFun hks σ
    change x.F.wave 3 (a • v) k σ = a * x.F.wave 3 v k σ at hκ
    rw [hkr, hκ, hk]
    simp [coefficient, oneDateMarkerPhysical, hσ]

private theorem shifted_exterior_le {w : Shell 3 → ℂ} {T R : ℝ} {X : Space3}
    (hX : ‖X‖ ≤ R) :
    (∫⁻ y in {y : Shell 3 | ∃ j, T + R ≤ ‖y j‖},
      ENNReal.ofReal (‖w (y - shift X)‖^2)) ≤
      ∫⁻ y in {y : Shell 3 | ∃ j, T ≤ ‖y j‖}, ENNReal.ofReal (‖w y‖^2) := by
  let E : Set (Shell 3) := {y | ∃ j, T + R ≤ ‖y j‖}
  let H : Set (Shell 3) := {y | ∃ j, T ≤ ‖y j‖}
  let W (y : Shell 3) := ENNReal.ofReal (‖w y‖^2)
  have hsub : E ⊆ (fun y : Shell 3 => y - shift X) ⁻¹' H := by
    rintro y ⟨j, hj⟩
    refine ⟨j, ?_⟩
    change T ≤ ‖y j - X‖
    have htri := norm_add_le (y j - X) X
    rw [sub_add_cancel] at htri
    linarith
  have hemb : MeasurableEmbedding (fun y : Shell 3 => y - shift X) := by
    simp only [sub_eq_add_neg]
    exact (Homeomorph.addRight (-shift X)).toMeasurableEquiv.measurableEmbedding
  exact (lintegral_mono_set hsub).trans_eq
    ((shift_preserving X).setLIntegral_comp_preimage_emb hemb W H)

/-- A translated singleton graph for the actual normalized smooth marker. -/
theorem interior_of_comoving_tail {c : Constants} (x : Realized c) {q : ℕ} (hq : 0 < q)
    {τ : ℝ} (ha : 1 ≤ referenceScale q) (hρ : 0 < referenceRadius q τ)
    (hw : referenceRadius q τ < (20 * referenceScale q ^ (3 / 4 : ℝ))⁻¹)
    {v : x.H.E} (hv : x.F.wave 3 v =ᵐ[volume] coefficient c hq τ)
    (hz : ∀ n, 3 ≠ n → x.F.wave n v =ᵐ[volume] 0)
    {T R δ d : ℝ} {l : ℕ}
    (hd : d ≤ radiusScale (positionConstants c hq) * T)
    (htail : (4:ℝ)^(2*l) *
      (∫ p in {p : Cartesian | d ≤ ‖p‖}, ‖(𝓕⁻ (oneDateMarkerComoving ha hρ hw)) p‖^2) ≤ δ^2) :
    BodyPlacement.InteriorGraph x (fun _ : Fin 1 => v) (T + R) R δ l := by
  intro X hX a haCoeff
  simp only [Fin.sum_univ_one] at haCoeff ⊢
  let g := 𝓕⁻ (oneDateMarkerComoving ha hρ hw)
  let w := physicalPosition (n := 3) (positionConstants c hq) (⇑g)
  let z (n : ℕ) (σ : Spins n) : Shell n → ℂ := by
    by_cases hn : n = 3
    · subst n
      exact if σ = scalarSpin then fun y => a 0 * w (y - shift X) else 0
    · exact 0
  have z3 (σ : Spins 3) : z 3 σ =
      if σ = scalarSpin then fun y => a 0 * w (y - shift X) else 0 := by simp [z]
  have z0 (n : ℕ) (hn : n ≠ 3) (σ : Spins n) : z n σ = 0 := by simp [z, hn]
  refine ⟨z, ?_, ?_⟩
  · intro n σ
    by_cases hn : n = 3
    · subst n
      rw [z3]
      exact restored_position x hq ha hρ hw hv X (a 0) σ
    · rw [z0 n hn]
      exact restored_positionWave_zero x X (a 0) n σ (hz n (Ne.symm hn))
  · rw [tsum_eq_single 3]
    swap
    · intro n hn
      simp [z0 n hn]
    have hsum (y : Shell 3) :
        (∑ σ : Spins 3, ENNReal.ofReal ((1+(3:ℝ))^(2*l) * ‖z 3 σ y‖^2)) =
          ENNReal.ofReal ((4:ℝ)^(2*l)*‖a 0 * w (y-shift X)‖^2) := by
      rw [Finset.sum_eq_single scalarSpin]
      · norm_num [z3]
      · intro σ _ hσ
        simp [z3, hσ]
      · simp
    simp only [Nat.cast_ofNat]
    simp_rw [hsum]
    refine le_trans (lintegral_mono (g := fun y => ENNReal.ofReal ((4:ℝ)^(2*l)) *
      ENNReal.ofReal (‖w (y-shift X)‖^2)) fun y => ?_) ?_
    · dsimp only
      rw [← ENNReal.ofReal_mul (by positivity), norm_mul, mul_pow]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (sq_nonneg _) haCoeff) (by positivity)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hE := shifted_exterior_le (w := w) (T := T) hX
      refine le_trans (show _ ≤ ENNReal.ofReal ((4:ℝ)^(2*l)) *
          ∫⁻ y in {y : Shell 3 | ∃ j, T ≤ ‖y j‖}, ENNReal.ofReal (‖w y‖^2) from
        mul_le_mul_of_nonneg_left hE zero_le) ?_
      rw [show (∫⁻ y in {y : Shell 3 | ∃ j, T ≤ ‖y j‖}, ENNReal.ofReal (‖w y‖^2)) =
        ∫⁻ p in {p : Cartesian | ∃ j, radiusScale (positionConstants c hq) * T ≤ ‖toShell p j‖},
          ENNReal.ofReal (‖g p‖^2) from physicalPosition_exterior _ g.continuous.measurable T]
      have hG : Integrable (fun p => ‖g p‖ ^ 2) :=
        (memLp_two_iff_integrable_sq g.continuous.aestronglyMeasurable.norm).mp (g.memLp 2).norm
      have hSub : {p : Cartesian | ∃ j, radiusScale (positionConstants c hq) * T ≤ ‖toShell p j‖} ⊆
          {p : Cartesian | d ≤ ‖p‖} := by
        rintro p ⟨j,hj⟩
        exact hd.trans (hj.trans (marker_leg_norm_le p j))
      refine le_trans (show _ ≤ ENNReal.ofReal ((4:ℝ)^(2*l)) *
          ∫⁻ p in {p : Cartesian | d ≤ ‖p‖}, ENNReal.ofReal (‖g p‖^2) by
        gcongr) ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hG.integrableOn
        (Eventually.of_forall fun p => sq_nonneg ‖g p‖), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal htail

end QG.Scalar.Microscopic.PhysicalCopyTrueMarker
