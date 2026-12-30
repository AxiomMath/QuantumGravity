import QG.Scalar.Scattering.PhaseSpace.MeasureScale
import QG.Scalar.Scattering.Radial.OccupationRadialCarrier
import QG.Scalar.Scattering.Radial.RadialHardDilation
import QG.Scalar.Scattering.Radial.RadialTimedActiveEntry

/-! Positive dilation covariance of the fixed-width radial principal value. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

open private rest_smul_total halfDensity_rescale_coefficient from
  QG.Scalar.Scattering.Radial.RadialHardDilation
open private boostTo_scale_total from QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
open private boostTo_smul from QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
open private transport_const_mul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
open private nullVec_smul from QG.Scalar.Scattering.SoftLimits.Packets.Hard

private theorem fixedWidth_restShape_dilate {a : ℝ} (ha : 0 < a)
    {n : ℕ} {p : Shell n} (hp : massShell p) :
    restShape (a • p) = restShape p := by
  have hP := future_total_of_massShell hp
  have hlin (z : Four) : rest (total p) (a • z) = a • rest (total p) z :=
    boostTo_smul ((total p).1, -(total p).2) a z
  funext l
  simp only [restShape, total_smul a ha.le, invariantMass_smul a ha.le,
    Pi.smul_apply, nullVec_smul a ha.le, rest_smul_total ha hP, hlin, Prod.smul_snd, smul_smul]
  rw [mul_inv, mul_right_comm, inv_mul_cancel₀ ha.ne', one_mul]

private theorem fixedWidth_coordinate_dilate (ϑ : Cutoff) {a : ℝ} (ha : 0 < a)
    {n : ℕ} {p : Shell n} (hp : massShell p) :
    logCoordinate ϑ (total (a • p)) = logCoordinate ϑ (total p) + Real.log a := by
  rw [logCoordinate, logCoordinate, total_smul a ha.le, invariantMass_smul a ha.le,
    mul_div_assoc, Real.log_mul ha.ne' (div_pos hp.2 ϑ.massUnit_pos).ne', add_comm]

private theorem fixedWidth_slice_rescale (ϑ : Cutoff) (w : ℝ) {a : ℝ} (ha : 0 < a)
    {n : ℕ} (hn : 2 ≤ n) {p : Shell n} (hp : massShell p) (u : Sector n)
    (ε : ℝ) (i : Spins n) :
    radialSliceIntegral ϑ (some w) (rescalePacket a u) (a • p) ε i =
      (((a * Real.sqrt a)⁻¹ : ℝ) : ℂ) * radialSliceIntegral ϑ (some w) u p ε i := by
  let x := logCoordinate ϑ (total p)
  let b := Real.log a
  let F := radialIntegrand ϑ (some w) (rescalePacket a u) (a • p) i
  have hpre : (fun y : ℝ => y + b) ⁻¹' excision (x+b) ε = excision x ε := by
    ext y
    simp only [mem_preimage, excision, mem_ofPred_eq, add_sub_add_right_eq_sub]
  have htrans := (measurePreserving_add_right (volume : Measure ℝ) b).setIntegral_preimage_emb
    (Homeomorph.addRight b).measurableEmbedding F (excision (x+b) ε)
  change (∫ y in (fun y : ℝ => y + b) ⁻¹' excision (x+b) ε, F (y+b)) =
    ∫ y in excision (x+b) ε, F y at htrans
  rw [hpre] at htrans
  unfold radialSliceIntegral
  rw [fixedWidth_coordinate_dilate ϑ ha hp, ← htrans, ← integral_const_mul]
  apply setIntegral_congr_fun
  · exact (continuous_abs.comp (continuous_const.sub continuous_id)).measurable measurableSet_Ioi
  · intro y _
    change F (y + Real.log a) = _
    dsimp only [F, radialIntegrand]
    rw [fixedWidth_coordinate_dilate ϑ ha hp, total_smul a ha.le, Prod.smul_snd,
      fixedWidth_restShape_dilate ha hp, restWave_rescalePacket_add_log ϑ ha hn]
    simp only [kernel, effectiveWidth, add_sub_add_right_eq_sub]
    exact mul_left_comm _ _ _

private theorem fixedWidth_truncated_rescale (ϑ : Cutoff) (w : ℝ) {a : ℝ} (ha : 0 < a)
    {n : ℕ} (hn : 2 ≤ n) (u : Sector n) (ε : ℝ) (p : Shell n) (i : Spins n) :
    truncated ϑ (some w) ε (rescalePacket a u) (a • p) i =
      (((a⁻¹ : ℝ)^n : ℝ) : ℂ) * truncated ϑ (some w) ε u p i := by
  by_cases hp : massShell p
  · have hap := (massShell_dilate a ha p).mpr hp
    rw [truncated_eq_radialReconstruct ϑ (some w) ⟨hn, hap⟩,
      truncated_eq_radialReconstruct ϑ (some w) ⟨hn, hp⟩]
    let P := total p
    let m := invariantMass P
    let z : ℂ := (((a * Real.sqrt a)⁻¹ : ℝ) : ℂ)
    let C : ℂ := (((a⁻¹ : ℝ)^n : ℝ) : ℂ)
    let A := radialSliceIntegral ϑ (some w) u p ε
    have hslice : radialSliceIntegral ϑ (some w) (rescalePacket a u) (a • p) ε =
        fun j => z * A j := funext (fixedWidth_slice_rescale ϑ w ha hn hp u ε)
    have hboost : boostTo (total (a • p)) = boostTo P := by
      rw [total_smul a ha.le]
      exact funext (boostTo_scale_total ha P (future_total_of_massShell hp))
    have hD : (halfDensity n m P.1 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (halfDensity_total_pos hp).ne'
    have hDa : (halfDensity n (a*m) (a*P.1) : ℂ) ≠ 0 := by
      have h := Complex.ofReal_ne_zero.mpr (halfDensity_total_pos hap).ne'
      simpa only [total_smul a ha.le, invariantMass_smul a ha.le, Prod.smul_fst, smul_eq_mul] using h
    have hratio : (halfDensity n (a*m) (a*P.1) : ℂ) * C = z * (halfDensity n m P.1 : ℂ) := by
      dsimp only [C, z]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      exact congrArg (fun d : ℝ => (d : ℂ)) (halfDensity_rescale_coefficient ha hn)
    unfold radialReconstruct
    rw [hslice, hboost, fixedWidth_restShape_dilate ha hp, transport_const_mul]
    simp only [total_smul a ha.le, invariantMass_smul a ha.le, Prod.smul_fst, smul_eq_mul]
    change z * transport (boostTo P) (restShape p) A i / (halfDensity n (a*m) (a*P.1) : ℂ) =
      C * (transport (boostTo P) (restShape p) A i / (halfDensity n m P.1 : ℂ))
    field_simp [hDa, hD]
    linear_combination transport (boostTo P) (restShape p) A i * (-hratio)
  · have hbad : ¬ massShell (a • p) := fun h => hp ((massShell_dilate a ha p).mp h)
    simp [truncated, hp, hbad]

/-- At fixed positive width, the canonical radial transform commutes
almost everywhere with physical positive dilations on ordered packets. -/
theorem cartesian_radialTransform_rescale (c : Constants) (ϑ : Cutoff)
    {w : ℝ} (hw : WidthValid (some w)) {a : ℝ} (ha : 0 < a)
    {n : ℕ} (hn : 2 ≤ n) {u : Sector n} (hu : Ordered (cartesian c u)) :
    cartesian c (transform ϑ (some w) (rescalePacket a u)) =ᵐ[volume]
      cartesian c (rescalePacket a (transform ϑ (some w) u)) := by
  have hv := occupationRadial_hasPrincipalValue c ϑ hw n (rescalePacket a u)
    (ordered_rescale c a ha u hu)
  have huPV := occupationRadial_hasPrincipalValue c ϑ hw n u hu
  have huD := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
    (inv_ne_zero ha.ne')).ae huPV
  filter_upwards [hv, huD] with k hk hpre
  funext i
  let p := a⁻¹ • (c.hbar • k)
  let C : ℂ := (((a⁻¹ : ℝ)^n : ℝ) : ℂ)
  have hap : a • p = c.hbar • k := smul_inv_smul₀ ha.ne' _
  have hR : Tendsto (fun ε => C * truncated ϑ (some w) ε u p i) (𝓝[>] 0)
      (𝓝 (C * transform ϑ (some w) u p i)) := by
    apply tendsto_const_nhds.mul
    simpa only [p, smul_comm a⁻¹ c.hbar] using hpre.2 i
  have hR' : Tendsto (fun ε => truncated ϑ (some w) ε (rescalePacket a u) (c.hbar • k) i)
      (𝓝[>] 0) (𝓝 (C * transform ϑ (some w) u p i)) := by
    refine hR.congr fun ε => ?_
    rw [← hap, fixedWidth_truncated_rescale ϑ w ha hn u ε p i]
  have he := tendsto_nhds_unique (hk.2 i) hR'
  change transform ϑ (some w) (rescalePacket a u) (c.hbar • k) i / _ =
    (C * transform ϑ (some w) u p i) / _
  rw [he]

private theorem ordered_cartesian_labTimed (c : Constants) (t : ℝ)
    {n : ℕ} {u : Sector n} (hu : Ordered (cartesian c u)) :
    Ordered (cartesian c (labTimedSector t u)) := by
  let F (k : Shell n) := cis (-(t * (total (c.hbar • k)).1))
  have he (k : Shell n) (i : Spins n) :
      cartesian c (labTimedSector t u) k i = F k * cartesian c u k i := by
    simp only [F, cartesian, labTimedSector, mul_div_assoc]
  refine ⟨fun i => ?_, ?_⟩
  · simp_rw [he]
    have hc : Continuous F := by unfold F cis total nullVec; fun_prop
    refine (hu.1 i).of_le_mul (c := 1) (hc.aestronglyMeasurable.mul (hu.1 i).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun k => by simp only [F, cis, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, le_refl]
  · filter_upwards [hu.2] with k hk i j
    simp only [he]
    exact QG.Boson.screen_smul (F k) (hk i j)

private theorem labTimedSector_rescale {a : ℝ} (ha : 0 < a)
    {n : ℕ} (u : Sector n) (t : ℝ) :
    labTimedSector t (rescalePacket a u) = rescalePacket a (labTimedSector (a*t) u) := by
  funext p i
  have ht : total p = a • total (a⁻¹ • p) := by
    rw [← total_smul a ha.le, smul_inv_smul₀ ha.ne']
  simp only [labTimedSector, rescalePacket, ht, Prod.smul_fst, smul_eq_mul]
  rw [show t * (a * (total (a⁻¹ • p)).1) = (a*t) * (total (a⁻¹ • p)).1 by ring]
  ring

private theorem rescalePacket_sub_smul (a : ℝ) (z : ℂ) {n : ℕ} (U W : Sector n) :
    rescalePacket a (U - z • W) = rescalePacket a U - z • rescalePacket a W := by
  funext p i
  simp only [rescalePacket, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Dilation commutes with the fixed-width residual and rescales the
laboratory timing parameter by the same positive factor. -/
theorem timedActiveRadialResidual_rescale (c : Constants) (ϑ : Cutoff)
    {w : ℝ} (hw : WidthValid (some w)) {a : ℝ} (ha : 0 < a)
    {n : ℕ} (hn : 2 ≤ n) {u : Sector n} (hu : Ordered (cartesian c u)) (t : ℝ) (z : ℂ) :
    cartesian c (timedActiveRadialResidual ϑ (some w) t z (rescalePacket a u)) =ᵐ[volume]
      cartesian c (rescalePacket a (timedActiveRadialResidual ϑ (some w) (a*t) z u)) := by
  unfold timedActiveRadialResidual
  rw [labTimedSector_rescale ha, rescalePacket_sub_smul]
  have h := cartesian_radialTransform_rescale c ϑ hw ha hn (ordered_cartesian_labTimed c (a*t) hu)
  filter_upwards [h] with k hk
  funext i
  have hi := congrFun hk i
  simp only [cartesian, Pi.sub_apply, sub_div] at hi ⊢
  rw [hi]

end QG.Scalar.Scattering
