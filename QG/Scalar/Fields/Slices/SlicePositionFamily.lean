import QG.Scalar.Fields.Slices.PhysicalSliceDual
import QG.Scalar.Geometry.Dirichlet.ScalarFourier
import QG.Canonical.CarrierLabels

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology
namespace QG.Scalar.Fields
open ScalarModel Boson Boson.Labels Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

/-- The ordinary Fourier load of a smooth compact spatial coefficient. -/
def slicePositionDualWeight (c : Constants) : Test →L[ℝ] MomentumLp :=
  (Real.sqrt c.hbar / Real.sqrt 2) • (momentumToLp ∘L transformSchwartz)

/-- The numerical constant in the ordinary position bound is a continuous
seminorm of the native Schwartz coefficient. -/
theorem slicePosition_test_norm_le (c : Constants) (i : Component) (q : Test) (z : Label) :
    |∫ x, position (energyData c z) i x * q x| ≤
      2 * ‖PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i‖ *
        ‖slicePositionDualWeight c q‖ * normAmp (amplitude c.hbar z) := by
  let L := PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i
  let b := slicePositionDualWeight c q
  let f := amplitude c.hbar z
  let a := L.compLpL 2 volume (ampLp f)
  let y := energyData c z
  let D (k : Space3) := conj (a k) * b k
  let w (k : Space3) := positionFourierWeight k * (y k i + (1 : ℝ) • realMate y k i)
  have ha : ⇑a =ᵐ[volume] fun k => f k i := by
    filter_upwards [L.coeFn_compLpL (ampLp f), frameRep_ampLp (amplitude_valid c.quantum z)]
      with k hk hf
    exact hk.trans (congrFun hf i)
  have hb : ⇑b =ᵐ[volume] fun k =>
      (Real.sqrt c.hbar / Real.sqrt 2 : ℝ) • ((momentumWeight k : ℂ) * transform q k) := by
    filter_upwards [Lp.coeFn_smul (Real.sqrt c.hbar / Real.sqrt 2 : ℝ)
        (momentumToLp (transformSchwartz q)), momentumToLp_coe (transformSchwartz q)] with k h₁ h₂
    rw [show b k = (Real.sqrt c.hbar / Real.sqrt 2 : ℝ) •
      (momentumToLp (transformSchwartz q)) k from h₁, h₂, transformSchwartz_apply]
  have hD : Integrable D := by
    simpa only [D, RCLike.inner_apply'] using (L2.integrable_inner (𝕜 := ℂ) a b)
  obtain ⟨hw, hposition⟩ := positionDerivative_spectrum (m := 2) (a := []) (by decide)
    (Canonical.CarrierLabels.smoothLabels c z) i
  change position y i = inverseReal w at hposition
  have hwint : Integrable w := spectrum_integrable (Canonical.CarrierLabels.smoothLabels c z 2) hw 1 i
  rw [hposition, inverseReal_test_pair hwint q]
  have hnegPres : MeasurePreserving (fun k : Space3 => -k) volume volume :=
    Measure.measurePreserving_neg volume
  have hzero : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := ae_iff.mpr (by simp)
  have hsum : (fun k => w k * conj (transform q k)) =ᵐ[volume]
      fun k => conj (D k) + D (-k) := by
    filter_upwards [ha, hb, hnegPres.quasiMeasurePreserving.ae ha,
      hnegPres.quasiMeasurePreserving.ae hb, hzero] with k ha₁ hb₁ ha₂ hb₂ hk
    change a (-k) = f (-k) i at ha₂
    change b (-k) = (Real.sqrt c.hbar / Real.sqrt 2 : ℝ) •
      ((momentumWeight (-k) : ℂ) * transform q (-k)) at hb₂
    simp only [D, ha₁, hb₁, ha₂, hb₂]
    have hn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
    have hr : (Real.sqrt ‖k‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr hk)).ne'
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hsq : (Real.sqrt ‖k‖ : ℂ) ^ 2 = (‖k‖ : ℂ) := by
      exact_mod_cast Real.sq_sqrt (norm_nonneg k)
    simp only [w, y, energyData, toEnergy, weightedAmp, positionFourierWeight,
      momentumWeight, positionWeight, realMate, norm_neg, Pi.smul_apply, one_smul,
      Complex.real_smul, test_transform_neg, map_mul, Complex.conj_conj,
      Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
      map_div₀, map_inv₀,
      Real.sqrt_mul c.quantum.le]
    field_simp [h2, hn, hr]
    linear_combination ((Real.sqrt c.hbar : ℂ) * (f k i + conj (f (-k) i)) *
      conj (transform q k)) * hsq
  have hconj : Integrable (fun k => conj (D k)) :=
    hD.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hD.aestronglyMeasurable)
      (ae_of_all _ fun k => by rw [Complex.norm_conj])
  have hneg : Integrable (fun k => D (-k)) := hnegPres.integrable_comp_of_integrable hD
  rw [integral_congr_ae hsum, integral_add hconj hneg, integral_conj, integral_neg_eq_self,
    Complex.add_re, Complex.conj_re, ← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hab : ‖a‖ ≤ ‖L‖ * normAmp f := by
    rw [← ampLp_norm (amplitude_valid c.quantum z)]
    exact L.norm_compLp_le _
  have hinner : (∫ k, D k) = ⟪a,b⟫_ℂ := by
    simp only [L2.inner_def, D, RCLike.inner_apply']
  rw [hinner]
  calc
    _ ≤ 2 * ‖⟪a,b⟫_ℂ‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ ≤ 2 * (‖a‖ * ‖b‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)
    _ ≤ 2 * ((‖L‖ * normAmp f) * ‖b‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab (norm_nonneg _)) (by norm_num)
    _ = _ := by ring

/-- A continuous path of configuration coefficients gives an ordinary
label bound for its differences, tending to zero at every interior date. -/
theorem slicePosition_test_continuous_norm (c : Constants) (i : Component)
    {I : Set ℝ} {q : ℝ → Test} (hq : ContinuousOn q I) {t : ℝ} (ht : t ∈ I)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[I] t, ∀ z : Label,
      |(∫ x, position (energyData c z) i x * q s x) -
        (∫ x, position (energyData c z) i x * q t x)| ≤
        ε * normAmp (amplitude c.hbar z) := by
  let L := PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i
  let b := slicePositionDualWeight c
  have hlim : Tendsto (fun s => 2 * ‖L‖ * ‖b (q s - q t)‖) (𝓝[I] t) (𝓝 0) := by
    have hd := (hq t ht).sub (continuousWithinAt_const (b := q t))
    have he := ((b.continuous.continuousAt.comp_continuousWithinAt hd).norm.const_mul
      (2 * ‖L‖)).tendsto
    simpa only [Function.comp_apply, Pi.sub_apply, sub_self, map_zero, norm_zero, mul_zero] using he
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with s hs z
  let u := position (energyData c z) i
  have hint (v : Test) : Integrable (fun x => u x * v x) := by
    let C := scalarDerivativeBCF [] (by simp)
      (positionInput i (coordinates 2 (energyData c z)))
    have hU : (C : Space3 → ℝ) = u :=
      funext (positionInput_apply (Canonical.CarrierLabels.smoothLabels c z) i)
    rw [← hU]
    exact v.integrable.bdd_mul C.continuous.aestronglyMeasurable (c := ‖C‖)
      (ae_of_all _ fun r => C.norm_coe_le_norm r)
  rw [← integral_sub (hint (q s)) (hint (q t))]
  simp_rw [← mul_sub]
  exact (slicePosition_test_norm_le c i (q s - q t) z).trans
    (mul_le_mul_of_nonneg_right hs.le (by rw [← ampLp_norm (amplitude_valid c.quantum z)]; positivity))

end QG.Scalar.Fields
