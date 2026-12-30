import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerWaveEnergy
import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerTrialWave
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Wronskian
import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerTransmissionRapid

/-! The full-line reflected amplitude from an outgoing trial wave
with an integrable residual on the original scalar barrier. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Barriers
open scoped ContDiff Topology

namespace QG.Scalar.Microscopic

/-- The exact unit-incident Jost wave and a trial wave with a single
outgoing branch give the reflected amplitude by a Wronskian integral. -/
theorem scalarJost_reflection_le_of_residual {l : ℕ} {z M : ℝ} (hz : 0 < z)
    (f : Jost .scalar l z) {g E : Wave} {A : ℂ}
    (hf : ∀ u, ‖f.χ u‖ ≤ M) (hg : Differentiable ℝ g)
    (hd : ∀ u, HasDerivAt (deriv g)
      (((radialPotential (centrifugal l) 2 u : ℂ) - (z : ℂ) ^ 2) * g u + E u) u)
    (hi : Integrable E) (hin : asymptote g z atBot 1 0) (hout : asymptote g z atTop A 0)
    (hA : 1 / 2 ≤ ‖A‖) :
    ‖f.B‖ ≤ M * (∫ u, ‖E u‖) / z := by
  have hfd := f.equation.1.differentiable (by decide)
  have hw (u : ℝ) : HasDerivAt (waveBracket f.χ g) (-(f.χ u * E u)) u := by
    exact waveBracket_deriv (hfd u) (hg u)
      (hasDerivAt_jost_deriv f.equation.1 (scalarJost_optical_equation f) u) (hd u)
  have hbot := waveBracket_limit (.of_forall hfd) (.of_forall hg) f.inWave hin
  have htop := waveBracket_limit (.of_forall hfd) (.of_forall hg) f.outWave hout
  simp only [mul_zero, zero_mul, sub_zero] at hbot
  simp only [mul_zero, zero_sub] at htop
  have hdom (u : ℝ) : ‖-(f.χ u * E u)‖ ≤ M * ‖E u‖ := by
    rw [norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_right (hf u) (norm_nonneg _)
  have hprod : Integrable (fun u => -(f.χ u * E u)) :=
    (hi.norm.const_mul M).mono' (hfd.continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable).neg
      (.of_forall hdom)
  have hwr := integral_of_hasDerivAt_of_tendsto hw hprod hbot htop
  rw [sub_zero] at hwr
  have hbnd : ‖2 * Complex.I * (z : ℂ) * -(f.B * A)‖ ≤ M * (∫ u, ‖E u‖) := by
    rw [← hwr, ← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hprod.norm (hi.norm.const_mul M) (.of_forall hdom))
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hz.le, norm_neg, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hbnd
  apply (le_div_iff₀ hz).mpr
  refine le_trans ?_ hbnd
  have h := mul_le_mul_of_nonneg_left hA (show 0 ≤ 2 * z * ‖f.B‖ by positivity)
  convert h using 1 <;> ring

/-- Polynomial amplitude estimates of every order on the physical
window give the exact original rapid transmission statement. -/
theorem originalPartnerScalarTransmissionRapid_of_reflection (F : Barrier)
    (hR : ∀ n : ℕ, ∃ K > (0 : ℝ), ∀ C > (1 : ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ l ≤ 4 * ⌈r j ^ (9/8 : ℝ)⌉₊,
        ∀ z ∈ Ioc (r j ^ (13/10 : ℝ) / C) ((10/9 : ℝ) * C * r j ^ (13/10 : ℝ)),
          ‖F.B .scalar l z‖ ≤ K / z ^ (n + 1)) :
    OriginalPartnerScalarTransmissionRapid F := by
  intro C hC a ha
  obtain ⟨n, hn⟩ := exists_nat_gt a
  obtain ⟨K, hK, hbound⟩ := hR n
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hrpow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).comp hr).eventually_ge_atTop C
  filter_upwards [hbound C hC, hrpow, hr.eventually_ge_atTop (max 1 K)] with j hj hpow hlarge l hl z hz
  have hr1 : 1 ≤ r j := (le_max_left _ _).trans hlarge
  have hrpos := zero_lt_one.trans_le hr1
  have hlow : r j ≤ z := by
    apply le_trans _ hz.1.le
    rw [le_div_iff₀ (zero_lt_one.trans hC),
      show (13 / 10 : ℝ) = 1 + 3 / 10 by norm_num, Real.rpow_add hrpos, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hpow hrpos.le
  have hzpos := hrpos.trans_le hlow
  have hl' : l ≤ 4 * ⌈r j ^ (9/8 : ℝ)⌉₊ := by
    rcases hl with hl | hl
    · have hp : 0 < ⌈r j ^ (9 / 8 : ℝ)⌉₊ :=
        Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hrpos _)
      omega
    · exact (Finset.mem_Icc.mp hl).2
  let i : ModeIndex := ⟨.scalar, l, 0, fun h => False.elim (h rfl)⟩
  have hA : 1 ≤ ‖F.A .scalar l z‖ := one_le_A F i.high hzpos
  have hB : ‖F.B .scalar l z‖ ≤ (r j) ^ (-(n : ℝ)) := calc
    _ ≤ K / z ^ (n + 1) := hj l hl' z hz
    _ ≤ K / (r j) ^ (n + 1) :=
      div_le_div_of_nonneg_left hK.le (pow_pos hrpos _) (pow_le_pow_left₀ hrpos.le hlow _)
    _ ≤ r j / (r j) ^ (n + 1) :=
      div_le_div_of_nonneg_right ((le_max_right _ _).trans hlarge) (pow_nonneg hrpos.le _)
    _ = _ := by rw [Real.rpow_neg hrpos.le, Real.rpow_natCast, pow_succ]; field_simp
  have hρ : ‖reflectOut F i z‖ ≤ (r j) ^ (-a) := calc
    _ ≤ ‖F.B .scalar l z‖ := by
      change ‖F.B .scalar l z * (F.A .scalar l z)⁻¹‖ ≤ _
      rw [norm_mul, norm_inv]
      exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hA)
    _ ≤ _ := hB.trans (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
  have hρ1 : ‖reflectOut F i z‖ ≤ 1 :=
    hρ.trans (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith))
  have hb := reflect_balance F i hzpos
  change ‖reflectOut F i z‖ ^ 2 + Γ F .scalar l z = 1 at hb
  rw [← hb, add_sub_cancel_right]
  exact (show ‖reflectOut F i z‖ ^ 2 ≤ ‖reflectOut F i z‖ by
    simpa only [pow_two] using mul_le_of_le_one_right (norm_nonneg (reflectOut F i z)) hρ1).trans hρ

/-- The full-line WKB trial and the uniform exact-wave bound give
rapid transmission for the original scalar barrier coefficients,
without changing the angular window or the physical potential. -/
theorem originalPartnerScalarTransmissionRapid (F : Barrier) : OriginalPartnerScalarTransmissionRapid F := by
  apply originalPartnerScalarTransmissionRapid_of_reflection
  intro n
  obtain ⟨M, hM, hMbound⟩ := physicalPartnerJost_uniform
  obtain ⟨_, _, R, hR, hTrial⟩ := physicalPartnerTrialWave_spec n
  refine ⟨M * R, mul_pos hM hR, fun C hC => ?_⟩
  filter_upwards [hMbound C hC, hTrial C hC] with j hwave htrial l hl z hz
  have H := (htrial l hl z hz).2
  have hf : validMode .scalar l := fun h => False.elim (h rfl)
  obtain ⟨f, _, hfB⟩ := F.solutions .scalar l hf z H.frequency_pos
  rw [hfB]
  calc
    ‖f.B‖ ≤ M * (∫ u, ‖physicalPartnerTrialResidual l z n u‖) / z :=
      scalarJost_reflection_le_of_residual H.frequency_pos f (hwave l hl z hz f)
        (H.wave_smooth.differentiable (by simp)) H.residual_equation H.residual_integrable
        H.inWave H.outWave H.amplitude_lower
    _ ≤ M * (R / z ^ n) / z :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H.residual_norm hM.le) H.frequency_pos.le
    _ = M * R / z ^ (n + 1) := by rw [← mul_div_assoc, div_div, pow_succ]

end QG.Scalar.Microscopic
