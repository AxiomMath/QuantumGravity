import QG.Scalar.Measurements.Area.Modular.AreaReflectedLogit
import QG.Scalar.Measurements.Area.Focusing.FlatConePairing

/-! The signed-line exterior profile and its positive-frequency bracket. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open scoped Topology ComplexConjugate

namespace QG.Scalar.Laboratory

/-- Negatively reflect the zero-extended logit profile on the projective
line. Subtract its value at infinity to use a decaying affine representative. -/
def areaReflectedLogitProfile (a b : ℝ) (q : ℝ → ℝ) (r : ℝ) : ℝ :=
  q 0 - if r ∈ Iio a ∪ Ioi b then q (Real.log ((r-a)/(r-b))) else 0

theorem areaReflectedLogitProfile_pullback {a b : ℝ} (hab : a < b) (q : ℝ → ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    areaReflectedLogitProfile a b q (areaLogitRadius a b (-1) t) = q 0 - q t := by
  have hm := areaLogitRadius_mem_exterior hab ht
  rw [areaReflectedLogitProfile, ite_eq_left hm]
  have hv : 1 + -(Real.exp t) ≠ 0 := by
    intro h
    apply ht
    apply Real.exp_injective
    rw [Real.exp_zero]
    linarith
  have h := areaProjectiveRadius_coordinate hab hv
  have hp : (areaLogitRadius a b (-1) t - a) / (areaLogitRadius a b (-1) t - b) =
      Real.exp t := by
    rw [← neg_sub b, div_neg]
    simpa only [areaLogitRadius, neg_one_mul, neg_neg] using congrArg Neg.neg h
  rw [hp, Real.log_exp]

theorem areaReflectedLogitProfile_deriv_zero {a b r : ℝ} (hr : r ∈ Ioo a b) (q : ℝ → ℝ) :
    deriv (areaReflectedLogitProfile a b q) r = 0 := by
  have h : areaReflectedLogitProfile a b q =ᶠ[𝓝 r] fun _ => q 0 :=
    Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2) fun z hz => by
      change a < z ∧ z < b at hz
      simp [areaReflectedLogitProfile, not_lt_of_ge hz.1.le, not_lt_of_ge hz.2.le]
  rw [h.deriv_eq, deriv_const]

/-- Reflect the scalar slots only. This ensures zero cross terms with
the two tensor lists even where their transformed profiles have tails. -/
def areaReflectedScalarProfiles (I : Band) (q : Profile) : Profile :=
  fun j => if j.type = .scalar then areaReflectedLogitProfile I.A I.B (q j) else 0

open private LineData LineData.mk line_half_pairing transform_lineData transform1_zero
  from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

private theorem areaReflectedScalar_mode_im_zero {I : Band} {Y q : Profile}
    (hY : smoothList Y I.range) (j : ModeIndex)
    (hq : j.type = .scalar → LineData (areaReflectedLogitProfile I.A I.B (q j))) :
    (∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) *
      conj (transform1 (areaReflectedScalarProfiles I q j) ξ) *
      transform1 (transformShape Y j) ξ).im = 0 := by
  by_cases hj : j.type = .scalar
  · simp only [areaReflectedScalarProfiles, transformShape, hj, ite_true]
    obtain ⟨K, _, hKI, hYK⟩ := hY.1
    have hYzero (r : ℝ) (hr : r ∉ I.range) : Y j r = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun ht => hr (hKI (hYK j ht))
    have hA : 0 < I.A := sub_pos.mpr I.inside.2
    have hAB : I.A < I.B := by unfold Band.A Band.B; linarith [I.inside.1]
    have hY' : LineData (Y j) := (transform_lineData hA hAB (hY.2.1 j 1)
      (fun r hr => hYzero r (fun hi => hr.not_gt hi.1))
      (fun r hr => hYzero r (fun hi => hr.not_gt hi.2))).1
    have hprod : ∫ r, deriv (areaReflectedLogitProfile I.A I.B (q j)) r * Y j r = 0 := by
      have he (r : ℝ) : deriv (areaReflectedLogitProfile I.A I.B (q j)) r * Y j r = 0 := by
        by_cases hr : r ∈ I.range
        · rw [areaReflectedLogitProfile_deriv_zero hr, zero_mul]
        · rw [hYzero r hr, mul_zero]
      simp only [he, integral_zero]
    linarith [(line_half_pairing (hq hj) hY').1, hprod]
  · simp [areaReflectedScalarProfiles, hj, transform1_zero]

/-- The scalar negative reflection has zero signed-line bracket with
every smooth profile of the measured interval, including tensor reads. -/
theorem areaReflectedScalar_shearGram_im_zero {I : Band} {q Y : Profile}
    (hY : smoothList Y I.range)
    (hq : ∀ j, j.type = .scalar →
      let f := areaReflectedLogitProfile I.A I.B (q j)
      ContDiff ℝ 1 f ∧ MemLp f 2 volume ∧ MemLp (deriv f) 2 volume ∧
      Integrable (deriv f) ∧ Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0))
    (hSum : Summable (fun j => ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) *
      conj (transform1 (areaReflectedScalarProfiles I q j) ξ) *
      transform1 (transformShape Y j) ξ)) :
    (shearGram (areaReflectedScalarProfiles I q) (transformShape Y)).im = 0 := by
  let Z := fun j => ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) *
    conj (transform1 (areaReflectedScalarProfiles I q j) ξ) * transform1 (transformShape Y j) ξ
  have him : (∑' j, Z j).im = ∑' j, (Z j).im := Complex.imCLM.map_tsum hSum
  change ((2 : ℂ) * ∑' j, Z j).im = 0
  rw [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, him]
  have hz j : (Z j).im = 0 := areaReflectedScalar_mode_im_zero hY j fun hj => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hq j hj
    exact LineData.mk h₁ h₂ h₃ h₄ h₅ h₆
  simp [hz]

/-- Normalize the signed chiral bracket on the installed bulk carrier, using
a signed-chart Gram identity for the exterior inverse and each literal read. -/
theorem areaReflectedScalar_physical_pairAmp_im_zero {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    (q : Profile) (g : Amp) {Y : Profile} (hY : smoothList Y I.range)
    (hq : ∀ j, j.type = .scalar →
      let f := areaReflectedLogitProfile I.A I.B (q j)
      ContDiff ℝ 1 f ∧ MemLp f 2 volume ∧ MemLp (deriv f) 2 volume ∧
      Integrable (deriv f) ∧ Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0))
    (hSum : Summable (fun j => ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) *
      conj (transform1 (areaReflectedScalarProfiles I q j) ξ) *
      transform1 (transformShape Y j) ξ))
    (hPair : pairAmp g (B.test Y) =
      shearGram (areaReflectedScalarProfiles I q) (transformShape Y) / c.hbar) :
    (pairAmp g (B.test Y)).im = 0 := by
  rw [hPair, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im,
    areaReflectedScalar_shearGram_im_zero hY hq hSum]
  simp

end QG.Scalar.Laboratory
