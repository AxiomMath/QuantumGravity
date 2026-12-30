import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCauchyQuadratures
import QG.Boson.LabelBounds
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylSharpNorm

/-! Quantitative weighted Cauchy errors on the common compact cutoff. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Geometry QG.Boson QG.Boson.Labels
open scoped ContDiff SchwartzMap

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.PressureFillingCauchyInverse
open QG.Scalar.Binding.PressureFillingDifferentialTT
open QG.Scalar.Binding.PressureFillingWeylPhaseVolume (scalarTTProjection)
open QG.Boson.LabelBounds
open private sliceLabel from QG.Boson.Annulus
open private projection_norm_le from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylSharpNorm
open private radialMajorant radialMajorant_nonneg radialMajorant_memLp weight_near weight_far
  from QG.Boson.LabelBounds.Schwartz
open private transform_zero from QG.Boson.Annulus

/-- `false` is the zero-shift quadrature and `true` the complementary one. -/
def oneDateCauchyQuadrature (shifted : Bool) (s : Slice) : Label :=
  if shifted then oneDateShiftQuadrature s else sliceLabel s

/-- The real potential omitted by the common cutoff. -/
def oneDateOmittedPotential (χ f : Test) : Test :=
  f - SchwartzMap.smulLeftCLM ℝ (⇑χ) f

private theorem slice_sub_cut (χ q : Test) (P : TensorTest) :
    sliceOfPotentials q P - cutSlice χ q P =
      sliceOfPotentials (oneDateOmittedPotential χ q) (fun i j => oneDateOmittedPotential χ (P i j)) := by
  have hBlock (a b : Axis) (v w : Test) :
      transverseBlock a b (v - w) = transverseBlock a b v - transverseBlock a b w := by
    apply Subtype.ext
    funext i j
    simp only [transverseBlock_apply, transverseTest, map_sub, Submodule.coe_sub,
      Pi.sub_apply, smul_sub, smul_add]
    abel
  simp only [cutSlice, sliceOfPotentials, Prod.mk_sub_mk, oneDateOmittedPotential,
    reconstruct, hBlock, Finset.sum_sub_distrib]

private theorem quadrature_sub (shifted : Bool) (s t : Slice) :
    oneDateCauchyQuadrature shifted (s - t) =
      oneDateCauchyQuadrature shifted s - oneDateCauchyQuadrature shifted t := by
  obtain ⟨u, q⟩ := s
  obtain ⟨v, p⟩ := t
  cases shifted <;> simp [oneDateCauchyQuadrature, oneDateShiftQuadrature, sliceLabel,
    Prod.mk_sub_mk]

/-- The amplitude error is exactly the Cauchy amplitude of the omitted
scalar and TT potentials, for either choice of slots. -/
theorem oneDate_cut_quadrature_error (h : ℝ) (shifted : Bool) (χ q : Test) (P : TensorTest) :
    amplitude h (oneDateCauchyQuadrature shifted (sliceOfPotentials q P)) -
      amplitude h (oneDateCauchyQuadrature shifted (cutSlice χ q P)) =
    amplitude h (oneDateCauchyQuadrature shifted
      (sliceOfPotentials (oneDateOmittedPotential χ q) (fun i j => oneDateOmittedPotential χ (P i j)))) := by
  rw [← amplitude_sub_label, ← quadrature_sub, slice_sub_cut]

private theorem projection_entry_le (k : Space3) (hk : k ≠ 0) (i j : Component) :
    ‖scalarTTProjection k i j‖ ≤ 1 := by
  let e := EuclideanSpace.basisFun Component ℂ j
  let z := (scalarTTProjection k).toEuclideanLin e
  have h : ‖z i‖ ≤ ‖z‖ := PiLp.norm_apply_le z i
  have hz : z i = scalarTTProjection k i j := by
    simp [z, e, Matrix.toLpLin_apply]
  rw [← hz]
  exact h.trans ((projection_norm_le hk e).trans_eq ((EuclideanSpace.basisFun Component ℂ).orthonormal.norm_eq_one j))

private theorem fourier_potential_bound {k : Space3} (hk : k ≠ 0) (q : Test) (P : TensorTest)
    {V : ℝ} (hV : 0 ≤ V) (hq : ‖transformSchwartz q k‖ ≤ V)
    (hP : ∀ a b, ‖transformSchwartz (P a b) k‖ ≤ V) (i : Component) :
    ‖fourierSlice (sliceOfPotentials q P) k i‖ ≤ 9 * (1 + ‖k‖) ^ 4 * V := by
  rcases i with ⟨i,j⟩ | ⟨⟩
  · rw [fourierSlice_component]
    change ‖transformSchwartz ((reconstruct P).val i j) k‖ ≤ _
    rw [reconstruct_fourier P hk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsum : ‖∑ a : Axis, ∑ b : Axis,
        scalarTTProjection k (.inl (i,j)) (.inl (a,b)) * transformSchwartz (P a b) k‖ ≤ 9 * V := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _a : Axis, ∑ _b : Axis, V := by
          refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul, ← one_mul V]
          exact mul_le_mul (projection_entry_le k hk _ _) (hP a b) (norm_nonneg _) zero_le_one
        _ = _ := by simp [Axis]; ring
    calc
      _ ≤ ‖k‖ ^ 4 * (9 * V) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (1 + ‖k‖) ^ 4 * (9 * V) := by
        gcongr
        linarith
      _ = _ := by ring
  · rw [fourierSlice_component]
    change ‖transformSchwartz q k‖ ≤ _
    refine hq.trans (le_mul_of_one_le_left hV ?_)
    have hK : 1 ≤ (1 + ‖k‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg k])
    linarith

private theorem transform_zero_fun (k : Space3) : transform (0 : Space3 → ℝ) k = 0 :=
  transform_zero k

private theorem quadrature_amplitude_bound {h : ℝ} (hh : 0 < h) (shifted : Bool)
    (s : Slice) (k : Space3) (i : Component) :
    ‖amplitude h (oneDateCauchyQuadrature shifted s) k i‖ ≤
      ‖fieldScale h‖ * radialBound k * ‖fourierSlice s k i‖ := by
  have hpos := positionWeight_le_radialBound k
  have hmom := momentumWeight_le_radialBound k
  have pos : ‖fieldScale h * ((positionWeight k : ℂ) * fourierSlice s k i)‖ ≤
      ‖fieldScale h‖ * radialBound k * ‖fourierSlice s k i‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_assoc]
    gcongr
  have mom : ‖fieldScale h * (Complex.I * ((momentumWeight k : ℂ) * fourierSlice s k i))‖ ≤
      ‖fieldScale h‖ * radialBound k * ‖fourierSlice s k i‖ := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_assoc]
    gcongr
  rw [amplitude_eq_weighted hh]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, weightedSlice]
  rcases i with ⟨i,j⟩ | ⟨⟩ <;> cases shifted
  · simpa [oneDateCauchyQuadrature, sliceLabel, fourierSlice, transform_zero_fun] using pos
  · simpa [oneDateCauchyQuadrature, oneDateShiftQuadrature, fourierSlice, transform_zero_fun] using mom
  · simpa [oneDateCauchyQuadrature, sliceLabel, fourierSlice, transform_zero_fun] using mom
  · simpa [oneDateCauchyQuadrature, oneDateShiftQuadrature, fourierSlice, transform_zero_fun] using pos

private theorem harmonic_envelope (m : ℕ) (k : Space3) :
    labelWeight m k * radialBound k ≤
      (2 : ℝ) ^ (m + 1) * (1 + ‖k‖) ^ (m + 3) * radialMajorant k := by
  by_cases h : ‖k‖ < 1
  · refine (weight_near m k h).trans ?_
    have hn : 1 ≤ (1 + ‖k‖) ^ (m + 3) := one_le_pow₀ (by linarith [norm_nonneg k])
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hn) (radialMajorant_nonneg k)
  · refine (weight_far m k (le_of_not_gt h)).trans ?_
    have htwo : (2 : ℝ) ≤ 2 ^ (m + 1) := by
      exact le_self_pow₀ (by norm_num) (by omega)
    rw [radialMajorant, ite_eq_right h, show m + 3 = (m + 1) + 2 by omega,
      pow_add (1 + ‖k‖) (m + 1) 2]
    have hK : (1 + ‖k‖) ^ 2 ≠ 0 := by positivity
    rw [← mul_assoc ((2 : ℝ) ^ (m + 1)) _ ((1 + ‖k‖) ^ 2), mul_inv_cancel_right₀ hK]
    exact mul_le_mul_of_nonneg_right htwo (by positivity)

/-- Both half-energy conversions and the fourth-order tensor reconstruction
are controlled in the weighted, screened one-body norm by a uniform Fourier
bound of order `m + 7` on the omitted potentials. `labelWeight m` dominates
the ordinary graph weight and the additional inverse half-energy weight. -/
private theorem weighted_quadrature_bound {h : ℝ} (hh : 0 < h) (m : ℕ)
    (shifted : Bool) (q : Test) (P : TensorTest) {ε : ℝ} (hε : 0 ≤ ε)
    (hq : ∀ k, (1 + ‖k‖) ^ (m + 7) * ‖transformSchwartz q k‖ ≤ ε)
    (hP : ∀ a b k, (1 + ‖k‖) ^ (m + 7) * ‖transformSchwartz (P a b) k‖ ≤ ε) :
    let f := weightAmp (labelWeight m) (amplitude h (oneDateCauchyQuadrature shifted (sliceOfPotentials q P)))
    ‖ampLp f‖ ≤ (Fintype.card Component : ℝ) * (9 * ‖fieldScale h‖ * (2 : ℝ) ^ (m + 1)) *
      ‖radialMajorant_memLp.toLp radialMajorant‖ * ε := by
  intro f
  let D : ℝ := 9 * ‖fieldScale h‖ * 2 ^ (m + 1)
  let g := radialMajorant_memLp.toLp radialMajorant
  have hD : 0 ≤ D := by positivity
  have hf : Amplitude f := weighted_amplitude_valid m hh _
  have hpoint (k : Space3) (i : Component) : ‖f k i‖ ≤ (D * ε) * radialMajorant k := by
    by_cases hk : k = 0
    · subst k
      simpa [f, weightAmp, amplitude] using mul_nonneg (mul_nonneg hD hε) (radialMajorant_nonneg 0)
    let U := (1 + ‖k‖) ^ (m + 7)
    have hU : 0 < U := by dsimp [U]; positivity
    have hbound (v : Test) (hv : U * ‖transformSchwartz v k‖ ≤ ε) :
        ‖transformSchwartz v k‖ ≤ ε / U := by
      rw [le_div_iff₀ hU]
      simpa only [mul_comm] using hv
    have hs := fourier_potential_bound hk q P (div_nonneg hε hU.le)
      (hbound q (hq k)) (fun a b => hbound (P a b) (hP a b k)) i
    change ‖(labelWeight m k : ℂ) * amplitude h (oneDateCauchyQuadrature shifted (sliceOfPotentials q P)) k i‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold labelWeight; positivity)]
    calc
      _ ≤ ‖fieldScale h‖ * (labelWeight m k * radialBound k) *
          ‖fourierSlice (sliceOfPotentials q P) k i‖ := by
        simpa only [mul_left_comm, mul_assoc] using
          mul_le_mul_of_nonneg_left
            (quadrature_amplitude_bound hh shifted _ k i) (show 0 ≤ labelWeight m k by unfold labelWeight; positivity)
      _ ≤ ‖fieldScale h‖ * ((2 : ℝ) ^ (m + 1) * (1 + ‖k‖) ^ (m + 3) * radialMajorant k) *
          (9 * (1 + ‖k‖) ^ 4 * (ε / U)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (harmonic_envelope m k) (norm_nonneg _))
          hs (norm_nonneg _) (by positivity [radialMajorant_nonneg k])
      _ = _ := by
        have he : U = (1 + ‖k‖) ^ (m + 3) * (1 + ‖k‖) ^ 4 := by
          unfold U
          rw [show m + 7 = (m + 3) + 4 by omega, pow_add]
        rw [← mul_div_assoc, ← mul_div_assoc]
        apply (div_eq_iff hU.ne').2
        rw [he]
        dsimp [D]
        ring
  have hL : ‖ampLp f‖ ≤ ‖((Fintype.card Component : ℝ) * (D * ε)) • g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [frameRep_ampLp hf, Lp.coeFn_smul ((Fintype.card Component : ℝ) * (D * ε)) g,
      radialMajorant_memLp.coeFn_toLp] with k hk hfG hg
    have hsum : ‖(ampLp f) k‖ ≤ ∑ i : Component, ‖f k i‖ := by
      have he : (ampLp f) k = ∑ i : Component, f k i • EuclideanSpace.basisFun Component ℂ i := by
        let e := EuclideanSpace.basisFun Component ℂ
        conv_lhs => rw [← e.sum_repr ((ampLp f) k)]
        exact Finset.sum_congr rfl fun i _ => by
          simp only [e, EuclideanSpace.basisFun_repr]
          exact congrArg (fun z : ℂ => z • e i) (congrFun hk i)
      rw [he]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by
        rw [norm_smul, (EuclideanSpace.basisFun Component ℂ).orthonormal.norm_eq_one i, mul_one])
    rw [hfG, Pi.smul_apply, show g k = radialMajorant k from hg, norm_smul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (radialMajorant_nonneg k)]
    exact hsum.trans ((Finset.sum_le_sum fun i _ => hpoint k i).trans_eq (by simp; ring))
  refine hL.trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ (Fintype.card Component : ℝ) * (D * ε) by positivity)]
  dsimp [D, g]
  ring

/-- The ordinary polynomial Cauchy weight, with an optional inverse half
of the physical momentum norm. -/
def oneDateCauchyWeight (m : ℕ) (vacuum : Bool) (k : Space3) : ℝ :=
  (1 + ‖k‖) ^ m * (if vacuum then momentumWeight k else 1)

private theorem oneDateCauchyWeight_control (m : ℕ) (vacuum : Bool) (k : Space3) :
    |oneDateCauchyWeight m vacuum k| ≤ labelWeight m k := by
  have hMw : 0 ≤ momentumWeight k := inv_nonneg.mpr (Real.sqrt_nonneg _)
  unfold oneDateCauchyWeight labelWeight
  rw [abs_mul, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cases vacuum
  · simp only [Bool.false_eq_true, ite_false, abs_one]
    linarith [Real.rpow_nonneg (norm_nonneg k) (-3 / 4 : ℝ)]
  · simp only [ite_true, abs_of_nonneg hMw]
    by_cases hzero : k = 0
    · simp [hzero, momentumWeight, positionWeight, Real.zero_rpow]
    have hK : 0 < ‖k‖ := norm_pos_iff.mpr hzero
    by_cases hk : ‖k‖ ≤ 1
    · have hW : momentumWeight k = ‖k‖ ^ (-1 / 2 : ℝ) := by
        rw [momentumWeight, positionWeight, Real.sqrt_eq_rpow,
          show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hK.le]
      rw [hW]
      have hc := Real.rpow_le_rpow_of_exponent_ge hK hk (show (-3 / 4 : ℝ) ≤ -1 / 2 by norm_num)
      linarith
    · have hs : 1 ≤ Real.sqrt ‖k‖ := by simpa using Real.sqrt_le_sqrt (le_of_not_ge hk)
      have hi : momentumWeight k ≤ 1 := inv_le_one_of_one_le₀ hs
      linarith [Real.rpow_nonneg hK.le (-3 / 4 : ℝ)]

private theorem ampLp_weight_control {f : Amp} {w v : Space3 → ℝ} (hw : Measurable w)
    (hf : Amplitude f) (hv : Amplitude (weightAmp v f)) (h : ∀ k, |w k| ≤ |v k|) :
    Amplitude (weightAmp w f) ∧ ‖ampLp (weightAmp w f)‖ ≤ ‖ampLp (weightAmp v f)‖ := by
  have hW : Amplitude (weightAmp w f) := by
    refine ⟨?_, ?_⟩
    · intro i
      have hi : MemLp (fun k => f k i) 2 volume := hf.1 i
      refine (hv.1 i).mono ?_ (ae_of_all _ fun k => ?_)
      · exact (Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable.mul hi.aestronglyMeasurable
      · simp only [weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (h k) (norm_nonneg _)
    · filter_upwards [hf.2] with k hk
      exact screen_smul _ hk
  refine ⟨hW, Lp.norm_le_norm_of_ae_le ?_⟩
  filter_upwards [frameRep_ampLp hW, frameRep_ampLp hv] with k hW' hV'
  have hRep (u : RealFrameAmbient) (a : Space3 → ℝ) (ha : frameRep u k = weightAmp a f k) :
      u k = (a k : ℂ) • packFrame f k := by
    apply PiLp.ext
    intro i
    exact congrFun ha i
  rw [hRep _ _ hW', hRep _ _ hV', norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h k) (norm_nonneg _)

/-- For the two physical quadratures, a Fourier bound on all omitted
potentials yields a uniform error bound in Lebesgue `L²` of screened scalar/TT
amplitudes. `vacuum = true` includes inverse half-energy at the origin.
The constant depends only on `h` and `m`. -/
theorem oneDate_weighted_cut_quadrature_bound {h : ℝ} (hh : 0 < h) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (shifted vacuum : Bool) (χ q : Test) (P : TensorTest) (ε : ℝ), 0 ≤ ε →
      (∀ k, (1 + ‖k‖) ^ (m + 7) * ‖transformSchwartz (oneDateOmittedPotential χ q) k‖ ≤ ε) →
      (∀ a b k, (1 + ‖k‖) ^ (m + 7) * ‖transformSchwartz (oneDateOmittedPotential χ (P a b)) k‖ ≤ ε) →
      let f := amplitude h (oneDateCauchyQuadrature shifted (sliceOfPotentials q P)) -
        amplitude h (oneDateCauchyQuadrature shifted (cutSlice χ q P))
      let e := weightAmp (oneDateCauchyWeight m vacuum) f
      Amplitude e ∧ ‖ampLp e‖ ≤ C * ε := by
  let C := (Fintype.card Component : ℝ) * (9 * ‖fieldScale h‖ * (2 : ℝ) ^ (m + 1)) *
    ‖radialMajorant_memLp.toLp radialMajorant‖
  refine ⟨C, by positivity, fun shifted vacuum χ q P ε hε hq hP => ?_⟩
  dsimp only
  rw [oneDate_cut_quadrature_error]
  let z := oneDateCauchyQuadrature shifted
    (sliceOfPotentials (oneDateOmittedPotential χ q) (fun a b => oneDateOmittedPotential χ (P a b)))
  have hw : Measurable (oneDateCauchyWeight m vacuum) := by
    cases vacuum
    · change Measurable (fun k : Space3 => (1 + ‖k‖) ^ m * (1 : ℝ))
      fun_prop
    · change Measurable (fun k : Space3 => (1 + ‖k‖) ^ m * momentumWeight k)
      exact ((measurable_const.add continuous_norm.measurable).pow_const _).mul measurable_momentumWeight
  have hcontrol (k : Space3) : |oneDateCauchyWeight m vacuum k| ≤ |labelWeight m k| :=
    (oneDateCauchyWeight_control m vacuum k).trans (le_abs_self _)
  obtain ⟨he, hle⟩ := ampLp_weight_control hw (amplitude_valid hh z) (weighted_amplitude_valid m hh z) hcontrol
  exact ⟨he, hle.trans (weighted_quadrature_bound hh m shifted _ _ hε hq hP)⟩

/-- A finite collection of ordinary position derivative bounds suffices
for the polynomial Fourier supremum used in the physical Cauchy error.
The finite set and the constant depend only on the requested Fourier order. -/
theorem oneDate_potential_fourier_bound_of_seminorms (m : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∃ C ≥ (0 : ℝ), ∀ (f : Test) (ε : ℝ), 0 ≤ ε →
      (∀ i ∈ S, ∀ y : Space3, ‖y‖ ^ i.1 * ‖iteratedFDeriv ℝ i.2 f y‖ ≤ ε) →
      ∀ k, (1 + ‖k‖) ^ (m + 7) * ‖transformSchwartz f k‖ ≤ C * ε := by
  let t := Finset.Iic (m + 7, 0)
  let q := t.sup (schwartzSeminormFamily ℝ Space3 ℂ)
  let p := q.comp transformSchwartz.toLinearMap
  have hq : Continuous q := Seminorm.continuous_finsetSup fun i _ =>
    (schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm i
  have hp : Continuous p := hq.comp transformSchwartz.continuous
  obtain ⟨S, K, _, hK⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ Space3 ℝ) p hp
  refine ⟨S, (2 : ℝ) ^ (m + 7) * (K : ℝ), by positivity, fun f ε hε hf k => ?_⟩
  have hs : (S.sup (schwartzSeminormFamily ℝ Space3 ℝ)) f ≤ ε := by
    apply Seminorm.finset_sup_apply_le hε
    intro i hi
    exact SchwartzMap.seminorm_le_bound ℝ i.1 i.2 f hε (hf i hi)
  calc
    _ ≤ (2 : ℝ) ^ (m + 7) * p f := by
      unfold p q t schwartzSeminormFamily
      simpa only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, norm_iteratedFDeriv_zero] using
        SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m + 7, 0))
          le_rfl le_rfl (transformSchwartz f) k
    _ ≤ (2 : ℝ) ^ (m + 7) * ((K : ℝ) * ε) :=
      mul_le_mul_of_nonneg_left ((hK f).trans (mul_le_mul_of_nonneg_left hs K.coe_nonneg)) (by positivity)
    _ = _ := by ring

end QG.Scalar.Laboratory
