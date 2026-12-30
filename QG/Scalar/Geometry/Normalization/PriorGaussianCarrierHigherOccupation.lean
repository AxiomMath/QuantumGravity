import QG.Scalar.Geometry.Normalization.PriorGaussianCarrierOccupationMoments
import QG.Scalar.Geometry.Normalization.PriorGaussianLeftAnalyticMoments

/-! All polynomial occupation moments of the same finite Gaussian density. -/

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped InnerProductSpace ENNReal Topology

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration Recognition

variable {m n : ℕ} {p : Prior} {S : Tangent} {H : Hilbert} {ħ : ℝ}

private def labelGaussian (m : ℕ) : Measure (PhaseLabel m) :=
  volume.withDensity fun z => ENNReal.ofReal (gaussianWeylWeight z)

private theorem labelGaussian_integral (f : PhaseLabel m → ℝ) :
    ∫ z, f z ∂labelGaussian m = ∫ z, gaussianWeylWeight z * f z := by
  unfold labelGaussian
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (μ := (volume : Measure (PhaseLabel m)))
    (f := fun z => ENNReal.ofReal (gaussianWeylWeight z))
    gaussianWeylWeight_continuous.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  simp only [gaussianWeylWeight, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

private def gaussianQuadratic (Q : Matrix (PhaseIndex m) (PhaseIndex m) ℝ) (z : PhaseLabel m) : ℝ :=
  z ⬝ᵥ Q *ᵥ z

private theorem gaussianQuadratic_continuous (Q : Matrix (PhaseIndex m) (PhaseIndex m) ℝ) :
    Continuous (gaussianQuadratic Q) := by
  unfold gaussianQuadratic dotProduct mulVec
  fun_prop

private theorem gaussianQuadratic_scale (Q : Matrix (PhaseIndex m) (PhaseIndex m) ℝ)
    (t : ℝ) (z : PhaseLabel m) :
    gaussianQuadratic Q (t • z) = t ^ 2 * gaussianQuadratic Q z := by
  rw [gaussianQuadratic, gaussianQuadratic, mulVec_smul, dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul]
  ring

private theorem gaussianQuadratic_mgf_analytic (Q : Matrix (PhaseIndex m) (PhaseIndex m) ℝ)
    (hQ : ∀ z, 0 ≤ gaussianQuadratic Q z) :
    AnalyticAt ℝ (mgf (gaussianQuadratic Q) (labelGaussian m)) 0 := by
  let K := ∑ i, ∑ j, |Q i j|
  let δ := (2 * (K + 1))⁻¹
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  apply analyticAt_mgf
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [Ioo_mem_nhds (show -δ < 0 by linarith) hδ] with s hs
  change Integrable (fun z => Real.exp (s * gaussianQuadratic Q z)) (labelGaussian m)
  rw [labelGaussian, integrable_withDensity_iff_integrable_smul₀'
    gaussianWeylWeight_continuous.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hsweight (z : PhaseLabel m) : 0 ≤ gaussianWeylWeight z := Real.exp_nonneg _
  have hbound (z : PhaseLabel m) : gaussianQuadratic Q z ≤ K * carrierRadius z := by
    simpa only [one_smul, one_pow, one_mul, gaussianQuadratic, K] using covariance_le_radius Q 1 z
  have hcoef : δ * K ≤ 1/2 := by
    dsimp only [δ]
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have hMeas : Measurable (fun z : PhaseLabel m =>
      (ENNReal.ofReal (gaussianWeylWeight z)).toReal • Real.exp (s * gaussianQuadratic Q z)) := by
    simp_rw [ENNReal.toReal_ofReal (hsweight _), smul_eq_mul]
    exact gaussianWeylWeight_continuous.measurable.mul
      ((measurable_const.mul (gaussianQuadratic_continuous Q).measurable).exp)
  refine (integrable_carrierGaussian (m := m) (a := 1/2) (by norm_num)).mono'
    hMeas.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [ENNReal.toReal_ofReal (hsweight z), smul_eq_mul,
    Real.norm_of_nonneg (mul_nonneg (hsweight z) (Real.exp_nonneg _)),
    gaussianWeylWeight, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_right hs.2.le (hQ z)
  have h₂ := mul_le_mul_of_nonneg_left (hbound z) hδ.le
  have h₃ := mul_le_mul_of_nonneg_right hcoef (carrierRadius_nonneg z)
  linarith only [h₁, h₂, h₃]

private def occupationParameter (u : ℝ) : ℝ := (Real.exp u - 1) / (Real.exp u + 1)

private theorem occupationParameter_analytic : AnalyticAt ℝ occupationParameter 0 := by
  unfold occupationParameter
  fun_prop (disch := norm_num)

private theorem exp_rpow_eq (u e : ℝ) : Real.exp u ^ e = Real.exp (u * e) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]

private theorem carrierState_mgf_extension (F : Fock H ħ) (D : Difference p n S)
    (b : OrthonormalBasis (Fin m) ℂ (carrier D))
    (ρ : Density (fockCarrier F (carrier D)))
    (hρ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      ρ.read (carrierWeyl F (carrier D) f) = Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ)) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G 0 ∧
      Set.EqOn (mgf (fun e : ℝ => max 0 e)
        (Measure.sum (fun i => F.number.law (ρ.vec i : H.E)))) G (Set.Ioo (-(1/2 : ℝ)) 0) := by
  let Q := finiteCovariance D b
  let X := gaussianQuadratic Q
  let G (u : ℝ) := ((1 - occupationParameter u) / Real.pi) ^ m *
    mgf X (labelGaussian m) (occupationParameter u)
  have hpos (z : PhaseLabel m) : 0 ≤ X z := by
    change 0 ≤ z ⬝ᵥ finiteCovariance D b *ᵥ z
    rw [← finiteCovariance_value D b (ampLabel_valid D b z) z rfl]
    unfold gaussian
    positivity
  refine ⟨G, ?_, ?_⟩
  · have hg := gaussianQuadratic_mgf_analytic Q hpos
    have hq0 : occupationParameter 0 = 0 := by norm_num [occupationParameter]
    have hLeft : AnalyticAt ℝ (fun u => ((1 - occupationParameter u) / Real.pi) ^ m) 0 :=
      ((analyticAt_const.sub occupationParameter_analytic).div_const).pow m
    exact hLeft.mul ((show AnalyticAt ℝ (mgf X (labelGaussian m)) (occupationParameter 0)
      from hq0.symm ▸ hg).comp occupationParameter_analytic)
  · intro u hu
    have hu₀ : u < 0 := hu.2
    have hExp₁ : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hu₀
    have hExp₀ : (1/2 : ℝ) < Real.exp u := by linarith [hu.1, Real.add_one_le_exp u]
    let s := occupationParameter u
    have hs : s < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hExp₁) (by positivity)
    have hs₁ : -2 * s ≤ 1 := by
      dsimp only [s, occupationParameter]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    let t := Real.sqrt (-2 * s)
    have ht : t ^ 2 = -2 * s := Real.sq_sqrt (by linarith)
    have ht₁ := ht.trans_le hs₁
    have hrate : gaussianWeylRate t = Real.exp u := by
      rw [gaussianWeylRate, ht]
      dsimp only [s, occupationParameter]
      have h₁ : Real.exp u + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hval (z : PhaseLabel m) :
        gaussian p n S (ampLabel D b (t • z)) = t ^ 2 * X z :=
      (finiteCovariance_value D b (ampLabel_valid D b _) _ rfl).trans
        (gaussianQuadratic_scale Q t z)
    have havg := carrierState_average F D b ρ ht₁ hρ
    simp_rw [hval, hrate, exp_rpow_eq, ht] at havg
    simp only [show ∀ z : PhaseLabel m, -(-2 * s * X z / 2) = s * X z by intro; ring,
      show 1 + -2 * s / 2 = 1 - s by ring] at havg
    change (∫ z : PhaseLabel m, gaussianWeylWeight z * Real.exp (s * X z)) =
      (Real.pi / (1 - s)) ^ m * ∫ e, Real.exp (u * max 0 e) ∂_ at havg
    change (∫ e, Real.exp (u * max 0 e) ∂_) = ((1 - s) / Real.pi) ^ m * mgf X (labelGaussian m) s
    rw [mgf, labelGaussian_integral, havg]
    have h₁ : 1 - s ≠ 0 := by linarith
    rw [← mul_assoc, ← mul_pow, div_mul_div_comm, mul_comm Real.pi (1 - s), div_self (mul_ne_zero h₁ Real.pi_ne_zero),
      one_pow, one_mul]

/-- Every finite integer moment of the actual ordinary occupation law
is finite for the same density that realizes the prescribed characteristic. -/
theorem finiteCarrierGaussian_occupation_pow (F : Fock H ħ) (D : Difference p n S)
    (ρ : Density (fockCarrier F (carrier D)))
    (hρ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      ρ.read (carrierWeyl F (carrier D) f) = Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    (k : ℕ) :
    (∫⁻ e, ENNReal.ofReal (e ^ k) ∂Measure.sum (fun i => F.number.law (ρ.vec i : H.E))) < ⊤ := by
  let σ : State H := ⟨fun i => (ρ.vec i : H.E), ρ.trace_one⟩
  let μ := Witness.stateLaw σ F.number
  obtain ⟨G,hG,hEq⟩ := carrierState_mgf_extension F D (stdOrthonormalBasis ℂ (carrier D)) ρ hρ
  have hfin := moments_finite_of_left_analytic μ (X := fun e : ℝ => max 0 e)
    (measurable_const.max measurable_id) (fun e => le_max_left 0 e) hG (by norm_num) hEq k
  convert hfin using 1
  apply lintegral_congr_ae
  filter_upwards [stateLaw_number_ae_nat F σ] with e he
  obtain ⟨j,rfl⟩ := he
  rw [max_eq_right (Nat.cast_nonneg j)]

end QG.Scalar.Geometry.PriorGaussian
