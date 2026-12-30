import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualValue

/-! Integration of the ordinary logarithmic resolvent in the compact
parameter of the physical interval variational test. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped ContDiff SchwartzMap

namespace QG.Scalar.Laboratory

open private lp_sq angular_derivative_sq angular_memLp angular_plancherel angular_continuous
  from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGraphCore
open private density_measurable logitMemLp_iff transform1_reflect_conj
  from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita
open private physicalEquiv_apply from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitPhysicalTomita

private theorem resolventLog_den_pos (q : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < x + (1-x) * Real.exp (-q) := by
  rcases eq_or_lt_of_le hx.1 with rfl | h
  · simpa using Real.exp_pos (-q)
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg (sub_nonneg.mpr hx.2) (Real.exp_pos _).le)

/-- The ordinary resolvent density after centering by the reference vacuum
and changing to the compact integration parameter. -/
def areaMonopoleFockResolventLog (x q : ℝ) : ℝ :=
  (1 - Real.exp (-q)) / (x + (1-x) * Real.exp (-q))

theorem areaMonopoleFockResolventLog_eq_centered {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (q : ℝ) :
    areaMonopoleFockResolventLog x q =
      (areaMonopoleFockResolventMultiplier ((1-x)/x) q - x) / (x*(1-x)) := by
  have h := (resolventLog_den_pos q ⟨hx.1.le,hx.2.le⟩).ne'
  have hz := hx.1.ne'
  have ho := (sub_pos.mpr hx.2).ne'
  have hd : 1 + (1-x)/x * Real.exp (-q) = (x + (1-x) * Real.exp (-q))/x := by
    field_simp
  rw [areaMonopoleFockResolventLog, areaMonopoleFockResolventMultiplier, hd, inv_div]
  let a := Real.exp (-q)
  let d := x + (1-x)*a
  change (1-a)/d = (x/d - x)/(x*(1-x))
  field_simp [show d ≠ 0 from h, hz, ho]
  dsimp [d]
  ring

private theorem resolventLog_continuousOn (q : ℝ) :
    ContinuousOn (fun x => areaMonopoleFockResolventLog x q) (Icc 0 1) := by
  unfold areaMonopoleFockResolventLog
  apply continuousOn_const.div
  · fun_prop
  · exact fun x hx => (resolventLog_den_pos q hx).ne'

/-- The compact relative integrand has exactly the original modular
frequency as its integral in Lebesgue measure. -/
theorem areaMonopoleFockResolventLog_integral (q : ℝ) :
    (∫ x in Ioc (0 : ℝ) 1, areaMonopoleFockResolventLog x q) = q := by
  let f := fun x : ℝ => Real.log (x + (1-x) * Real.exp (-q))
  have hF (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivAt f (areaMonopoleFockResolventLog x q) x := by
    have h :=
      (hasDerivAt_id x).add (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul_const
        (Real.exp (-q)))
    have h' := h.log (resolventLog_den_pos q hx).ne'
    convert h' using 1 <;> simp [areaMonopoleFockResolventLog] <;> ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hF x (by simpa only [uIcc_of_le zero_le_one] using hx))
    ((resolventLog_continuousOn q).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one] at hi
  simpa [f] using hi

/-- Its absolute integral is exactly the absolute frequency. This gives
the first-moment majorant for integrating the occupied spectral measure. -/
theorem areaMonopoleFockResolventLog_integral_norm (q : ℝ) :
    (∫ x in Ioc (0 : ℝ) 1, ‖areaMonopoleFockResolventLog x q‖) = |q| := by
  have hne (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :=
    (resolventLog_den_pos q ⟨hx.1.le,hx.2⟩).le
  rcases le_total q 0 with hq | hq
  · have hn (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : areaMonopoleFockResolventLog x q ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.one_le_exp (neg_nonneg.mpr hq))) (hne x hx)
    calc
      _ = ∫ x in Ioc (0 : ℝ) 1, -areaMonopoleFockResolventLog x q :=
        setIntegral_congr_fun measurableSet_Ioc (fun x hx => by rw [Real.norm_eq_abs, abs_of_nonpos (hn x hx)])
      _ = _ := by rw [integral_neg, areaMonopoleFockResolventLog_integral, abs_of_nonpos hq]
  · have hn (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : 0 ≤ areaMonopoleFockResolventLog x q := by
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq))) (hne x hx)
    calc
      _ = ∫ x in Ioc (0 : ℝ) 1, areaMonopoleFockResolventLog x q :=
        setIntegral_congr_fun measurableSet_Ioc (fun x hx => by rw [Real.norm_eq_abs, abs_of_nonneg (hn x hx)])
      _ = _ := by rw [areaMonopoleFockResolventLog_integral, abs_of_nonneg hq]

/-- The compact parameter can be integrated before the spectral variable
under the original weighted first absolute frequency moment. -/
theorem areaMonopoleFockResolventLog_integrate_spectrum {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {q ρ : X → ℝ} (hq : Measurable q) (hρ : Measurable ρ)
    (hMoment : Integrable (fun p => ρ p * q p) μ) :
    (∫ x in Ioc (0 : ℝ) 1, ∫ p, ρ p * areaMonopoleFockResolventLog x (q p) ∂μ) =
      ∫ p, ρ p * q p ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let F (p : X × ℝ) := ρ p.1 * areaMonopoleFockResolventLog p.2 (q p.1)
  have hF : Measurable F := by
    unfold F areaMonopoleFockResolventLog
    fun_prop
  have hInt : Integrable F (μ.prod ν) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨ae_of_all _ fun p => ?_, ?_⟩
    · exact (((resolventLog_continuousOn (q p)).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self).const_mul (ρ p)
    · refine hMoment.norm.congr (ae_of_all _ fun p => ?_)
      change ‖ρ p * q p‖ = ∫ x, ‖ρ p * areaMonopoleFockResolventLog x (q p)‖ ∂ν
      simp only [norm_mul, integral_const_mul]
      change ‖ρ p‖ * |q p| = ‖ρ p‖ * (∫ x in Ioc (0 : ℝ) 1, ‖areaMonopoleFockResolventLog x (q p)‖)
      rw [areaMonopoleFockResolventLog_integral_norm]
  change (∫ x, ∫ p, F (p,x) ∂μ ∂ν) = _
  rw [← integral_integral_swap (f := fun p x => F (p,x)) hInt]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change (∫ x in Ioc (0 : ℝ) 1, ρ p * areaMonopoleFockResolventLog x (q p)) = ρ p * q p
  rw [integral_const_mul, areaMonopoleFockResolventLog_integral]

/-- A momentum product with one distinguished leg has exactly the
one-body weighted frequency moment times the mass of the other legs. -/
theorem areaResolvent_spectralProduct_firstMoment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {ρ q : X → ℝ} (hρ : Integrable ρ μ)
    (hMoment : Integrable (fun x => ρ x * q x) μ) (n : ℕ) :
    let ν := Measure.pi (fun _ : Fin (n+1) => μ)
    let D := fun p : Fin (n+1) → X => (∏ i, ρ (p i)) * ∑ i, q (p i)
    Integrable D ν ∧ (∫ p, D p ∂ν) =
      (n+1 : ℕ) * (∫ p, ρ p * q p ∂μ) * (∫ p, ρ p ∂μ)^n := by
  classical
  intro ν D
  let w (i j : Fin (n+1)) (p : X) := if j = i then ρ p * q p else ρ p
  have hLeg (i : Fin (n+1)) : Integrable (fun p : Fin (n+1) → X => ∏ j, w i j (p j)) ν :=
    Integrable.fintype_prod fun j => by
      by_cases hji : j = i
      · simpa [w, hji] using hMoment
      · simpa [w, hji] using hρ
  have hD (p : Fin (n+1) → X) : D p = ∑ i, ∏ j, w i j (p j) := by
    dsimp only [D]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hRest : ∏ j ∈ Finset.univ.erase i, w i j (p j) =
        ∏ j ∈ Finset.univ.erase i, ρ (p j) :=
      Finset.prod_congr rfl fun j hj => by simp [w, (Finset.mem_erase.mp hj).1]
    rw [hRest]
    simp only [w, ite_eq_left rfl, mul_assoc]
  rw [show D = _ from funext hD]
  constructor
  · exact integrable_finsetSum _ fun i _ => hLeg i
  · rw [integral_finsetSum _ fun i _ => hLeg i]
    have hOne (i : Fin (n+1)) :
        (∫ p, ∏ j, w i j (p j) ∂ν) = (∫ p, ρ p * q p ∂μ) * (∫ p, ρ p ∂μ)^n := by
      rw [integral_fintype_prod_eq_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      have hRest : ∏ j ∈ Finset.univ.erase i, (∫ p, w i j p ∂μ) =
          ∏ _j ∈ Finset.univ.erase i, (∫ p, ρ p ∂μ) :=
        Finset.prod_congr rfl fun j hj => by simp [w, (Finset.mem_erase.mp hj).1]
      rw [hRest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
      simp [w, mul_comm]
    simp only [hOne, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- Summing the distinguished-leg moment on the original factorial
occupation law gives the one-body moment. -/
theorem areaResolvent_coherent_firstMoment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {ρ q : X → ℝ} (hρ : Integrable ρ μ)
    (hMoment : Integrable (fun x => ρ x * q x) μ) :
    let m := ∫ p, ρ p ∂μ
    let I := ∫ p, ρ p * q p ∂μ
    HasSum (fun n : ℕ => Real.exp (-m) / n.factorial *
      ∫ p : Fin n → X, (∏ i, ρ (p i)) * ∑ i, q (p i) ∂Measure.pi (fun _ => μ)) I := by
  intro m I
  let A (n : ℕ) := Real.exp (-m) / n.factorial *
    ∫ p : Fin n → X, (∏ i, ρ (p i)) * ∑ i, q (p i) ∂Measure.pi (fun _ => μ)
  change HasSum A I
  have hTail (n : ℕ) : A (n+1) = (Real.exp (-m) * I) * (m^n / n.factorial) := by
    dsimp only [A]
    rw [(areaResolvent_spectralProduct_firstMoment μ hρ hMoment n).2, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    field_simp
    rfl
  have hExp : HasSum (fun n : ℕ => m^n / n.factorial) (Real.exp m) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hTailSum : HasSum (fun n => A (n+1)) I := by
    simp_rw [hTail]
    convert hExp.mul_left (Real.exp (-m) * I) using 1
    rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  simpa only [Finset.sum_range_one, show A 0 = 0 by simp [A], add_zero] using
    (hasSum_nat_add_iff (f := A) 1).mp hTailSum

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- The occupied frequency measure of the ordinary physical scalar
coherent column has the exact signed first moment of its installed
one-particle amplitude. -/
theorem areaMonopoleFockSpectral_firstMoment (B : FlatInverse e H I) (t : ℝ)
    (a : AreaMonopoleOneBody B t)
    (hMoment : Integrable (fun p => ‖(areaMonopoleLogitPhysicalEquiv B t).symm a p‖^2 *
      (2 * Real.pi * p)) (areaMonopoleLogitMeasure c)) :
    HasSum (fun n : ℕ => areaMonopoleFockSpectralMass B t n a *
      ∫ p, areaMonopoleFockSpectralDensity B t a p * areaMonopoleFockFrequency p
        ∂areaMonopoleFockFrequencyMeasure c n)
      (∫ p, ‖(areaMonopoleLogitPhysicalEquiv B t).symm a p‖^2 * (2 * Real.pi * p)
        ∂areaMonopoleLogitMeasure c) := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  have hρ : Integrable (fun p => ‖U.symm a p‖^2) (areaMonopoleLogitMeasure c) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (U.symm a))).mp (Lp.memLp _)
  have hm := lp_sq (Lp.memLp (U.symm a))
  rw [Lp.toLp_coeFn, U.symm.norm_map] at hm
  simpa only [areaMonopoleFockSpectralDensity, areaMonopoleFockSpectralMass,
    areaMonopoleFockFrequency, ← hm] using
      areaResolvent_coherent_firstMoment _ hρ hMoment

/-- The first signed frequency moment of the actual compact real profile
equals its logit Dirichlet form on Lebesgue measure. -/
theorem areaMonopoleLogitTest_firstMoment (c : Constants) (f : AreaMonopoleLogitTest) :
    Integrable (fun p => ‖areaMonopoleLogitTestFrequency c f p‖^2 * (2 * Real.pi * p))
      (areaMonopoleLogitMeasure c) ∧
    (∫ p, ‖areaMonopoleLogitTestFrequency c f p‖^2 * (2 * Real.pi * p)
      ∂areaMonopoleLogitMeasure c) = (2 * Real.pi / c.hbar) * ∫ x, |deriv f.1 x|^2 := by
  have hf : Integrable f.1 volume := f.2.2.continuous.integrable_of_hasCompactSupport f.2.1
  let F : 𝓢(ℝ, ℂ) := (f.2.1.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp f.2.2)
  let G := SchwartzMap.derivCLM ℂ ℂ F
  let b := fun p => ‖transform1 f.1 p‖^2
  let W := areaMonopoleLogitWeight c
  let J := fun p => W p * (b p * (2 * Real.pi * p))
  have hF (p : ℝ) : areaMonopoleLogitTransform F p = transform1 f.1 p :=
    areaMonopoleLogitTransform_ofReal hf p
  have hm (u : 𝓢(ℝ, ℂ)) :
      Integrable (fun p => W p * ‖areaMonopoleLogitTransform u p‖^2) := by
    have h := areaMonopoleLogitTomita_domain c (angular_continuous u).aestronglyMeasurable
    exact (logitMemLp_iff c (angular_continuous u).aestronglyMeasurable).mp
      (h.mp (angular_memLp c u)).1
  have hJ : Integrable J := by
    apply (((hm F).add (hm G)).const_mul (2 * Real.pi)).mono'
    · have hc : Continuous J := by
        simp only [J, b, ← hF]
        exact (areaMonopoleLogitWeight_continuous c).mul (((angular_continuous F).norm.pow 2).mul
          (continuous_const.mul continuous_id'))
      exact hc.aestronglyMeasurable
    · filter_upwards with p
      have hW := (areaMonopoleLogitWeight_pos c p).le
      have hP : |p| ≤ 1+p^2 := by
        nlinarith [sq_nonneg (|p| - 1), sq_abs p]
      change ‖W p * (‖transform1 f.1 p‖^2 * ((2 * Real.pi) * p))‖ ≤ _
      rw [← hF, norm_mul, Real.norm_of_nonneg hW, norm_mul, Real.norm_of_nonneg (sq_nonneg _),
        norm_mul, Real.norm_of_nonneg (show 0 ≤ 2 * Real.pi by positivity [Real.pi_pos]), Real.norm_eq_abs]
      simp only [Pi.add_apply]
      rw [← angular_derivative_sq F]
      calc
        _ ≤ W p * (‖areaMonopoleLogitTransform F p‖^2 * ((2 * Real.pi) * (1+p^2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hP (by positivity [Real.pi_pos])) (sq_nonneg _)) hW
        _ = _ := by ring
  have hEq : (fun p => ‖areaMonopoleLogitTestFrequency c f p‖^2 * (2 * Real.pi * p)) =ᵐ[areaMonopoleLogitMeasure c]
      fun p => b p * (2 * Real.pi * p) := (areaMonopoleLogitTestFrequency_ae c f).mono
    fun p he => by simp only [b, he]
  constructor
  · apply Integrable.congr _ hEq.symm
    rw [areaMonopoleLogitMeasure, integrable_withDensity_iff_integrable_smul' (density_measurable c) (by simp)]
    simpa only [ENNReal.toReal_ofReal (areaMonopoleLogitWeight_pos c _).le, smul_eq_mul] using hJ
  · rw [integral_congr_ae hEq, areaMonopoleLogitMeasure,
      integral_withDensity_eq_integral_toReal_smul (density_measurable c) (by simp)]
    simp only [ENNReal.toReal_ofReal (areaMonopoleLogitWeight_pos c _).le, smul_eq_mul]
    change (∫ p, J p) = _
    have hEven (p : ℝ) : b (-p) = b p := by
      dsimp only [b]
      rw [← transform1_reflect_conj hf p, Complex.norm_conj]
    have hOdd (p : ℝ) : W p - W (-p) = 2 * p / c.hbar := by
      by_cases hp : p = 0
      · simp [hp, W]
      · dsimp only [W]
        rw [areaMonopoleLogitWeight_covariance c hp,
          areaMonopoleLogitWeight_covariance c (neg_ne_zero.mpr hp)]
        simp only [mul_neg, Real.cosh_neg, Real.sinh_neg, div_neg, neg_mul, neg_neg]
        ring
    have hSymm (p : ℝ) : J p + J (-p) = 2 * ((2 * Real.pi / c.hbar) *
        ‖areaMonopoleLogitTransform G p‖^2) := by
      rw [← angular_derivative_sq F, hF, show ‖transform1 f.1 p‖^2 = b p from rfl]
      simp only [J, hEven]
      calc
        _ = (W p - W (-p)) * (b p * (2 * Real.pi * p)) := by ring
        _ = _ := by rw [hOdd]; ring
    have hIntegral : (∫ p, J p) + (∫ p, J p) =
        2 * ((2 * Real.pi / c.hbar) * ∫ p, ‖areaMonopoleLogitTransform G p‖^2) := by
      calc
        _ = (∫ p, J p) + (∫ p, J (-p)) := congrArg ((∫ p, J p) + ·) ((Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
          (Homeomorph.neg ℝ).measurableEmbedding J).symm
        _ = _ := by
          rw [← integral_add hJ hJ.comp_neg]
          simp_rw [hSymm, integral_const_mul]
    rw [angular_plancherel G] at hIntegral
    have hG : (∫ p, ‖G p‖^2) = ∫ p, |deriv f.1 p|^2 := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      change ‖(SchwartzMap.derivCLM ℂ ℂ F) p‖^2 = |deriv f.1 p|^2
      rw [SchwartzMap.derivCLM_apply]
      have hD := (fun x : ℝ => f.2.2.differentiable (by simp) x) p
      have h' := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p hD.hasDerivAt).deriv
      change deriv (fun u => ((f.1 u : ℝ) : ℂ)) p = ((deriv f.1 p : ℝ) : ℂ) at h'
      change ‖deriv (fun u => ((f.1 u : ℝ) : ℂ)) p‖^2 = _
      rw [h', Complex.norm_real, Real.norm_eq_abs]
    rw [hG] at hIntegral
    linarith

/-- The same signed Dirichlet value is the coherent occupation moment of
the original installed compact real scalar test. -/
theorem areaMonopoleFockSpectral_firstMoment_test (B : FlatInverse e H I) (t : ℝ)
    (f : AreaMonopoleLogitTest) :
    let a := areaMonopolePhysicalLogitTest B t f
    HasSum (fun n : ℕ => areaMonopoleFockSpectralMass B t n a *
      ∫ p, areaMonopoleFockSpectralDensity B t a p * areaMonopoleFockFrequency p
        ∂areaMonopoleFockFrequencyMeasure c n)
      ((2 * Real.pi / c.hbar) * ∫ p, |deriv f.1 p|^2) := by
  intro a
  obtain ⟨hInt,hValue⟩ := areaMonopoleLogitTest_firstMoment c f
  have hU : (areaMonopoleLogitPhysicalEquiv B t).symm a = areaMonopoleLogitTestFrequency c f := by
    simpa only [a, physicalEquiv_apply, LinearIsometryEquiv.symm_apply_apply] using
      (LinearIsometryEquiv.symm_apply_apply (areaMonopoleLogitPhysicalEquiv B t)
        (areaMonopoleLogitTestFrequency c f))
  simpa only [hU, hValue] using
    areaMonopoleFockSpectral_firstMoment B t a (by simpa only [hU] using hInt)

end QG.Scalar.Laboratory
