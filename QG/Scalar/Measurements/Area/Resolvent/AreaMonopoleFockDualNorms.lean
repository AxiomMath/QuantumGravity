import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualFourier

/-! Squared occupation norms of the ordinary scalar Weyl integral. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open scoped BigOperators ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private fockLogitPhase from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualOrbit
open private lp_inner_integral from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitMultiplierAdjoint
open private measure_ac_volume from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita
open private cis_sum from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualFourier

private def dualFourier (k : ℝ → ℂ) (q : ℝ) : ℂ := ∫ r, k r * cis (q * r)

private theorem cis_add_values (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem cis_conj_value (a : ℝ) : conj (cis a) = cis (-a) := by
  rw [cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  unfold cis
  rw [Complex.ofReal_neg, neg_mul, mul_neg]

private theorem dualFourier_norm_le (k : ℝ → ℂ) (q : ℝ) :
    ‖dualFourier k q‖ ≤ ∫ r, ‖k r‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, show ∀ b : ℝ, ‖cis b‖ = 1 from Complex.norm_exp_I_mul_ofReal, mul_one]

private theorem dualFourier_continuous {k : ℝ → ℂ} (hk : Integrable k volume) :
    Continuous (dualFourier k) := by
  rw [continuous_iff_continuousAt]
  intro q
  apply tendsto_integral_filter_of_dominated_convergence (fun r => ‖k r‖)
  · exact .of_forall fun _ => hk.aestronglyMeasurable.mul (by unfold cis; fun_prop)
  · exact .of_forall fun _ => ae_of_all _ fun _ => by
      rw [norm_mul, show ‖cis _‖ = 1 from Complex.norm_exp_I_mul_ofReal _, mul_one]
  · exact hk.norm
  · exact ae_of_all _ fun r => (show Continuous (fun a : ℝ => k r * cis (a * r)) from by
      unfold cis
      fun_prop).tendsto q

private theorem dualFourier_conj (k : ℝ → ℂ) (q : ℝ) :
    dualFourier (fun r => conj (k r)) (-q) = conj (dualFourier k q) := by
  unfold dualFourier
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  change conj (k r) * cis (-q*r) = conj (k r * cis (q*r))
  rw [map_mul, cis_conj_value, neg_mul]

private theorem weightedPhase_swap {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {ω : X → ℝ} (hω : Measurable ω) {k : ℝ → ℂ} (hk : Integrable k volume)
    {ρ : X → ℂ} (hρ : Integrable ρ μ) :
    (∫ r, k r * (∫ p, ρ p * cis (ω p * r) ∂μ)) =
      ∫ p, ρ p * dualFourier k (ω p) ∂μ := by
  let F (r : ℝ) (p : X) := k r * ρ p * cis (ω p * r)
  have hp := hk.mul_prod hρ
  have hphase : Measurable (fun z : ℝ × X => cis (ω z.2 * z.1)) :=
    (show Continuous cis from by unfold cis; fun_prop).measurable.comp ((hω.comp measurable_snd).mul measurable_fst)
  have hi : Integrable (Function.uncurry F) (volume.prod μ) := by
    refine hp.norm.mono' (hp.aestronglyMeasurable.mul hphase.aestronglyMeasurable) ?_
    exact ae_of_all _ fun z => by
      change ‖k z.1 * ρ z.2 * cis (ω z.2 * z.1)‖ ≤ ‖k z.1 * ρ z.2‖
      rw [norm_mul, show ‖cis _‖ = 1 from Complex.norm_exp_I_mul_ofReal _, mul_one]
  calc
    _ = ∫ r, ∫ p, F r p ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      change k r * (∫ p, ρ p * cis (ω p * r) ∂μ) = _
      simp only [F, mul_assoc, integral_const_mul]
    _ = ∫ p, (∫ r, F r p) ∂μ := integral_integral_swap hi
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      change (∫ r, F r p) = ρ p * (∫ r, k r * cis (ω p * r))
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun r => by dsimp only [F]; ring)

private theorem squareFourier_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {ω : X → ℝ} (hω : Measurable ω) {k : ℝ → ℂ} (hk : Integrable k volume)
    {ρ : X → ℝ} (hρ : Integrable ρ μ) :
    (∫ r, conj (k r) * (∫ z, k z * (∫ p, (ρ p : ℂ) * cis (ω p * (z-r)) ∂μ))) =
      ((∫ p, ρ p * ‖dualFourier k (ω p)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hρC : Integrable (fun p => (ρ p : ℂ)) μ :=
    hρ.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable hρ.aestronglyMeasurable)
      (ae_of_all _ fun p => by rw [Complex.norm_real])
  have hkc : Integrable (fun r => conj (k r)) volume :=
    hk.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hk.aestronglyMeasurable)
      (ae_of_all _ fun r => by simp)
  have hi (r : ℝ) : Integrable (fun p => (ρ p : ℂ) * cis (-ω p * r)) μ := by
    refine hρC.norm.mono' (hρC.aestronglyMeasurable.mul
      ((show Continuous cis from by unfold cis; fun_prop).measurable.comp (hω.neg.mul_const r)).aestronglyMeasurable) ?_
    exact ae_of_all _ fun p => by rw [norm_mul, show ‖cis _‖ = 1 from Complex.norm_exp_I_mul_ofReal _, mul_one]
  have he (r z : ℝ) :
      (∫ p, (ρ p : ℂ) * cis (ω p * (z-r)) ∂μ) =
       ∫ p, ((ρ p : ℂ) * cis (-ω p * r)) * cis (ω p * z) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change (ρ p : ℂ) * cis (ω p * (z-r)) = _
    rw [show ω p * (z-r) = -ω p*r + ω p*z by ring, cis_add_values]
    exact (mul_assoc _ _ _).symm
  have hQ : Integrable (fun p => (ρ p : ℂ) * dualFourier k (ω p)) μ := by
    refine (hρC.norm.mul_const (∫ r, ‖k r‖)).mono'
      (hρC.aestronglyMeasurable.mul ((dualFourier_continuous hk).measurable.comp hω).aestronglyMeasurable) ?_
    exact ae_of_all _ fun p => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (dualFourier_norm_le k _) (norm_nonneg _)
  simp_rw [he]
  simp_rw [weightedPhase_swap hω hk (hi _)]
  have he' (r : ℝ) : (∫ p, ((ρ p : ℂ) * cis (-ω p * r)) * dualFourier k (ω p) ∂μ) =
      ∫ p, ((ρ p : ℂ) * dualFourier k (ω p)) * cis ((-ω p) * r) ∂μ :=
    integral_congr_ae (ae_of_all _ fun p => mul_right_comm _ _ _)
  simp_rw [he']
  have hw := weightedPhase_swap hω.neg hkc hQ
  change (∫ r, conj (k r) * (∫ p, _ * cis (-ω p*r) ∂μ)) = _ at hw
  rw [hw, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change (ρ p : ℂ) * dualFourier k (ω p) * dualFourier (fun r => conj (k r)) (-ω p) =
    ((ρ p * ‖dualFourier k (ω p)‖ ^ 2 : ℝ) : ℂ)
  rw [dualFourier_conj, Complex.ofReal_mul, mul_assoc, Complex.mul_conj', Complex.ofReal_pow]

private theorem integral_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f volume) :
    ⟪(∫ r, f r), (∫ r, f r)⟫_ℂ = ∫ r, ∫ z, ⟪f r, f z⟫_ℂ := by
  rw [← inner_conj_symm (∫ r, f r) (∫ r, f r), ← integral_inner hf, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  change conj ⟪∫ z, f z, f r⟫_ℂ = _
  rw [inner_conj_symm]
  exact (integral_inner hf (f r)).symm

set_option maxHeartbeats 600000 in
private theorem spectral_gram_norm {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {ω : X → ℝ} (hω : Measurable ω) {ρ : X → ℝ} (hρ : Integrable ρ μ)
    {k : ℝ → ℂ} (hk : Integrable k volume) {f : ℝ → E}
    (hf : Integrable (fun r => k r • f r) volume) (C : ℝ)
    (hg : ∀ r z : ℝ, ⟪f r,f z⟫_ℂ = (C : ℂ) * (∫ p, (ρ p : ℂ) * cis (ω p * (z-r)) ∂μ)) :
    ‖∫ r, k r • f r‖ ^ 2 = C * ∫ p, ρ p * ‖dualFourier k (ω p)‖ ^ 2 ∂μ := by
  have he (r z : ℝ) :
      ⟪k r • f r, k z • f z⟫_ℂ =
        (C : ℂ) * (conj (k r) * (k z * (∫ p, (ρ p : ℂ) * cis (ω p * (z-r)) ∂μ))) := by
    rw [inner_smul_left, inner_smul_right, hg]
    ring
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), integral_gram hf]
  simp_rw [he]
  have ha (r : ℝ) :
      (∫ z, (C : ℂ) * (conj (k r) * (k z * (∫ p, (ρ p : ℂ) * cis (ω p * (z-r)) ∂μ)))) =
      (C : ℂ) * (conj (k r) * (∫ z, k z * (∫ p, (ρ p : ℂ) * cis (ω p * (z-r)) ∂μ))) := by
    rw [integral_const_mul, integral_const_mul]
  simp_rw [ha]
  rw [integral_const_mul, squareFourier_integral hω hk hρ, ← Complex.ofReal_mul]
  rfl

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

open private anti_inner half_on_real from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockComplement
open private complement_weyl_continuous from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualOrbit
open private complement_inverse_continuous complement_vacuum from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualFourier
open private areaWeightedOrbit_integrable from QG.Scalar.Measurements.Area.Modular.AreaCommutantIntegral

/-- The product of the squared scalar frequency amplitudes in occupation
`n`, relative to the product of the exact scalar covariance measures. -/
def areaMonopoleFockSpectralDensity (B : FlatInverse e H I) (t : ℝ) {n : ℕ}
    (a : AreaMonopoleOneBody B t) (p : Fin n → ℝ) : ℝ :=
  ∏ j, ‖(areaMonopoleLogitPhysicalEquiv B t).symm a (p j)‖ ^ 2

/-- Ordinary Weyl normalization squared, including the occupation factorial. -/
def areaMonopoleFockSpectralMass (B : FlatInverse e H I) (t : ℝ) (n : ℕ)
    (a : AreaMonopoleOneBody B t) : ℝ := Real.exp (-‖a‖ ^ 2) / n.factorial

private theorem frequency_measurable (n : ℕ) :
    Measurable (areaMonopoleFockFrequency (n := n)) := by
  unfold areaMonopoleFockFrequency
  fun_prop

theorem areaMonopoleFockSpectralDensity_integrable (B : FlatInverse e H I) (t : ℝ) (n : ℕ)
    (a : AreaMonopoleOneBody B t) :
    Integrable (areaMonopoleFockSpectralDensity B t a) (areaMonopoleFockFrequencyMeasure c n) := by
  let a' := (areaMonopoleLogitPhysicalEquiv B t).symm a
  exact Integrable.fintype_prod fun _ =>
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable a')).mp (Lp.memLp a')

private theorem gram_power (B : FlatInverse e H I) (t : ℝ) (n : ℕ)
    (a : AreaMonopoleOneBody B t) (v : ℝ → AreaMonopoleOneBody B t)
    (hv : ∀ r, (areaMonopoleLogitPhysicalEquiv B t).symm (v r) =ᵐ[volume]
      fun p => fockLogitPhase r p * (areaMonopoleLogitPhysicalEquiv B t).symm a p)
    (r z : ℝ) :
    ⟪v r, v z⟫_ℂ ^ n = ∫ p : Fin n → ℝ, (areaMonopoleFockSpectralDensity B t a p : ℂ) *
      cis (areaMonopoleFockFrequency p * (z-r)) ∂areaMonopoleFockFrequencyMeasure c n := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  have he : ⟪v r,v z⟫_ℂ =
      ∫ p, (‖U.symm a p‖ ^ 2 : ℝ) * (fockLogitPhase (z-r) p : ℂ) ∂areaMonopoleLogitMeasure c := by
    rw [← U.symm.inner_map_map, lp_inner_integral]
    refine integral_congr_ae ?_
    filter_upwards [(measure_ac_volume c).ae_eq (hv r), (measure_ac_volume c).ae_eq (hv z)] with p h₁ h₂
    change conj (U.symm (v r) p) * U.symm (v z) p =
      ((‖U.symm a p‖ ^ 2 : ℝ) : ℂ) * fockLogitPhase (z-r) p
    rw [h₁, h₂, map_mul]
    have hphase : conj (fockLogitPhase r p) * fockLogitPhase z p = fockLogitPhase (z-r) p := by
      unfold fockLogitPhase
      rw [cis_conj_value, ← cis_add_values]
      congr 1
      ring
    have hn (b : ℂ) : conj b * b = (‖b‖ ^ 2 : ℝ) :=
      mul_comm _ _ |>.trans (by rw [Complex.mul_conj', Complex.ofReal_pow])
    calc
      _ = (conj (U.symm a p) * U.symm a p) * (conj (fockLogitPhase r p) * fockLogitPhase z p) := by ring
      _ = _ := by rw [hphase, hn]
  rw [he]
  have hpi := integral_fintype_prod_eq_pow (ι := Fin n) (μ := areaMonopoleLogitMeasure c)
    (fun p => ((‖U.symm a p‖ ^ 2 : ℝ) : ℂ) * fockLogitPhase (z-r) p)
  rw [Fintype.card_fin] at hpi
  rw [← hpi]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change (∏ i, ((‖U.symm a (p i)‖ ^ 2 : ℝ) : ℂ) * fockLogitPhase (z-r) (p i)) =
    ((∏ i, ‖U.symm a (p i)‖ ^ 2 : ℝ) : ℂ) * cis (areaMonopoleFockFrequency p * (z-r))
  rw [Finset.prod_mul_distrib, cis_sum, Complex.ofReal_prod]

private theorem complement_phase (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (r : ℝ) :
    let U := areaMonopoleLogitPhysicalEquiv B t
    let J := areaMonopolePhysicalLogitModularConj B t
    U.symm (J (areaMonopoleFockRealOrbit B t u r)) =ᵐ[volume]
      fun p => fockLogitPhase r p * U.symm (J u) p := by
  intro U J
  have he := (areaMonopolePhysicalLogitMulGraph_mem_iff B t _ _ _).mp (half_on_real B t u)
  filter_upwards [he, areaMonopoleFockComplementOrbit_ae B t u r] with p hp hq
  change U.symm (J u) p = (areaMonopoleLogitHalf p : ℂ) * U.symm u p at hp
  rw [hq, hp]
  ring

set_option maxHeartbeats 900000 in
private theorem ordinary_occupation_integral_norms (B : FlatInverse e H I) (t : ℝ) (n : ℕ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (s : ℝ) :
    let Y := areaMonopoleFockDualTrial B t u s
    let P := x.F.number.P ({(n : ℝ)} : Set ℝ)
    let J := areaMonopolePhysicalLogitModularConj B t
    let M := areaMonopoleFockSpectralMass B t n u
    let K := dualFourier (areaScalarDualKernel s)
    let ω := areaMonopoleFockFrequency (n := n)
    let ν := areaMonopoleFockFrequencyMeasure c n
    ‖P (Y x.F.o)‖ ^ 2 = M *
      ∫ p, areaMonopoleFockSpectralDensity B t (J u) p * ‖K (ω p)‖ ^ 2 ∂ν ∧
    ‖P (Y.adjoint x.F.o)‖ ^ 2 = M *
      ∫ p, areaMonopoleFockSpectralDensity B t (u : AreaMonopoleOneBody B t) p * ‖K (ω p)‖ ^ 2 ∂ν := by
  intro Y P J M K ω ν
  let k := areaScalarDualKernel s
  let h := areaMonopoleFockRealOrbit B t u
  let g (r : ℝ) := J (h r)
  let V (r : ℝ) := areaMonopoleFockComplementWeyl B t (h r)
  let A (r : ℝ) := P (V r x.F.o)
  let D (r : ℝ) := P ((V r).symm x.F.o)
  let C := Real.exp (-‖(u : AreaMonopoleOneBody B t)‖ ^ 2 / 2)
  have hC : C ^ 2 = Real.exp (-‖(u : AreaMonopoleOneBody B t)‖ ^ 2) := by
    dsimp [C]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hk : Integrable k volume := areaScalarDualKernel_integrable s
  have hk' : Integrable (fun r => conj (k r)) volume :=
    hk.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hk.aestronglyMeasurable)
      (ae_of_all _ fun r => by simp)
  have hV (v : x.H.E) : AEStronglyMeasurable (fun r => V r v) volume :=
    (complement_weyl_continuous B t u v).aestronglyMeasurable
  have hV' (v : x.H.E) : AEStronglyMeasurable (fun r => (V r).symm v) volume :=
    (complement_inverse_continuous B t u v).aestronglyMeasurable
  have hA₀ := areaWeightedOrbit_integrable V hk x.F.o (hV x.F.o)
  have hD₀ := areaWeightedOrbit_integrable (fun r => (V r).symm) hk' x.F.o (hV' x.F.o)
  have hA : Integrable (fun r => k r • A r) volume := by
    simpa only [map_smul, A, Function.comp_def] using P.integrable_comp hA₀
  have hD : Integrable (fun r => conj (k r) • D r) volume := by
    simpa only [map_smul, D, Function.comp_def] using P.integrable_comp hD₀
  have hY : P (Y x.F.o) = ∫ r, k r • A r := by
    change P (∫ r, k r • V r x.F.o) = _
    simp only [← P.integral_comp_comm hA₀, map_smul, A]
  have hY' : P (Y.adjoint x.F.o) = ∫ r, conj (k r) • D r := by
    rw [show Y.adjoint x.F.o = ∫ r, conj (k r) • (V r).symm x.F.o from
      areaWeightedOrbit_adjoint_apply V hV k hk x.F.o (hV' x.F.o)]
    simp only [← P.integral_comp_comm hD₀, map_smul, D]
  have hAc (r : ℝ) : A r = (C : ℂ) • areaMonopoleFockOccupation B t n (g r) := by
    dsimp only [A]
    rw [(complement_vacuum B t u r).1, map_smul]
    rfl
  have hDc (r : ℝ) : D r = (C : ℂ) • areaMonopoleFockOccupation B t n (-g r) := by
    dsimp only [D]
    rw [(complement_vacuum B t u r).2, map_smul]
    rfl
  have hρg := areaMonopoleFockSpectralDensity_integrable B t n (J u)
  have hρu := areaMonopoleFockSpectralDensity_integrable B t n (u : AreaMonopoleOneBody B t)
  have hgramA (r z : ℝ) : ⟪A r,A z⟫_ℂ = (M : ℂ) * ∫ p,
      (areaMonopoleFockSpectralDensity B t (J u) p : ℂ) * cis (ω p * (z-r)) ∂ν := by
    rw [hAc, hAc, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      areaMonopoleFockOccupation_inner, gram_power B t n (J u) g (complement_phase B t u)]
    have hm : (M : ℂ) = (C : ℂ)^2 / n.factorial := by
      change ((Real.exp (-‖(u : AreaMonopoleOneBody B t)‖ ^ 2) / n.factorial : ℝ) : ℂ) = _
      rw [← hC]
      push_cast
      rfl
    rw [hm]
    ring
  have hgramD (r z : ℝ) : ⟪D r,D z⟫_ℂ = (M : ℂ) * ∫ p,
      (areaMonopoleFockSpectralDensity B t (u : AreaMonopoleOneBody B t) p : ℂ) *
        cis ((-ω p) * (z-r)) ∂ν := by
    rw [hDc, hDc, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      areaMonopoleFockOccupation_inner, inner_neg_neg, anti_inner, ← map_pow,
      gram_power B t n (u : AreaMonopoleOneBody B t) (fun r => h r) (areaMonopoleFockRealOrbit_ae B t u),
      ← integral_conj]
    have hm : (M : ℂ) = (C : ℂ)^2 / n.factorial := by
      change ((Real.exp (-‖(u : AreaMonopoleOneBody B t)‖ ^ 2) / n.factorial : ℝ) : ℂ) = _
      rw [← hC]
      push_cast
      rfl
    rw [hm]
    have he : (∫ p, conj ((areaMonopoleFockSpectralDensity B t (u : AreaMonopoleOneBody B t) p : ℂ) *
        cis (ω p * (z-r))) ∂ν) = ∫ p, (areaMonopoleFockSpectralDensity B t (u : AreaMonopoleOneBody B t) p : ℂ) *
        cis ((-ω p) * (z-r)) ∂ν := by
      exact integral_congr_ae (ae_of_all _ fun p => by simp only [map_mul, Complex.conj_ofReal, cis_conj_value, neg_mul])
    rw [he]
    ring
  rw [hY, hY']
  constructor
  · exact spectral_gram_norm (frequency_measurable n) hρg hk hA M hgramA
  · rw [spectral_gram_norm (frequency_measurable n).neg hρu hk' hD M hgramD]
    simp only [K, k, ω, Pi.neg_apply, dualFourier_conj, Complex.norm_conj]; rfl

end QG.Scalar.Laboratory
