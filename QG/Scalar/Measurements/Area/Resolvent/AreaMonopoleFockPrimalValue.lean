import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPrimalTrial

/-! Occupation evaluation of the two ordinary primal columns. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private areaWeightedOrbit_integrable from QG.Scalar.Measurements.Area.Modular.AreaCommutantIntegral
open private D D_neg from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPairedDensity
open private dualFourier dualFourier_conj weightedPhase_swap spectral_gram_norm gram_power
  complement_phase frequency_measurable from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualNorms
open private density_half number_parseval spectralDensity_integral weyl_column_scale multiplier_bounds multiplier_continuous
  from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualValue
open private lp_sq from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGraphCore
open private cis_conj_value from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualNorms
open private measure_ac_volume from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita
open private fockLogitPhase phase_norm from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualOrbit
open private anti_inner from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockComplement
open private primalKernel primalKernel_integrable primalKernel_fourier ordinaryWeightedPrimal
  ordinary_weyl_continuous ordinary_inverse_continuous primal_multiplier_bound
  primal_multiplier_continuous primal_multiplier_tendsto primal_multiplier_one_sub_bound
  from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPrimalTrial

private theorem affine_gram_norm {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {ω : X → ℝ} (hω : Measurable ω) {ρ : X → ℝ} (hρ : Integrable ρ μ)
    {k : ℝ → ℂ} (hk : Integrable k volume) {f : ℝ → E}
    (hf : Integrable (fun r => k r • f r) volume) (C b : ℝ)
    (hg : ∀ r z : ℝ, ⟪f r,f z⟫_ℂ = (C : ℂ) * (∫ p, (ρ p : ℂ) * cis (ω p * (z-r)) ∂μ))
    {L : ℝ → ℝ} (hL : ∀ q, dualFourier k q = (L q : ℂ))
    {A : ℝ} (hLm : Measurable L) (hLb : ∀ q, ‖L q‖ ≤ A) :
    ‖(b : ℂ) • f 0 + ∫ r, k r • f r‖ ^ 2 =
      C * ∫ p, ρ p * (b + L (ω p)) ^ 2 ∂μ := by
  let z := ∫ r, k r • f r
  have hρC : Integrable (fun p => (ρ p : ℂ)) μ := Complex.ofRealCLM.integrable_comp hρ
  have hρL : Integrable (fun p => ρ p * L (ω p)) μ :=
    hρ.mul_bdd ((hLm.comp hω).aestronglyMeasurable) (ae_of_all _ fun p => hLb (ω p))
  have hρL₂ : Integrable (fun p => ρ p * L (ω p)^2) μ :=
    hρ.mul_bdd (c := A^2) (((hLm.comp hω).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun p => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hLb _) 2)
  have h00 : ‖f 0‖ ^ 2 = C * ∫ p, ρ p ∂μ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hg, sub_self]
    simp only [mul_zero, cis, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    rw [integral_complex_ofReal, ← Complex.ofReal_mul]
    rfl
  have h0z : (⟪f 0,z⟫_ℂ).re = C * ∫ p, ρ p * L (ω p) ∂μ := by
    dsimp only [z]
    rw [← integral_inner hf]
    simp_rw [inner_smul_right, hg, sub_zero, ← mul_assoc, mul_comm _ (C : ℂ), mul_assoc]
    rw [integral_const_mul, weightedPhase_swap hω hk hρC]
    simp_rw [hL, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal, ← Complex.ofReal_mul]
    rfl
  have hzz : ‖z‖ ^ 2 = C * ∫ p, ρ p * L (ω p)^2 ∂μ := by
    rw [spectral_gram_norm hω hρ hk hf C hg]
    simp_rw [hL, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change ‖(b : ℂ) • f 0 + z‖ ^ 2 = _
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs,
    sq_abs, h00, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
    Complex.re_ofReal_mul, h0z, hzz]
  calc
    _ = C * (b^2 * (∫ p, ρ p ∂μ) + 2*b * (∫ p, ρ p * L (ω p) ∂μ) +
      (∫ p, ρ p * L (ω p)^2 ∂μ)) := by ring
    _ = _ := by
      have hi := integral_add (hρ.const_mul (b^2)) (hρL.const_mul (2*b))
      have hi' := integral_add ((hρ.const_mul (b^2)).add (hρL.const_mul (2*b))) hρL₂
      simp only [Pi.add_apply] at hi hi'
      rw [← integral_const_mul, ← integral_const_mul, ← hi, ← hi']
      congr 1
      apply integral_congr_ae (ae_of_all _ fun p => ?_)
      ring

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

private theorem primal_orbit_zero (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) : areaMonopoleFockRealOrbit B t u 0 = u := by
  apply Subtype.ext
  apply (areaMonopoleLogitPhysicalEquiv B t).symm.injective
  apply Lp.ext
  filter_upwards [(measure_ac_volume c).ae_eq (areaMonopoleFockRealOrbit_ae B t u 0)] with p hp
  simpa [fockLogitPhase, cis] using hp

private theorem primal_orbit_norm (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (r : ℝ) :
    ‖(areaMonopoleFockRealOrbit B t u r : AreaMonopoleOneBody B t)‖ =
      ‖(u : AreaMonopoleOneBody B t)‖ := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  let f := U.symm (areaMonopoleFockRealOrbit B t u r)
  let g := U.symm (u : AreaMonopoleOneBody B t)
  rw [← U.symm.norm_map (areaMonopoleFockRealOrbit B t u r : AreaMonopoleOneBody B t),
    ← U.symm.norm_map (u : AreaMonopoleOneBody B t)]
  change ‖f‖ = ‖g‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hf := lp_sq (Lp.memLp f)
  have hg := lp_sq (Lp.memLp g)
  rw [Lp.toLp_coeFn] at hf hg
  rw [hf, hg]
  apply integral_congr_ae
  filter_upwards [(measure_ac_volume c).ae_eq (areaMonopoleFockRealOrbit_ae B t u r)] with p hp
  change f p = _ at hp
  rw [hp, norm_mul, phase_norm, one_mul]

set_option maxHeartbeats 1500000 in
private theorem ordinary_primal_gram (B : FlatInverse e H I) (t : ℝ) (n : ℕ)
    (u : areaMonopolePhysicalLogitRealSpan B t) :
    let h := areaMonopoleFockRealOrbit B t u
    let P := x.F.number.P ({(n : ℝ)} : Set ℝ)
    let f (r : ℝ) := P (D B t (h r) x.F.o)
    let f' (r : ℝ) := P ((D B t (h r)).symm x.F.o)
    let J := areaMonopolePhysicalLogitModularConj B t
    let ρ := areaMonopoleFockSpectralDensity B t (u : AreaMonopoleOneBody B t)
    let ρ' := areaMonopoleFockSpectralDensity B t (J u) (n := n)
    let M := areaMonopoleFockSpectralMass B t n u
    let ν := areaMonopoleFockFrequencyMeasure c n
    let ω := areaMonopoleFockFrequency (n := n)
    (∀ r z, ⟪f r,f z⟫_ℂ = (M : ℂ) * ∫ p, (ρ p : ℂ) * cis (ω p*(z-r)) ∂ν) ∧
    (∀ r z, ⟪f' r,f' z⟫_ℂ = (M : ℂ) * ∫ p, (ρ' p : ℂ) * cis (-ω p*(z-r)) ∂ν) := by
  intro h P f f' J ρ ρ' M ν ω
  let C := Real.exp (-‖(u : AreaMonopoleOneBody B t)‖ ^ 2 / 2)
  have hM : (M : ℂ) = (C : ℂ)^2 / n.factorial := by
    change ((Real.exp (-‖(u : AreaMonopoleOneBody B t)‖ ^ 2) / n.factorial : ℝ) : ℂ) = _
    have he : C^2 = Real.exp (-‖(u : AreaMonopoleOneBody B t)‖ ^ 2) := by
      unfold C
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [← he]
    push_cast
    rfl
  have hf (r : ℝ) : f r = (C : ℂ) • areaMonopoleFockOccupation B t n (h r) := by
    dsimp only [f]
    rw [weyl_column_scale, map_smul, primal_orbit_norm]
    rfl
  have hf' (r : ℝ) : f' r = (C : ℂ) • areaMonopoleFockOccupation B t n (-(h r : AreaMonopoleOneBody B t)) := by
    dsimp only [f']
    rw [D_neg, weyl_column_scale, map_smul]
    change (↑(Real.exp (-‖-(h r : AreaMonopoleOneBody B t)‖ ^ 2 / 2)) : ℂ) • _ = _
    rw [norm_neg, primal_orbit_norm]
    rfl
  constructor
  · intro r z
    rw [hf, hf, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      areaMonopoleFockOccupation_inner,
      gram_power B t n (u : AreaMonopoleOneBody B t) (fun r => h r) (areaMonopoleFockRealOrbit_ae B t u),
      hM]
    ring
  · intro r z
    rw [hf', hf', inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      areaMonopoleFockOccupation_inner, inner_neg_neg]
    rw [← show conj ⟪J (h r),J (h z)⟫_ℂ = ⟪(h r : AreaMonopoleOneBody B t),h z⟫_ℂ by
      rw [anti_inner, starRingEnd_self_apply], ← map_pow,
      gram_power B t n (J u) (fun r => J (h r)) (complement_phase B t u), ← integral_conj, hM]
    have hc : (∫ p, conj ((ρ' p : ℂ) * cis (ω p*(z-r))) ∂ν) =
        ∫ p, (ρ' p : ℂ) * cis (-ω p*(z-r)) ∂ν := by
      exact integral_congr_ae (ae_of_all _ fun p => by
        simp only [map_mul, Complex.conj_ofReal, cis_conj_value, neg_mul])
    rw [hc]
    ring


set_option maxHeartbeats 1500000 in
private theorem ordinary_primal_occupation (B : FlatInverse e H I) (t : ℝ) (n : ℕ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (s : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let v := D B t u x.F.o
    let Z := areaMonopoleFockPrimalZ B t u s τ
    let P := x.F.number.P ({(n : ℝ)} : Set ℝ)
    let J := areaMonopolePhysicalLogitModularConj B t
    let M := areaMonopoleFockSpectralMass B t n u
    let ρ := areaMonopoleFockSpectralDensity B t (u : AreaMonopoleOneBody B t)
    let ρ' := areaMonopoleFockSpectralDensity B t (J u) (n := n)
    let ν := areaMonopoleFockFrequencyMeasure c n
    let ω := areaMonopoleFockFrequency (n := n)
    let m := areaMonopoleFockPrimalMultiplier s τ
    ‖P v‖ ^ 2 = M * (∫ p, ρ p ∂ν) ∧
    ‖P (v - Z x.F.o)‖ ^ 2 = M * (∫ p, ρ p * (1 - m (ω p))^2 ∂ν) ∧
    ‖P (Z.adjoint x.F.o)‖ ^ 2 = M * (∫ p, ρ' p * (m (ω p))^2 ∂ν) := by
  intro v Z P J M ρ ρ' ν ω m
  let h := areaMonopoleFockRealOrbit B t u
  let V (r : ℝ) := D B t (h r)
  let f (r : ℝ) := P (V r x.F.o)
  let f' (r : ℝ) := P ((V r).symm x.F.o)
  let k := primalKernel s τ
  have hk : Integrable k volume := primalKernel_integrable s hτ
  have hk' : Integrable (fun r => conj (k r)) volume :=
    hk.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hk.aestronglyMeasurable)
      (ae_of_all _ fun _ => by simp)
  have hm (q : ℝ) : dualFourier k q = ((m q - 1/2 : ℝ) : ℂ) :=
    primalKernel_fourier s q hτ
  have hmp : Continuous m := primal_multiplier_continuous s hτ
  have hmb (q : ℝ) : ‖m q‖ ≤ 3/2 := primal_multiplier_bound s q hτ
  have hV (w : x.H.E) : AEStronglyMeasurable (fun r => V r w) volume :=
    (ordinary_weyl_continuous B t u w).aestronglyMeasurable
  have hV' (w : x.H.E) : AEStronglyMeasurable (fun r => (V r).symm w) volume :=
    (ordinary_inverse_continuous B t u w).aestronglyMeasurable
  have hi := areaWeightedOrbit_integrable V hk x.F.o (hV x.F.o)
  have hi' := areaWeightedOrbit_integrable (fun r => (V r).symm) hk' x.F.o (hV' x.F.o)
  have hP : Integrable (fun r => k r • f r) volume := by
    simpa only [Function.comp_def, map_smul, f] using P.integrable_comp hi
  have hP' : Integrable (fun r => conj (k r) • f' r) volume := by
    simpa only [Function.comp_def, map_smul, f'] using P.integrable_comp hi'
  have h0 : V 0 = D B t u := congrArg (D B t) (primal_orbit_zero B t u)
  obtain ⟨hg, hg'⟩ := ordinary_primal_gram B t n u
  have hPv : P v = f 0 := by dsimp only [f, v]; rw [h0]
  have hvv : ‖P v‖ ^ 2 = M * (∫ p, ρ p ∂ν) := by
    rw [hPv, norm_sq_eq_re_inner (𝕜 := ℂ), show ⟪f 0,f 0⟫_ℂ = _ from hg 0 0, sub_self]
    simp only [mul_zero, cis, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    rw [integral_complex_ofReal, ← Complex.ofReal_mul]
    rfl
  have hZ : P (Z x.F.o) = (1/2 : ℂ) • f 0 + ∫ r, k r • f r := by
    unfold Z areaMonopoleFockPrimalZ ordinaryWeightedPrimal
    rw [dite_eq_left hτ]
    change P ((1/2 : ℂ) • v + ∫ r, k r • V r x.F.o) = _
    rw [map_add, map_smul, hPv, ← P.integral_comp_comm hi]
    simp only [map_smul, f]
  have hZ' : P (Z.adjoint x.F.o) = (1/2 : ℂ) • f' 0 + ∫ r, conj (k r) • f' r := by
    unfold Z areaMonopoleFockPrimalZ ordinaryWeightedPrimal
    rw [dite_eq_left hτ]
    change P (star ((1/2 : ℂ) • unitaryOp (D B t u) + _) x.F.o) = _
    simp only [star_add, star_smul, Complex.star_def, map_div₀, map_one, map_ofNat,
      ContinuousLinearMap.star_eq_adjoint, add_apply, smul_apply, map_add, map_smul]
    rw [areaWeightedOrbit_adjoint_apply V hV k hk _ (hV' x.F.o),
      ← P.integral_comp_comm hi']
    rw [show (unitaryOp (D B t u)).adjoint = unitaryOp (D B t u).symm from
      (D B t u).adjoint_eq_symm, ← h0]
    simp only [f', map_smul]
    rfl
  have hb : ∀ q, dualFourier (fun r => -k r) q = ((1/2 - m q : ℝ) : ℂ) := by
    intro q
    have hq := hm q
    unfold dualFourier at *
    simp_rw [neg_mul, integral_neg, hq, Complex.ofReal_sub]
    ring
  have hb' : ∀ q, dualFourier (fun r => conj (k r)) q = ((m (-q) - 1/2 : ℝ) : ℂ) := by
    intro q
    rw [← neg_neg q, dualFourier_conj, hm, Complex.conj_ofReal, neg_neg]
  have hPneg : Integrable (fun r => (-k r) • f r) volume := by
    exact hP.neg.congr (ae_of_all _ fun r => (neg_smul (k r) (f r)).symm)
  refine ⟨hvv, ?_, ?_⟩
  · rw [map_sub, hPv, hZ, show f 0 - ((1/2 : ℂ) • f 0 + ∫ r, k r • f r) =
      (1/2 : ℂ) • f 0 + ∫ r, (-k r) • f r by
        simp_rw [neg_smul, integral_neg]
        module]
    have hnegk : Integrable (fun r => -k r) volume := hk.neg
    have hBound (q : ℝ) : ‖1/2 - m q‖ ≤ 2 := (norm_sub_le ..).trans (by
      rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
      linarith [hmb q])
    have he := affine_gram_norm (frequency_measurable n)
      (areaMonopoleFockSpectralDensity_integrable B t n u) hnegk hPneg M (1/2) hg hb
      (measurable_const.sub hmp.measurable) hBound
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at he
    rw [he]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun p => by ring)
  · rw [hZ']
    have hBound (q : ℝ) : ‖m (-q) - 1/2‖ ≤ 2 := (norm_sub_le ..).trans (by
      rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
      linarith [hmb (-q)])
    have he := affine_gram_norm (frequency_measurable n).neg
      (areaMonopoleFockSpectralDensity_integrable B t n (J u))
      hk' hP' M (1/2) hg' hb' ((hmp.measurable.comp measurable_neg).sub measurable_const) hBound
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at he
    rw [he]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change ρ' p * (1/2 + (m (- -ω p) - 1/2))^2 = _
    rw [neg_neg]
    ring


private theorem weighted_square_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (ρ g : X → ℝ) {b : ℝ} (hρ₀ : ∀ p, 0 ≤ ρ p) (hρ : Integrable ρ μ)
    (hg : Measurable g) (hgb : ∀ p, ‖g p‖ ≤ b) :
    (∫ p, ρ p * (g p)^2 ∂μ) ≤ b^2 * (∫ p, ρ p ∂μ) := by
  rw [← integral_const_mul]
  refine integral_mono (hρ.mul_bdd (hg.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun p => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hgb p) 2))
    (hρ.const_mul _) fun p => ?_
  rw [mul_comm (b^2), ← sq_abs (g p)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hgb p) 2) (hρ₀ p)

private theorem weighted_square_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ρ : X → ℝ} (hρ₀ : ∀ p, 0 ≤ ρ p) (hρ : Integrable ρ μ)
    {F : ℝ → X → ℝ} {G : X → ℝ} {b : ℝ}
    (hF : ∀ τ > 0, Measurable (F τ)) (hFb : ∀ τ > 0, ∀ p, ‖F τ p‖ ≤ b)
    (hlim : ∀ p, Tendsto (fun τ => F τ p) (𝓝[>] (0 : ℝ)) (𝓝 (G p))) :
    Tendsto (fun τ => ∫ p, ρ p * (F τ p)^2 ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p, ρ p * (G p)^2 ∂μ)) := by
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  refine tendsto_integral_filter_of_dominated_convergence (fun p => b^2 * ρ p) ?_ ?_
    (hρ.const_mul _) (ae_of_all _ fun p => ((hlim p).pow 2).const_mul _)
  · filter_upwards [hev] with τ hτ
    exact hρ.aestronglyMeasurable.mul ((hF τ hτ).pow_const 2).aestronglyMeasurable
  · filter_upwards [hev] with τ hτ
    exact ae_of_all _ fun p => by
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (hρ₀ p), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hFb τ hτ p) 2) (hρ₀ p)

private theorem primal_trial_loss (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (s τ : ℝ) :
    let v := D B t u x.F.o
    let Z := areaMonopoleFockPrimalZ B t u s τ
    let X := areaMonopoleFockPrimalTrial B t u s τ
    areaColumnTrial s v v x.F.o X = ‖v‖^2 - ‖v - Z x.F.o‖^2 - s * ‖Z.adjoint x.F.o‖^2 := by
  intro v Z X
  let U := unitaryOp (D B t u)
  have hu : U.adjoint = unitaryOp (D B t u).symm := (D B t u).adjoint_eq_symm
  have hX : X v = Z x.F.o := by
    change Z (U.adjoint (D B t u x.F.o)) = _
    rw [hu]
    exact congrArg Z ((D B t u).symm_apply_apply x.F.o)
  have hx' : ‖X.adjoint x.F.o‖ = ‖Z.adjoint x.F.o‖ := by
    change ‖star (Z * star U) x.F.o‖ = _
    rw [star_mul, star_star]
    exact (D B t u).norm_map _
  rw [areaColumnTrial, hX, hx', norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]
  ring

private theorem count_integral_tsum {g : ℕ → ℝ} (hg : Summable (fun n => ‖g n‖)) :
    (∫ n, g n ∂Measure.count) = ∑' n, g n := by
  rw [integral_countable (integrable_count_iff.mpr hg)]
  simp [measureReal_def]

private theorem cutoff_occupation_limit (B : FlatInverse e H I) (t : ℝ) (n : ℕ)
    (u : areaMonopolePhysicalLogitRealSpan B t) {s : ℝ} (hs : 0 < s) :
    let v := D B t u x.F.o
    let Z := areaMonopoleFockPrimalZ B t u s
    let P := x.F.number.P ({(n : ℝ)} : Set ℝ)
    let M := areaMonopoleFockSpectralMass B t n u
    let ρ := areaMonopoleFockSpectralDensity B t (u : AreaMonopoleOneBody B t)
    let ν := areaMonopoleFockFrequencyMeasure c n
    let ω := areaMonopoleFockFrequency (n := n)
    Tendsto (fun τ => ‖P v‖^2 - ‖P (v - Z τ x.F.o)‖^2 - s * ‖P ((Z τ).adjoint x.F.o)‖^2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (M * ∫ p, ρ p * areaMonopoleFockResolventMultiplier s (ω p) ∂ν)) := by
  intro v Z P M ρ ν ω
  let J := areaMonopolePhysicalLogitModularConj B t
  let ρ' := areaMonopoleFockSpectralDensity B t (J u) (n := n)
  let m := areaMonopoleFockPrimalMultiplier s
  let R := areaMonopoleFockResolventMultiplier s
  have hρ : Integrable ρ ν := areaMonopoleFockSpectralDensity_integrable B t n u
  have hρ' : Integrable ρ' ν := areaMonopoleFockSpectralDensity_integrable B t n (J u)
  have hρ₀ (p : Fin n → ℝ) : 0 ≤ ρ p := by unfold ρ areaMonopoleFockSpectralDensity; positivity
  have hρ₀' (p : Fin n → ℝ) : 0 ≤ ρ' p := by unfold ρ' areaMonopoleFockSpectralDensity; positivity
  have hω := frequency_measurable n
  have hlim₁ := weighted_square_tendsto (b := 5/2) hρ₀ hρ
    (F := fun τ p => 1 - m τ (ω p)) (G := fun p => 1 - R (ω p))
    (fun _ hτ => measurable_const.sub ((primal_multiplier_continuous s hτ).measurable.comp hω))
    (fun _ hτ p => primal_multiplier_one_sub_bound s (ω p) hτ)
    (fun p => (primal_multiplier_tendsto hs (ω p)).const_sub 1)
  have hlim₂ := weighted_square_tendsto (b := 3/2) hρ₀' hρ'
    (F := fun τ p => m τ (ω p)) (G := fun p => R (ω p))
    (fun _ hτ => (primal_multiplier_continuous s hτ).measurable.comp hω)
    (fun _ hτ p => primal_multiplier_bound s (ω p) hτ)
    (fun p => primal_multiplier_tendsto hs (ω p))
  have h := ((hlim₁.const_mul M).const_sub (M * ∫ p, ρ p ∂ν)).sub
    ((hlim₂.const_mul M).const_mul s)
  have hv' : (M * ∫ p, ρ p ∂ν) - M * (∫ p, ρ p * (1-R (ω p))^2 ∂ν) -
      s * (M * ∫ p, ρ' p * R (ω p)^2 ∂ν) = M * ∫ p, ρ p * R (ω p) ∂ν := by
    have hm : Measurable (fun p => R (ω p)) := (multiplier_continuous hs).measurable.comp hω
    have h₁ : Integrable (fun p => ρ p * (1-R (ω p))^2) ν :=
      hρ.mul_bdd ((measurable_const.sub hm).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun p => by
          have hb := multiplier_bounds hs (ω p)
          rw [norm_pow, Real.norm_of_nonneg (sub_nonneg.mpr hb.2)]
          exact pow_le_one₀ (sub_nonneg.mpr hb.2) (by linarith [hb.1]))
    have h₂ : Integrable (fun p => ρ' p * R (ω p)^2) ν :=
      hρ'.mul_bdd (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p => by
        have hb := multiplier_bounds hs (ω p)
        rw [norm_pow, Real.norm_of_nonneg hb.1]
        exact pow_le_one₀ hb.1 hb.2)
    calc
      _ = M * ((∫ p, ρ p ∂ν) - (∫ p, ρ p*(1-R (ω p))^2 ∂ν) -
        s * (∫ p, ρ' p * R (ω p)^2 ∂ν)) := by ring
      _ = _ := by
        have hi := integral_sub hρ h₁
        have hi' := integral_sub (hρ.sub h₁) (h₂.const_mul s)
        simp only [Pi.sub_apply] at hi hi'
        rw [← integral_const_mul, ← hi, ← hi']
        congr 1
        apply integral_congr_ae
        filter_upwards [density_half B t n u] with p hp
        rw [show ρ' p = Real.exp (-(ω p)) * ρ p from hp]
        unfold R areaMonopoleFockResolventMultiplier
        field_simp [show 0 < 1 + s*Real.exp (-(ω p)) by positivity]
        ring
  rw [hv'] at h
  refine h.congr' ?_
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioi (0 : ℝ))] with τ hτ
  obtain ⟨hv, h₁, h₂⟩ := ordinary_primal_occupation B t n u s hτ
  change ‖P v‖^2 = _ at hv
  change ‖P (v - Z τ x.F.o)‖^2 = _ at h₁
  change ‖P ((Z τ).adjoint x.F.o)‖^2 = _ at h₂
  rw [hv, h₁, h₂]


set_option maxHeartbeats 1500000 in
/-- On the original ordinary scalar Fock carrier, the values of the literal
positive-cutoff Weyl trials converge to the exact ordinary dual cost. -/
theorem areaMonopoleFockPrimalTrial_tendsto (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) {s : ℝ} (hs : 0 < s) :
    let v := x.F.D (frameRep (u : AreaMonopoleOneBody B t)) x.F.o
    let Y := areaMonopoleFockDualTrial B t u s
    Tendsto (fun τ => areaColumnTrial s v v x.F.o (areaMonopoleFockPrimalTrial B t u s τ))
      (𝓝[>] (0 : ℝ)) (𝓝 (‖v - Y x.F.o‖^2 + s⁻¹ * ‖Y.adjoint v‖^2)) := by
  intro v Y
  let Z := areaMonopoleFockPrimalZ B t u s
  let P (n : ℕ) := x.F.number.P ({(n : ℝ)} : Set ℝ)
  let F (τ : ℝ) (n : ℕ) := ‖P n v‖^2 - ‖P n (v - Z τ x.F.o)‖^2 -
    s * ‖P n ((Z τ).adjoint x.F.o)‖^2
  let M (n : ℕ) := areaMonopoleFockSpectralMass B t n u
  let ν n := areaMonopoleFockFrequencyMeasure c n
  let ρ {n : ℕ} := areaMonopoleFockSpectralDensity B t (u : AreaMonopoleOneBody B t) (n := n)
  let R := areaMonopoleFockResolventMultiplier s
  let G (n : ℕ) := M n * ∫ p, ρ p * R (areaMonopoleFockFrequency p) ∂ν n
  let Dmax (n : ℕ) := (1 + (5/2)^2 + s*(3/2)^2) * ‖P n v‖^2
  have hD : Integrable Dmax Measure.count := by
    refine integrable_count_iff.mpr ?_
    have hpos : 0 ≤ 1 + (5/2)^2 + s*(3/2)^2 := by positivity
    have hn (n : ℕ) : ‖Dmax n‖ = Dmax n :=
      Real.norm_of_nonneg (mul_nonneg hpos (sq_nonneg _))
    simp_rw [hn]
    exact (number_parseval v).summable.mul_left _
  have hb (τ : ℝ) (hτ : 0 < τ) (n : ℕ) : ‖F τ n‖ ≤ Dmax n := by
    let J := areaMonopolePhysicalLogitModularConj B t
    let ρ' := areaMonopoleFockSpectralDensity B t (J u) (n := n)
    let m := areaMonopoleFockPrimalMultiplier s τ
    let ω := areaMonopoleFockFrequency (n := n)
    have hρ (p : Fin n → ℝ) : 0 ≤ ρ p := by unfold ρ areaMonopoleFockSpectralDensity; positivity
    have hρ' (p : Fin n → ℝ) : 0 ≤ ρ' p := by unfold ρ' areaMonopoleFockSpectralDensity; positivity
    have hm : Measurable (fun p => m (ω p)) :=
      (primal_multiplier_continuous s hτ).measurable.comp (frequency_measurable n)
    have hM : 0 ≤ M n := by unfold M areaMonopoleFockSpectralMass; positivity
    have hsame : (∫ p, ρ' p ∂ν n) = ∫ p, ρ p ∂ν n := by
      dsimp only [ρ', ρ, ν]
      rw [spectralDensity_integral, spectralDensity_integral, J.norm_map]
    obtain ⟨h₀, h₁, h₂⟩ := ordinary_primal_occupation B t n u s hτ
    change ‖P n v‖^2 = M n * (∫ p, ρ p ∂ν n) at h₀
    change ‖P n (v - Z τ x.F.o)‖^2 = M n * (∫ p, ρ p * (1 - m (ω p))^2 ∂ν n) at h₁
    change ‖P n ((Z τ).adjoint x.F.o)‖^2 = M n * (∫ p, ρ' p * (m (ω p))^2 ∂ν n) at h₂
    have hA : ‖P n (v - Z τ x.F.o)‖^2 ≤ (5/2)^2 * ‖P n v‖^2 := by
      rw [h₁, h₀, ← mul_assoc, mul_comm ((5/2 : ℝ)^2) (M n), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hM
      exact weighted_square_bound ρ (fun p => 1-m (ω p)) hρ
        (areaMonopoleFockSpectralDensity_integrable B t n u) (measurable_const.sub hm)
        (fun p => primal_multiplier_one_sub_bound s (ω p) hτ)
    have hB : ‖P n ((Z τ).adjoint x.F.o)‖^2 ≤ (3/2)^2 * ‖P n v‖^2 := by
      rw [h₂, h₀, ← hsame, ← mul_assoc, mul_comm ((3/2 : ℝ)^2) (M n), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hM
      exact weighted_square_bound ρ' (fun p => m (ω p)) hρ'
        (areaMonopoleFockSpectralDensity_integrable B t n (J u)) hm
        (fun p => primal_multiplier_bound s (ω p) hτ)
    unfold F Dmax
    refine (norm_sub_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg hs.le (sq_nonneg _))]
    linarith [mul_le_mul_of_nonneg_left hB hs.le]
  have hFsum (τ : ℝ) : HasSum (F τ) (areaColumnTrial s v v x.F.o (areaMonopoleFockPrimalTrial B t u s τ)) := by
    rw [primal_trial_loss]
    exact ((number_parseval v).sub (number_parseval (v - Z τ x.F.o))).sub
      ((number_parseval ((Z τ).adjoint x.F.o)).mul_left s)
  have hGsum : HasSum G (‖v - Y x.F.o‖^2 + s⁻¹ * ‖Y.adjoint v‖^2) :=
    areaMonopoleFockDualValue_hasSum B t u hs
  have hG : Summable (fun n => ‖G n‖) := by
    refine hGsum.summable.congr ?_
    intro n
    exact (Real.norm_of_nonneg (mul_nonneg (by unfold M areaMonopoleFockSpectralMass; positivity)
      (integral_nonneg fun p => mul_nonneg
        (by unfold ρ areaMonopoleFockSpectralDensity; positivity)
        (multiplier_bounds hs _).1))).symm
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hFa : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Integrable (F τ) Measure.count := by
    filter_upwards [hev] with τ hτ
    exact hD.mono' (Measurable.aestronglyMeasurable (measurable_of_countable _))
      (ae_of_all _ (hb τ hτ))
  have h := tendsto_integral_filter_of_dominated_convergence (μ := Measure.count) Dmax
    (hFa.mono fun _ hi => hi.aestronglyMeasurable)
    (hev.mono fun τ hτ => ae_of_all _ (hb τ hτ)) hD
    (ae_of_all _ fun n => cutoff_occupation_limit B t n u hs)
  rw [count_integral_tsum hG, hGsum.tsum_eq] at h
  refine h.congr' ?_
  filter_upwards [hFa] with τ hτ
  rw [count_integral_tsum (integrable_count_iff.mp hτ), (hFsum τ).tsum_eq]

open private generated_adjoint_mem from QG.Scalar.Measurements.Area.Resolvent.AreaScalarDualWindow

/-- The ordinary scalar primal supremum over the original double commutant,
on the normalized vacuum and reached Weyl columns. -/
def areaMonopoleFockPrimalSupremum (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (s : ℝ) : ℝ :=
  let v := x.F.D (frameRep (u : AreaMonopoleOneBody B t)) x.F.o
  sSup ((fun X => areaColumnTrial s v v x.F.o X) '' generated (areaMonopoleOrdinaryWeyls B t))

/-- The reverse dual inequality and the upper bound coincide on the original
ordinary scalar supremum. -/
theorem areaMonopoleFockPrimalSupremum_eq (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) {s : ℝ} (hs : 0 < s) :
    let v := x.F.D (frameRep (u : AreaMonopoleOneBody B t)) x.F.o
    let Y := areaMonopoleFockDualTrial B t u s
    areaMonopoleFockPrimalSupremum B t u s = ‖v - Y x.F.o‖^2 + s⁻¹ * ‖Y.adjoint v‖^2 := by
  intro v Y
  let S := (fun X => areaColumnTrial s v v x.F.o X) '' generated (areaMonopoleOrdinaryWeyls B t)
  let d := ‖v - Y x.F.o‖^2 + s⁻¹ * ‖Y.adjoint v‖^2
  have hupper : ∀ q ∈ S, q ≤ d := by
    rintro q ⟨X, hX, rfl⟩
    have hcomm := areaMonopoleFockDualTrial_mem B t u s _ (generated_adjoint_mem hX)
    exact areaColumnTrial_dual_le hs v v x.F.o X Y hcomm.star_left
  have ht (τ : ℝ) : areaColumnTrial s v v x.F.o (areaMonopoleFockPrimalTrial B t u s τ) ∈ S :=
    ⟨_, areaMonopoleFockPrimalTrial_mem B t u s τ, rfl⟩
  change sSup S = d
  exact (csSup_le ⟨_, ht 1⟩ hupper).antisymm
    (le_of_tendsto' (areaMonopoleFockPrimalTrial_tendsto B t u hs)
      (fun τ => le_csSup ⟨d, hupper⟩ (ht τ)))

/-- Exact coherent occupation sum for the original ordinary scalar primal
supremum. -/
theorem areaMonopoleFockPrimalSupremum_hasSum (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : ℕ => areaMonopoleFockSpectralMass B t n u *
      ∫ p : Fin n → ℝ, areaMonopoleFockSpectralDensity B t (u : AreaMonopoleOneBody B t) p *
        areaMonopoleFockResolventMultiplier s (areaMonopoleFockFrequency p)
        ∂areaMonopoleFockFrequencyMeasure c n)
      (areaMonopoleFockPrimalSupremum B t u s) := by
  rw [areaMonopoleFockPrimalSupremum_eq B t u hs]
  exact areaMonopoleFockDualValue_hasSum B t u hs

end QG.Scalar.Laboratory
