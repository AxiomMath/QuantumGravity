import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualNorms

/-! The exact ordinary scalar dual value on the physical Fock carrier. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open scoped BigOperators ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private dualFourier dualFourier_continuous dualFourier_norm_le ordinary_occupation_integral_norms
  from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualNorms
open private measure_ac_volume from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita
open private half_on_real from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockComplement
open private lp_sq from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGraphCore
open private D_neg D from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPairedDensity
open private weylSpan_mem_generated from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockGraphCore

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- Ordinary scalar log-modular resolvent multiplier. -/
def areaMonopoleFockResolventMultiplier (s q : ℝ) : ℝ :=
  (1 + s * Real.exp (-q))⁻¹

private theorem multiplier_bounds {s : ℝ} (hs : 0 < s) (q : ℝ) :
    0 ≤ areaMonopoleFockResolventMultiplier s q ∧ areaMonopoleFockResolventMultiplier s q ≤ 1 := by
  unfold areaMonopoleFockResolventMultiplier
  have ha := (mul_pos hs (Real.exp_pos (-q))).le
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩

private theorem multiplier_continuous {s : ℝ} (hs : 0 < s) :
    Continuous (areaMonopoleFockResolventMultiplier s) := by
  unfold areaMonopoleFockResolventMultiplier
  exact (show Continuous (fun q : ℝ => 1 + s * Real.exp (-q)) from by fun_prop).inv₀
    (fun q => (show 0 < 1 + s * Real.exp (-q) by positivity).ne')

private theorem kernel_sq {s : ℝ} (hs : 0 < s) (q : ℝ) :
    Real.exp (-q) * ‖dualFourier (areaScalarDualKernel s) q‖ ^ 2 =
      (1 - areaMonopoleFockResolventMultiplier s q) ^ 2 := by
  have h := congrArg (fun z : ℂ => ‖z‖ ^ 2) (areaScalarDualKernel_resolvent hs q)
  have he : Real.exp (-q / 2) ^ 2 = Real.exp (-q) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simpa only [dualFourier, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, he,
    areaMonopoleFockResolventMultiplier] using h

private theorem dual_quadratic {s : ℝ} (hs : 0 < s) (q : ℝ) :
    areaMonopoleFockResolventMultiplier s q ^ 2 +
        s⁻¹ * ‖dualFourier (areaScalarDualKernel s) q‖ ^ 2 =
      areaMonopoleFockResolventMultiplier s q := by
  have he : Real.exp q * (1 - areaMonopoleFockResolventMultiplier s q) ^ 2 =
      ‖dualFourier (areaScalarDualKernel s) q‖ ^ 2 := by
    rw [← kernel_sq hs, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have h := areaScalarDualKernel_quadratic hs q
  dsimp only at h
  rw [areaScalarDualKernel_resolvent hs, Complex.ofReal_re, sub_sub_cancel] at h
  change areaMonopoleFockResolventMultiplier s q ^ 2 +
    s⁻¹ * Real.exp q * (1 - areaMonopoleFockResolventMultiplier s q) ^ 2 = _ at h
  rwa [mul_assoc, he] at h

private theorem density_half (B : FlatInverse e H I) (t : ℝ) (n : ℕ)
    (u : areaMonopolePhysicalLogitRealSpan B t) :
    areaMonopoleFockSpectralDensity B t (areaMonopolePhysicalLogitModularConj B t u) =ᵐ[
      areaMonopoleFockFrequencyMeasure c n] fun p =>
      Real.exp (-areaMonopoleFockFrequency p) * areaMonopoleFockSpectralDensity B t u p := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  let J := areaMonopolePhysicalLogitModularConj B t
  have he := (measure_ac_volume c).ae_eq ((areaMonopolePhysicalLogitMulGraph_mem_iff B t _ _ _).mp
    (half_on_real B t u))
  have hprod : ∀ᵐ p : Fin n → ℝ ∂areaMonopoleFockFrequencyMeasure c n, ∀ j,
      U.symm (J u) (p j) = (areaMonopoleLogitHalf (p j) : ℂ) * U.symm u (p j) :=
    ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => areaMonopoleLogitMeasure c) j).ae he
  filter_upwards [hprod] with p hp
  change (∏ j, ‖U.symm (J u) (p j)‖ ^ 2) =
    Real.exp (-areaMonopoleFockFrequency p) * (∏ j, ‖U.symm u (p j)‖ ^ 2)
  simp only [hp, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, areaMonopoleLogitHalf_sq,
    areaMonopoleLogitDelta, Finset.prod_mul_distrib]
  rw [← Real.exp_sum, Finset.sum_neg_distrib, areaMonopoleFockFrequency]

private theorem spectralDensity_integral (B : FlatInverse e H I) (t : ℝ) (n : ℕ)
    (a : AreaMonopoleOneBody B t) :
    (∫ p, areaMonopoleFockSpectralDensity B t a p ∂areaMonopoleFockFrequencyMeasure c n) =
      (‖a‖ ^ 2)^n := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  have hpi := integral_fintype_prod_eq_pow (ι := Fin n) (μ := areaMonopoleLogitMeasure c)
    (fun p => ‖U.symm a p‖ ^ 2)
  rw [Fintype.card_fin] at hpi
  have h := lp_sq (Lp.memLp (U.symm a))
  rw [Lp.toLp_coeFn, U.symm.norm_map] at h
  exact hpi.trans (congrArg (fun q : ℝ => q ^ n) h.symm)

private theorem coherentDensity_self (B : FlatInverse e H I) (t : ℝ) {n : ℕ}
    (a : AreaMonopoleOneBody B t) (p : Fin n → ℝ) :
    areaMonopoleFockCoherentDensity B t a a p = (areaMonopoleFockSpectralDensity B t a p : ℂ) := by
  rw [areaMonopoleFockCoherentDensity, areaMonopoleFockSpectralDensity, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]

private theorem weyl_column_scale (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) :
    D B t u x.F.o = (Real.exp (-‖(u : AreaMonopoleOneBody B t)‖ ^ 2 / 2) : ℂ) •
      (areaMonopoleFockExp B t u : x.H.E) := by
  let a : AreaMonopoleOneBody B t := u
  let f := frameRep a
  have hu := areaMonopoleFockAmp_valid B t a
  have hC : Complex.exp (-pairAmp f f / 2) = (Real.exp (-‖a‖ ^ 2 / 2) : ℂ) := by
    rw [← ampLp_inner hu hu, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      frameRep_ext (frameRep_ampLp hu)]
    change Complex.exp (-((‖a‖ : ℝ) : ℂ) ^ 2 / 2) = _
    push_cast
    rfl
  exact (areaMonopoleFockWeyl_columns B t u).1.trans (by rw [hC])

private theorem kernel_sq_continuous (s : ℝ) :
    Continuous (fun q => ‖dualFourier (areaScalarDualKernel s) q‖ ^ 2) :=
  (dualFourier_continuous (areaScalarDualKernel_integrable s)).norm.pow 2

private theorem kernel_sq_bound (s q : ℝ) :
    ‖‖dualFourier (areaScalarDualKernel s) q‖ ^ 2‖ ≤ (Real.sqrt s / 2) ^ 2 := by
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (dualFourier_norm_le (areaScalarDualKernel s) q).trans_eq (areaScalarDualKernel_integral_norm s)

set_option maxHeartbeats 1000000 in
private theorem dual_value_occupation (B : FlatInverse e H I) (t : ℝ) (n : ℕ)
    (u : areaMonopolePhysicalLogitRealSpan B t) {s : ℝ} (hs : 0 < s) :
    let v := D B t u x.F.o
    let Y := areaMonopoleFockDualTrial B t u s
    let P := x.F.number.P ({(n : ℝ)} : Set ℝ)
    let ν := areaMonopoleFockFrequencyMeasure c n
    let ω := areaMonopoleFockFrequency (n := n)
    let ρ := areaMonopoleFockSpectralDensity B t (u : AreaMonopoleOneBody B t)
    let M := areaMonopoleFockSpectralMass B t n u
    ‖P (v - Y x.F.o)‖ ^ 2 + s⁻¹ * ‖P (Y.adjoint x.F.o)‖ ^ 2 =
      M * (∫ p, ρ p * areaMonopoleFockResolventMultiplier s (ω p) ∂ν) := by
  intro v Y P ν ω ρ M
  let a : AreaMonopoleOneBody B t := u
  let C := Real.exp (-‖a‖ ^ 2 / 2)
  let R (p : Fin n → ℝ) := areaMonopoleFockResolventMultiplier s (ω p)
  let S (p : Fin n → ℝ) := ‖dualFourier (areaScalarDualKernel s) (ω p)‖ ^ 2
  have hC : C ^ 2 = Real.exp (-‖a‖ ^ 2) := by
    dsimp [C]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hM : (M : ℂ) = (C : ℂ)^2 / n.factorial := by
    change ((Real.exp (-‖a‖ ^ 2) / n.factorial : ℝ) : ℂ) = _
    rw [← hC]
    push_cast
    rfl
  have hv : P v = (C : ℂ) • areaMonopoleFockOccupation B t n a := by
    change P (D B t u x.F.o) = _
    rw [weyl_column_scale, map_smul]
    rfl
  have hvv : ‖P v‖ ^ 2 = M * (∫ p, ρ p ∂ν) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hv, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      areaMonopoleFockOccupation_inner]
    have ha : ⟪a, a⟫_ℂ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) a)
    rw [ha]
    rw [show (∫ p, ρ p ∂ν) = (‖a‖ ^ 2)^n from spectralDensity_integral B t n a]
    have he : (C : ℂ) * ((C : ℂ) * ((↑(‖a‖ ^ 2) : ℂ)^n / n.factorial)) =
      ((M * (‖a‖ ^ 2)^n : ℝ) : ℂ) := by simp only [Complex.ofReal_mul, Complex.ofReal_pow, hM]; ring
    rw [he]
    rfl
  have hvy : ⟪P v,P (Y x.F.o)⟫_ℂ = ((M * ∫ p, ρ p * (1 - R p) ∂ν : ℝ) : ℂ) := by
    have h := (areaMonopoleFockDualTrial_fourier B t n u a hs).1
    change ⟪areaMonopoleFockOccupation B t n a, P (Y x.F.o)⟫_ℂ =
      (C : ℂ) / n.factorial * (∫ p, areaMonopoleFockCoherentDensity B t a a p *
        ((1 - R p : ℝ) : ℂ) ∂ν) at h
    rw [hv, inner_smul_left, Complex.conj_ofReal, h]
    simp_rw [coherentDensity_self]
    change (C : ℂ) * ((C : ℂ) / n.factorial *
      (∫ p, (ρ p : ℂ) * ((1 - R p : ℝ) : ℂ) ∂ν)) = _
    simp_rw [← show ∀ p, ((ρ p * (1 - R p) : ℝ) : ℂ) = (ρ p : ℂ) * ((1 - R p : ℝ) : ℂ) from
      fun p => Complex.ofReal_mul _ _, integral_complex_ofReal]
    rw [Complex.ofReal_mul, hM]
    ring
  obtain ⟨hy, hy'⟩ := ordinary_occupation_integral_norms B t n u s
  have hy₁ : ‖P (Y x.F.o)‖ ^ 2 = M * (∫ p, ρ p * (1 - R p)^2 ∂ν) := by
    change ‖P (Y x.F.o)‖ ^ 2 = _ at hy
    rw [hy]
    congr 1
    apply integral_congr_ae
    filter_upwards [density_half B t n u] with p hp
    change _ * S p = ρ p * (1 - R p)^2
    rw [hp]
    change ((Real.exp (-(ω p)) * ρ p) * S p) = _
    rw [mul_comm (Real.exp (-(ω p))), mul_assoc, show Real.exp (-(ω p)) * S p = (1 - R p)^2
      from kernel_sq hs (ω p)]
  have hy₂ : ‖P (Y.adjoint x.F.o)‖ ^ 2 = M * ∫ p, ρ p * S p ∂ν := hy'
  have hρ : Integrable ρ ν := areaMonopoleFockSpectralDensity_integrable B t n a
  have hcR : Continuous R := (multiplier_continuous hs).comp (by
    unfold ω areaMonopoleFockFrequency
    fun_prop)
  have hR (p : Fin n → ℝ) : ‖1 - R p‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (multiplier_bounds hs _).2)]
    exact sub_le_self _ (multiplier_bounds hs _).1
  have hi₁ : Integrable (fun p => ρ p * (1 - R p)) ν :=
    hρ.mul_bdd (continuous_const.sub hcR).aestronglyMeasurable (ae_of_all _ hR)
  have hi₂ : Integrable (fun p => ρ p * (1 - R p)^2) ν :=
    hρ.mul_bdd ((continuous_const.sub hcR).pow 2).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hR p))
  have hi₃ : Integrable (fun p => ρ p * S p) ν :=
    hρ.mul_bdd ((kernel_sq_continuous s).comp (by unfold ω areaMonopoleFockFrequency; fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun p => kernel_sq_bound s (ω p))
  rw [map_sub, norm_sub_sq (𝕜 := ℂ), hvv, hvy, hy₁, hy₂]
  change M * (∫ p, ρ p ∂ν) - 2 * (M * ∫ p, ρ p * (1 - R p) ∂ν) +
    M * (∫ p, ρ p * (1 - R p)^2 ∂ν) + s⁻¹ * (M * ∫ p, ρ p * S p ∂ν) = _
  calc
    _ = M * ((∫ p, ρ p ∂ν) - (2 * ∫ p, ρ p * (1 - R p) ∂ν) +
      (∫ p, ρ p * (1 - R p)^2 ∂ν) + s⁻¹ * (∫ p, ρ p * S p ∂ν)) := by ring
    _ = _ := by
      have hI₁ := integral_sub hρ (hi₁.const_mul 2)
      have hI₂ := integral_add (hρ.sub (hi₁.const_mul 2)) hi₂
      have hI₃ := integral_add ((hρ.sub (hi₁.const_mul 2)).add hi₂) (hi₃.const_mul s⁻¹)
      simp only [Pi.sub_apply, Pi.add_apply] at hI₁ hI₂ hI₃
      rw [← integral_const_mul 2, ← hI₁, ← hI₂, ← integral_const_mul s⁻¹, ← hI₃]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      change ρ p - 2 * (ρ p * (1 - R p)) + ρ p * (1 - R p)^2 + s⁻¹ * (ρ p * S p) = _
      calc
        _ = ρ p * (R p^2 + s⁻¹ * S p) := by ring
        _ = _ := by rw [dual_quadratic hs (ω p)]

private theorem number_parseval (v : x.H.E) :
    HasSum (fun n : ℕ => ‖x.F.number.P ({(n : ℝ)} : Set ℝ) v‖ ^ 2) (‖v‖ ^ 2) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  refine ((x.F.inner v v).map Complex.reCLM Complex.reCLM.continuous).congr_fun fun n => ?_
  let P := x.F.number.P ({(n : ℝ)} : Set ℝ)
  change ‖P v‖ ^ 2 = (sectorInner (x.F.wave n v) (x.F.wave n v)).re
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← (x.F.inner (P v) (P v)).tsum_eq]
  have he (m : ℕ) : x.F.wave m (P v) =ᵐ[volume] if m = n then x.F.wave m v else 0 := by
    filter_upwards [x.F.count ({(n : ℝ)} : Set ℝ) (measurableSet_singleton _) m v] with p hp
    rw [hp, Set.mem_singleton_iff, Nat.cast_inj]
    by_cases h : m = n <;> simp [h]
  rw [tsum_eq_single n]
  · rw [sectorInner_congr (he n) (he n), ite_eq_left rfl]
    rfl
  · intro m hm
    rw [sectorInner_congr (he m) (he m), ite_eq_right hm]
    simp [sectorInner]

private theorem dual_adjoint_weyl_norm (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (s : ℝ) :
    let Y := areaMonopoleFockDualTrial B t u s
    ‖Y.adjoint (D B t u x.F.o)‖ = ‖Y.adjoint x.F.o‖ := by
  intro Y
  let U := unitaryOp (D B t u)
  have hU : star U ∈ generated (areaMonopoleOrdinaryWeyls B t) := by
    change (unitaryOp (D B t u)).adjoint ∈ _
    rw [show (unitaryOp (D B t u)).adjoint = unitaryOp (D B t u).symm from (D B t u).adjoint_eq_symm, D_neg]
    exact weylSpan_mem_generated B t (Submodule.subset_span ⟨-u, rfl⟩)
  have hc : Commute Y (star U) := areaMonopoleFockDualTrial_mem B t u s _ hU
  have hd : Commute (star Y) U := hc.star_left
  change ‖(star Y) (U x.F.o)‖ = _
  rw [show (star Y) (U x.F.o) = U ((star Y) x.F.o) from DFunLike.congr_fun hd.eq x.F.o]
  exact (D B t u).norm_map _

/-- Exact ordinary dual cost on the physical normalized scalar Weyl column.
The sum uses every particle occupation with its original covariance
measure, coherent normalization, and factorial. -/
theorem areaMonopoleFockDualValue_hasSum (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) {s : ℝ} (hs : 0 < s) :
    let v := x.F.D (frameRep (u : AreaMonopoleOneBody B t)) x.F.o
    let Y := areaMonopoleFockDualTrial B t u s
    HasSum (fun n : ℕ => areaMonopoleFockSpectralMass B t n u *
      ∫ p : Fin n → ℝ, areaMonopoleFockSpectralDensity B t (u : AreaMonopoleOneBody B t) p *
        areaMonopoleFockResolventMultiplier s (areaMonopoleFockFrequency p)
        ∂areaMonopoleFockFrequencyMeasure c n)
      (‖v - Y x.F.o‖^2 + s⁻¹ * ‖Y.adjoint v‖^2) := by
  intro v Y
  have he : ‖Y.adjoint v‖ = ‖Y.adjoint x.F.o‖ := dual_adjoint_weyl_norm B t u s
  rw [he]
  exact ((number_parseval (v - Y x.F.o)).add ((number_parseval (Y.adjoint x.F.o)).mul_left s⁻¹)).congr_fun
    (fun n => (dual_value_occupation B t n u hs).symm)

end QG.Scalar.Laboratory
