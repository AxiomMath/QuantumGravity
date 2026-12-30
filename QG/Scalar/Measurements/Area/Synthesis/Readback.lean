import QG.Scalar.Measurements.Area.Synthesis.Generating
import QG.Scalar.Measurements.Area.Synthesis.Monomials

/-! Recover the occupation readback from the ordinary white coherent
generating function, using almost-everywhere series only at a countable
set of scalar arguments. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition
open scoped Topology

namespace QG.Scalar.Measurements.Area.Synthesis

private def degreeEquiv : ℕ × ℕ ≃ Σ n : ℕ, Fin (n/2+1) where
  toFun p := ⟨2*p.1+p.2, ⟨p.1, by omega⟩⟩
  invFun p := (p.2, p.1-2*p.2)
  left_inv p := by cases p; simp
  right_inv p := by
    obtain ⟨n, ⟨j, hj⟩⟩ := p
    have he : 2*j+(n-2*j) = n := by omega
    exact Sigma.ext he ((Fin.heq_ext_iff (congrArg (fun m => m/2+1) he)).2 rfl)

private theorem wickOccupation_hasSum (r : ℝ) (q g z : ℂ) :
    HasSum (fun n : ℕ => z^n * ∑ j ∈ Finset.range (n/2+1),
      wickOccupationCoefficient r q n j * g^(n-2*j))
      (Complex.exp (z * r * g - (z*r)^2 * q/2)) := by
  let a := -(z*r)^2 * q/2
  let d := z * r * g
  let aTerm (j : ℕ) := a^j / j.factorial
  let dTerm (k : ℕ) := d^k / k.factorial
  have ha : HasSum aTerm (Complex.exp a) := by
    simpa only [← Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp a
  have hd : HasSum dTerm (Complex.exp d) := by
    simpa only [← Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp d
  have hNorm (w : ℂ) : Summable (fun k : ℕ => ‖w^k / (k.factorial : ℂ)‖) := by
    simpa only [norm_div, norm_pow, Complex.norm_natCast] using Real.summable_pow_div_factorial ‖w‖
  have hProd := ha.mul hd (summable_mul_of_summable_norm (hNorm a) (hNorm d))
  have hs := (degreeEquiv.symm.hasSum_iff.mpr hProd).sigma
    (g := fun n => ∑ j : Fin (n/2+1), aTerm j * dTerm (n-2*j)) (fun _ => hasSum_fintype _)
  rw [← Complex.exp_add] at hs
  convert hs using 1
  · funext n
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => aTerm j * dTerm (n-2*j)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have he : n = 2*j+(n-2*j) := by
      have hj' := Finset.mem_range.mp hj
      omega
    rw [wickOccupationCoefficient]
    dsimp only [aTerm, dTerm, a, d]
    conv_lhs => congr; rw [he, pow_add, pow_mul]
    rw [show ((r : ℂ)^n) = ((r : ℂ)^2)^j * (r : ℂ)^(n-2*j) by
      rw [← pow_mul, ← pow_add, ← he]]
    rw [show -(z*(r:ℂ))^2 * q/2 = (z^2*(r:ℂ)^2)*(-q/2) by ring,
      mul_pow, mul_pow, mul_pow, mul_pow]
    ring
  · congr 1
    dsimp [a, d]
    ring

private theorem powerSeries_coeff_of_seq {a d : ℕ → ℂ} {z : ℕ → ℂ}
    (hz : Tendsto z atTop (𝓝[≠] 0))
    (ha : ∀ w : ℂ, Summable (fun n => w^n * a n))
    (hd : ∀ w : ℂ, Summable (fun n => w^n * d n))
    (hEq : ∀ k, (∑' n, (z k)^n * a n) = ∑' n, (z k)^n * d n) (n : ℕ) : a n = d n := by
  let A := FormalMultilinearSeries.ofScalars ℂ a
  let D := FormalMultilinearSeries.ofScalars ℂ d
  let f (w : ℂ) := ∑' n, w^n * a n
  let g (w : ℂ) := ∑' n, w^n * d n
  have haCoeff (k : ℕ) : A.coeff k = a k := by
    change FormalMultilinearSeries.ofScalars ℂ a k (fun _ => 1) = _
    rw [FormalMultilinearSeries.ofScalars_apply_eq]
    simp only [one_pow, smul_eq_mul, mul_one]
  have hdCoeff (k : ℕ) : D.coeff k = d k := by
    change FormalMultilinearSeries.ofScalars ℂ d k (fun _ => 1) = _
    rw [FormalMultilinearSeries.ofScalars_apply_eq]
    simp only [one_pow, smul_eq_mul, mul_one]
  have ha' : HasFPowerSeriesAt f A 0 := by
    rw [hasFPowerSeriesAt_iff]
    exact Eventually.of_forall (fun w => by
      simpa only [haCoeff, zero_add, smul_eq_mul] using (ha w).hasSum)
  have hd' : HasFPowerSeriesAt g D 0 := by
    rw [hasFPowerSeriesAt_iff]
    exact Eventually.of_forall (fun w => by
      simpa only [hdCoeff, zero_add, smul_eq_mul] using (hd w).hasSum)
  have hf : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f w = g w := by
    apply hz.frequently
    exact (Frequently.of_forall hEq)
  have hfg := (ha'.analyticAt.frequently_eq_iff_eventually_eq hd'.analyticAt).mp hf
  have he := (ha'.congr hfg).eq_formalMultilinearSeries hd'
  rw [← haCoeff, ← hdCoeff, he]

variable {K : Hilbert} {h : ℝ}

private theorem gaussian_occupation_hasSum (F : Fock K h) (S : Sectors K) (b : WhiteBasis)
    {f : Amp} (hf : Amplitude f) (w : ℂ) : ∀ᵐ x ∂Gaussian.law,
      HasSum (fun j : ℕ => w^j * S.gaussian b (F.number.P {(j : ℝ)} (F.expVec f)) x)
        (S.gaussian b (F.expVec (w • f)) x) := by
  let v (j : ℕ) := S.gaussian b (F.number.P {(j : ℝ)} (F.expVec f))
  have hNorm : Summable (fun j => ‖w^j • v j‖) := by
    simpa only [v, norm_smul, (S.gaussian b).norm_map] using (occupation_hasSum F hf w).2
  have hSum : HasSum (fun j => w^j • v j) (S.gaussian b (F.expVec (w • f))) := by
    refine ((occupation_hasSum F hf w).1.map (S.gaussian b).toLinearEquiv.toLinearMap
      (S.gaussian b).continuous).congr_fun fun j => ?_
    exact ((S.gaussian b).map_smul (w^j) (F.number.P {(j : ℝ)} (F.expVec f))).symm
  have hN := tsum_enorm_ne_top_iff_summable_norm.mpr hNorm
  rw [← hSum.tsum_eq]
  filter_upwards [Lp.hasSum_coeFn_tsum hN,
    ae_all_iff.mpr fun j : ℕ => Lp.coeFn_smul (w^j) (v j)] with x hx he
  exact hx.congr_fun fun j => (he j).symm

private theorem ae_wickOccupation (r : ℝ) (q : ℂ) (g : (ℕ → ℝ) → ℂ)
    (hg : ∀ k : ℕ, MemLp (fun x => g x ^ k) 2 Gaussian.law) (n : ℕ) :
    ∀ᵐ x ∂Gaussian.law,
      (∑ j ∈ Finset.range (n/2+1), wickOccupationCoefficient r q n j •
        sqRep Gaussian.law (fun y => g y ^ (n-2*j)) : Lp ℂ 2 Gaussian.law) x =
        ∑ j ∈ Finset.range (n/2+1), wickOccupationCoefficient r q n j * g x^(n-2*j) := by
  filter_upwards [
    Lp.coeFn_fun_finsetSum (Finset.range (n/2+1)) (fun j =>
      wickOccupationCoefficient r q n j • sqRep Gaussian.law (fun x => g x ^ (n-2*j))),
    ae_all_iff.mpr (fun j : ℕ => (Lp.coeFn_smul (wickOccupationCoefficient r q n j)
      (sqRep Gaussian.law (fun x => g x ^ (n-2*j)))).trans
        ((sqCoe (hg (n-2*j))).const_smul _))] with x hFin hTerm
  simp only [hFin, hTerm, Pi.smul_apply, smul_eq_mul]

/-- The exact white Wick-power identity follows from the ordinary white
generating function along the sequence `1/(k+1)`. The coefficient
comparison uses the original number projections on the Fock carrier. -/
theorem occupation_white_readback_of_generating (F : Fock K h) (S : Sectors K) (b : WhiteBasis)
    {f : Amp} (hf : Amplitude f) (r : ℝ) (q : ℂ) (g : (ℕ → ℝ) → ℂ)
    (hg : ∀ k : ℕ, MemLp (fun x => g x ^ k) 2 Gaussian.law)
    (hExp : ∀ k : ℕ, let z : ℂ := 1 / ((k : ℂ)+1)
      ∀ᵐ x ∂Gaussian.law, S.gaussian b (F.expVec (z • f)) x =
        Complex.exp (z * r * g x - (z*r)^2 * q/2)) (n : ℕ) :
    S.gaussian b (F.number.P {(n : ℝ)} (F.expVec f)) =
      ∑ j ∈ Finset.range (n/2+1), wickOccupationCoefficient r q n j •
        sqRep Gaussian.law (fun x => g x ^ (n-2*j)) := by
  let v (j : ℕ) := S.gaussian b (F.number.P {(j : ℝ)} (F.expVec f))
  let z (k : ℕ) : ℂ := 1 / ((k : ℂ)+1)
  have hz : Tendsto z atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun k => by
      have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
      exact one_div_ne_zero hk⟩
  have hNorm (w : ℂ) : Summable (fun j => ‖w^j • v j‖) := by
    simpa only [v, norm_smul, (S.gaussian b).norm_map] using (occupation_hasSum F hf w).2
  have hPointNorm : ∀ᵐ x ∂Gaussian.law, ∀ k : ℕ,
      Summable (fun j => ‖((k : ℂ)+1)^j * v j x‖) := by
    apply ae_all_iff.mpr
    intro k
    let w : ℂ := (k : ℂ)+1
    have hs := tsum_enorm_ne_top_iff_summable_norm.mpr (hNorm w)
    have ha := summable_norm_of_tsum_eLpNorm_ne_top (μ := Gaussian.law) (p := 2)
      (f := fun j => w^j • v j) (by norm_num) (by simpa only [Lp.enorm_def] using hs)
    filter_upwards [ha, ae_all_iff.mpr fun j : ℕ => Lp.coeFn_smul (w^j) (v j)] with x hx hEq
    simpa only [hEq, Pi.smul_apply, smul_eq_mul] using hx
  change v n = _
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun k => gaussian_occupation_hasSum F S b hf (z k)),
    ae_all_iff.mpr hExp, hPointNorm, ae_wickOccupation r q g hg n] with x hValues hExp' hAbs hFin
  rw [hFin]
  let d (i : ℕ) := ∑ j ∈ Finset.range (i/2+1), wickOccupationCoefficient r q i j * g x^(i-2*j)
  change v n x = d n
  apply powerSeries_coeff_of_seq hz _ (fun w => (wickOccupation_hasSum r q (g x) w).summable) _ n
  · intro w
    obtain ⟨k, hk⟩ := exists_nat_ge ‖w‖
    apply Summable.of_norm
    refine (hAbs k).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    simp only [norm_mul, norm_pow]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (k : ℝ)+1)] using
        (hk.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)))
  · intro k
    exact ((hValues k).tsum_eq.trans (hExp' k)).trans
      (wickOccupation_hasSum r q (g x) (z k)).tsum_eq.symm

/-- White generating reads on a real sequence determine the white coherent
column at every complex scalar on the same ordinary line. -/
theorem gaussian_expVec_of_white_generating (F : Fock K h) (S : Sectors K) (b : WhiteBasis)
    {f : Amp} (hf : Amplitude f) (r : ℝ) (q : ℂ) (g : (ℕ → ℝ) → ℂ)
    (hg : ∀ k : ℕ, MemLp (fun x => g x ^ k) 2 Gaussian.law)
    (hExp : ∀ k : ℕ, let z : ℂ := 1 / ((k : ℂ)+1)
      ∀ᵐ x ∂Gaussian.law, S.gaussian b (F.expVec (z • f)) x =
        Complex.exp (z * r * g x - (z*r)^2 * q/2)) (z : ℂ) :
    ∀ᵐ x ∂Gaussian.law, S.gaussian b (F.expVec (z • f)) x =
      Complex.exp (z * r * g x - (z*r)^2 * q/2) := by
  have hCoe (n : ℕ) : ∀ᵐ x ∂Gaussian.law,
      S.gaussian b (F.number.P {(n : ℝ)} (F.expVec f)) x =
        ∑ j ∈ Finset.range (n/2+1), wickOccupationCoefficient r q n j * g x^(n-2*j) := by
    rw [occupation_white_readback_of_generating F S b hf r q g hg hExp n]
    exact ae_wickOccupation r q g hg n
  filter_upwards [gaussian_occupation_hasSum F S b hf z, ae_all_iff.mpr hCoe] with x hx he
  exact (hx.congr_fun fun n => by rw [he n]).unique (wickOccupation_hasSum r q (g x) z)

end QG.Scalar.Measurements.Area.Synthesis
