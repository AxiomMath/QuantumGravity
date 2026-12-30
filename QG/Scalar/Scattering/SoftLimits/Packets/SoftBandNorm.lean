import QG.Scalar.Scattering.Radial.FockRadialAssembly
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Cartesian norm convergence on compact momentum bands away from zero legs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

/-- Uniform domination gives square integrability on a compact separated
band. Almost everywhere convergence there then gives Cartesian norm convergence. -/
theorem softBand_norm (c : Constants) {m : ℕ} {P : Set (Shell m)}
    (hP : IsCompact P) {δ : ℝ} (hδ : 0 < δ)
    (hleg : ∀ k ∈ P, ∀ j, δ ≤ ‖k j‖) {w : ℕ → Sector m}
    (hmeas : ∀ᶠ n in atTop, ∀ i, Measurable (fun k => w n k i)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ n in atTop, ∀ k ∈ P, ∀ i, ‖w n k i‖ ≤ C) :
    (∀ᶠ n in atTop, ∀ i, MemLp (fun k => cartesian c (P.indicator (w n)) k i) 2 volume) ∧
    ((∀ᵐ k ∂(volume.restrict P), ∀ i, Tendsto (fun n => w n k i) atTop (𝓝 0)) →
      Tendsto (fun n => normSector (cartesian c (P.indicator (w n)))) atTop (𝓝 0)) := by
  let P' := (fun k : Shell m => c.hbar • k) ⁻¹' P
  let f (n : ℕ) := cartesian c (P.indicator (w n))
  have hP' : IsCompact P' := by
    let e : Shell m ≃ₜ Shell m := Homeomorph.smulOfNeZero c.hbar c.quantum.ne'
    change IsCompact (e ⁻¹' P)
    rw [← e.image_symm]
    exact hP.image e.symm.continuous
  let J := Real.sqrt ((2 * Real.pi) ^ 3 * 2 * δ / c.hbar ^ 3)
  have hJ : 0 < J := Real.sqrt_pos.2 (by positivity [Real.pi_pos, c.quantum])
  have hJac (k : Shell m) (hk : k ∈ P') : J ^ m ≤ jac c (c.hbar • k) := by
    calc
      J ^ m = ∏ _j : Fin m, J := by simp
      _ ≤ _ := by
        unfold jac
        refine Finset.prod_le_prod₀ (fun _ _ => hJ.le) fun j _ => ?_
        apply Real.sqrt_le_sqrt
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hleg (c.hbar • k) hk j) (by positivity [Real.pi_pos])) (by positivity [c.quantum])
  let K := C / J ^ m
  let D : Shell m → ℝ := P'.indicator (fun _ => K ^ 2)
  have hD : Integrable D (volume : Measure (Shell m)) :=
    (integrableOn_const hP'.measure_lt_top.ne).integrable_indicator hP'.measurableSet
  have hzero (n : ℕ) (k : Shell m) (hk : k ∉ P') (i : Spins m) : f n k i = 0 := by
    simp [f, cartesian, indicator_of_notMem (show c.hbar • k ∉ P from hk)]
  have hfMeas : ∀ᶠ n in atTop, ∀ i, Measurable (fun k => f n k i) := by
    have hs : Measurable (fun k : Shell m => c.hbar • k) := measurable_const_smul _
    have hj : Measurable (fun p : Shell m => (jac c p : ℂ)) := by unfold jac; fun_prop
    filter_upwards [hmeas] with n hn i
    have hi : Measurable (fun k => P.indicator (w n) k i) := by
      have heq : (fun k => P.indicator (w n) k i) = P.indicator (fun k => w n k i) := by
        funext k
        by_cases hk : k ∈ P <;> simp [hk]
      rw [heq]
      exact (hn i).indicator hP.measurableSet
    exact (hi.comp hs).div (hj.comp hs)
  have hfDom : ∀ᶠ n in atTop, ∀ k i, ‖f n k i‖ ^ 2 ≤ D k := by
    filter_upwards [hb] with n hn k i
    by_cases hk : k ∈ P'
    · rw [show D k = K ^ 2 from indicator_of_mem hk _]
      apply pow_le_pow_left₀ (norm_nonneg _)
      have hp := (pow_pos hJ m).trans_le (hJac k hk)
      change ‖P.indicator (w n) (c.hbar • k) i / (jac c (c.hbar • k) : ℂ)‖ ≤ K
      rw [indicator_of_mem (show c.hbar • k ∈ P from hk), norm_div, Complex.norm_real,
        Real.norm_of_nonneg hp.le]
      exact (div_le_div_of_nonneg_right (hn (c.hbar • k) hk i) hp.le).trans
        (div_le_div_of_nonneg_left hC (pow_pos hJ m) (hJac k hk))
    · rw [show D k = 0 from indicator_of_notMem hk _, hzero n k hk i, norm_zero]
      norm_num
  constructor
  · filter_upwards [hfMeas, hfDom] with n hm hn i
    apply (memLp_two_iff_integrable_sq_norm (hm i).aestronglyMeasurable).mpr
    refine hD.mono' ((hm i).norm.pow_const 2).aestronglyMeasurable (.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hn k i
  intro hlim
  have hfLim : ∀ᵐ k : Shell m ∂volume, ∀ i, Tendsto (fun n => f n k i) atTop (𝓝 0) := by
    have hscale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell m)) c.quantum.ne'
    filter_upwards [hscale.ae ((ae_restrict_iff' hP.measurableSet).mp hlim)] with k hk i
    by_cases hmem : c.hbar • k ∈ P
    · simpa only [f, cartesian, indicator_of_mem hmem, zero_div] using
        (hk hmem i).div_const (↑(jac c (c.hbar • k)) : ℂ)
    · have heq : (fun n => f n k i) = fun _ => 0 := funext fun n => hzero n k hmem i
      rw [heq]
      exact tendsto_const_nhds
  let g (n : ℕ) (k : Shell m) := ∑ i : Spins m, ‖f n k i‖ ^ 2
  have hDCT : Tendsto (fun n => ∫ k, g n k) atTop (𝓝 (∫ _ : Shell m, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun k => ∑ _i : Spins m, D k)
      ?_ ?_ (integrable_finsetSum _ fun (_ : Spins m) _ => hD) ?_
    · filter_upwards [hfMeas] with n hn
      exact (Finset.measurable_sum _ fun i _ => (hn i).norm.pow_const 2).aestronglyMeasurable
    · filter_upwards [hfDom] with n hn
      exact .of_forall fun k => by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Finset.sum_le_sum fun i _ => hn k i
    · filter_upwards [hfLim] with k hk
      simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ (fun i _ => (hk i).norm.pow 2)
  simp only [integral_zero] at hDCT
  simpa only [Function.comp_def, Real.sqrt_zero, normSector, sectorInner_diag_re, g, f] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hDCT

end QG.Scalar.Scattering
