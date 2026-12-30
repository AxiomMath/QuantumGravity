import QG.Scalar.Scattering.Radial.FockRadialAssembly
import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreIntegral

/-! A bounded multiplier on a compact observation band lifts an ordered pair to a Cartesian triple. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

private def softBandSnoc : Shell 2 × Space3 ≃ᵐ Shell 3 where
  toFun x := Fin.snoc x.1 x.2
  invFun k := (firstTwo k, k 2)
  left_inv x := by
    refine Prod.ext (funext fun i => ?_) ?_
    · fin_cases i <;> rfl
    · change (Fin.snoc x.1 x.2 : Shell 3) (Fin.last 2) = x.2
      exact Fin.snoc_last _ _
  right_inv k := by
    funext i
    fin_cases i <;> rfl
  measurable_toFun := measurable_shell_snoc 2
  measurable_invFun :=
    (measurable_pi_iff.mpr fun i => by
      fin_cases i
      · exact measurable_pi_apply 0
      · exact measurable_pi_apply 1).prodMk (measurable_pi_apply 2)

set_option maxHeartbeats 1000000 in
/-- The Cartesian lift of an ordered pair by a bounded measurable factor is
square integrable on a compact observation band separated from zero last momentum. -/
theorem softBand_lift (c : Constants) {P : Set (Shell 3)} (hP : IsCompact P)
    {δ : ℝ} (hδ : 0 < δ) (hleg : ∀ k ∈ P, δ ≤ ‖k 2‖) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {z : Sector 3}, (∀ j, Measurable (fun k => z k j)) →
      (∀ k ∈ P, ∀ j, ‖z k j‖ ≤ M) → ∀ {u : Sector 2}, Ordered (cartesian c u) →
        let f := cartesian c (P.indicator (fun k j => z k j * u (firstTwo k) (firstTwo j)))
        (∀ j, MemLp (fun k => f k j) 2 volume) ∧
          normSector f ≤ C * normSector (cartesian c u) := by
  let e := softBandSnoc
  let μ := (volume : Measure (Shell 2)).prod (volume : Measure Space3)
  have he : MeasurePreserving e μ volume := shell_snoc_volume_preserving 2
  let Q := (fun k : Shell 3 => c.hbar⁻¹ • k 2) '' P
  have hQ : IsCompact Q := hP.image ((continuous_const_smul c.hbar⁻¹).comp (continuous_apply 2))
  let L (q : Space3) := Real.sqrt ((2 * Real.pi)^3 * 2 * ‖q‖ / c.hbar^3)
  let J := Real.sqrt ((2 * Real.pi)^3 * 2 * δ / c.hbar^3)
  have hJ : 0 < J := Real.sqrt_pos.2 (by positivity [Real.pi_pos, c.quantum])
  let W : Space3 → ℝ := Q.indicator (fun _ => (M / J)^2)
  have hW : Integrable W volume :=
    (integrableOn_const hQ.measure_lt_top.ne).integrable_indicator hQ.measurableSet
  have hW₀ (q : Space3) : 0 ≤ W q := by
    by_cases hq : q ∈ Q <;> simp [W, hq, sq_nonneg]
  let N : ℝ := Fintype.card (Spins 3)
  let S := N * ∫ q, W q
  have hS : 0 ≤ S := mul_nonneg (Nat.cast_nonneg _) (integral_nonneg hW₀)
  refine ⟨Real.sqrt S, Real.sqrt_nonneg _, ?_⟩
  intro z hz hzbound u hu
  let g := cartesian c u
  let f := cartesian c (P.indicator (fun k j => z k j * u (firstTwo k) (firstTwo j)))
  let E := (fun x : Shell 2 × Space3 => c.hbar • e x) ⁻¹' P
  have hcoord : Measurable (fun x : Shell 2 × Space3 => c.hbar • e x) :=
    (measurable_const_smul _).comp e.measurable
  have hE : MeasurableSet E := hcoord hP.measurableSet
  let w (j : Spins 3) :=
    E.indicator (fun x : Shell 2 × Space3 => z (c.hbar • e x) j / (L (c.hbar • x.2) : ℂ))
  have hw (j : Spins 3) : Measurable (w j) := by
    have hLj : Measurable (fun x : Shell 2 × Space3 => (L (c.hbar • x.2) : ℂ)) := by
      unfold L
      fun_prop
    exact (((hz j).comp hcoord).div hLj).indicator hE
  have hsoft (x : Shell 2 × Space3) : (c.hbar • e x) 2 = c.hbar • x.2 := by
    change c.hbar • (Fin.snoc x.1 x.2 : Shell 3) (Fin.last 2) = _
    rw [Fin.snoc_last]
  have hfactor (x : Shell 2 × Space3) (j : Spins 3) :
      f (e x) j = w j x * g x.1 (firstTwo j) := by
    by_cases hx : x ∈ E
    · have hhard : firstTwo (c.hbar • e x) = c.hbar • x.1 := by
        funext i
        fin_cases i <;> rfl
      have hjac : jac c (c.hbar • e x) = jac c (c.hbar • x.1) * L (c.hbar • x.2) := by
        simp only [jac, Fin.prod_univ_three, Fin.prod_univ_two, L, hsoft,
          show (c.hbar • e x) 0 = (c.hbar • x.1) 0 from congrFun hhard 0,
          show (c.hbar • e x) 1 = (c.hbar • x.1) 1 from congrFun hhard 1]
      simp only [f, w, g, cartesian, indicator_of_mem hx,
        indicator_of_mem (show c.hbar • e x ∈ P from hx),
        hhard, hjac, Complex.ofReal_mul, div_mul_div_comm]
      rw [mul_comm (↑(L (c.hbar • x.2)) : ℂ) _]
    · simp [f, w, cartesian, hx, indicator_of_notMem (show c.hbar • e x ∉ P from hx)]
  have hwbound (x : Shell 2 × Space3) (j : Spins 3) : ‖w j x‖^2 ≤ W x.2 := by
    by_cases hx : x ∈ E
    · have hq : x.2 ∈ Q := by
        refine ⟨c.hbar • e x, hx, ?_⟩
        change c.hbar⁻¹ • (c.hbar • e x) 2 = x.2
        rw [hsoft, inv_smul_smul₀ c.quantum.ne']
      have hJL : J ≤ L (c.hbar • x.2) := by
        apply Real.sqrt_le_sqrt
        have hd := hleg (c.hbar • e x) hx
        rw [hsoft] at hd
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity [Real.pi_pos]))
          (pow_nonneg c.quantum.le 3)
      rw [show w j x = _ from indicator_of_mem hx _, show W x.2 = _ from indicator_of_mem hq _]
      apply pow_le_pow_left₀ (norm_nonneg _)
      have hp := hJ.trans_le hJL
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le]
      exact (div_le_div_of_nonneg_right (hzbound (c.hbar • e x) hx j) hp.le).trans
        (div_le_div_of_nonneg_left hM hJ hJL)
    · simpa [w, hx] using hW₀ x.2
  let G (p : Shell 2) := ∑ s : Spins 2, ‖g p s‖^2
  let A (x : Shell 2 × Space3) := G x.1 * W x.2
  have hG : Integrable G volume :=
    integrable_finsetSum _ (fun s _ => (hu.1 s).integrable_norm_pow (by decide))
  have hA : Integrable A μ := hG.mul_prod hW
  have hdom (x : Shell 2 × Space3) (j : Spins 3) : ‖f (e x) j‖^2 ≤ A x := by
    rw [hfactor, norm_mul, mul_pow]
    have hGbound : ‖g x.1 (firstTwo j)‖^2 ≤ G x.1 :=
      Finset.single_le_sum (fun s _ => sq_nonneg ‖g x.1 s‖) (Finset.mem_univ _)
    exact (mul_le_mul (hwbound x j) hGbound (sq_nonneg _) (hW₀ _)).trans_eq (mul_comm _ _)
  have hLpE (j : Spins 3) : MemLp (fun x => f (e x) j) 2 μ := by
    have hfm : AEStronglyMeasurable (fun x => f (e x) j) μ := by
      simp_rw [hfactor]
      exact (hw j).aestronglyMeasurable.mul
        ((hu.1 (firstTwo j)).aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)
    apply (memLp_two_iff_integrable_sq_norm hfm).mpr
    refine hA.mono' (hfm.norm.pow 2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hdom x j
  have hLp (j : Spins 3) : MemLp (fun k => f k j) 2 volume := by
    rw [← he.map_eq, e.memLp_map_measure_iff]
    exact hLpE j
  refine ⟨hLp, ?_⟩
  simp only [normSector, sectorInner_diag_re, ← Real.sqrt_mul hS]
  apply Real.sqrt_le_sqrt
  calc
    (∫ k, ∑ j, ‖f k j‖^2) =
        ∫ x, ∑ j, ‖f (e x) j‖^2 ∂μ := (he.integral_comp' _).symm
    _ ≤ ∫ x, N * A x ∂μ := by
      refine integral_mono
        (integrable_finsetSum _ fun j _ => (hLpE j).integrable_norm_pow (by decide))
        (hA.const_mul N) fun x => ?_
      calc
        _ ≤ ∑ _j : Spins 3, A x := Finset.sum_le_sum fun j _ => hdom x j
        _ = N * A x := by simp [N, nsmul_eq_mul]
    _ = S * ∫ p, G p := by
      rw [integral_const_mul, show (∫ x, A x ∂μ) = (∫ p, G p) * ∫ q, W q from integral_prod_mul G W]
      unfold S
      ring

end QG.Scalar.Scattering
