import QG.Scalar.Scattering.Radial.FockRadialAssembly
import QG.Scalar.Scattering.Shifts.HardShiftSectionAction
import QG.Scalar.Scattering.Radial.OccupationRadialReturnNorm
import QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketRegular

/-! A uniform occupation norm bound for the physical free raising section. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private packetBox packetBox_measure softLeg_ball_measure
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketRegular
open private occupationLegMeasure_unitEnergyLegs_lt_top
  from QG.Scalar.Scattering.Radial.OccupationRestMeasure

/-- The fixed mass cap turns any pointwise bound on the free marked
section into a uniform Cartesian norm bound for its symmetric raise. -/
theorem late_raise_norm (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass / 2) (t : ℝ) (u : Sector 2)
      (D : ℝ), 0 ≤ D → (∀ i, Measurable (fun k => u k i)) →
        (∀ k a, ‖hardShiftFreeMarked c B c.mass t u k a‖ ≤ D) →
        normSector (cartesian c (Canonical.HardShift.raise (hardShiftData c hB hb)
          (hardShiftFreeMultiply c t u))) ≤ C * D := by
  let P := packetBox 3 c.mass
  let μ := occupationPacketMeasure 1
  let N : ℝ := Fintype.card (Spins 3)
  let K : ℝ := N * 3 * (μ P).toReal
  have hK : 0 ≤ K := by dsimp only [K, N]; positivity
  have hM : μ P ≠ ⊤ := by
    change spectatorMomentumMeasure 3 (packetBox 3 c.mass) ≠ ⊤
    have hc : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
    rw [packetBox_measure, softLeg_ball_measure hc]
    exact (ENNReal.pow_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top occupationLegMeasure_unitEnergyLegs_lt_top)).ne
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, ?_⟩
  intro B hB hb t u D hD hu hbound
  let u' := hardShiftFreeMultiply c t u
  let m := Canonical.HardShift.marked (hardShiftData c hB hb) u'
  let R := Canonical.HardShift.raise (hardShiftData c hB hb) u'
  have hphase (s e : ℝ) : ‖forward c.hbar s e‖ = 1 := by
    unfold forward
    rw [neg_mul, mul_comm Complex.I, ← neg_mul, ← Complex.ofReal_neg]
    exact Complex.norm_exp_ofReal_mul_I _
  have heq (k : Shell 3) (a : Spins 3) :
      ‖hardShiftFreeMarked c B c.mass t u k a‖ = ‖m k a‖ := by
    simp only [hardShiftFreeMarked_eq_conjugate c hB hb, hardShiftFreeMultiply, norm_mul,
      hphase, one_mul, m, u']
  have hzero (k : Shell 3) (hk : k ∉ P) (a : Spins 3) : m k a = 0 := by
    have hcap : ¬ energy k ≤ c.mass := by
      intro hE
      apply hk
      apply mem_univ_pi.mpr
      intro j
      rw [Metric.mem_closedBall, dist_zero_right]
      have hs : energy k = ∑ l : Fin 3, ‖k l‖ := by simp [energy, total, nullVec, Prod.fst_sum]
      rw [hs] at hE
      exact (Finset.single_le_sum (fun l _ => norm_nonneg (k l)) (Finset.mem_univ j)).trans hE
    apply norm_eq_zero.mp
    rw [← heq]
    simp [hardShiftFreeMarked, hcap]
  have hRzero (k : Shell 3) (hk : k ∉ P) (a : Spins 3) : R k a = 0 := by
    have hz (σ : Equiv.Perm (Fin 3)) : m (k ∘ σ) (a ∘ σ) = 0 := by
      apply hzero
      intro hσ
      apply hk
      exact mem_univ_pi.mpr fun j => by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
          (mem_univ_pi.mp hσ) (σ.symm j)
    change (Real.sqrt 3 : ℂ) * symmetrize m k a = 0
    simp [symmetrize, hz]
  have hRbound (k : Shell 3) (a : Spins 3) : ‖R k a‖ ≤ Real.sqrt 3 * D := by
    change ‖(Real.sqrt 3 : ℂ) * symmetrize m k a‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have hfact : 0 < ((3 : ℕ).factorial : ℝ) := by norm_num
    rw [symmetrize, norm_div, Complex.norm_natCast, div_le_iff₀ hfact]
    calc
      _ ≤ ∑ _σ : Equiv.Perm (Fin 3), D :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun σ _ =>
          (heq (k ∘ σ) (a ∘ σ)) ▸ hbound (k ∘ σ) (a ∘ σ)
      _ = _ := by simp [Fintype.card_perm, mul_comm]
  have hU (a : Spins 2) : Measurable (fun k => u' k a) := by
    apply Measurable.mul _ (hu a)
    unfold forward total nullVec
    fun_prop
  have hm (a : Spins 3) : Measurable (fun k => m k a) := by
    change Measurable (fun k => Canonical.HardShift.marked (hardShiftData c hB hb) u' k a)
    rw [← hardShiftFreeMarked_zero_at_massCap c hB hb u']
    exact measurable_hardShiftFreeMarked c B c.mass 0 hU a
  have hR (a : Spins 3) : Measurable (fun k => R k a) := by
    change Measurable (fun k => (Real.sqrt 3 : ℂ) *
      ((∑ σ : Equiv.Perm (Fin 3), m (k ∘ σ) (a ∘ σ)) / (3 : ℕ).factorial))
    have hterm (σ : Equiv.Perm (Fin 3)) :
        Measurable (fun k : Shell 3 => m (k ∘ σ) (a ∘ σ)) :=
      (hm (a ∘ σ)).comp (Measurable.of_eval fun j => measurable_pi_apply (σ j))
    exact measurable_const.mul ((Finset.measurable_sum _ fun σ _ => hterm σ).div_const _)
  let T := N * (Real.sqrt 3 * D) ^ 2
  have hT : 0 ≤ T := by dsimp only [T, N]; positivity
  have hInt : (∫⁻ k, ENNReal.ofReal (∑ a, ‖R k a‖ ^ 2) ∂μ) ≤ ENNReal.ofReal T * μ P := by
    refine (lintegral_mono (g := P.indicator (fun _ => ENNReal.ofReal T)) ?_).trans
      (lintegral_indicator_const_le P _)
    intro k
    by_cases hk : k ∈ P
    · rw [indicator_of_mem hk]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ∑ _a : Spins 3, (Real.sqrt 3 * D) ^ 2 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hRbound k a) _
        _ = _ := by simp [T, N]
    · simp [indicator_of_notMem hk, hRzero k hk]
  have hCart := Finset.measurable_sum Finset.univ fun a (_ : a ∈ Finset.univ) =>
    (measurable_cartesian_component c (hR a)).norm.pow_const 2
  change normSector (cartesian c R) ≤ _
  rw [normSector, sectorInner_diag_re]
  calc
    _ ≤ Real.sqrt (K * D ^ 2) := by
      apply Real.sqrt_le_sqrt
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hCart.aestronglyMeasurable,
        lintegral_occupationPacketMeasure_cartesian_norm_sq c 1 hR]
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM) hInt).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hT]
      dsimp only [T, K]
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    _ = _ := by rw [Real.sqrt_mul hK, Real.sqrt_sq hD]

end QG.Scalar.Scattering
