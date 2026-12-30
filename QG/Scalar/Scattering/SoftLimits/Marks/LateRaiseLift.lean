import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLift
import QG.Scalar.Scattering.Shifts.HardShiftReverseSpectator

/-! The norm of single-occupation raising from spectator section bounds. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical Canonical.HardShift

open private gatedShiftBlock hardShiftGatedRaising_series
  from QG.Scalar.Scattering.Shifts.HardShiftGatedOperator
open private softMarkLift_zero from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLift
open private sectorInner_raw_norm_le from QG.Scalar.Scattering.Shifts.HardShiftReverseSpectator
open private lintegral_cartesian_spectator_norm from QG.Scalar.Scattering.Radial.RadialSpectator
open private fullSectorLIntegral_le from QG.Scalar.Scattering.LowerClock.LowerClockSpectatorBound
open private cartesian_spectator_eq from QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections
open private lowerClock_gate_contract from QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator

private theorem lateRaise_test_norm {c : Constants} {x : Realized c} {n : ℕ}
    (v : x.H.E) (a : Spins n) :
    let V (z : Shell n) := normSector (cartesian c (spectator (r := 3) x v z a))
    MemLp V 2 volume ∧ Real.sqrt (∫ z, (V z)^2) ≤ ‖v‖ := by
  intro V
  let μ := (volume : Measure (Shell n)).prod (volume : Measure (Shell 3))
  let F (z : Shell n × Shell 3) (i : Spins 3) := cartesian c (spectator x v z.1 a) z.2 i
  let J (z : Shell n × Shell 3) := ∑ i : Spins 3, ‖F z i‖ ^ 2
  let H (z : Shell n) := ∫ p : Shell 3, J (z,p)
  have hF (i : Spins 3) : MemLp (fun z => F z i) 2 μ :=
    (wave_append_cartesian_memLp v (Fin.append i a)).ae_eq
      ((cartesian_spectator_eq v a).mono fun _ hz => (congrFun hz i).symm)
  have hJ : Integrable J μ :=
    integrable_finsetSum _ fun i _ => (hF i).integrable_norm_pow (by decide)
  have hJ₀ (z : Shell n × Shell 3) : 0 ≤ J z :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hH : Integrable H volume := hJ.integral_prod_left
  have hH₀ (z : Shell n) : 0 ≤ H z := integral_nonneg (fun _ => hJ₀ _)
  have hV (z : Shell n) : V z = Real.sqrt (H z) := by
    change Real.sqrt (sectorInner _ _).re = _
    rw [sectorInner_diag_re]
  have hSq (z : Shell n) : (V z)^2 = H z := by rw [hV, Real.sq_sqrt (hH₀ z)]
  have hV₀ (z : Shell n) : 0 ≤ V z := by rw [hV]; exact Real.sqrt_nonneg _
  have hVm : AEStronglyMeasurable V volume := by
    rw [funext hV]
    exact (Real.continuous_sqrt.measurable.comp_aemeasurable
      hH.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine ⟨(memLp_two_iff_integrable_sq_norm hVm).mpr ?_, ?_⟩
  · simpa only [Real.norm_of_nonneg (hV₀ _), hSq] using hH
  · simp_rw [hSq]
    apply (Real.sqrt_le_left (norm_nonneg _)).mpr
    apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hH (ae_of_all _ hH₀)]
    calc
      _ = ∫⁻ z : Shell n, ∫⁻ p : Shell 3, ENNReal.ofReal (J (z,p)) := by
        apply lintegral_congr_ae
        filter_upwards [hJ.prod_right_ae] with z hz
        exact ofReal_integral_eq_lintegral_ofReal hz (ae_of_all _ (fun _ => hJ₀ _))
      _ ≤ ∑ b : Spins n, ∫⁻ z : Shell n, ∫⁻ p : Shell 3,
          ENNReal.ofReal (∑ i, ‖cartesian c (spectator x v z b) p i‖ ^ 2) :=
        Finset.single_le_sum (f := fun b : Spins n => ∫⁻ z : Shell n, ∫⁻ p : Shell 3,
          ENNReal.ofReal (∑ i, ‖cartesian c (spectator x v z b) p i‖ ^ 2))
          (fun _ _ => bot_le) (Finset.mem_univ a)
      _ = _ := lintegral_cartesian_spectator_norm 3 n v
      _ ≤ _ := fullSectorLIntegral_le (3+n) v

set_option maxHeartbeats 650000 in
/-- A scalar square-integrable majorant for each raised two-leg spectator
section controls the norm of the physical gated raising at that occupation. -/
theorem late_raise_lift {c : Constants} {x : Realized c} {B : ℝ}
    (hB : 0 < B) (hb : B ≤ c.mass/2) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ u : x.H.E, LowerClock.cut x B (n+3) u = u →
      (∀ m, 2+n ≠ m → x.F.wave m u =ᵐ[volume] 0) →
      ∀ W : Shell n → ℝ, MemLp W 2 volume →
        (∀ a : Spins n, ∀ᵐ z : Shell n ∂volume,
          normSector (cartesian c (Canonical.HardShift.raise (hardShiftData c hB hb)
            (spectator x u z a))) ≤ W z) →
        ‖hardShiftGatedRaising hB hb u‖ ≤ C * Real.sqrt (∫ z, W z ^ 2) := by
  let Q := RadialForms.coefficient 2 3 n
  let M : ℝ := Fintype.card (Spins 3)
  let C := Q * (Fintype.card (Spins n) : ℝ) * M
  have hQ : 0 ≤ Q := by dsimp only [Q, RadialForms.coefficient]; positivity
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hQ (Nat.cast_nonneg _)) hM
  refine ⟨C, hC, ?_⟩
  intro u hu hc W hWL hW
  let P := LowerClock.cut x B (n+3)
  let d := hardShiftData c hB hb
  let T : Op x.H := hardShiftGatedRaising hB hb
  have hpair (v : x.H.E) :
      ‖⟪v,T u⟫_ℂ‖ ≤ C * Real.sqrt (∫ z, W z^2) * ‖v‖ := by
    let V := P v
    have hV : ‖V‖ ≤ ‖v‖ := by
      change ‖LowerClock.cut x B (n+3) v‖ ≤ ‖v‖
      rw [LowerClock.cut_apply_eq_gate]
      exact (lowerClock_gate_contract B _).trans
        ((Recognition.fromSpectral x.F.number).toEvents.contract measurableSet_Iic _)
    have hdom : RadialForms.Sections x (LowerClock.shiftPair d)
        (fun a b => Domain d a ∧ SymmetricSector (cartesian c b)) n u V := by
      have hs := (lowerClock_shiftGated_sections_bound hB hb (n+3) n u v).1
      rw [hu] at hs
      exact hs
    have hterm (a : Spins n) :
        ‖∫ z : Shell n, LowerClock.shiftPair d (spectator x u z a) (spectator x V z a)‖ ≤
          M * Real.sqrt (∫ z, W z^2) * ‖v‖ := by
      let S (z : Shell n) := normSector (cartesian c (spectator (r := 3) x V z a))
      let f (z : Shell n) := LowerClock.shiftPair d (spectator x u z a) (spectator x V z a)
      have hS₀ (z : Shell n) : 0 ≤ S z := Real.sqrt_nonneg _
      have hSL : MemLp S 2 volume := (lateRaise_test_norm V a).1
      have hSn : Real.sqrt (∫ z, (S z)^2) ≤ ‖v‖ :=
        (lateRaise_test_norm V a).2.trans hV
      have hpoint : ∀ᵐ z : Shell n ∂volume, ‖f z‖ ≤ M * (S z * ‖W z‖) := by
        filter_upwards [(hdom a).1, hW a] with z hz hw
        refine (sectorInner_raw_norm_le hz.2.1 hz.1.2.2.1).trans ?_
        change M * S z * normSector (cartesian c (raise d (spectator x u z a))) ≤ _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hw.trans (Real.le_norm_self _)) (hS₀ z)) hM
      have hI := (hSL.integrable_mul hWL.norm).const_mul M
      change ‖∫ z, f z‖ ≤ _
      calc
        _ ≤ ∫ z, ‖f z‖ := norm_integral_le_integral_norm f
        _ ≤ ∫ z, M * (S z * ‖W z‖) := integral_mono_ae (hdom a).2.norm hI hpoint
        _ = M * ∫ z, S z * ‖W z‖ := integral_const_mul _ _
        _ ≤ M * (Real.sqrt (∫ z, (S z)^2) * Real.sqrt (∫ z, W z^2)) := by
          apply mul_le_mul_of_nonneg_left _ hM
          simpa only [Real.norm_eq_abs, sq_abs] using
            (integral_mul_le_sqrt_integral_sq_mul hSL hWL.norm hS₀ (fun _ => norm_nonneg _))
        _ ≤ M * (‖v‖ * Real.sqrt (∫ z, W z^2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSn (Real.sqrt_nonneg _)) hM
        _ = _ := by ring
    have hok (m : ℕ) (hm : m ≠ n) : gatedShiftBlock hB hb m u v = 0 := by
      unfold gatedShiftBlock
      apply softMarkLift_zero
      filter_upwards [LowerClock.cut_wave x B (m+3) (2+m) u,
        hc (2+m) (by omega)] with z hz he
      rw [hz, he]
      split_ifs <;> rfl
    rw [show T = hardShiftGatedRaising hB hb from rfl,
      hardShiftGatedRaising_series, tsum_eq_single n hok]
    unfold gatedShiftBlock RadialForms.lifted
    rw [hu]
    change ‖(Q : ℂ) * (∑ a : Spins n, ∫ z : Shell n,
      LowerClock.shiftPair d (spectator x u z a) (spectator x V z a))‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hQ]
    calc
      _ ≤ Q * ∑ a : Spins n, ‖∫ z : Shell n,
          LowerClock.shiftPair d (spectator x u z a) (spectator x V z a)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hQ
      _ ≤ Q * ∑ _a : Spins n, M * Real.sqrt (∫ z, W z^2) * ‖v‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a) hQ
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [C]
        ring
  have h := hpair (T u)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h
  by_cases hzero : ‖T u‖ = 0
  · change ‖T u‖ ≤ _
    rw [hzero]
    exact mul_nonneg hC (Real.sqrt_nonneg _)
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using h)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))

end QG.Scalar.Scattering
