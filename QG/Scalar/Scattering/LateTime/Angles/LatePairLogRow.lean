import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedQuarticJets
import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentPhysicalLogProfile
import QG.Scalar.Scattering.Collision.Mixed.SmoothMixedCollision
import QG.Scalar.Scattering.LateTime.Angles.LateLogMajorant

/-! A single angular majorant on the entire low-mass ray. Apply the
integrated quartic estimate at two consecutive orders, including the
actual mixed adjustment, before taking a pointwise supremum in mass. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

theorem late_unit_pair {p : Shell 2} (hp : total p = (1,0)) :
    ∃ a, p = boostedRestPair (1,0) a := by
  obtain ⟨a,ha⟩ := pair_has_restAngle p (hp.symm ▸ unitOccupationTotal_future)
  exact ⟨a,by rwa [hp] at ha⟩

namespace SmoothMixedCollision
open private correctionAngularLogJet_bound adjustedAngularRows_of_bound
  from QG.Scalar.Scattering.Collision.Generators.AdjustedQuarticLogJet
open private hasDerivAt_measuredAdjustedQuarticLogJet
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalAdjustedQuarticLogDerivative

variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)

include D in
theorem late_base_charge : OrderedChargeEquation c A := by
  have h := (D.solution.preparation D.adjustment).2.1
  unfold OrderedChargeEquation at h
  rw [orderedExponential_adjusted_eq] at h
  exact h

private theorem late_physical_profile (k : ℕ) :
    ContDiffOn ℝ k (fun y => D.adjustment.β (Real.exp y)) (Iio 0) ∧
    ∃ B ≥ (0 : ℝ), ∀ j ≤ k, ∀ x < (0 : ℝ),
      ‖iteratedDeriv j (fun y => D.adjustment.β (Real.exp y)) x‖ ≤ B := by
  let r := D.solution.contraction.fixedPoint
  have hp : ContDiff ℝ k (fun y => D.adjustment.β (Real.exp y)) :=
    (D.adjustment.smooth k).comp_contDiff Real.contDiff_exp (fun y => Real.exp_pos y)
  refine ⟨hp.contDiffOn,?_⟩
  rw [D.profile,mixedAdjustmentProfile_comp_exp_eq] at hp
  have hr : ContDiff ℝ k (mixedAdjustmentLogProfile r) := by
    have he : ContDiff ℝ k (fun y => Real.exp ((3/2 : ℝ)*y)) := by fun_prop
    convert hp.div he (fun y => Real.exp_ne_zero _) using 1
    funext y
    exact (mul_div_cancel_left₀ _ (Real.exp_ne_zero _)).symm
  choose C hC hc using D.jets
  let U := ∑ i ∈ Finset.range (k+1), C i
  have hU : 0 ≤ U := Finset.sum_nonneg (fun i _ => hC i)
  obtain ⟨_,K,hK,h⟩ := exists_mixedAdjustmentPhysicalLogJet_bound r k hr hU
    (fun i hi x => (hc i x).trans (Finset.single_le_sum (fun j _ => hC j)
      (Finset.mem_range.mpr (by omega))))
  rw [D.profile]
  exact ⟨K,hK,fun j hj x hx => (h j hj x).trans
    (mul_le_of_le_one_right hK (Real.exp_le_one_iff.mpr (by linarith)))⟩

/-- The actual measured jet at fixed output shape. Its variable is the
logarithm of G times the squared physical mass divided by ℏ. -/
def latePairJet (k : ℕ) (i j : Spins 2) (q : Shell 2) (x : ℝ) (p : Shell 2) : ℂ :=
  measuredAdjustedQuarticLogJet A c D.adjustment.β k 0 x i j p q

theorem late_pair_derivative (k : ℕ) {p q : Shell 2} (hp : total p = (1,0))
    (hq : total q = (1,0)) (i j : Spins 2) {x : ℝ}
    (hx : Real.exp x < min 1 (A.edge/2)) :
    HasDerivAt (fun y => D.latePairJet k i j q y p) (D.latePairJet (k+1) i j q x p) x := by
  obtain ⟨s,rfl⟩ := late_unit_pair hp
  obtain ⟨t,rfl⟩ := late_unit_pair hq
  have hx₀ := Real.exp_lt_one_iff.mp (hx.trans_le (min_le_left _ _))
  exact hasDerivAt_measuredAdjustedQuarticLogJet A c D.late_base_charge _ k
    (D.late_physical_profile (k+1)).1 hx₀ hx i j _ unitOccupationTotal_future le_rfl s t

private theorem late_pair_measurable (k : ℕ) (i j : Spins 2) (q : Shell 2) :
    Measurable (Function.uncurry (D.latePairJet k i j q)) :=
  (measurable_measuredAdjustedQuarticLogJet_joint A c D.late_base_charge _ k
    (D.late_physical_profile k).1 i j).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

private theorem late_pair_slice (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (i j : Spins 2) (q : Shell 2), total q = (1,0) →
      ∀ x ≤ Real.log (fixedTotalTimedQuarticCap A),
        (∫⁻ p, ‖D.latePairJet k i j q x p‖ₑ ∂occupationRestMeasure 0) ≤
          ENNReal.ofReal (C * (Real.exp x * (1+|x|)^(k+7))) := by
  have ha := D.late_base_charge
  obtain ⟨C,hC,hrows⟩ := unadjustedQuarticLogJet_uniform_angular_rows_allOrders A c ha k
  obtain ⟨hβ,B,hB,hb⟩ := D.late_physical_profile k
  obtain ⟨J,hJ,hg⟩ := correctionAngularLogJet_bound A c _ k hβ hB hb
  refine ⟨C+J*phaseTwo.real univ,add_nonneg hC (mul_nonneg hJ ENNReal.toReal_nonneg),?_⟩
  intro i j q hq x hx
  obtain ⟨a,rfl⟩ := late_unit_pair hq
  have hc := (Real.le_log_iff_exp_le (fixedTotalTimedQuarticCap_pos A)).mp hx
  have he := hc.trans_lt (fixedTotalTimedQuarticCap_lt_edge A)
  have hn := Real.exp_lt_one_iff.mp (he.trans_le (min_le_left _ _))
  have h := adjustedAngularRows_of_bound A c ha D.adjustment.β k (X:=0) he hC hJ _
    unitOccupationTotal_future le_rfl i j a (hrows _ unitOccupationTotal_future le_rfl x hc i j a)
    (fun s t => hg x hn _ unitOccupationTotal_future le_rfl s t i j)
  have hm : Measurable (D.latePairJet k i j (boostedRestPair (1,0) a) x) :=
    (D.late_pair_measurable k i j _).of_uncurry_left
  have hpair : Measurable (boostedRestPair (1,0)) := measurable_boostedRestPair.of_uncurry_left
  rw [occupationRestMeasure,occupationFibreMeasure,ite_eq_left unitOccupationTotal_future,
    lintegral_map hm.enorm hpair]
  exact h.2

theorem late_pair_majorant (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (i j : Spins 2) (q : Shell 2), total q = (1,0) →
      ∃ g : Shell 2 → ℝ, Integrable g (occupationRestMeasure 0) ∧
        (∫ p, g p ∂occupationRestMeasure 0) ≤ C ∧
        ∀ᵐ p ∂occupationRestMeasure 0, 0 ≤ g p ∧
          ∀ x ≤ Real.log (fixedTotalTimedQuarticCap A), ‖D.latePairJet k i j q x p‖ ≤ g p := by
  obtain ⟨C,hC,hf⟩ := D.late_pair_slice k
  obtain ⟨J,hJ,hg⟩ := D.late_pair_slice (k+1)
  have hcap := fixedTotalTimedQuarticCap_pos A
  have hedge := fixedTotalTimedQuarticCap_lt_edge A
  have hX := Real.log_nonpos hcap.le (hedge.le.trans (min_le_left _ _))
  obtain ⟨K,hK,h⟩ := late_log_majorant _ hX (k+1+7) (C+J) (by positivity)
  refine ⟨K,hK,?_⟩
  intro i j q hq
  apply h (occupationRestMeasure 0) _ _ (D.late_pair_measurable k i j q)
    (D.late_pair_measurable (k+1) i j q)
  · filter_upwards [ae_occupationRestMeasure_total 0] with p hp x hx
    exact D.late_pair_derivative k hp hq i j ((Real.le_log_iff_exp_le hcap).mp hx |>.trans_lt hedge)
  · intro x hx
    refine (hf i j q hq x hx).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (le_add_of_nonneg_right hJ)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg x))
        (by omega)) (Real.exp_nonneg x)) (by positivity) (by positivity)
  · intro x hx
    exact (hg i j q hq x hx).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity)))

end SmoothMixedCollision
end QG.Scalar.Scattering
