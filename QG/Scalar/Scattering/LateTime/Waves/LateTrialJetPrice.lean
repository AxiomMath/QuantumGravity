import QG.Scalar.Scattering.LateTime.Groups.LateRadialColumn

/-! An explicit dilation power for the external error in the physical
log chart. The same power works in all sectors. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {m : ℕ}

/-- Use the original spatial ball as a common majorant for all small dilates. -/
def lateBoxBound (m : ℕ) (R a : ℝ) (z : ActiveSpectatorRestBase m 0) : ℝ :=
  if ‖z.2.1‖ ≤ R then R / a^2 else 0

private theorem lateBoxBound_integral (m : ℕ) (R : ℝ) :
    ∃ D ≥ (0 : ℝ), ∀ a, Integrable (fun z => lateBoxBound m R a z ^ 2)
        (activeSpectatorRestMeasure m 0) ∧
      (∫ z, lateBoxBound m R a z ^ 2 ∂activeSpectatorRestMeasure m 0) = D / a^4 := by
  let μ := activeSpectatorRestMeasure m 0
  let S : Set (ActiveSpectatorRestBase m 0) :=
    univ ×ˢ (Metric.closedBall (0 : Space3) R ×ˢ univ)
  have hS : MeasurableSet S := .prod .univ (measurableSet_closedBall.prod .univ)
  have hfin : μ S ≠ ∞ := by
    let : IsFiniteMeasure (occupationRestMeasure m) := finite_occupationRestMeasure m
    let : SFinite ((volume : Measure Space3).prod (occupationRestMeasure m)) :=
      Measure.prod.instSFinite
    dsimp only [μ,activeSpectatorRestMeasure,S]
    rw [Measure.prod_prod,Measure.prod_prod,Measure.volume_pi_eq_dirac (Fin.elim0 : Shell 0),
      measure_univ,one_mul]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne (measure_ne_top _ _)
  refine ⟨μ.real S * R^2, mul_nonneg measureReal_nonneg (sq_nonneg _),fun a => ?_⟩
  have he : (fun z => lateBoxBound m R a z ^ 2) = S.indicator (fun _ => (R/a^2)^2) := by
    funext z
    by_cases hz : ‖z.2.1‖ ≤ R <;>
      simp [lateBoxBound,S,hz,Set.indicator,Metric.mem_closedBall]
  rw [he]
  refine ⟨(integrableOn_const hfin).integrable_indicator hS,?_⟩
  rw [integral_indicator hS,setIntegral_const,smul_eq_mul,div_pow,← pow_mul]
  exact (mul_div_assoc _ _ _).symm

/-- The box length is translation invariant and each lower mass factor
costs one power of the dilation. -/
theorem late_trial_jet_price (ϑ : Cutoff) (m : ℕ) {R μ E : ℝ} (hR : 1 ≤ R)
    (hμ : 0 < μ) (hE : 0 < E) :
    ∃ C ≥ (0 : ℝ), ∀ a ∈ Ioc (0 : ℝ) 1, ∀ U : Spins (2+m) →
        RadialProductL2 (activeSpectatorRestMeasure m 0),
      (∀ i, LateRadialBand ϑ (fun z => z.2.1) (-R + Real.log a) (R + Real.log a)
        (a*μ) E (lateBoxBound m R a) (U i)) → LateRadialJets ϑ m 0 U (C / a^8) := by
  obtain ⟨K,hK,hϑ⟩ := late_cutoff_price ϑ
  obtain ⟨D,hD,hint⟩ := lateBoxBound_integral m R
  let L := 1+E/μ^2+2*E
  let V := 2*(R+1)
  let B := V * (52 * K * L^3)^2 * (Fintype.card (Spins (2+m)) * D)
  have hV : 0 ≤ V := by unfold V; linarith
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨Real.sqrt B,Real.sqrt_nonneg _,?_⟩
  intro a ha U hu
  have ha₀ := ha.1
  have hsq : a^2 ≤ 1 := pow_le_one₀ ha₀.le ha.2
  refine ⟨by positivity,_,_,_,_,K,fun _ => lateBoxBound m R a,mul_pos ha₀ hμ,hE,hK,hϑ,hu,?_⟩
  have hL : 1 + E / (a*μ)^2 + 2*E ≤ L/a^2 := by
    rw [mul_pow, mul_comm (a^2),← div_div]
    unfold L
    rw [add_div,add_div]
    exact add_le_add (add_le_add (le_div_self zero_le_one (by positivity) hsq) le_rfl)
      (le_div_self (by positivity) (by positivity) hsq)
  have hvol : volume.real (Icc (-R + Real.log a - 1) (R + Real.log a + 1)) = V := by
    rw [Real.volume_real_Icc_of_le (by linarith)]
    unfold V
    ring
  simp only [hvol, (hint a).2, Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
  calc
    _ ≤ V * (52*K*(L/a^2)^3)^2 * (Fintype.card (Spins (2+m)) * (D/a^4)) := by gcongr
    _ = _ := by
      rw [div_pow (Real.sqrt B),Real.sq_sqrt hB]
      unfold B
      ring

end QG.Scalar.Scattering
