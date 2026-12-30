import QG.Scalar.Scattering.Collision.Angular.FullMixedPacketComparison
import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredLimit

/-! Propagate an identification of all mixed-channel powers to the
physical signed exponential. Absolute convergence in L² gives a single
pointwise series at almost every base point. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

section Series
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

set_option maxHeartbeats 850000 in
omit [CompleteSpace F] in
private theorem packet_exp_series (B : E →L[ℂ] E) (L : E →L[ℂ] F) (v : E) (s : ℝ) :
    let w (n : ℕ) := ((n.factorial : ℂ)⁻¹ * ((s : ℂ) * Complex.I)^n) • L ((B^n) v)
    HasSum w (L (exp (s • (Complex.I • B)) v)) ∧ Summable (fun n => ‖w n‖) := by
  intro w
  let Z := s • (Complex.I • B)
  let D : (E →L[ℂ] E) →L[ℂ] F := L.comp (ContinuousLinearMap.apply ℂ E v)
  have hw (n : ℕ) : w n = D ((n.factorial : ℂ)⁻¹ • Z ^ n) := by
    change _ = L (((n.factorial : ℂ)⁻¹ • Z ^ n) v)
    have he : Z = ((s : ℂ) * Complex.I) • B := by
      rw [← smul_smul, Complex.coe_smul]
    simp only [w,he,smul_pow,smul_smul,smul_apply,map_smul]
  rw [show w = (fun n : ℕ => D ((n.factorial : ℂ)⁻¹ • Z ^ n)) from funext hw]
  refine ⟨D.hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) Z),?_⟩
  refine ((norm_expSeries_summable' (𝕂 := ℂ) Z).mul_left ‖D‖).of_norm_bounded fun n => ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact D.le_opNorm _

omit [CompleteSpace F] in
/-- A spectral cut containing all the images of the powers contains
the image of the entire signed exponential. -/
theorem packet_exp_fixed (B : E →L[ℂ] E) (P : F →L[ℂ] F) (L : E →L[ℂ] F)
    (v : E) (s : ℝ) (h : ∀ n : ℕ, P (L ((B^n) v)) = L ((B^n) v)) :
    P (L (exp (s • (Complex.I • B)) v)) = L (exp (s • (Complex.I • B)) v) := by
  have hs := (packet_exp_series B L v s).1
  refine (P.hasSum hs).unique ?_
  simpa only [Function.comp_def, map_smul, h] using hs

/-- A.e. equality of every power suffices for the signed exponential.
The fibre operator norm need only be finite on each individual fibre. -/
theorem ae_packet_exp {X : Type} [MeasurableSpace X] {μ : Measure X}
    (B : E →L[ℂ] E) (L : E →L[ℂ] Lp F 2 μ) (v : E)
    (K : X → G →L[ℂ] G) (R : X → G →L[ℂ] F) (u : X → G)
    (h : ∀ n : ℕ, ∀ᵐ t ∂μ, L ((B^n) v) t = R t ((K t ^ n) (u t))) (s : ℝ) :
    ∀ᵐ t ∂μ, L (exp (s • (Complex.I • B)) v) t =
      R t (exp (s • (Complex.I • K t)) (u t)) := by
  let a (n : ℕ) := (n.factorial : ℂ)⁻¹ * ((s : ℂ) * Complex.I)^n
  have h₁ := packet_exp_series B L v s
  rw [← h₁.1.tsum_eq]
  have hs := Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr h₁.2)
  filter_upwards [hs,ae_all_iff.mpr h,ae_all_iff.mpr fun n =>
    Lp.coeFn_smul (a n) (L ((B^n) v))] with t ht hp hw
  rw [ht, ← (packet_exp_series (K t) (R t) (u t) s).1.tsum_eq]
  apply tsum_congr
  intro n
  change (a n • L ((B ^ n) v)) t = a n • R t ((K t ^ n) (u t))
  rw [hw n,Pi.smul_apply,hp n]

end Series

open private BoundedFibreKernel.integrable_row from QG.Scalar.Scattering.Collision.Angular.AngularOperator
open private trialMixedRestFibreKernel from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing

/-- An angular L² representative in the incident coordinate is sufficient
for all the chart iterates. -/
theorem mixedChartAction_ae_power (c : Constants) (A : CollisionData) (α : Adjustment)
    (P : futureCone) (f : Four → Angular) (g : Lp ℂ 2 angularPhase)
    (hg : ⇑g =ᵐ[angularPhase] fun a => f P a.1 a.2) (n : ℕ) :
    let K := trialMixedRestFibreKernel A c α.β (α.smooth 0).continuousOn P
    ⇑((K.operator angularPhase ^ n) g) =ᵐ[angularPhase] fun a =>
      (mixedChartAction_of_prescription c (adjusted A α) true)^[n] f P a.1 a.2 := by
  intro K
  let F := mixedChartAction_of_prescription c (adjusted A α) true
  have he (b a : AngularIndex) :
      K.value b a = boostedOrderedSG c (adjusted A α) true P b.1 a.1 b.2 a.2 := by
    rw [← trialMixedRestAngularKernel_adjusted]
    rfl
  induction n with
  | zero => simpa only [pow_zero,one_apply_eq_self,Function.iterate_zero_apply] using hg
  | succ n ih =>
    let w := (K.operator angularPhase ^ n) g
    rw [pow_succ',mul_apply_eq_comp,Function.iterate_succ_apply']
    filter_upwards [K.operator_ae_eq angularPhase w] with b hb
    rw [hb,BoundedFibreKernel.act]
    have hi := BoundedFibreKernel.integrable_row angularPhase K ((Lp.memLp w).integrable (by norm_num)) b
    have hcongr : (fun a => K.value b a * w a) =ᵐ[angularPhase]
        fun a => K.value b a * F^[n] f P a.1 a.2 :=
      ih.mono fun a ha => congrArg (K.value b a * ·) ha
    erw [integral_congr_ae hcongr, integral_prod _ (hi.congr hcongr)]
    simp only [integral_count,he,F,mixedChartAction_of_prescription]

end QG.Scalar.Scattering
