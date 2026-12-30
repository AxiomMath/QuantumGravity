import QG.Scalar.Scattering.LowerClock.LowerClockRestInput
import QG.Scalar.Scattering.Delay.DelayStarColumnDual

/-! Strong and dual convergence on the screened joint rest columns of every width. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass

open private RestBase restBaseVolume spectatorRestVolume from QG.Scalar.Scattering.Radial.RadialSpectator
open private LowerClockRestColumn LowerClockRestScreened lowerClock_screenedColumns
  from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private ae_radialProductOperator_screen from QG.Scalar.Scattering.Radial.OccupationRadialValid
open private screenedColumns_dual_tendsto from QG.Scalar.Scattering.Delay.DelayStarColumnDual

set_option maxHeartbeats 950000

private theorem lowerClock_productPhase_screen (ϑ : Cutoff) (m n : ℕ) (t : ℝ)
    (U : LowerClockRestColumn m n)
    (hU : LowerClockRestScreened m n U) :
    ∀ᵐ z ∂spectatorRestVolume m n, SpinScreened z.1.2.2
      (fun i => productRadialPhase ϑ (measurable_fst.comp measurable_snd :
        Measurable (fun b : Shell n × RestBase m => b.2.1)) t (U i) z) := by
  let h := (measurable_fst.comp measurable_snd :
    Measurable (fun b : Shell n × RestBase m => b.2.1))
  filter_upwards [hU, ae_all_iff.mpr fun i => productRadialPhase_ae ϑ h t (U i)] with z hz he
  rw [funext he]
  exact spinScreened_const_mul _ hz

private abbrev LowerClockRestL2 (m n : ℕ) := Lp ℂ 2 (spectatorRestVolume m n)

private def lowerClock_restPhase (ϑ : Cutoff) (m n : ℕ) (t : ℝ) : LowerClockRestL2 m n ≃ₗᵢ[ℂ] LowerClockRestL2 m n :=
  productRadialPhaseUnitary ϑ
    (measurable_fst.comp measurable_snd : Measurable (fun b : Shell n × RestBase m => b.2.1)) t

private def lowerClock_restConjugate (c : Constants) (ϑ : Cutoff) (w : ℝ) (m n : ℕ) (t : ℝ) :
    LowerClockRestL2 m n →L[ℂ] LowerClockRestL2 m n :=
  let U := lowerClock_restPhase ϑ m n (t / c.hbar)
  (U.symm : LowerClockRestL2 m n →L[ℂ] LowerClockRestL2 m n).comp
    ((radialProductOperator ((volume : Measure (Shell n)).prod (restBaseVolume m)) (radialFourierOperator ϑ w)).comp (U : LowerClockRestL2 m n →L[ℂ] LowerClockRestL2 m n))

private theorem lowerClock_restConjugate_adjoint (c : Constants) (ϑ : Cutoff) (w : ℝ) (m n : ℕ) (t : ℝ) :
    (lowerClock_restConjugate c ϑ w m n t).adjoint = -lowerClock_restConjugate c ϑ w m n t := by
  let E := LowerClockRestL2 m n
  let T : E →L[ℂ] E := radialProductOperator ((volume : Measure (Shell n)).prod (restBaseVolume m))
    (radialFourierOperator ϑ w)
  let U := lowerClock_restPhase ϑ m n (t / c.hbar)
  have hT : T.adjoint = -T := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    have h := radialProductOperator_skew_inner ((volume : Measure (Shell n)).prod (restBaseVolume m))
      (radialFourierOperator ϑ w) (radialFourierOperator_adjoint ϑ w) u v
    change ⟪T u, v⟫_ℂ = -⟪u, T v⟫_ℂ at h
    rw [h, neg_neg]
  change ((U.symm : E →L[ℂ] E).comp (T.comp (U : E →L[ℂ] E))).adjoint =
    -((U.symm : E →L[ℂ] E).comp (T.comp (U : E →L[ℂ] E)))
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.symm_symm, hT, comp_neg, neg_comp, comp_assoc]

private theorem lowerClock_restConjugate_tendsto (c : Constants) (ϑ : Cutoff) (w : ℝ) (hw : 0 < w) (m n : ℕ)
    (out : Bool) (f : LowerClockRestL2 m n) :
    Tendsto (fun t => lowerClock_restConjugate c ϑ w m n t f) (times out)
      (𝓝 ((if out then Complex.I else -Complex.I) • f)) := by
  have ht : Tendsto (fun t : ℝ => t / c.hbar) (times out) (times out) := by
    cases out
    · exact (tendsto_id : Tendsto (fun t : ℝ => t) atBot atBot).atBot_div_const c.quantum
    · exact (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).atTop_div_const c.quantum
  exact (productRadialFourierOperator_free_conjugates ϑ
    (measurable_fst.comp measurable_snd : Measurable (fun b : Shell n × RestBase m => b.2.1)) hw out f).comp ht

private def lowerClock_screenedConjugate (c : Constants) (ϑ : Cutoff) (w : ℝ) (m n : ℕ) (t : ℝ) :
    lowerClock_screenedColumns m n →L[ℂ] lowerClock_screenedColumns m n := by
  let T := lowerClock_restConjugate c ϑ w m n t
  let F := (LinearMap.pi fun i : Spins (2+m) => T.toLinearMap.comp
    ((LinearMap.proj i).comp (lowerClock_screenedColumns m n).subtype))
  have hF (u : lowerClock_screenedColumns m n) : F u ∈ lowerClock_screenedColumns m n := by
    let h := (measurable_fst.comp measurable_snd : Measurable (fun b : Shell n × RestBase m => b.2.1))
    have h₁ := lowerClock_productPhase_screen ϑ m n (t / c.hbar) u.val u.property
    have h₂ := ae_radialProductOperator_screen
      (μ := (volume : Measure (Shell n)).prod (restBaseVolume m))
      (measurable_snd.comp measurable_snd : Measurable (fun b : Shell n × RestBase m => b.2.2))
      (radialFourierOperator ϑ w) _ h₁
    exact lowerClock_productPhase_screen ϑ m n (-(t / c.hbar)) _ h₂
  refine (F.codRestrict _ hF).mkContinuous ‖T‖ ?_
  intro u
  change ‖fun i => T (u.val i)‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i
  exact (T.le_opNorm (u.val i)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (f := u.val) i) (norm_nonneg _))

private def lowerClock_screenedConjugateDifference (c : Constants) (ϑ : Cutoff) (w : ℝ) (m n : ℕ) (out : Bool)
    (t : ℝ) : lowerClock_screenedColumns m n →L[ℂ] lowerClock_screenedColumns m n :=
  lowerClock_screenedConjugate c ϑ w m n t - (if out then Complex.I else -Complex.I) • 1

private theorem lowerClock_screenedConjugateDifference_dual (c : Constants) (ϑ : Cutoff) (w : ℝ) (hw : 0 < w) (m n : ℕ)
    (out : Bool) (F : StrongDual ℂ (lowerClock_screenedColumns m n)) :
    Tendsto (fun t => ‖F.comp (lowerClock_screenedConjugateDifference c ϑ w m n out t)‖)
      (times out) (𝓝 0) := by
  let σ := if out then Complex.I else -Complex.I
  let D (t : ℝ) := lowerClock_restConjugate c ϑ w m n t - σ • (1 : LowerClockRestL2 m n →L[ℂ] LowerClockRestL2 m n)
  apply screenedColumns_dual_tendsto (lowerClock_screenedColumns m n) (times out) _ D
  · intro t u i
    rfl
  · intro v
    have h (t : ℝ) : (D t).adjoint = -D t := by
      have hs : conj σ = -σ := by cases out <;> simp [σ]
      apply ContinuousLinearMap.ext
      intro u
      apply ext_inner_right ℂ
      intro z
      rw [adjoint_inner_left]
      have hT := (lowerClock_restConjugate c ϑ w m n t).adjoint_inner_left z u
      rw [lowerClock_restConjugate_adjoint, neg_apply, inner_neg_left] at hT
      simp only [D, sub_apply, smul_apply, one_apply_eq_self, neg_apply, inner_neg_left,
        inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, hs]
      linear_combination -hT
    have ht := (lowerClock_restConjugate_tendsto c ϑ w hw m n out v).sub_const (σ • v)
    rw [sub_self] at ht
    simpa only [h, D, neg_apply, sub_apply, smul_apply, one_apply_eq_self, neg_zero] using ht.neg

end QG.Scalar.Scattering
