import QG.Scalar.Scattering.Delay.DelayStarColumns
import QG.Scalar.Scattering.Delay.DelayStarColumnDual
import QG.Scalar.Scattering.Delay.DelayStarCovariance

/-! Signed strong and dual-norm comparison of the screened active
rest-chart conjugates. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay Canonical.LogMass

variable {c : Constants} {x : Realized c}

open private RestBase spectatorRestVolume restBaseVolume from QG.Scalar.Scattering.Radial.RadialSpectator
open private screenedRestColumns activeRestStar screenedRestReturnCLM maskedRestInputCLM
  rawActiveColumnsCLM_eq from QG.Scalar.Scattering.Delay.DelayStarColumns
open private productRadialPhase_screen maskedStarRestEvolution from QG.Scalar.Scattering.Delay.DelayStarReturn
open private ae_radialProductOperator_screen from QG.Scalar.Scattering.Radial.OccupationRadialValid
open private starConjugateActiveColumns from QG.Scalar.Scattering.Delay.DelayStarCovariance
open private AllActiveColumns from QG.Scalar.Scattering.Delay.DelayStarQuartic
open private screenedColumns_dual_tendsto from QG.Scalar.Scattering.Delay.DelayStarColumnDual
open private ActiveColumn from QG.Scalar.Scattering.Delay.DelayStarSchur
open private rawActiveColumnsCLM from QG.Scalar.Scattering.Delay.DelayStarColumns
open private spectatorRestReturnLp maskedStarRestDifference maskedStarRestDifference_screen from QG.Scalar.Scattering.Delay.DelayStarReturn

private abbrev ActiveRestL2 (n : ℕ) := Lp ℂ 2 (spectatorRestVolume 0 n)

private def activeRestPhase (ϑ : Cutoff) (n : ℕ) (t : ℝ) : ActiveRestL2 n ≃ₗᵢ[ℂ] ActiveRestL2 n :=
  productRadialPhaseUnitary ϑ
    (measurable_fst.comp measurable_snd : Measurable (fun b : Shell n × RestBase 0 => b.2.1)) t

private def activeRestConjugate (c : Constants) (ϑ : Cutoff) (n : ℕ) (t : ℝ) :
    ActiveRestL2 n →L[ℂ] ActiveRestL2 n :=
  let U := activeRestPhase ϑ n (t / c.hbar)
  (U.symm : ActiveRestL2 n →L[ℂ] ActiveRestL2 n).comp
    ((activeRestStar ϑ n).comp (U : ActiveRestL2 n →L[ℂ] ActiveRestL2 n))

private theorem activeRestConjugate_adjoint (c : Constants) (ϑ : Cutoff) (n : ℕ) (t : ℝ) :
    (activeRestConjugate c ϑ n t).adjoint = -activeRestConjugate c ϑ n t := by
  have hT : (activeRestStar ϑ n).adjoint = -activeRestStar ϑ n := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    have h := radialProductOperator_skew_inner ((volume : Measure (Shell n)).prod (restBaseVolume 0))
      (starRadialOperator ϑ) (starRadialOperator_adjoint ϑ) u v
    change ⟪activeRestStar ϑ n u, v⟫_ℂ = -⟪u, activeRestStar ϑ n v⟫_ℂ at h
    rw [h, neg_neg]
  simp only [activeRestConjugate, adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.symm_symm, hT, neg_comp, comp_neg, comp_assoc]

private theorem activeRestConjugate_tendsto (c : Constants) (ϑ : Cutoff) (n : ℕ)
    (out : Bool) (f : ActiveRestL2 n) :
    Tendsto (fun t => activeRestConjugate c ϑ n t f) (times out)
      (𝓝 ((if out then Complex.I else -Complex.I) • f)) := by
  have ht : Tendsto (fun t : ℝ => t / c.hbar) (times out) (times out) := by
    cases out
    · exact (tendsto_id : Tendsto (fun t : ℝ => t) atBot atBot).atBot_div_const c.quantum
    · exact (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).atTop_div_const c.quantum
  exact (productStarRadialOperator_free_conjugates ϑ
    (measurable_fst.comp measurable_snd : Measurable (fun b : Shell n × RestBase 0 => b.2.1)) out f).comp ht

private def screenedRestConjugate (c : Constants) (ϑ : Cutoff) (n : ℕ) (t : ℝ) :
    screenedRestColumns n →L[ℂ] screenedRestColumns n := by
  let T := activeRestConjugate c ϑ n t
  let F := (LinearMap.pi fun i : Spins 2 => T.toLinearMap.comp
    ((LinearMap.proj i).comp (screenedRestColumns n).subtype))
  have hF (u : screenedRestColumns n) : F u ∈ screenedRestColumns n := by
    let h := (measurable_fst.comp measurable_snd : Measurable (fun b : Shell n × RestBase 0 => b.2.1))
    have h₁ := productRadialPhase_screen ϑ n (t / c.hbar) u.val u.property
    have h₂ := ae_radialProductOperator_screen
      (μ := (volume : Measure (Shell n)).prod (restBaseVolume 0))
      (measurable_snd.comp measurable_snd : Measurable (fun b : Shell n × RestBase 0 => b.2.2))
      (starRadialOperator ϑ) _ h₁
    exact productRadialPhase_screen ϑ n (-(t / c.hbar)) _ h₂
  refine (F.codRestrict _ hF).mkContinuous ‖T‖ ?_
  intro u
  change ‖fun i => T (u.val i)‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i
  exact (T.le_opNorm (u.val i)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (f := u.val) i) (norm_nonneg _))

private def screenedRestConjugateDifference (c : Constants) (ϑ : Cutoff) (n : ℕ) (out : Bool)
    (t : ℝ) : screenedRestColumns n →L[ℂ] screenedRestColumns n :=
  screenedRestConjugate c ϑ n t - (if out then Complex.I else -Complex.I) • 1

private theorem screenedRestConjugateDifference_dual (c : Constants) (ϑ : Cutoff) (n : ℕ)
    (out : Bool) (F : StrongDual ℂ (screenedRestColumns n)) :
    Tendsto (fun t => ‖F.comp (screenedRestConjugateDifference c ϑ n out t)‖)
      (times out) (𝓝 0) := by
  let σ := if out then Complex.I else -Complex.I
  let D (t : ℝ) := activeRestConjugate c ϑ n t - σ • (1 : ActiveRestL2 n →L[ℂ] ActiveRestL2 n)
  apply screenedColumns_dual_tendsto (screenedRestColumns n) (times out) _ D
  · intro t u i
    rfl
  · intro v
    have h (t : ℝ) : (D t).adjoint = -D t := by
      have hs : conj σ = -σ := by cases out <;> simp [σ]
      apply ContinuousLinearMap.ext
      intro u
      apply ext_inner_right ℂ
      intro w
      rw [adjoint_inner_left]
      have hT := (activeRestConjugate c ϑ n t).adjoint_inner_left w u
      rw [activeRestConjugate_adjoint, neg_apply, inner_neg_left] at hT
      simp only [D, sub_apply, smul_apply, one_apply_eq_self, neg_apply, inner_neg_left,
        inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, hs]
      linear_combination -hT
    have ht := (activeRestConjugate_tendsto c ϑ n out v).sub_const (σ • v)
    rw [sub_self] at ht
    simpa only [h, D, neg_apply, sub_apply, smul_apply, one_apply_eq_self, neg_zero] using ht.neg

private def conjugateActiveColumnsCLM (ϑ : Cutoff) (W : Windows) (n : ℕ) (t : ℝ) :
    x.H.E →L[ℂ] AllActiveColumns n :=
  ContinuousLinearMap.pi fun a => (screenedRestReturnCLM c ϑ n).comp
    ((screenedRestConjugate c ϑ n t).comp (maskedRestInputCLM ϑ W n a))

private theorem conjugateActiveColumnsCLM_eq (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (u : x.H.E) (t : ℝ) :
    conjugateActiveColumnsCLM ϑ W n t u = starConjugateActiveColumns ϑ W n u t := rfl

private def conjugateActiveColumnsDifference (ϑ : Cutoff) (W : Windows) (n : ℕ) (out : Bool)
    (t : ℝ) : x.H.E →L[ℂ] AllActiveColumns n :=
  ContinuousLinearMap.pi fun a => (screenedRestReturnCLM c ϑ n).comp
    ((screenedRestConjugateDifference c ϑ n out t).comp (maskedRestInputCLM ϑ W n a))

private theorem conjugateActiveColumnsDifference_apply (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (out : Bool) (t : ℝ) (u : x.H.E) :
    conjugateActiveColumnsDifference ϑ W n out t u =
      conjugateActiveColumnsCLM ϑ W n t u -
      (if out then Complex.I else -Complex.I) • rawActiveColumnsCLM ϑ W n u := by
  funext a
  simp only [conjugateActiveColumnsDifference, conjugateActiveColumnsCLM, rawActiveColumnsCLM,
    pi_apply, comp_apply, screenedRestConjugateDifference, sub_apply, smul_apply, one_apply_eq_self,
    map_sub, map_smul, Pi.sub_apply, Pi.smul_apply]

private theorem conjugateActiveColumnsDifference_strong (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (out : Bool) (u : x.H.E) :
    Tendsto (fun t => conjugateActiveColumnsDifference ϑ W n out t u) (times out) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro a
  apply tendsto_pi_nhds.mpr
  intro i
  exact delayMaskedStar_return_tendsto ϑ W n u a out i

private theorem conjugateActiveColumnsDifference_dual_bound (ϑ : Cutoff) (W : Windows) (n : ℕ)
    (out : Bool) (F : StrongDual ℂ (AllActiveColumns n)) :
    ∃ b : ℝ → ℝ, (∀ t, 0 ≤ b t) ∧ Tendsto b (times out) (𝓝 0) ∧
      ∀ t (v : x.H.E), ‖F (conjugateActiveColumnsDifference ϑ W n out t v)‖ ≤ b t * ‖v‖ := by
  classical
  let Z := screenedRestConjugateDifference c ϑ n out
  let R := screenedRestReturnCLM c ϑ n
  let U (a : Spins n) : x.H.E →L[ℂ] screenedRestColumns n := maskedRestInputCLM ϑ W n a
  let ℓ (a : Spins n) : StrongDual ℂ (screenedRestColumns n) :=
    (F.comp (ContinuousLinearMap.single (R := ℂ) (φ := fun _ : Spins n => Spins 2 → ActiveColumn n) a)).comp R
  let b (t : ℝ) := ∑ a, ‖(ℓ a).comp (Z t)‖ * ‖U a‖
  refine ⟨b, fun t => Finset.sum_nonneg fun a _ => mul_nonneg
    ((ℓ a).comp (Z t)).opNorm_nonneg (U a).opNorm_nonneg, ?_, ?_⟩
  · simpa only [b, zero_mul, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun a _ =>
        (screenedRestConjugateDifference_dual c ϑ n out (ℓ a)).mul_const ‖U a‖)
  · intro t v
    let z := conjugateActiveColumnsDifference ϑ W n out t v
    change ‖F z‖ ≤ _
    have hz (a : Spins n) : z a = R (Z t (U a v)) := rfl
    have hf : F z = ∑ a, (ℓ a).comp (Z t) (U a v) := by
      calc
        _ = F (∑ a, Pi.single a (z a)) := by rw [Finset.univ_sum_single]
        _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [hz]; rfl
    rw [hf]
    calc
      _ ≤ ∑ a, ‖(ℓ a).comp (Z t) (U a v)‖ := norm_sum_le _ _
      _ ≤ ∑ a, (‖(ℓ a).comp (Z t)‖ * ‖U a‖) * ‖v‖ := Finset.sum_le_sum fun a _ =>
        (((ℓ a).comp (Z t)).le_opNorm (U a v)).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((U a).le_opNorm v) (norm_nonneg _))
      _ = _ := (Finset.sum_mul _ _ _).symm

end QG.Scalar.Scattering
