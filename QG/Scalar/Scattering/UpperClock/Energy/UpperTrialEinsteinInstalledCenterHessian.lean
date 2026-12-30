import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterHessian
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterCoefficientBounds
import Mathlib.Analysis.Normed.Operator.Extend
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterContinuity

/-! Bounds for the literal Einstein center Hessian, with the installed Fourier localizer. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

/-- The installed localizer is contractive in the unweighted phase norm:
the two tapers, bump multiplication, and screen are all contractions. -/
theorem trialEinsteinInstalledLocalizer_weakContraction
    {η θ θ' : Space3 → ℝ} {A R : ℝ} (L : TrialEinsteinCenterOperators η θ θ' A R)
    (hg : Measurable (fun y : Space3 => η (A⁻¹ • y)))
    (hG : ∀ y : Space3, |η (A⁻¹ • y)| ≤ 1)
    (hgi : Integrable (fun y : Space3 => η (A⁻¹ • y)))
    (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1)
    (b : Space3) {B : ℝ} (hf : trialEinsteinMultiplierBound (trialEinsteinPositionBump η A b) B)
    (x : E) : weakNorm (L.localize b x) ≤ weakNorm x := by
  let U := trialEinsteinTaperedPosition hθ (taper_abs hθ₁)
  let V := trialEinsteinTaperedPosition hθ' (taper_abs hθ'₁)
  let p := U (weakHilbert x)
  let q := trialEinsteinCenterMultiply (trialEinsteinPositionBump η A b) p
  have hU : ‖U‖ ≤ 1 := trialEinsteinTaperedPosition_norm _ _
  have hV : ‖V.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact trialEinsteinTaperedPosition_norm _ _
  have hq : ‖q‖ ≤ ‖p‖ := by
    refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans_eq (one_mul _)
    filter_upwards [trialEinsteinCenterMultiply_ae hf p] with y hy
    change ‖q y‖ ≤ 1 * ‖p y‖
    rw [show q y = _ from hy, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hG (y-b)) (norm_nonneg _)
  have he : weakHilbert (L.localize b x) = hilbertFreeSpace.starProjection (V.adjoint q) :=
    trialEinsteinInstalledLocalizer_eq L hg hG hgi hθ hθ₁ hθR hθ' hθ'₁ b hf x
  change ‖weakHilbert (L.localize b x)‖ ≤ ‖weakHilbert x‖
  rw [he]
  calc
    _ ≤ ‖V.adjoint q‖ := hilbertFreeSpace.norm_starProjection_apply_le _
    _ ≤ ‖q‖ := (V.adjoint.le_opNorm q).trans
      ((mul_le_mul_of_nonneg_right hV (norm_nonneg _)).trans_eq (one_mul _))
    _ ≤ ‖p‖ := hq
    _ ≤ _ := (U.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hU (norm_nonneg _)).trans_eq (one_mul _))

/-- Uniform strong operator and weak vector bounds for the installed localizer
and the weak adjoint needed by the center gradient. -/
theorem trialEinsteinInstalledLocalizer_bounds
    {η : Space3 → ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hη₀ : ∀ b, |η b| ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {θ θ' : Space3 → ℝ} {A R : ℝ}
      (L : TrialEinsteinCenterOperators η θ θ' A R),
      1 ≤ A → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
      (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
      Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
      ∃ P : TrialEinsteinCenterPullback L, ∀ b,
        ‖L.localize b‖ ≤ K ∧ ‖P.localizeAdjoint b‖ ≤ K ∧
          ∀ x, weakNorm (L.localize b x) ≤ weakNorm x := by
  obtain ⟨B, hB, hStrong⟩ := trialEinsteinInstalledLocalizer_strongPullback hη hηc hη₀
  obtain ⟨U, _, hBump⟩ := trialEinsteinPositionBump_multiplier_uniform hη hηc hη₀
  let F := phaseEquiv.toContinuousLinearMap
  let G := phaseEquiv.symm.toContinuousLinearMap
  let K := 1 + ‖F‖ * (13 * B) * ‖G‖
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hK : 1 ≤ K := by
    dsimp only [K]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨K, hK, ?_⟩
  intro θ θ' A R L hA hθ hθ₁ hθR hθ' hθ'₁
  obtain ⟨P, hP⟩ := hStrong L hA hθ hθ₁ hθR hθ' hθ'₁
  have hOperator (T : E →L[ℝ] E) (hT : ∀ x, ‖G (T x).val‖ ≤ 13 * B * ‖G x.val‖) :
      ‖T‖ ≤ K := by
    apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hK)
    intro x
    calc
      ‖T x‖ = ‖F (G (T x).val)‖ := by
        change ‖(T x).val‖ = ‖phaseEquiv (phaseEquiv.symm (T x).val)‖
        rw [phaseEquiv.apply_symm_apply]
      _ ≤ ‖F‖ * ‖G (T x).val‖ := F.le_opNorm _
      _ ≤ ‖F‖ * (13 * B * (‖G‖ * ‖x‖)) := mul_le_mul_of_nonneg_left
        ((hT x).trans (mul_le_mul_of_nonneg_left (G.le_opNorm x.val) (by positivity))) (norm_nonneg _)
      _ = (K - 1) * ‖x‖ := by dsimp only [K]; ring
      _ ≤ K * ‖x‖ := mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (norm_nonneg _)
  have hg : Measurable (fun y : Space3 => η (A⁻¹ • y)) := by
    exact hη.continuous.measurable.comp (by fun_prop)
  have hgi : Integrable (fun y : Space3 => η (A⁻¹ • y)) :=
    (hη.continuous.integrable_of_hasCompactSupport hηc).comp_smul
      (inv_ne_zero (zero_lt_one.trans_le hA).ne')
  exact ⟨P, fun b => ⟨hOperator _ (fun x => (hP b x).1), hOperator _ (fun x => (hP b x).2),
    trialEinsteinInstalledLocalizer_weakContraction L hg (fun y => hη₀ _) hgi
      hθ hθ₁ hθR hθ' hθ'₁ b (hBump A hA b)⟩⟩

/-- The center-integrated second derivative of the installed mass has
degree-uniform weak cost over all admissible cutoffs, tapers and centers. -/
theorem trialEinsteinInstalledCenterHessian_bound (c : Constants)
    {η : Space3 → ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hη₀ : ∀ b, |η b| ≤ 1) :
    ∃ K r C : ℝ, 1 ≤ K ∧ 0 < r ∧ 0 < C ∧
      ∀ {θ θ' : Space3 → ℝ} {A R : ℝ} (L : TrialEinsteinCenterOperators η θ θ' A R),
        1 ≤ A → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
        (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
        Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
        ∀ (N : ℕ) {t β : ℝ} (x : E),
          0 ≤ β → β ≤ t → K * t ≤ r → ‖x‖ ≤ t → weakNorm x ≤ t →
          ∀ v w : E, |fderiv ℝ (fderiv ℝ (trialEinsteinCenterMass L c N β)) x v w| ≤
            C * t ^ 5 * weakNorm v * weakNorm w := by
  obtain ⟨K, hK, hLocalized⟩ := trialEinsteinInstalledLocalizer_bounds hη hηc hη₀
  obtain ⟨r, C, hr, hC, hHessian⟩ := trialEinsteinCenterHessian_integral_bound c hK
    (D := 1) zero_le_one
  refine ⟨K, r, C, hK, hr, hC, ?_⟩
  intro θ θ' A R L hA hθ hθ₁ hθR hθ' hθ'₁ N t β x hβ hβt ht hxs hxw v w
  obtain ⟨_, hLoc⟩ := hLocalized L hA hθ hθ₁ hθR hθ' hθ'₁
  have hStrong b := (hLoc b).1
  have hWave (u z : E) := trialEinsteinTaperedPosition_pair L hθ (taper_abs hθ₁) hθR u z
  have hWaveStrong (u z : E) : (∫ b, ‖L.wave b u‖ * ‖L.wave b z‖) ≤
      ‖weakHilbert‖ ^ 2 * ‖u‖ * ‖z‖ := by
    refine (hWave u z).2.trans ?_
    exact (mul_le_mul (weakHilbert.le_opNorm u) (weakHilbert.le_opNorm z) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hU := trialEinsteinInstalledWave_continuous L hθ hθ₁ hθR
  have hKc := trialEinsteinInstalledLocalizer_continuous L hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁
  have hMeas (u z : E) :
      AEStronglyMeasurable (fun b => trialEinsteinCenterHessian L c N β x b u z) volume :=
    (trialEinsteinCenterHessian_continuous c L hU hKc N β x u z).aestronglyMeasurable
  rw [trialEinsteinCenterMass_hessian_of_continuous c L hU hKc hStrong
    (fun u z => (hWave u z).1) hWaveStrong N β x v w]
  exact hHessian L N x hβ hβt ht hxs hxw hStrong
    (fun b z => ((hLoc b).2.2 z).trans (le_mul_of_one_le_left (norm_nonneg _) hK))
    (fun u z => (hWave u z).1) (fun u z => by simpa only [one_mul] using (hWave u z).2) hMeas v w

open private weakHilbert_mem from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPullback
open private weakHilbert_injective from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalizationAdjoint
open private deweightPhase deweightPhase_screen deweight_measurable deweight_bound
  weakHilbert_eq_deweight phaseRealMul_adjoint from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeightTransport

private abbrev H := ↥hilbertFreeSpace
private local instance : NormedAddCommGroup (H →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (H →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private def weakEmbedding : E →L[ℝ] H := weakHilbert.codRestrict hilbertFreeSpace weakHilbert_mem

private theorem weakEmbedding_dense : DenseRange weakEmbedding := by
  let T : H →L[ℝ] H := (deweightPhase.comp hilbertFreeSpace.subtypeL).codRestrict
    hilbertFreeSpace (fun z => deweightPhase_screen z.property)
  have hT (z : E) : T ⟨phaseEquiv.symm z.val, by
      change phaseEquiv (phaseEquiv.symm z.val) ∈ freeSpace
      rw [phaseEquiv.apply_symm_apply]
      exact z.property⟩ = weakEmbedding z := by
    apply Subtype.ext
    exact (weakHilbert_eq_deweight z).symm
  have hr : range T = range weakEmbedding := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      let q : E := ⟨phaseEquiv z.val, z.property⟩
      have he : phaseEquiv.symm q.val = z.val := phaseEquiv.symm_apply_apply z.val
      exact ⟨q, (hT q).symm.trans (congrArg T (Subtype.ext he))⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, hT z⟩
  have hinj : Function.Injective T := by
    intro a b hab
    let p : E := ⟨phaseEquiv a.val, a.property⟩
    let q : E := ⟨phaseEquiv b.val, b.property⟩
    have ha : phaseEquiv.symm p.val = a.val := phaseEquiv.symm_apply_apply a.val
    have hb : phaseEquiv.symm q.val = b.val := phaseEquiv.symm_apply_apply b.val
    have hp : T a = weakEmbedding p := by
      rw [← hT p]
      exact congrArg T (Subtype.ext ha.symm)
    have hq : T b = weakEmbedding q := by
      rw [← hT q]
      exact congrArg T (Subtype.ext hb.symm)
    have hw : weakHilbert p = weakHilbert q := congrArg Subtype.val (hp.symm.trans (hab.trans hq))
    exact Subtype.ext (phaseEquiv.injective (congrArg Subtype.val (weakHilbert_injective hw)))
  have ha : T.adjoint = T := by
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
    intro p q
    change ⟪deweightPhase p.val, q.val⟫_ℝ = ⟪p.val, deweightPhase q.val⟫_ℝ
    have hd : deweightPhase.adjoint = deweightPhase := phaseRealMul_adjoint deweight_measurable deweight_bound
    calc
      _ = ⟪deweightPhase.adjoint p.val, q.val⟫_ℝ := by rw [hd]
      _ = _ := by rw [ContinuousLinearMap.adjoint_inner_left]
  have hk : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hc := T.orthogonal_ker
  rw [ha, hk, Submodule.bot_orthogonal_eq_top] at hc
  rw [denseRange_iff_closure_range, ← hr]
  change (T.range.topologicalClosure : Set H) = univ
  rw [← hc]
  exact Submodule.top_coe

/-- The weak Hessian extends uniquely to the original screened $L^2$ space,
with exactly the bound on the strong pairs. -/
theorem trialEinsteinCenterHessian_weakExtension (A : E →L[ℝ] E →L[ℝ] ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ v w : E, |A v w| ≤ M * weakNorm v * weakNorm w) :
    ∃! B : H →L[ℝ] H →L[ℝ] ℝ,
      (∀ v w : E, B (weakEmbedding v) (weakEmbedding w) = A v w) ∧ ‖B‖ ≤ M := by
  let e := weakEmbedding.toLinearMap
  have hd : DenseRange e := weakEmbedding_dense
  have hA' (v w : E) : ‖A v w‖ ≤ (M * ‖e v‖) * ‖e w‖ := hA v w
  let D (v : E) := (A v).toLinearMap.extendOfNorm e
  have hD (v w : E) : D v (e w) = A v w := LinearMap.extendOfNorm_eq hd ⟨_, hA' v⟩ w
  let J : E →ₗ[ℝ] (H →L[ℝ] ℝ) :=
    { toFun := D
      map_add' := fun v w => by
        ext x
        refine hd.induction_on x (isClosed_eq (D (v+w)).continuous ((D v).continuous.add (D w).continuous)) ?_
        intro y
        simp only [hD, map_add, add_apply]
      map_smul' := fun r v => by
        ext x
        refine hd.induction_on x (isClosed_eq (D (r • v)).continuous ((D v).continuous.const_smul r)) ?_
        intro y
        simp only [hD, map_smul, smul_apply, RingHom.id_apply] }
  have hJ (v : E) : ‖J v‖ ≤ M * ‖e v‖ :=
    LinearMap.opNorm_extendOfNorm_le hd (mul_nonneg hM (norm_nonneg _)) (hA' v)
  let B := J.extendOfNorm e
  have hB (v w : E) : B (e v) (e w) = A v w := by
    change (J.extendOfNorm e) (e v) (e w) = _
    rw [LinearMap.extendOfNorm_eq hd ⟨M, hJ⟩ v]
    exact hD v w
  refine ⟨B, ⟨hB, LinearMap.opNorm_extendOfNorm_le hd hM hJ⟩, ?_⟩
  intro G hG
  ext a b : 2
  refine hd.induction_on a
    (isClosed_eq (G.flip b).continuous (B.flip b).continuous) ?_
  intro u
  refine hd.induction_on b
    (isClosed_eq (G (e u)).continuous (B (e u)).continuous) ?_
  intro v
  exact (hG.1 u v).trans (hB u v).symm

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- The actual installed center-mass Hessian has a unique extension to
screened physical $L^2$, with norm at most $C t^5$. -/
theorem trialEinsteinInstalledCenterHessian_weakExtension (c : Constants)
    {η : Space3 → ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hη₀ : ∀ b, |η b| ≤ 1) :
    ∃ K r C : ℝ, 1 ≤ K ∧ 0 < r ∧ 0 < C ∧
      ∀ {θ θ' : Space3 → ℝ} {A R : ℝ} (L : TrialEinsteinCenterOperators η θ θ' A R),
        1 ≤ A → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
        (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
        Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
        ∀ (N : ℕ) {t β : ℝ} (x : E),
          0 ≤ β → β ≤ t → K * t ≤ r → ‖x‖ ≤ t → weakNorm x ≤ t →
          ∃! B : H →L[ℝ] H →L[ℝ] ℝ,
            (∀ v w : E, B (weakEmbedding v) (weakEmbedding w) =
              fderiv ℝ (fderiv ℝ (trialEinsteinCenterMass L c N β)) x v w) ∧ ‖B‖ ≤ C * t ^ 5 := by
  obtain ⟨K, r, C, hK, hr, hC, hHess⟩ := trialEinsteinInstalledCenterHessian_bound c hη hηc hη₀
  refine ⟨K, r, C, hK, hr, hC, ?_⟩
  intro θ θ' A R L hA hθ hθ₁ hθR hθ' hθ'₁ N t β x hβ hβt ht hxs hxw
  exact trialEinsteinCenterHessian_weakExtension _
    (mul_nonneg hC.le (pow_nonneg (hβ.trans hβt) _))
    (hHess L hA hθ hθ₁ hθR hθ' hθ'₁ N x hβ hβt ht hxs hxw)

end QG.Scalar.Scattering
