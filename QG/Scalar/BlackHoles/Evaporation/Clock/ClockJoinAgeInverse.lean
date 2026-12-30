import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinAdmission

/-! The original join adjoint acts isometrically on the full age line.
A packed read therefore pays its spectral deficit once and its original
join admission deficit once, before any cut of the recovered section. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 550000

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Recognition QG.Witness
open QG.Scalar.Microscopic
open scoped InnerProductSpace Topology

namespace QG.Scalar.Evaporation.ClockJoinAgeInverse

open ClockAngularFourierLp ClockJoinedPlateau ClockJoinAdmission ClockJoinCountWindow
open ClockJoinOpticalBudget
open private lifted_action from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2
open private joinedLp_ae from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinedPlateau
open private norm_sq from QG.Scalar.BlackHoles.Evaporation.Clock.ClockAngularFourierLp
open private projected_memLp from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention

variable {c : Constants} (x : Realized c) (h : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting)

local notation "J" => openingWaveCombine x h s

private abbrev Age (K : Hilbert) := Lp K.E 2 (volume : Measure ℝ)

private theorem adjoint_norm (b : ℝ) (v : x.H.E) :
    ‖((J).mix b).adjoint v‖ = ‖v‖ := by
  let M := (J).mix b
  have hCo : M (M.adjoint v) = v := physicalWaveCombine_coisometry x h s _ _ _ b v
  have hSq : ‖M.adjoint v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      M.adjoint_inner_left]
    rw [show M (M.adjoint v) = v from hCo]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp hSq

/-- The genuine adjoint is strongly continuous at all real dates. This
uses the native coisometry and the already verified strong forward law. -/
theorem join_adjoint_continuous (v : x.H.E) :
    Continuous (fun b => ((J).mix b).adjoint v) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let w := ((J).mix a).adjoint v
  have hEq (b : ℝ) : ‖((J).mix b).adjoint v - w‖ =
      Real.sqrt (‖v‖ ^ 2 - 2 * (⟪(J).mix b w, v⟫_ℂ).re + ‖v‖ ^ 2) := by
    have hSq : ‖((J).mix b).adjoint v - w‖ ^ 2 =
        ‖v‖ ^ 2 - 2 * (⟪(J).mix b w, v⟫_ℂ).re + ‖v‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), adjoint_norm x h s b,
        show ‖w‖ = ‖v‖ from adjoint_norm x h s a v, inner_re_symm]
      rw [((J).mix b).adjoint_inner_right, RCLike.re_eq_complex_re]
    rw [← hSq, Real.sqrt_sq (norm_nonneg _)]
  have hC : Continuous (fun b => ‖((J).mix b).adjoint v - w‖) := by
    have hRe := Complex.continuous_re.comp
      ((PhysicalOpeningContinuation.join_continuous x h s w).inner
        (continuous_const : Continuous (fun _ : ℝ => v)))
    exact (Real.continuous_sqrt.comp ((continuous_const.sub (continuous_const.mul hRe)).add
      continuous_const)).congr (fun b => (hEq b).symm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ha : ‖((J).mix a).adjoint v - w‖ = 0 := by simp [w]
  have hlim : Tendsto (fun b => ‖((J).mix b).adjoint v - w‖) (𝓝 a)
      (𝓝 ‖((J).mix a).adjoint v - w‖) := hC.continuousAt
  rwa [ha] at hlim

private def inverseValue (v : Age x.H) (t : ℝ) : (J).total.E :=
  ((J).mix (t - opens s)).adjoint (v t)

private theorem inverseValue_memLp (v : Age x.H) :
    MemLp (inverseValue x h s v) 2 volume := by
  have hm : AEStronglyMeasurable (inverseValue x h s v) volume :=
    lifted_action (T := fun u b => ((J).mix b).adjoint u)
    (fun _ => ContinuousLinearMap.continuous _) (fun u =>
      (join_adjoint_continuous x h s u).stronglyMeasurable)
    (measurable_id.sub measurable_const) (Lp.memLp v).aestronglyMeasurable
  exact (Lp.memLp v).norm.mono' hm (ae_of_all _ fun t =>
    (adjoint_norm x h s (t - opens s) (v t)).le)

/-- The canonical section recovered by the pointwise adjoint of the
same original dated opening. -/
def inverseLp (v : Age x.H) : Age (J).total :=
  (inverseValue_memLp x h s v).toLp _

private theorem inverseLp_ae (v : Age x.H) :
    inverseLp x h s v =ᵐ[volume] inverseValue x h s v :=
  (inverseValue_memLp x h s v).coeFn_toLp

theorem inverseLp_dist_sq (v w : Age x.H) :
    ‖inverseLp x h s v - inverseLp x h s w‖ ^ 2 = ‖v - w‖ ^ 2 := by
  rw [norm_sq, norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (inverseLp x h s v) (inverseLp x h s w), Lp.coeFn_sub v w,
    inverseLp_ae x h s v, inverseLp_ae x h s w] with t h₁ h₂ hv hw
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, hv, hw, inverseValue, inverseValue, ← map_sub, adjoint_norm]

/-- Exact integrated failure mass of the original age-conditioned
inverse, before using the count window or any optical approximation. -/
theorem inverse_join_deficit (u : Age (J).total) :
    ‖u - inverseLp x h s (joinedLp x h s u)‖ ^ 2 =
      ‖u‖ ^ 2 - ‖joinedLp x h s u‖ ^ 2 := by
  let v := joinedLp x h s u
  let z := inverseLp x h s v
  rw [norm_sq, norm_sq u, norm_sq v,
    ← integral_sub ((Lp.memLp u).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      ((Lp.memLp v).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u z, inverseLp_ae x h s v, joinedLp_ae x h s u]
    with t hs hz hv
  change (u - z) t = u t - z t at hs
  change z t = inverseValue x h s v t at hz
  change v t = joined x h s u t at hv
  rw [hs, hz, inverseValue, hv, joined]
  exact admission_inverse_deficit x h s (t - opens s) (u t)

theorem inverse_join_sq_le (u : Age (J).total) (cap : ℕ) {m : ℝ} (hm : 0 ≤ m)
    (hCap : ∀ᵐ t ∂volume, nativeJointCutoff x h s cap (u t) = u t)
    (G : ℝ → ℝ) (hG : Integrable G)
    (hBudget : ∀ᵐ t ∂volume, 2 * ∑ n ∈ Finset.range (cap + 1),
      opticalMarginIntensity x h s (t - opens s) m (u t) n ≤ G t) :
    ‖u - inverseLp x h s (joinedLp x h s u)‖ ^ 2 ≤ ∫ t, G t := by
  let z := inverseLp x h s (joinedLp x h s u)
  rw [norm_sq]
  refine integral_mono_ae ((Lp.memLp (u - z)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    hG ?_
  filter_upwards [Lp.coeFn_sub u z, inverseLp_ae x h s (joinedLp x h s u),
    joinedLp_ae x h s u, hCap, hBudget] with t hs hz hv hc hb
  change (u - z) t = u t - z t at hs
  change z t = inverseValue x h s (joinedLp x h s u) t at hz
  rw [hs, hz, inverseValue, hv, joined]
  exact (admission_inverse_sq_le x h s (t - opens s) m hm cap (u t) hc).trans hb

/-- The actual finite packed section, transformed back into the original
age line before applying the native inverse. -/
def packedAge (K : PackedRadialKeys s) (u : Age (J).total) : Age x.H :=
  let v := angular (joinedLp x h s u)
  angular.symm ((projected_memLp K v).toLp _)

theorem packedAge_dist_sq (K : PackedRadialKeys s) (u : Age (J).total) :
    let v := angular (joinedLp x h s u)
    ‖joinedLp x h s u - packedAge x h s K u‖ ^ 2 =
      ∫ k, ‖v k - ClockPackedVectorRetention.projected K v k‖ ^ 2 := by
  let v := angular (joinedLp x h s u)
  let w := (projected_memLp K v).toLp _
  change ‖joinedLp x h s u - angular.symm w‖ ^ 2 = _
  rw [← angular.norm_map (joinedLp x h s u - angular.symm w), map_sub,
    LinearIsometryEquiv.apply_symm_apply, norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub v w, (projected_memLp K v).coeFn_toLp] with k hSub hw
  change (v - w) k = v k - w k at hSub
  change w k = ClockPackedVectorRetention.projected K v k at hw
  rw [hSub, hw]

/-- Any checked packing bound combines with the microscopic admission
budget to control the actual recovered section on the two-wave carrier. -/
theorem inverse_packed_sq_le (K : PackedRadialKeys s) (u : Age (J).total)
    {a p : ℝ}
    (hAdmission : ‖u - inverseLp x h s (joinedLp x h s u)‖ ^ 2 ≤ a)
    (hPacked :
      let v := angular (joinedLp x h s u)
      (∫ k, ‖v k - ClockPackedVectorRetention.projected K v k‖ ^ 2) ≤ p) :
    ‖u - inverseLp x h s (packedAge x h s K u)‖ ^ 2 ≤ 2 * (a + p) := by
  let v := inverseLp x h s (joinedLp x h s u)
  let w := inverseLp x h s (packedAge x h s K u)
  have hp : ‖v - w‖ ^ 2 ≤ p := by
    rw [inverseLp_dist_sq, packedAge_dist_sq]
    exact hPacked
  have ht : ‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (u - v) (v - w)
  have ht₂ := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith only [ht₂, hAdmission, hp, sq_nonneg (‖u - v‖ - ‖v - w‖)]

end QG.Scalar.Evaporation.ClockJoinAgeInverse
