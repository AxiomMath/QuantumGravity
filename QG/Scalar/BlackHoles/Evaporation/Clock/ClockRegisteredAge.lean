import QG.Scalar.BlackHoles.Evaporation.Clock.ClockAgeRetentionLp
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockContinuedAge
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockStationaryRead

/-! The age-supported continuation supplies the time-error budget in
the actual registered resident and departed radial reads. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Opening Feed RecoilSpace fieldContinued)
open private packingPlateau radialWindow from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention
open private guardedRecoil_memLp from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPolygonPlaces
open private energy_eq from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPrecutAge
open scoped Classical ComplexConjugate

namespace QG.Scalar.Evaporation.ClockRegisteredAge

open ClockPolygonPlaces (guardedRecoil)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b}
  {T : QG.Canonical.BH.IdleLaw.Table B} (key : QG.Canonical.BH.IdleLaw.Live B)
  (G : Feed p (T.atKey key))

private theorem guarded_transform_error (u ref : RecoilSpace x.H) :
    (∫ k, ∫ η, ‖guardedRecoil key G u k η - guardedRecoil key G ref k η‖ ^ 2) ≤ ‖u - ref‖ ^ 2 := by
  let S : Set (Space3 × ℝ) := {q | ‖q.1‖ ≤ r key.val.1 ^ (3/4 : ℝ)}
  have hS : MeasurableSet S := (isClosed_le (continuous_norm.comp continuous_fst)
    continuous_const).measurableSet
  let U := G.recoil.fourier (u - ref)
  let W (q : Space3 × ℝ) := ‖U (q.2,q.1)‖ ^ 2
  have hI : Integrable W volume := by
    exact (integrable_swap_iff
      (f := fun q : Four => ‖U q‖ ^ 2)).mpr
      ((Lp.memLp U).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  let e (q : Space3 × ℝ) := ‖guardedRecoil key G u q.1 q.2 - guardedRecoil key G ref q.1 q.2‖ ^ 2
  have hEq : e =ᵐ[volume] S.indicator W := by
    have hSub : U = G.recoil.fourier u - G.recoil.fourier ref := map_sub _ _ _
    have hp := (Measure.measurePreserving_swap (μ := (volume : Measure Space3))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae
        (Lp.coeFn_sub (G.recoil.fourier u) (G.recoil.fourier ref))
    filter_upwards [hp] with q hq
    unfold e guardedRecoil
    by_cases h : q ∈ S
    · have hM : ‖q.1‖ ≤ r key.val.1 ^ (3/4 : ℝ) := h
      rw [indicator_of_mem h]
      change (G.recoil.fourier u - G.recoil.fourier ref : RecoilSpace x.H) (q.2,q.1) =
        _ at hq
      simp only [ite_eq_left hM, W, hSub, hq, Pi.sub_apply]
      rfl
    · have hM : ¬ ‖q.1‖ ≤ r key.val.1 ^ (3/4 : ℝ) := h
      rw [indicator_of_notMem h]
      simp [hM]
  calc
    _ = ∫ q, e q := (integral_prod e ((hI.indicator hS).congr hEq.symm)).symm
    _ = ∫ q, S.indicator W q := integral_congr_ae hEq
    _ ≤ ∫ q, W q := by
      rw [integral_indicator hS]
      exact setIntegral_le_integral hI (ae_of_all _ fun _ => sq_nonneg _)
    _ = _ := by
      rw [show (∫ q, W q) = ∫ q, ‖U q‖ ^ 2 from
        integral_prod_swap (fun q : Four => ‖U q‖ ^ 2)]
      rw [← energy_eq, LinearIsometryEquiv.norm_map]

/-- Both the exact physical momentum guard and the smooth packing
taper are retained. The squared cost of the inverse time window at
each momentum has a second term controlled on the full recoil L². -/
theorem guarded_time_error (hs : 0 < reserve key.val) {u ref : RecoilSpace x.H}
    (hAge : ∀ᵐ q ∂volume, q.1 ∉ radialWindow key.val → ref q = 0) :
    ∀ᵐ k ∂volume,
      (∫ t in (radialWindow key.val)ᶜ,
        ‖TerminalSpectatorTail.transform
          (ClockTaperedRetention.tapered key.val (guardedRecoil key G u k)) t‖ ^ 2) ≤
      2 * ((∫ η in (packingPlateau key.val)ᶜ, ‖guardedRecoil key G u k η‖ ^ 2) +
        ∫ η, ‖guardedRecoil key G u k η - guardedRecoil key G ref k η‖ ^ 2) := by
  filter_upwards [ClockAgeRetentionLp.age_tail_recoil hs G.recoil ref hAge u,
    guardedRecoil_memLp key G u] with k hk hLp
  have hD := ClockAgeRetention.taper_deficit_le hs hLp
  by_cases h : ‖k‖ ≤ r key.val.1 ^ (3/4 : ℝ)
  · have hU : guardedRecoil key G u k = fun η => G.recoil.fourier u (η,k) := by
      funext η
      exact ite_eq_left h
    have hR : guardedRecoil key G ref k = fun η => G.recoil.fourier ref (η,k) := by
      funext η
      exact ite_eq_left h
    rw [hU, hR]
    rw [hU] at hD
    linarith
  · simp [guardedRecoil, h, ClockTaperedRetention.tapered, TerminalSpectatorTail.transform]

/-- On an admitted frame all the old-precursor errors for a fixed
sign and slot pass to the same guarded momentum comparison. -/
theorem exists_guarded_comparison (M : QG.Scalar.Microscopic.PhysicalPackedContinuationL2.MeasurableInputs G)
    {g : Mat3} (hg : spinFrame g) (a : QG.Canonical.PartnerFrame.Signs) (z : QG.ScalarModel.BH.IdleLaw.Slot)
    (v : x.H.E) {u : RecoilSpace x.H} (hu : u =ᵐ[volume] fieldContinued G v g a z)
    (hs : 0 < reserve key.val) :
    ∃ ref : RecoilSpace x.H,
      (∀ᵐ q ∂volume, q.1 ∉ radialWindow key.val → ref q = 0) ∧
      ((∫ k, ∫ η, ‖guardedRecoil key G u k η - guardedRecoil key G ref k η‖ ^ 2) ≤
        (∑ l, ‖G.place z l‖) ^ 2 * ((T.atKey key).orient : ℝ) *
          ∑ j, ∫ η in (QG.Canonical.Precut.translatingWindow key.val)ᶜ,
            ‖G.precut.fourier (G.precut.guarded (G.old j v)) η‖ ^ 2) ∧
      ∀ᵐ k ∂volume,
        (∫ t in (radialWindow key.val)ᶜ,
          ‖TerminalSpectatorTail.transform
            (ClockTaperedRetention.tapered key.val (guardedRecoil key G u k)) t‖ ^ 2) ≤
        2 * ((∫ η in (packingPlateau key.val)ᶜ, ‖guardedRecoil key G u k η‖ ^ 2) +
          ∫ η, ‖guardedRecoil key G u k η - guardedRecoil key G ref k η‖ ^ 2) := by
  obtain ⟨ref, hAge, hBound⟩ := ClockContinuedAge.exists_age_comparison G M hg a z v
  refine ⟨ref, hAge, (guarded_transform_error key G u ref).trans ?_,
    guarded_time_error key G hs hAge⟩
  rw [energy_eq]
  refine le_trans (le_of_eq ?_) hBound
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u ref, hu] with q hq hU
  rw [hq, Pi.sub_apply, hU]

end QG.Scalar.Evaporation.ClockRegisteredAge
