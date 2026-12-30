import QG.Scalar.BlackHoles.Evaporation.Clock.ClockRecoilFubini
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockAgeRetention

/-! The clock support comparison on complete recoil L² fibres. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Microscopic (scaledPackingTaper PackedRadialKeys)
open QG.Canonical.BH.IdleLaw (RecoilSpace RecoilTransform)
open private radialWindow packingPlateau from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention
open private taper_memLp taper_integrable from QG.Scalar.BlackHoles.Evaporation.Clock.ClockTaperedRetention
open private sub_sq_le taper_change from QG.Scalar.BlackHoles.Evaporation.Clock.ClockAgeRetention
open private oldLp_integral_sq from QG.Scalar.BlackHoles.Evaporation.Observations.OldAxisPlancherel

namespace QG.Scalar.Evaporation.ClockAgeRetentionLp

open ClockRecoilFubini (recoil_inverse_age_support ageCurry ageCurry_ae)
open ClockAngularFourierLp (angular angular_symm_real_ae)

variable {s : IdleLaw.Setting} {H : Hilbert}

private abbrev RadialLp (H : Hilbert) := Lp H.E 2 (volume : Measure ℝ)

private theorem norm_sq (u : RadialLp H) : ‖u‖ ^ 2 = ∫ k, ‖u k‖ ^ 2 := by
  simpa only [Lp.toLp_coeFn] using (oldLp_integral_sq (Lp.memLp u)).symm

private theorem transform_congr {u v : ℝ → H.E} (h : u =ᵐ[volume] v) :
    TerminalSpectatorTail.transform u = TerminalSpectatorTail.transform v := by
  funext t
  unfold TerminalSpectatorTail.transform
  congr 1
  exact integral_congr_ae (h.mono fun k hk => congrArg (fun z => cis (t*k) • z) hk)

/-- The loss bound only uses L² for the age-supported reference. The
smooth physical taper alone gives the integrability of the section
whose time trace is integrated. -/
theorem age_tail_le (hs : 0 < reserve s) {u : ℝ → H.E}
    (hu : MemLp u 2 volume) (v : RadialLp H)
    (hage : ∀ᵐ t ∂volume.restrict (radialWindow s)ᶜ, angular.symm v t = 0) :
    (∫ t in (radialWindow s)ᶜ,
      ‖TerminalSpectatorTail.transform (ClockTaperedRetention.tapered s u) t‖ ^ 2) ≤
      2 * ((∫ k, (1 - scaledPackingTaper s k ^ 2) * ‖u k‖ ^ 2) +
        ∫ k, ‖u k - v k‖ ^ 2) := by
  let w := ClockTaperedRetention.tapered s u
  let hW := taper_memLp hs hu
  let W := hW.toLp w
  have hRep : W =ᵐ[volume] w := hW.coeFn_toLp
  have hI : Integrable (⇑W) := (taper_integrable hs hu).congr hRep.symm
  have hInv : angular.symm W =ᵐ[volume] TerminalSpectatorTail.transform w :=
    (angular_symm_real_ae W hI).trans (ae_of_all _ fun t => congrFun (transform_congr hRep) t)
  let d : RadialLp H := angular.symm (W - v)
  have hd : Integrable (fun t => ‖d t‖ ^ 2) := (Lp.memLp d).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hTime : d =ᵐ[volume.restrict (radialWindow s)ᶜ] TerminalSpectatorTail.transform w := by
    have hDiff : d =ᵐ[volume] fun t => angular.symm W t - angular.symm v t := by
      dsimp only [d]
      rw [map_sub]
      exact Lp.coeFn_sub _ _
    filter_upwards [ae_mono Measure.restrict_le_self hDiff, ae_mono Measure.restrict_le_self hInv,
      hage] with t hDiff' ht hV
    rw [hDiff', ht, hV, sub_zero]
  have hFreq : (W - v : RadialLp H) =ᵐ[volume] fun k => w k - v k := by
    filter_upwards [Lp.coeFn_sub W v, hRep] with k hD hW
    simp only [hD, Pi.sub_apply, hW]
  have hd₁ := (hW.sub hu).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hd₂ := (hu.sub (Lp.memLp v)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  calc
    _ = ∫ t in (radialWindow s)ᶜ, ‖d t‖ ^ 2 :=
      integral_congr_ae (hTime.symm.mono fun _ h => by rw [h])
    _ ≤ ∫ t, ‖d t‖ ^ 2 := setIntegral_le_integral hd (ae_of_all _ fun _ => sq_nonneg _)
    _ = ‖W - v‖ ^ 2 := by rw [← norm_sq, show d = angular.symm (W - v) from rfl,
      LinearIsometryEquiv.norm_map]
    _ = ∫ k, ‖w k - v k‖ ^ 2 := by
      rw [norm_sq]
      exact integral_congr_ae (hFreq.mono fun _ h => congrArg (fun z : H.E => ‖z‖ ^ 2) h)
    _ ≤ ∫ k, 2 * (‖w k - u k‖ ^ 2 + ‖u k - v k‖ ^ 2) :=
      integral_mono ((hW.sub (Lp.memLp v)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
        ((hd₁.add hd₂).const_mul _) (fun k => sub_sq_le (w k) (u k) (v k))
    _ = 2 * ((∫ k, ‖w k - u k‖ ^ 2) + ∫ k, ‖u k - v k‖ ^ 2) := by
      rw [integral_const_mul]
      exact congrArg (2 * ·) (integral_add hd₁ hd₂)
    _ ≤ _ := by linarith [taper_change hs hu]

/-- Each momentum fibre of the original recoil transform has a
reference with exact age support, using just a supported product
L² vector. -/
theorem age_tail_recoil (hs : 0 < reserve s) (T : RecoilTransform H) (ref : RecoilSpace H)
    (hAge : ∀ᵐ q ∂volume, q.1 ∉ radialWindow s → ref q = 0) (u : RecoilSpace H) :
    ∀ᵐ k ∂volume,
      (∫ t in (radialWindow s)ᶜ,
        ‖TerminalSpectatorTail.transform
          (ClockTaperedRetention.tapered s (fun η => T.fourier u (η,k))) t‖ ^ 2) ≤
        2 * ((∫ η, (1 - scaledPackingTaper s η ^ 2) * ‖T.fourier u (η,k)‖ ^ 2) +
          ∫ η, ‖T.fourier u (η,k) - T.fourier ref (η,k)‖ ^ 2) := by
  filter_upwards [recoil_inverse_age_support T ref measurableSet_Icc hAge,
    ageCurry_ae (T.fourier u), ageCurry_ae (T.fourier ref)] with k hSupport hU hRef
  let v := ageCurry (T.fourier ref) k
  have hLp : MemLp (fun η => T.fourier u (η,k)) 2 volume :=
    (memLp_congr_ae hU).mp (Lp.memLp (ageCurry (T.fourier u) k))
  have hV : ∀ᵐ t ∂volume.restrict (radialWindow s)ᶜ, angular.symm v t = 0 := by
    filter_upwards [ae_mono Measure.restrict_le_self hSupport,
      ae_restrict_mem measurableSet_Icc.compl] with t ht hOut
    exact ht hOut
  have hEq : (∫ η, ‖T.fourier u (η,k) - v η‖ ^ 2) =
      ∫ η, ‖T.fourier u (η,k) - T.fourier ref (η,k)‖ ^ 2 :=
    integral_congr_ae (hRef.mono fun η h => congrArg (fun z : H.E => ‖T.fourier u (η,k) - z‖ ^ 2) h)
  rw [← hEq]
  exact age_tail_le hs hLp v hV

end QG.Scalar.Evaporation.ClockAgeRetentionLp
