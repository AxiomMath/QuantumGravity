import QG.Scalar.Laboratory.Newton.Flow.NewtonClippedEquation

/-! Smooth amplitude representatives of the low-band equation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_add x_add)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- The low-band path has smooth energy at every date and solves the
physical coordinate equation on the signed interval wherever the full
amplitude is in the strong phase ball. -/
theorem newton_band_curve {f : E → ℝ} {r D : ℝ}
    (h : NewtonInteraction f r D 1) (hr : 0 < r) (N : ℕ)
    {z v : Amp} (hz : X 2 z) (hv : X 2 v) {T : ℝ} (hT : 0 < T) :
    ∃ u : ℝ → Amp, u 0 =ᵐ[volume] energyCutoff N z ∧
      (∀ s, SmoothEnergy (u s) ∧ energyCutoff N (u s) = u s) ∧
      ∀ t ∈ Ioo (-T) T, (∀ m, ContinuousAt (fun s => coordinates m (u s)) t) ∧
        (‖newtonPoint (u t + v)‖ ≤ r → HasDerivAt (fun s => coordinates 2 (u s))
          (cutJ N (newtonGradient (fun x => strongFree x + f x) (newtonPoint (u t + v)) : Phase)) t) := by
  obtain ⟨q, hq₀, hq⟩ := newton_clipped_equation h hr N (newtonPoint z) (newtonPoint v) hT
  have hRealize (s : ℝ) := freeSpace_realize (q s).property
  choose a ha hqa using hRealize
  let u (s : ℝ) := energyCutoff N (a s)
  have hu (s : ℝ) : SmoothEnergy (u s) := energyCutoff_smooth (ha s) N
  have hCut (s : ℝ) : energyCutoff N (u s) = u s := energyCutoff_idem N (a s)
  have hPoint (s : ℝ) (hs : s ∈ Ioo (-T) T) : newtonPoint (u s) = q s := by
    have hA : trialStrongPoint (ha s) = q s := Subtype.ext (hqa s)
    rw [newton_point_eq (hu s 2), ← newtonCut_apply N (ha s), hA]
    exact (hq s hs).1
  have hCoord (s : ℝ) (hs : s ∈ Ioo (-T) T) : coordinates 2 (u s) = (q s : Phase) :=
    (congrArg Subtype.val ((newton_point_eq (hu s 2)).symm.trans (hPoint s hs)))
  have hq₀' : q 0 = trialStrongPoint (energyCutoff_smooth hz N 2) := by
    rw [hq₀, newton_point_eq hz, newtonCut_apply]
  have hInitial : u 0 =ᵐ[volume] energyCutoff N z :=
    Canonical.SmallBranch.ae_eq_of_coordinates_eq (hu 0 2) (energyCutoff_smooth hz N 2)
      ((hCoord 0 ⟨neg_lt_zero.mpr hT, hT⟩).trans (congrArg Subtype.val hq₀'))
  refine ⟨u, hInitial, fun s => ⟨hu s, hCut s⟩, ?_⟩
  intro t ht
  have hNear : (fun s => coordinates 2 (u s)) =ᶠ[𝓝 t] (fun s => (q s : Phase)) :=
    Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs => hCoord s hs
  have hStrong : ContinuousAt (fun s => coordinates 2 (u s)) t :=
    (continuous_subtype_val.continuousAt.comp (hq t ht).2.1).congr_of_eventuallyEq hNear
  refine ⟨fun m => ?_, ?_⟩
  · have hc := (cutWeightCoordinates N m).continuous.continuousAt.comp hStrong
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun s =>
      (cutWeightCoordinates_supported N m (hu s 2) (EventuallyEq.of_eq (hCut s))).symm)
  · have hFull : newtonPoint (u t + v) = q t + newtonPoint v := by
      rw [← hPoint t ht, newton_point_eq (x_add (hu t 2) hv),
        newton_point_eq (hu t 2), newton_point_eq hv]
      exact Subtype.ext (coordinates_add (hu t 2) hv)
    intro hBall
    rw [hFull] at hBall ⊢
    exact ((hq t ht).2.2 hBall).congr_of_eventuallyEq hNear

end QG.Scalar.Laboratory
