import QG.Scalar.Geometry.Flow.CutFlow
import QG.Scalar.Laboratory.Newton.Flow.NewtonBandGradient
import QG.Scalar.Laboratory.Newton.Flow.NewtonBandRotation
import QG.Scalar.Laboratory.Newton.Flow.NewtonVelocityAccuracy

/-! The finite band equation and the scalar high rotation give the full velocity. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_add coordinates_smul x_add x_smul)
open QG.Canonical.SmallBranch (ae_eq_of_coordinates_eq coordinates_congr)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false

private abbrev E := ↥freeSpace

private theorem cutJ_cut_point (N : ℕ) (z : E) :
    cutJ N (newtonCut N z : Phase) = cutJ N (z : Phase) := by
  obtain ⟨y, hy, he⟩ := freeSpace_realize z.property
  change cutJ N (cutP N (z : Phase)) = cutJ N (z : Phase)
  rw [← he, cutP_apply N hy, cutJ_apply N (energyCutoff_smooth hy N 2),
    cutJ_apply N hy, energyCutoff_idem]

/-- Recombining the bounded equation and the scalar free rotation solves the
Hamiltonian equation in each weighted coordinate space. -/
theorem newton_band_derivative (N : ℕ) {F : E → ℝ} (hf : NewtonKernelPair F)
    {Φ : ℝ → E → ℝ} (split : ∀ z, F z = Φ (strongFree z) (newtonCut N z))
    (hΦ : ∀ x, Differentiable ℝ (fun e => Φ e x))
    {v g : Amp} {u : ℝ → Amp} {θ : ℝ → ℝ} {t : ℝ}
    (hv : SmoothEnergy v) (hvc : energyCutoff N v = 0)
    (hu : ∀ s, SmoothEnergy (u s) ∧ energyCutoff N (u s) = u s) (hg : SmoothEnergy g)
    (rep : newtonPoint g = newtonGradient F (newtonPoint (u t + freeFlight (θ t) v)))
    (hd : HasDerivAt (fun s => coordinates 2 (u s))
      (cutJ N (newtonGradient F (newtonPoint (u t + v)) : Phase)) t)
    (hθ : HasDerivAt θ (deriv (fun e => Φ e (newtonCut N (newtonPoint (u t + v))))
      (strongFree (newtonPoint (u t + v)))) t) (m : ℕ) :
    HasDerivAt (fun s => coordinates m (u s + freeFlight (θ s) v))
      (coordinates m (vectorField g)) t := by
  let w := freeFlight (θ t) v
  let z := newtonPoint (u t + w)
  let z₀ := newtonPoint (u t + v)
  let a := deriv (fun e => Φ e (newtonCut N z₀)) (strongFree z₀)
  let V := vectorField (energyCutoff N g)
  change newtonPoint g = newtonGradient F z at rep
  change HasDerivAt θ a t at hθ
  obtain ⟨_, hMass, hCut⟩ := newton_band_rotation N (hu t).1 hv (hu t).2 hvc (θ t)
  change strongFree z = strongFree z₀ at hMass
  change newtonCut N z = newtonCut N z₀ at hCut
  have hLow := newton_band_gradient_low N hf split hMass hCut
  have hG : (newtonPoint g : Phase) = coordinates 2 g := by rw [newton_point_eq (hg 2)]; rfl
  have hD2 : HasDerivAt (fun s => coordinates 2 (u s)) (coordinates 2 V) t := by
    change HasDerivAt (fun s => coordinates 2 (u s)) (cutJ N (newtonGradient F z₀ : Phase)) t at hd
    rw [← cutJ_cut_point N (newtonGradient F z₀), ← hLow, cutJ_cut_point, ← rep,
      hG, cutJ_apply N (hg 2)] at hd
    exact hd
  have hV : SmoothEnergy V := cutJ_smooth N (hg 2)
  have hVc : energyCutoff N V =ᵐ[volume] V := EventuallyEq.of_eq (by
    dsimp only [V]
    rw [energyCutoff_vectorField, energyCutoff_idem])
  have hDlow := cutCoordinates_hasDerivAt N m
    (Eventually.of_forall fun s => ⟨(hu s).1 2, EventuallyEq.of_eq (hu s).2⟩) (hV 2) hVc hD2

  have hw : SmoothEnergy w := fun j => freeFlight_X (θ t) (hv j)
  have hCutZ : newtonCut N z = newtonPoint (u t) :=
    hCut.trans (newton_band_cut_point N ((hu t).1 2) (hv 2) (hu t).2 hvc)
  have hHighZ : z - newtonCut N z = newtonPoint w := by
    rw [hCutZ, show z = newtonPoint (u t + w) from rfl,
      newton_point_add ((hu t).1 2) (hw 2), add_sub_cancel_left]
  have hHigh := newton_band_gradient_high N hf split hΦ z
  have hScalar : deriv (fun e => Φ e (newtonCut N z)) (strongFree z) = a := by
    rw [hMass, hCut]
  rw [← rep, newton_cut_point_apply N (hg 2), hScalar, hHighZ] at hHigh
  have hSum : newtonPoint g = newtonPoint (energyCutoff N g) + a • newtonPoint w :=
    (sub_eq_iff_eq_add.mp hHigh).trans (add_comm _ _)
  have hgcut := energyCutoff_smooth (hg 2) N
  have hGa : coordinates 2 g = coordinates 2 (energyCutoff N g + a • w) := by
    rw [newton_point_eq (hg 2), newton_point_eq (hgcut 2), newton_point_eq (hw 2)] at hSum
    rw [coordinates_add (hgcut 2) (x_smul a (hw 2)), coordinates_smul a (hw 2)]
    exact congrArg (fun p : E => (p : Phase)) hSum
  have hae := ae_eq_of_coordinates_eq (hg 2) (x_add (hgcut 2) (x_smul a (hw 2))) hGa
  have hVa : vectorField g =ᵐ[volume] V + a • vectorField w := by
    filter_upwards [hae] with k hk
    funext i
    simp only [vectorField, V, hk, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    ring
  have hW := newton_vector_smooth hw m
  have hVelocity : coordinates m (vectorField g) =
      coordinates m V + a • coordinates m (vectorField w) := by
    rw [← coordinates_smul a hW, ← coordinates_add (hV m) (x_smul a hW)]
    exact coordinates_congr (newton_vector_smooth hg m) (x_add (hV m) (x_smul a hW)) hVa
  have hDhigh : HasDerivAt (fun s => coordinates m (freeFlight (θ s) v))
      (a • coordinates m (vectorField w)) t := by
    simpa only [Function.comp_def] using (newton_free_flight_hasDerivAt hv m (θ t)).scomp t hθ
  rw [hVelocity, show (fun s => coordinates m (u s + freeFlight (θ s) v)) =
    (fun s => coordinates m (u s) + coordinates m (freeFlight (θ s) v)) from
      funext fun s => coordinates_add ((hu s).1 m) (freeFlight_X (θ s) (hv m))]
  exact hDlow.add hDhigh

end QG.Scalar.Laboratory
