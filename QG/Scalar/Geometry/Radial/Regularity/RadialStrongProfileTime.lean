import QG.Scalar.Geometry.Radial.Regularity.RadialWeightStrongMultiplier
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixFourier

/-! Strong time differentiation of the physical order-six profiles after
identifying the completed free-coordinate derivative. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry

open private rawRadialProfileSix from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private abbrev SpatialL2Real := Lp ℝ 2 (volume : Measure Space3)

/-- The chosen ordered free profile as a bounded map on the completed
order-six Fourier coordinates. This includes every scalar and TT slot. -/
def radialRawProfileSixCLM (i : RadialEnergySlotSix) : Phase →L[ℝ] SpatialL2Real :=
  let l := List.ofFn i.1.1.2
  match i.2 with
  | none => phaseSixVelocityDerivativeLp l (by simp [l]; omega) i.1.2
  | some j => phaseSixPositionDerivativeLp (l ++ [j]) (by simp)
      (by simp [l]) i.1.2

theorem radial_raw_profile_six_clm_ae {y : Amp} (hy : SmoothEnergy y) (i : RadialEnergySlotSix) :
    ⇑(radialRawProfileSixCLM i (coordinates 6 y)) =ᵐ[volume] rawRadialProfileSix y i := by
  rcases i with ⟨⟨⟨n, l⟩, c⟩, j⟩
  cases j with
  | none =>
    exact phaseSixVelocityDerivativeLp_ae (List.ofFn l)
      (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ n.isLt) c hy
  | some j =>
    simpa only [radialRawProfileSixCLM, rawRadialProfileSix, spatialDerivative, List.foldr_append,
      List.foldr_cons, List.foldr_nil] using
      (phaseSixPositionDerivativeLp_ae (List.ofFn l ++ [j]) (by simp)
        (by simp) c hy)

theorem radial_raw_profile_six_clm_norm (i : RadialEnergySlotSix) : ‖radialRawProfileSixCLM i‖ ≤ 2 := by
  rcases i with ⟨⟨⟨n, l⟩, c⟩, j⟩
  cases j with
  | none =>
    exact phaseSixVelocityDerivativeLp_norm (List.ofFn l)
      (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ n.isLt) c
  | some j => exact phaseSixPositionDerivativeLp_norm (List.ofFn l ++ [j]) (by simp) (by simp) c

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Supplies the `path` field of `RadialVariationOn` on a signed slab.
The requested free derivative is in the completed order-six norm, whether
or not its value has a smooth amplitude representative. -/
theorem radial_symmetrized_profiles_strong_time
    (A : Canonical.BH.Continuation g J) (d T : ℝ) (w : ℝ → Amp) (F : ℝ → Phase)
    (hSmooth : ∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy units (w s)))
    (hFree : ∀ s ∈ Icc (-T) T,
      HasDerivAt (fun t => coordinates 6 (toEnergy units (w t))) (F s) s) :
    ∃ U V : ℝ → RadialEnergySlotSix → SpatialL2Real,
      ∀ s ∈ Icc (-T) T, ∀ i,
        HasDerivAt (fun t => U t i) (V s i) s ∧
        ⇑(U s i) =ᵐ[volume] radialSymmetrizedProfileSix A (d+s) (w s) i ∧
        ⇑(V s i) =ᵐ[volume] fun x =>
          Real.sqrt (radialPrincipalWeight A (d+s) x i.1.2 i.2) * radialRawProfileSixCLM i (F s) x +
            deriv (fun a => Real.sqrt (radialPrincipalWeight A a x i.1.2 i.2)) (d+s) *
              rawRadialProfileSix (toEnergy units (w s)) i x := by
  classical
  choose M hM hMd using fun i : RadialEnergySlotSix =>
    radial_weighted_L2_path_hasDerivAt A d i.1.2 i.2
  let z (i : RadialEnergySlotSix) (s : ℝ) := radialRawProfileSixCLM i (coordinates 6 (toEnergy units (w s)))
  let U (s : ℝ) (i : RadialEnergySlotSix) := M i s (z i s)
  have hDeriv (s : Icc (-T) T) (i : RadialEnergySlotSix) : HasDerivAt (z i)
      (radialRawProfileSixCLM i (F s)) s :=
    (radialRawProfileSixCLM i).hasFDerivAt.comp_hasDerivAt (s : ℝ) (hFree s s.2)
  choose v hv hvRep using fun (s : Icc (-T) T) i => hMd i s (z i) _ (hDeriv s i)
  let V (s : ℝ) (i : RadialEnergySlotSix) := if hs : s ∈ Icc (-T) T then v ⟨s,hs⟩ i else 0
  refine ⟨U, V, fun s hs i => ⟨?_, ?_, ?_⟩⟩
  · simpa only [U, V, dite_eq_left hs] using hv ⟨s,hs⟩ i
  · filter_upwards [hM i s (z i s), radial_raw_profile_six_clm_ae (hSmooth s hs) i] with x h₁ h₂
    change U s i x = Real.sqrt (radialPrincipalWeight A (d+s) x i.1.2 i.2) *
      rawRadialProfileSix (toEnergy units (w s)) i x
    rw [show U s i x = _ from h₁, show z i s x = _ from h₂]
  · filter_upwards [hvRep ⟨s,hs⟩ i, radial_raw_profile_six_clm_ae (hSmooth s hs) i] with x h₁ h₂
    simp only [V, dite_eq_left hs, h₁, show z i s x = _ from h₂]

end QG.Scalar.Geometry.Dirichlet
