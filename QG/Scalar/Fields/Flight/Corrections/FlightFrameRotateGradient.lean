import QG.Scalar.Fields.Flight.Screen.VacuumGradient
import QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalEnergy

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

open private l2_limit_unique from QG.Scalar.Fields.Flight.Screen.VacuumGradient
open private rotate_L2Limit rotate_smul rotate_sub rotate_vectorField rotate_x
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow
open private rotate_add from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalEnergy

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 300000

theorem flight_frame_rotate_gradient {c : Constants} {C : Chart c} {B : StationaryEnergy c}
    (e : Canonical.Evolution C) (G : PhaseGradient B) (hg : e.grad = G.grad)
    {y : Amp} (hy : inBall e.radius y) (hG : inBall G.radius y)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (hRad : QG.Scalar.Laboratory.facePastRotateAmp R y =ᵐ[volume] y)
    {v w : Amp} (hv : X 2 v) (hw : X 2 w) (he : w =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp R v) :
    vectorField (G.linearization y w) =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp R (vectorField (G.linearization y v)) := by
  let Q (d : Amp) (t : ℝ) : Amp := t⁻¹ • (G.grad (y + t • d) - G.grad y)
  have hGradCongr {a b : Amp} (ha : X 2 a) (hb : X 2 b) (hab : a =ᵐ[volume] b) :
      G.grad a = G.grad b :=
    congrArg (fun p : Phase => loadAmplitude (G.load p))
      (Canonical.SmallBranch.coordinates_congr ha hb hab)
  have hBase : G.grad y =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp R (G.grad y) := by
    have h := QG.Scalar.Laboratory.facePast_gradient_rotate e R hy
    rw [hg, hGradCongr (rotate_x R hy.1) hy.1 hRad] at h
    exact h
  have hRay (t : ℝ) : QG.Scalar.Laboratory.facePastRotateAmp R (y + t • v) =ᵐ[volume] y + t • w := by
    rw [rotate_add, rotate_smul]
    filter_upwards [hRad, he] with k hk hkw
    simp only [Pi.add_apply, Pi.smul_apply, hk, hkw]
  have hQuotients : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      QG.Scalar.Laboratory.facePastRotateAmp R (Q v t) =ᵐ[volume] Q w t := by
    filter_upwards [(energy_ray_ball hy hv).filter_mono nhdsWithin_le_nhds] with t ht
    have hGrad := QG.Scalar.Laboratory.facePast_gradient_rotate e R ht
    rw [hg, hGradCongr (rotate_x R ht.1) (x_add hy.1 (x_smul t hw)) (hRay t)] at hGrad
    dsimp only [Q]
    rw [rotate_smul, rotate_sub]
    filter_upwards [hGrad, hBase] with k hk hky
    simp only [Pi.smul_apply, Pi.sub_apply, hk, hky]
  have hRotated : L2Limit (𝓝[≠] (0 : ℝ)) (fun t => QG.Scalar.Laboratory.facePastRotateAmp R (Q v t))
      (QG.Scalar.Laboratory.facePastRotateAmp R (G.linearization y v)) :=
    rotate_L2Limit R (G.linearization_limit hG hv)
  have hLimit : L2Limit (𝓝[≠] (0 : ℝ)) (Q w) (QG.Scalar.Laboratory.facePastRotateAmp R (G.linearization y v)) :=
    ScalarParity.l2Limit_congr hRotated hQuotients EventuallyEq.rfl
  have hLin := l2_limit_unique (G.linearization_limit hG hw) hLimit
  rw [rotate_vectorField]
  exact hLin.mono fun k hk => congrArg (fun a : Fibre => (-Complex.I * (‖k‖ : ℂ)) • a) hk

end QG.Scalar.Fields
