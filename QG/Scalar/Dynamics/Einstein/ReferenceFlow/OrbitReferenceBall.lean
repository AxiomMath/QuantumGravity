import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceScale
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceMass

/-! `sp:II:dy:fit-theorem`. The energy, gradient and two dilation identities use a common
ball for every point of a smooth restart. -/

noncomputable section

open Set Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering Fields
open QG.Scalar.Geometry (lower_X xNorm_add_le xNorm_nonneg phaseGradient_exists)
open QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory
open private gradient_near from QG.Scalar.Laboratory.Newton.Flow.NewtonOrbit
open private newton_energy_match from QG.Scalar.Laboratory.Newton.Flow.NewtonGradientMatch
open private xNorm_interp_two from QG.Scalar.Geometry.Flow.ScaleInterpolation

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {c : Constants} {C : Chart c} {a b₀ r : ℝ}

structure OrbitReferencePoint (e : Canonical.Evolution C) (a r : ℝ) (y : Amp) : Prop where
  energy : e.E y = (einsteinStationary c).E y
  mass : |e.E y - normAmp (newtonStrongCentre c y)^2| ≤
    (1/512)*normAmp (newtonStrongCentre c y)^2
  lower : 7 * normAmp y^2 ≤ 8 * normAmp (newtonStrongCentre c y)^2
  small : xNorm 2 (newtonStrongCentre c y) ≤ r/2
  strict : xNorm 2 (newtonStrongCentre c y) < Real.sqrt (c.mass*a)/(4*(1+c.length^2))
  gradient : ‖(trialEinsteinPhysicalGradient c).gradient (newtonPoint (newtonStrongCentre c y))‖ ≤ 1
  scale : NewtonScaledReference c a (4*Real.sqrt (c.mass*a)) (e.E y)
    {newtonPoint (newtonStrongCentre c y)}

theorem orbit_reference_ball (e : Canonical.Evolution C) (ha : 0 < a) (hr : 0 < r)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 b₀)
    (hCap : 3 * Real.sqrt (c.mass*(2*a)) <
      min (einsteinStationary c).radius (newton_scaled_gradient c).choose) :
    ∃ δ > (0:ℝ), ∀ {y : Amp}, SmoothEnergy y → xNorm 6 y ≤ δ → OrbitReferencePoint e a r y := by
  let G := Classical.choice (phaseGradient_exists (einsteinStationary c))
  obtain ⟨d₁,hd₁,mass⟩ := orbit_reference_mass e
  obtain ⟨d₂,hd₂,shear⟩ := newton_shear_margin c ha
  obtain ⟨d₃,hd₃,scale⟩ := orbit_reference_scale ha hSmall hCap
  obtain ⟨d₄,hd₄,gradient⟩ := gradient_near c
  obtain ⟨M,hM,centre⟩ := newton_strong_centre c
  have hNear : ContinuousAt (fun z : ℝ => z + M*z^2) 0 := by fun_prop
  obtain ⟨d,hd,hBound⟩ := Metric.eventually_nhds_iff.mp
    (hNear.eventually_lt_const (show (0:ℝ) + M*0^2 < min (r/2) d₄ by
      simpa using lt_min (half_pos hr) hd₄))
  have hG := G.positive
  have he := e.positive.1
  refine ⟨min (min d₁ d₂) (min d₃ (min d (min e.radius G.radius) / 2)),by positivity,?_⟩
  intro y hy hδ
  simp only [le_min_iff] at hδ
  have hTwo := (lower_X (by decide : 2 ≤ 6) (hy 6)).2
  have h : xNorm 2 y < min d (min e.radius G.radius) :=
    (hTwo.trans hδ.2.2).trans_lt (half_lt_self (by positivity))
  obtain ⟨hy₁,hy₂,hy₃⟩ := (show xNorm 2 y < d ∧ xNorm 2 y < e.radius ∧ xNorm 2 y < G.radius
    by simpa only [lt_min_iff] using h)
  have hEnergy := newton_energy_match e G ⟨hy 2,hy₂⟩ ⟨hy 2,hy₃⟩
  obtain ⟨hX,_,hDiff⟩ := centre (hy 2)
  have hCap' : xNorm 2 (newtonStrongCentre c y) < min (r/2) d₄ := by
    have hAdd := xNorm_add_le (hy 2) (x_sub hX (hy 2))
    rw [add_sub_cancel] at hAdd
    exact (hAdd.trans (add_le_add le_rfl hDiff)).trans_lt
      (hBound (by rw [dist_zero_right,Real.norm_of_nonneg (xNorm_nonneg _ _)]; exact hy₁))
  obtain ⟨_,hStrict,hLower⟩ := shear hy hδ.1.2
  refine ⟨hEnergy,mass hy hδ.1.1,hLower,(lt_min_iff.mp hCap').1.le,hStrict,
    (gradient _ ((newton_point_norm_le hX).trans (lt_min_iff.mp hCap').2.le)).2,?_⟩
  rw [hEnergy]
  exact scale hy hδ.2.1

theorem OrbitReferencePoint.incident {e : Canonical.Evolution C} {u : Amp}
    (h : OrbitReferencePoint e a r u) (hu : SmoothEnergy u) (hp : 0 < xNorm 6 u) :
    0 < normAmp (newtonStrongCentre c u)^2 := by
  have h₁ : 0 < normAmp u * xNorm (2*6) u :=
    (sq_pos_of_pos hp).trans_le (xNorm_interp_two hu)
  have h₂ := pos_of_mul_pos_left h₁ (xNorm_nonneg _ _)
  linarith only [h.lower,sq_pos_of_pos h₂]

theorem OrbitReferencePoint.collar {e : Canonical.Evolution C} {u v : Amp}
    (hi : OrbitReferencePoint e a r u) (h : OrbitReferencePoint e a r v)
    (hE : e.E v = e.E u) :
    let d := normAmp (newtonStrongCentre c u)^2
    normAmp (newtonStrongCentre c v)^2 ∈ Icc (127/128*d) (129/128*d) := by
  obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi.mass
  obtain ⟨h₁,h₂⟩ := abs_le.mp h.mass
  intro d
  unfold d
  constructor <;> linarith only [hi₁,hi₂,h₁,h₂,hE,sq_nonneg (normAmp (newtonStrongCentre c u))]

end QG.Scalar.Dynamics.Einstein
