import QG.Scalar.Measurements.Survey.Rim.PilotRimParamFace

/-! A common reference slope on the final closed prior. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric ScalarModel ScalarModel.Null Canonical
open Geometry.Dirichlet (StationaryEnergy)
open ScalarModel.Stations (faceSlopes)
open scoped Topology

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {τ b : ℝ} {p : Param}

private theorem rimReference_eq (B B₀ : SeedBox e hχ b τ p) {θ : Param}
    (h : θ ∈ B.V) (h₀ : θ ∈ B₀.V) :
    fderiv ℝ (fun y => faceSlopes (B.D y).g b) θ =
      fderiv ℝ (fun y => faceSlopes (B₀.D y).g b) θ := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [B.opened.mem_nhds h, B₀.opened.mem_nhds h₀] with y hy hy₀
  simp only [Canonical.Null.Diamond.g, B.label y hy, B₀.label y hy₀]

/-- Shrink the radius after fixing the centre. A single seed box suffices
to estimate the derivative for every subsequently chosen optical family. -/
theorem SeedBox.rimReference (B₀ : SeedBox e hχ b τ p) (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    ∃ s > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ B : SeedBox e hχ b τ p, B.r = r →
      let f := fun y => faceSlopes (B.D y).g b
      (∀ v : Param, s * ‖v‖ ≤ ‖fderiv ℝ f p v‖) ∧
      ∀ y ∈ closedBall p r, ‖fderiv ℝ f y - fderiv ℝ f p‖ ≤ s/4 := by
  let g := fun y => faceSlopes (B₀.D y).g b
  let A := fderiv ℝ g p
  have hp := mem_closedBall_self (x := p) B₀.positive.1.le
  have hKer : A.toLinearMap.ker = ⊥ := (B₀.rank p hp).2
  obtain ⟨K,hK,hAnti⟩ := A.toLinearMap.injective_iff_antilipschitz.mp
    (LinearMap.ker_eq_bot.mp hKer)
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  let s := (K:ℝ)⁻¹
  have hs : 0 < s := inv_pos.mpr hk
  obtain ⟨O,hO,hCover,hSmooth,_⟩ := B₀.pilotRimParam_face E hLift hRadius
  have hd : ContinuousAt (fderiv ℝ g) p :=
    (hSmooth.fderiv_of_isOpen (m := 1) hO (by decide)).continuousOn.continuousAt
      (hO.mem_nhds (hCover hp))
  obtain ⟨δ,hδ,hNear⟩ := Metric.mem_nhds_iff.mp
    (hd (ball_mem_nhds (fderiv ℝ g p) (show 0 < s/4 by positivity)))
  refine ⟨s,hs,?_⟩
  filter_upwards [(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds B₀.positive.1).filter_mono nhdsWithin_le_nhds]
    with r hr hr₀
  intro B hB f
  have hpB := B.covers (mem_closedBall_self B.positive.1.le)
  rw [show fderiv ℝ f p = fderiv ℝ g p from rimReference_eq B B₀ hpB (B₀.covers hp)]
  constructor
  · intro v
    have h := ZeroHomClass.bound_of_antilipschitz A.toLinearMap hAnti v
    change ‖v‖ ≤ (K:ℝ) * ‖A v‖ at h
    rw [show s = (K:ℝ)⁻¹ from rfl, inv_mul_eq_div]
    exact (div_le_iff₀ hk).mpr (by simpa only [mul_comm] using h)
  · intro y hy
    have h₀ := B₀.covers (closedBall_subset_closedBall hr₀.le hy)
    have h := B.covers (hB.symm ▸ hy)
    rw [show fderiv ℝ f y = fderiv ℝ g y from rimReference_eq B B₀ h h₀]
    simpa only [dist_eq_norm] using (mem_ball.mp (hNear (closedBall_subset_ball hr hy))).le

end QG.Scalar.Measurements.Stations
