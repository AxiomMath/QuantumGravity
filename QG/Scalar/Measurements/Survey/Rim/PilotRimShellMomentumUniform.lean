import QG.Scalar.Measurements.Survey.Rim.PilotRimShellMomentumAxis

/-! The uniform momentum remainder on the installed rim slot. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.PilotSettings QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Laboratory.PilotGrazingNewtonMargin QG.Scalar.Laboratory.PilotGrazingAmbient
open Filter Set Metric MeasureTheory Matrix
open scoped Topology InnerProductSpace

open private rimSeed_energy_scalar from QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch
open private scalar_tensor_fields from QG.Scalar.Geometry.Radial.Evolution.RadialBase
open private rimFreeze_support from QG.Scalar.Measurements.Survey.Rim.PilotRimFreeze
open private rimShell_l2_sum_bound rimShell_coefficient_gradients
  from QG.Scalar.Measurements.Survey.Rim.PilotRimShellMomentumAxis

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2400000

/-- The reduced canonical Hessian on the normalized pure momentum axis
has a uniform squared-radius remainder on the actual seed box. -/
theorem SeedBox.rimShell_momentumAxis {c : Constants} {x : Realized c}
    {e : Canonical.Background x} (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    ∃ d > (0 : ℝ), ∃ A ≥ (0 : ℝ),
      ∀ {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
      (Z : SeedBox e hχ b τ center) (_hτ : 0 < τ) {θ : Param} (_hθ : θ ∈ closedBall center Z.r),
      xNorm 6 (energyData c (Z.z θ)) < d →
      ∀ {i : Fin 6} (_hi : i ≠ 0) {K : ℝ} (_hK : 0 < K) (f : TT)
        {x₀ : Space3} {r : ℝ} (_hr : 0 ≤ r)
        (_hf : ∀ i j, tsupport (f.val i j : Function3) ⊆ closedBall x₀ r)
        (_hFlat : flat (f,0) (f,0) = 1),
      let y₀ := coordinates 2 (energyData c (Z.z θ))
      let q := coordinates 2 (toEnergy c (pilotChosenRimAxis c i K f))
      |fderiv ℝ (fderiv ℝ E.e) y₀ q q / (c.hbar*K) -
        ∫ x, ((Z.A θ).lapse (0,‖x‖) * (Z.A θ).ψ (0,‖x‖)^2) * pilotRimDensity (f,0) x| ≤
        A*r^2 := by
  obtain ⟨δ,hδ,M,hM,hGrad⟩ := rimShell_coefficient_gradients c
  obtain ⟨R,hR,hRest⟩ := StationaryEnergy.rimShell_momentumRemainder (c := c)
  obtain ⟨D,hD,hQuad⟩ := E.graph_quadratic
  let d := min (1/D) (min δ (R/2))
  let W := 4 * |c.kappa⁻¹| * M * ((Real.pi * 4 / 3) ^ (1/3 : ℝ)) *
    (3 * compactSobolevConstant)
  let A := E.bound * (9*W)^2
  refine ⟨d,lt_min (one_div_pos.mpr hD) (lt_min hδ (half_pos hR)),A,
    mul_nonneg (zero_le_one.trans E.bound_ge_one) (sq_nonneg _),?_⟩
  intro χ hχ b τ center Z hτ θ hθ hsize i hi K hK f x₀ r hr hf hFlat y₀ q
  let y := energyData c (Z.z θ)
  let a := E.lift y
  obtain ⟨hy,hs,hMom,hShift,ψ,hψ,hψS,hMetric,hRead⟩ := Z.rimShell_background hτ E hLift hRadius hθ
  have h₂ : xNorm 2 y < d := (lower_X (by decide : 2 ≤ 6) (hs 6)).2.trans_lt hsize
  have hp := coordinates_norm_le_xNorm hy.1
  have hball : coordinates 2 y ∈ ball (0 : Phase) E.radius := by
    rw [mem_ball,dist_zero_right]
    exact hp.trans_lt hy.2
  have hminor : D * ‖coordinates 2 y‖ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp ((hp.trans h₂.le).trans (min_le_left _ _))
  have hW : ‖E.w (coordinates 2 y)‖ ≤ ‖coordinates 2 y‖ :=
    (hQuad _ hball).trans (by nlinarith only [hminor,norm_nonneg (coordinates 2 y)])
  have hpδ : ‖E.w (coordinates 2 y)‖ < δ :=
    (hW.trans hp).trans_lt (h₂.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hsmall : xNorm 2 y + ‖E.w (coordinates 2 y)‖ < R := by
    have h := h₂.trans_le ((min_le_right (1/D) _).trans (min_le_right δ (R/2)))
    linarith only [h,hW,hp]
  have hSeed : Seed c χ θ (Z.z θ) := by
    rw [Z.label θ (Z.covers hθ)]
    exact seedLabel_spec c χ θ
  have hConf (u : Space3) : ψ u^4 = 1+a.1.1 u := by
    have hZero := (scalar_tensor_fields (rimSeed_energy_scalar hSeed) 0 0).1
    change position y (tt 0 0) = 0 at hZero
    have he := congrArg (fun M : Mat3 => M 0 0) (hMetric u)
    change (1+a.1.1 u)*kr 0 0 + c.kappa * position y (tt 0 0) u =
      (ψ u^4 • (1:Mat3)) 0 0 at he
    simpa [hZero,kr] using he.symm
  have he := hRest E hy hs f hr hM hf ψ hψ (hψS 2) hsmall hMetric hMom hShift
    (fun j x _ => hGrad (E.w (coordinates 2 y)) hpδ ψ hψ (hψS 2) hConf j x)
  let v := coordinates 2 (energyData c ((0,0),(f,0)))
  let s := Real.sqrt (c.hbar*K)
  have hw : toEnergy c (pilotChosenRimAxis c i K f) = s • energyData c ((0,0),(f,0)) := by
    simp only [pilotChosenRimAxis,hi,ite_false]
    funext k
    simp only [toEnergy,energyData,weightedAmp,Pi.smul_apply,s,
      smul_comm (Real.sqrt (c.hbar * ‖k‖))]
    rfl
  have hq : q = s • v := by
    change coordinates 2 (toEnergy c (pilotChosenRimAxis c i K f)) = _
    rw [hw,coordinates_smul s (CarrierLabels.smoothLabels c _ 2)]
  have hs₂ : s*s = c.hbar*K := by
    rw [← pow_two, Real.sq_sqrt (mul_nonneg c.quantum.le hK.le)]
  have hScale : fderiv ℝ (fderiv ℝ E.e) y₀ q q / (c.hbar*K) =
      fderiv ℝ (fderiv ℝ E.e) y₀ v v := by
    rw [hq]
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    rw [← mul_assoc,hs₂,mul_div_cancel_left₀ _ (mul_pos c.quantum hK).ne']
  have hReadIntegral :
      (∫ x, (1+a.2.1 x) * ψ x^2 * (∑ i, ∑ j, f.val i j x * f.val i j x)) =
      ∫ x, ((Z.A θ).lapse (0,‖x‖) * (Z.A θ).ψ (0,‖x‖)^2) * pilotRimDensity (f,0) x := by
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ x : Space3 ∂volume, x ≠ 0 from
      compl_mem_ae_iff.2 (measure_singleton 0)] with x hx
    obtain ⟨hψx,hNx⟩ := hRead x hx
    change 1+a.2.1 x = _ at hNx
    simp [hψx,hNx,pilotRimDensity]
  change |fderiv ℝ (fderiv ℝ E.e) y₀ v v -
      ∫ x, (1+a.2.1 x) * ψ x^2 * (∑ i, ∑ j, f.val i j x * f.val i j x)| ≤ _ at he
  rw [hScale,← hReadIntegral]
  have hLp := rimShell_l2_sum_bound f hFlat
  have hLp₀ : 0 ≤ ∑ i, ∑ j, lpNorm (f.val i j : Function3) 2 volume :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hW₀ : 0 ≤ W := by
    dsimp only [W]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hM)
      (Real.rpow_nonneg (by positivity) _))
      (mul_nonneg (by norm_num) compactSobolevConstant_nonneg)
  refine he.trans ?_
  have hFactor :
      4 * |c.kappa⁻¹| * (M * ((Real.pi * 4 / 3) ^ (1/3 : ℝ) * r)) *
        (3 * compactSobolevConstant) = W*r := by dsimp only [W]; ring
  rw [hFactor]
  calc
    _ ≤ E.bound * (W*r*9)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hW₀ hr) hLp₀)
        (mul_le_mul_of_nonneg_left hLp (mul_nonneg hW₀ hr)) _)
        (zero_le_one.trans E.bound_ge_one)
    _ = A*r^2 := by dsimp only [A]; ring

/-- The momentum slot of the scheduled rim Hessian estimate, on one
threshold before the entire seed box and all rim centers and covectors. -/
theorem SeedBox.pilotRimShell_momentum {c : Constants} {x : Realized c}
    {e : Canonical.Background x} (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    ∃ d > (0 : ℝ), ∀ {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
      (Z : SeedBox e hχ b τ center) (_hτ : 0 < τ),
      (∀ θ ∈ closedBall center Z.r, xNorm 6 (energyData c (Z.z θ)) < d) →
      (J : SeedPilotAnnulus Z) → ∀ (χrim : ContDiffBump (0 : Space3)) {k ρ : ℝ},
      0 < k → 0 < ρ →
      ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop,
        let K := k*(N:ℝ)^(25/24 : ℝ)
        let r := ρ/(N:ℝ)
        ∀ (y p : Space3), J.lo ≤ ‖y‖ → ‖y‖ ≤ b →
        ‖p‖ = K → ⟪y,p⟫_ℝ = 0 → (hr : 0 < r) →
        (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χrim.rOut < ‖q‖) →
        let f := pilotRimNormalize (pilotRimTensor χrim y p hr K hAnn)
        ∀ θ ∈ closedBall center Z.r, ∀ i : Fin 6, i ≠ 0 →
        let q := coordinates 2 (toEnergy c (pilotChosenRimAxis c i K f))
        let y₀ := coordinates 2 (energyData c (Z.z θ))
        |fderiv ℝ (fderiv ℝ E.e) y₀ q q / (c.hbar*K) -
          ∫ q, ((Z.A θ).lapse (0,‖q‖) * (Z.A θ).ψ (0,‖q‖)^2) * pilotRimDensity (f,0) q| ≤ ε := by
  obtain ⟨d,hd,A,_,hAxis⟩ := SeedBox.rimShell_momentumAxis E hLift hRadius
  refine ⟨d,hd,?_⟩
  intro χ hχ b τ center Z hτ hSize J χrim k ρ hk hρ ε hε
  have hShrink : Tendsto (fun N : ℕ => ρ/(N:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ρ
  have hErr : Tendsto (fun N : ℕ => A*(ρ/(N:ℝ))^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using (hShrink.pow 2).const_mul A
  filter_upwards [eventually_gt_atTop (0:ℕ), hErr.eventually_lt_const hε,
    pilotRimGridEnergy χrim (hi := b) J.posRadius hk hρ (1:ℝ) zero_lt_one]
    with N hN hErrN hMassN
  intro K r y p hy hb hp hTan hr hAnn f θ hθ i hi
  have hK : 0 < K := mul_pos hk (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  exact (hAxis Z hτ hθ (hSize θ hθ) hi hK f hr.le (rimFreeze_support χrim y p hr hAnn)
    (hMassN y p hy hb hp hTan hr hAnn).1).trans hErrN.le

end QG.Scalar.Measurements.Stations
