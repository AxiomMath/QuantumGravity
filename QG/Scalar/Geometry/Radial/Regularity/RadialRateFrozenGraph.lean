import QG.Scalar.Geometry.Radial.Evolution.RadialCentreFreeSecants
import QG.Scalar.Geometry.Radial.Evolution.RadialStationaryFirstVariation
import QG.Scalar.Geometry.Radial.Regularity.RadialHighFrequency
import QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! One strong stationary chart represents the moving selected affine germs. -/

noncomputable section

open Filter Metric Set
open scoped NNReal Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow
open private nativeAuxiliaryIncrement_add from QG.Scalar.Geometry.MassVariation.MassRayActionVariation

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem radial_free_centre_norm_tendsto (A : Canonical.BH.Continuation g J) (t : ℝ) :
    Tendsto (fun s => xNorm 6 (A.y s - A.y t)) (𝓝 t) (𝓝 0) := by
  obtain ⟨B, _, hB⟩ := radial_centre_free_secants A (isCompact_singleton (x := t))
  have hUpper : Tendsto (fun s : ℝ => B * |s-t|) (𝓝 t) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => B * |s-t|) := by fun_prop
    simpa only [sub_self, abs_zero, mul_zero] using hc.continuousAt (x := t).tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (.of_forall fun s => xNorm_nonneg _ _) (hB t (mem_singleton t))

private theorem radial_free_centre_coordinates_tendsto (A : Canonical.BH.Continuation g J) (t : ℝ) :
    Tendsto (fun s => coordinates 6 (A.y s) - coordinates 6 (A.y t)) (𝓝 t) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (radial_free_centre_norm_tendsto A t) (.of_forall fun _ => norm_nonneg _)
  exact .of_forall fun s => by
    have hs := (A.lift s).2.1 6
    have ht := (A.lift t).2.1 6
    rw [← coordinates_sub hs ht]
    exact coordinates_norm_le_xNorm (x_sub hs ht)

/-- The free continuation is strongly continuous in every finite weighted Fourier norm. -/
theorem radial_free_centre_coordinates_continuous (A : Canonical.BH.Continuation g J)
    (m : ℕ) : Continuous (fun s => coordinates m (A.y s)) := by
  have h6 : Continuous (fun s => coordinates 6 (A.y s)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have h := (radial_free_centre_coordinates_tendsto A t).add_const (coordinates 6 (A.y t))
    simpa only [ContinuousAt, sub_add_cancel, zero_add] using h
  have hY (s : ℝ) (k : ℕ) : X k (A.y s) := (A.lift s).2.1 k
  have hDown (k : ℕ) (h : Continuous (fun s => coordinates (k+1) (A.y s))) :
      Continuous (fun s => coordinates k (A.y s)) := by
    simpa only [coordinates_lower (hY _ (k+1)), Function.comp_def] using scaleBase.continuous.comp h
  induction m with
  | zero => exact hDown 0 (hDown 1 (hDown 2 (hDown 3 (hDown 4 (hDown 5 h6)))))
  | succ k hk =>
    apply continuous_iff_continuousAt.mpr
    intro t
    apply continuousAt_of_locally_uniform_approx_of_continuousAt
    intro S hS
    obtain ⟨η, hη, hSub⟩ := Metric.mem_uniformity_dist.mp hS
    obtain ⟨B, hB, hBound⟩ := continuation_compact_xNorm_bound A
      (I := Icc (t-1) (t+1)) isCompact_Icc (k+2)
    have hlim : Tendsto (fun n : ℕ => (2 * ((n : ℝ)+1)⁻¹) * B) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa only [zero_mul, mul_zero, Function.comp_apply] using (h.const_mul 2).mul_const B
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hη).exists
    refine ⟨Ioo (t-1) (t+1), isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩,
      fun s => radialHighLift n (coordinates k (A.y s)),
      (radialHighLift n).continuous.continuousAt.comp hk.continuousAt, fun s hs => hSub ?_⟩
    change dist (coordinates (k+1) (A.y s)) (radialHighLift n (coordinates k (A.y s))) < η
    rw [dist_comm, dist_eq_norm, radialHighLift_coordinates n k (hY s k),
      ← cutP_apply n (hY s (k+1))]
    refine ((radialHighCut_coordinates_tail n (k+1) (hY s (k+2))).trans ?_).trans_lt hn
    exact mul_le_mul_of_nonneg_left
      ((coordinates_norm_le_xNorm (hY s (k+2))).trans (hBound s (Ioo_subset_Icc_self hs)))
      (by positivity)

/-- A single completed stationary graph at the observation date realizes
every nearby selected stationary affine germ at a fixed smooth direction.
The moving coordinate is translated by the literal centre difference. -/
theorem radial_selected_affine_germs_in_unique_frozen_chart (A : Canonical.BH.Continuation g J)
    (t : ℝ) (w : Amp) (hw : SmoothEnergy w) (n : ℕ) :
    ∃ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ Z : Phase → StrongAux,
      Z 0 = 0 ∧ ContDiffOn ℝ n Z (ball 0 ε) ∧
      (∀ p ∈ ball (0 : Phase) ε, Z p ∈ closedBall (0 : StrongAux) ρ) ∧
      (∀ p ∈ ball (0 : Phase) ε, ∀ U ∈ closedBall (0 : StrongAux) ρ,
        ∀ Y : Amp, SmoothEnergy Y → coordinates 6 (A.y t) + p = coordinates 6 Y →
          (Z p = U ↔ ∀ v, QG.ScalarModel.variation v →
            weakVariation units Y (phaseSixAuxiliary (A.a t) (p,U)) v = 0)) ∧
      ∀ᶠ s in 𝓝 t, ∀ᶠ u : ℝ in 𝓝 0,
        let p := coordinates 6 (A.y s) - coordinates 6 (A.y t) + u • coordinates 6 w
        phaseSixAuxiliary (A.a t) (p, Z p) = A.solve s (A.y s + u • w) := by
  let K := Icc (t-1) (t+1)
  have ht : t ∈ K := ⟨by linarith, by linarith⟩
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨r, hr, L, hMix⟩ := continuation_selected_mixed_compact A hK n
  obtain ⟨Zt, _, _, _, _, hZt⟩ := hMix ⟨t, ht⟩
  obtain ⟨ε, hε, ρ, hρ, _, _, hG⟩ :=
    continuationCentre_phaseSixStationaryGraph_uniform_lipschitz A hK n
  obtain ⟨Z, hZ₀, hZsmooth, _, hZBound, hUnique⟩ := hG ⟨t, ht⟩
  let p (s : ℝ) := coordinates 6 (A.y s) - coordinates 6 (A.y t)
  have hp : Tendsto p (𝓝 t) (𝓝 0) := radial_free_centre_coordinates_tendsto A t
  let hY (s : ℝ) := (A.lift s).2.1
  have hDate : ∀ᶠ s in 𝓝 t, s ∈ K := by
    have h : ∀ᶠ s in 𝓝 t, s ∈ Ioo (t-1) (t+1) :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    exact h.mono fun _ hs => Ioo_subset_Icc_self hs
  have hE := radial_free_centre_norm_tendsto A t
  have hFrozen := radial_centre_eventually_in_frozen_chart A hK t ht hE
  have hCentreAux : ∀ᶠ s in 𝓝 t, (L : ℝ) * xNorm 6 (A.y s - A.y t) < ρ/2 := by
    have h := hE.const_mul (L : ℝ)
    rw [mul_zero] at h
    exact h.eventually_lt_const (half_pos hρ)
  have hCentre : ∀ᶠ s in 𝓝 t, p s ∈ ball 0 ε :=
    hp.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))
  refine ⟨ε, hε, ρ, hρ, Z, hZ₀, hZsmooth, hZBound, hUnique, ?_⟩
  filter_upwards [hDate, hFrozen, hE.eventually_lt_const hr, hCentreAux, hCentre]
    with s hsK hsFrozen hsR hsAux hsBall
  obtain ⟨Zs, _, _, _, _, hZs⟩ := hMix ⟨s, hsK⟩
  obtain ⟨hBase, _, hBaseNorm⟩ := hZt (A.y s) (hY s) hsR
  have hbase : phaseSixAuxiliary (A.a t) (p s, Zt (p s)) = A.a s := hBase.trans hsFrozen
  let U (u : ℝ) := u • coordinates 6 w
  let η (u : ℝ) := p s + U u
  have hηc : Continuous η := continuous_const.add (continuous_id.smul continuous_const)
  have hη₀ : η 0 = p s := by simp [η, U]
  have hηBall : ∀ᶠ u in 𝓝 0, η u ∈ ball 0 ε :=
    hηc.continuousAt.tendsto.eventually (hη₀.symm ▸ isOpen_ball.mem_nhds hsBall)
  have hSmall :
      ∀ᶠ u : ℝ in 𝓝 0, |u| * xNorm 6 w < r ∧ (L : ℝ) * (|u| * xNorm 6 w) < ρ/2 := by
    have hc : Continuous (fun u : ℝ => |u| * xNorm 6 w) := continuous_abs.mul continuous_const
    have h₁ : Tendsto (fun u : ℝ => |u| * xNorm 6 w) (𝓝 0) (𝓝 0) := by
      simpa only [abs_zero, zero_mul] using hc.continuousAt (x := (0 : ℝ)).tendsto
    have h₂ := h₁.const_mul (L : ℝ)
    rw [mul_zero] at h₂
    exact (h₁.eventually_lt_const hr).and (h₂.eventually_lt_const (half_pos hρ))
  filter_upwards [hηBall, hSmall] with u huBall hu
  let Y := A.y s + u • w
  have hYu : SmoothEnergy Y := fun m => x_add (hY s m) (x_smul u (hw m))
  have hCoord : coordinates 6 (A.y s) + U u = coordinates 6 Y := by
    dsimp only [Y, U]
    rw [coordinates_add (hY s 6) (x_smul u (hw 6)), coordinates_smul u (hw 6)]
  have hInc : xNorm 6 (Y - A.y s) = |u| * xNorm 6 w := by
    dsimp only [Y]
    rw [add_comm (A.y s), add_sub_cancel_right, xNorm_smul u (hw 6)]
  have huR : xNorm 6 (Y - A.y s) < r := hInc ▸ hu.1
  obtain ⟨hSolve, hStationary, hMoveNorm⟩ := hZs Y hYu huR
  have hMove := show phaseSixAuxiliary (A.a s) (U u, Zs (U u)) = A.solve s Y by
    simpa only [← hCoord, add_sub_cancel_left] using hSolve
  have hMoveSmall : ‖Zs (U u)‖ < ρ/2 := by
    have hb : ‖Zs (U u)‖ ≤ (L : ℝ) * xNorm 6 (Y - A.y s) := by
      simpa only [← hCoord, add_sub_cancel_left] using hMoveNorm
    rw [hInc] at hb
    exact hb.trans_lt hu.2
  have hT : Zt (p s) + Zs (U u) ∈ closedBall (0 : StrongAux) ρ := by
    rw [mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans (by linarith [hBaseNorm.trans_lt hsAux, hMoveSmall])
  have hTranslate :
      phaseSixAuxiliary (A.a t) (η u, Zt (p s) + Zs (U u)) = A.solve s Y := by
    change A.a t + nativeAuxiliaryIncrement (Zt (p s) + Zs (U u)) = A.solve s Y
    rw [nativeAuxiliaryIncrement_add, ← add_assoc]
    change phaseSixAuxiliary (A.a t) (p s, Zt (p s)) +
      nativeAuxiliaryIncrement (Zs (U u)) = A.solve s Y
    rw [hbase]
    exact hMove
  have hECoord : coordinates 6 (A.y t) + η u = coordinates 6 Y := by
    rw [← hCoord]
    dsimp only [η, p]
    abel
  have hEq := (hUnique (η u) huBall _ hT Y hYu hECoord).mpr (fun v hv => by
    rw [hTranslate]
    obtain ⟨z, rfl⟩ := exists_testAux hv
    exact stationary_compact_weak_zero hStationary hYu z hv)
  change phaseSixAuxiliary (A.a t) (η u, Z (η u)) = _
  rw [hEq, hTranslate]

/-- A single completed stationary graph realizes the nearby selected affine germs. -/
theorem radial_selected_affine_germs_in_frozen_chart (A : Canonical.BH.Continuation g J)
    (t : ℝ) (w : Amp) (hw : SmoothEnergy w) (n : ℕ) :
    ∃ ε > (0 : ℝ), ∃ Z : Phase → StrongAux,
      Z 0 = 0 ∧ ContDiffOn ℝ n Z (ball 0 ε) ∧
      ∀ᶠ s in 𝓝 t, ∀ᶠ u : ℝ in 𝓝 0,
        let p := coordinates 6 (A.y s) - coordinates 6 (A.y t) + u • coordinates 6 w
        phaseSixAuxiliary (A.a t) (p, Z p) = A.solve s (A.y s + u • w) := by
  obtain ⟨ε, hε, _, _, Z, hZ₀, hZ, _, _, hG⟩ :=
    radial_selected_affine_germs_in_unique_frozen_chart A t w hw n
  exact ⟨ε, hε, Z, hZ₀, hZ, hG⟩

/-- The actual selected auxiliary tangent is continuous in the completed
order-six Dirichlet norm at every fixed smooth free direction. -/
theorem radial_selected_auxiliary_tangent_continuousAt (A : Canonical.BH.Continuation g J)
    (t : ℝ) (w : Amp) (hw : SmoothEnergy w) :
    ∃ v : ℝ → StrongAux, ContinuousAt v t ∧ ∀ᶠ s in 𝓝 t, ∀ q x,
      HasDerivAt (fun u : ℝ => auxiliarySlot (A.solve s (A.y s + u • w)) q x)
        (auxiliarySlot (nativeAuxiliaryIncrement (v s)) q x) 0 := by
  obtain ⟨ε, hε, Z, _, hZ, hG⟩ := radial_selected_affine_germs_in_frozen_chart A t w hw 1
  let p (s : ℝ) := coordinates 6 (A.y s) - coordinates 6 (A.y t)
  let W := coordinates 6 w
  let v (s : ℝ) := fderiv ℝ Z (p s) W
  have hp : ContinuousAt p t := by
    have h := radial_free_centre_coordinates_tendsto A t
    simpa only [ContinuousAt, p, sub_self] using h
  have hp₀ : p t = 0 := sub_self _
  have hAt : ContinuousAt (fderiv ℝ Z) (p t) := by
    apply (hZ.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).continuousAt
    exact isOpen_ball.mem_nhds (hp₀.symm ▸ mem_ball_self hε)
  refine ⟨v, ((hAt.comp hp).clm_apply continuousAt_const), ?_⟩
  have hpNear : ∀ᶠ s in 𝓝 t, p s ∈ ball 0 ε :=
    hp.tendsto.eventually (isOpen_ball.mem_nhds (hp₀.symm ▸ mem_ball_self hε))
  filter_upwards [hG, hpNear] with s hs hsE q x
  let L : StrongAux →L[ℝ] ℝ := (BoundedContinuousFunction.evalCLM ℝ x).comp
    ((dirichletValue 4).comp (ContinuousLinearMap.proj q))
  let U (u : ℝ) := p s + u • W
  have hU : HasDerivAt U W 0 := by
    simpa only [U, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const W).const_add (p s)
  have hDf : HasFDerivAt Z (fderiv ℝ Z (p s)) (U 0) := by
    rw [show U 0 = p s by simp [U]]
    exact ((hZ.contDiffAt (isOpen_ball.mem_nhds hsE)).differentiableAt_one).hasFDerivAt
  have hRead := ((L.hasFDerivAt.comp_hasDerivAt 0 (hDf.comp_hasDerivAt 0 hU)).const_add
    (auxiliarySlot (A.a t) q x))
  have hRead' : HasDerivAt
      (fun u : ℝ => auxiliarySlot (phaseSixAuxiliary (A.a t) (U u, Z (U u))) q x)
      (auxiliarySlot (nativeAuxiliaryIncrement (v s)) q x) 0 := by
    simpa only [phaseSixAuxiliary_slot, nativeAuxiliaryIncrement_slot, Prod.snd,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      BoundedContinuousFunction.evalCLM_apply, Function.comp_apply, Pi.add_apply, L, v] using hRead
  apply hRead'.congr_of_eventuallyEq
  exact hs.mono fun u hu => congrArg (fun a => auxiliarySlot a q x) hu.symm

end QG.Scalar.Geometry.Dirichlet
