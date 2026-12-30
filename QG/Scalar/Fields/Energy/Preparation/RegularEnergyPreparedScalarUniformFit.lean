import QG.Scalar.Geometry.MassVariation.MassRayScalarStrongBall
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarSmoothFit

/-! The finite-plane selected germ implies one common fit aperture. -/

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (units Schedule)
open private translateMap translateMap_coordinates from QG.Scalar.Geometry.Flow.LinearizedAxis
open private dilatedEnergy_inv from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private regularEnergy_translate_cancel from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsTranslation
open private regularEnergyCutoffRatio_contDiff from QG.Scalar.Fields.Energy.Traces.RegularEnergyCompact
open private regularEnergyPreparedScalar_action_translate from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarSmoothFit

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The selected solve on the fixed-date scalar ball is represented by
an increment in any prescribed positive order-six uniqueness ball. -/
theorem regularEnergyPreparedScalar_smallIncrement_ball
    (A : Continuation g J) (t : ℝ) {d : ℝ} {B : ℕ → ℝ}
    (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ Y : Amp, SmoothEnergy Y → ScalarOnly Y →
      xNorm 6 (Y - A.y t) < r →
      ∃ v : AuxiliarySlot → ScalarCompletion 6, ‖v‖ < ε ∧
        phaseSixAuxiliary (A.a t) (coordinates 6 Y - coordinates 6 (A.y t),v) = A.solve t Y := by
  obtain ⟨R,hR,_,Z,hZ₀,hZ,_,hSelected⟩ := continuation_selected_scalar_strong_ball A t 1 hd chart
  have hCont := (hZ.contDiffAt (ball_mem_nhds (0 : Phase) hR)).continuousAt
  have hSmall : ∀ᶠ η in 𝓝 (0 : Phase), ‖Z η‖ < ε := by
    simpa only [hZ₀, mem_ball, dist_zero_right] using hCont.eventually (ball_mem_nhds (Z 0) hε)
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hSmall
  refine ⟨min R r, lt_min hR hr,fun Y hY hs hnear => ?_⟩
  let η := coordinates 6 Y - coordinates 6 (A.y t)
  have hη : ‖η‖ < min R r := by
    rw [show η = coordinates 6 (Y - A.y t) from
      (coordinates_sub (hY 6) ((A.lift t).2.1 6)).symm]
    exact (coordinates_norm_le_xNorm (x_sub (hY 6) ((A.lift t).2.1 6))).trans_lt hnear
  exact ⟨Z η,hBall η (by
    rw [mem_ball, dist_zero_right]
    exact hη.trans_le (min_le_right _ _)),hSelected Y hY hs (hnear.trans_le (min_le_left _ _))⟩

/-- One free radius applies to all smooth scalar perturbations and all
translations of the entrance of norm at most T. -/
theorem regularEnergyPreparedScalar_gluedSolver_ball
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (hNonzero : 0 < xNorm 6 (A.y t)) (T : ℝ) :
    ∃ lift : Amp → Aux, ∃ r > (0 : ℝ), ∀ (x : Space3), ‖x‖ ≤ T →
      ∀ y : Amp, SmoothEnergy y → ScalarOnly (DS.translate x y) →
        xNorm 6 (DS.translate x y - A.y t) < r →
        lift y = shiftAuxFields x (A.solve t (DS.translate x y)) := by
  obtain ⟨e,he,ε,hε,_,lift,_,_,hLift⟩ :=
    regularEnergyPrepared_stationaryGraph_glue A t hC hd chart hNonzero T 4 (by decide)
  obtain ⟨r,hr,hSmall⟩ := regularEnergyPreparedScalar_smallIncrement_ball A t hd chart hε
  refine ⟨lift,min e r,lt_min he hr,fun x hx y hy hs hNear => ?_⟩
  exact (hLift y hy x hx (hNear.trans_le (min_le_left _ _))).2.mp
    (hSmall _ (smoothEnergy_translate hy x) hs (hNear.trans_le (min_le_right _ _)))

/-- The completed physical free coordinates control the actual order-six
aperture of every smooth physical curve through the entrance. -/
private theorem preparedScalar_eventual_aperture
    {Y : ℝ → Amp} {y : Amp} (hy : SmoothEnergy y) (h₀ : Y 0 = y)
    (hY : ∀ᶠ τ in 𝓝 0, SmoothEnergy (Y τ))
    (hContinuous : ContinuousAt (fun τ => coordinates 6 (Y τ)) 0)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ τ in 𝓝 0, xNorm 6 (Y τ-y) < r := by
  have hDiff : ContinuousAt (fun τ => coordinates 6 (Y τ) - coordinates 6 y) 0 :=
    hContinuous.sub continuousAt_const
  have h : ContinuousAt (fun τ => phaseXTwo (coordinates 6 (Y τ) - coordinates 6 y)) 0 :=
    phaseXTwo_continuous.continuousAt.comp hDiff
  have h0 : phaseXTwo (coordinates 6 (Y 0) - coordinates 6 y) < r := by
    simpa only [h₀, sub_self, phaseXTwo, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, Real.sqrt_zero] using hr
  filter_upwards [hY,h.eventually_lt_const h0] with τ hτ hnear
  change phaseXTwo (coordinates 6 (Y τ) - coordinates 6 y) < r at hnear
  rwa [← coordinates_sub (hτ 6) (hy 6),phaseXTwo,← xNorm_sq (x_sub (hτ 6) (hy 6)),
    Real.sqrt_sq (xNorm_nonneg _ _)] at hnear

/-- Every prepared mesh curve whose pulled-back free data eventually
enter the scalar ball uses the same glued lift. This equality keeps the
native mesh, taper, preparation, dilation, probes and normalizer. -/
theorem regularEnergyPreparedScalar_fit_coefficients_ball
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (hNonzero : 0 < xNorm 6 (A.y t)) (T : ℝ) :
    ∃ lift : Amp → Aux, ∃ r > (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j) {lo hi : ℝ}
      (D : RegularEnergyAnnularCubic units lo hi) (L : ℝ) (x : Space3), ‖x‖ ≤ T →
      ∀ p : ℝ → EuclideanSpace ℂ (Fin S.modes.d),
        let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
        let y (τ : ℝ) := dilatedEnergy L⁻¹ (prepare (S.project (S.modes.vector (p τ))))
        let F (solve : Amp → Aux) (z : Amp) :=
          Energy.action units (prepare z) 0 (dilatedSolve L solve (prepare z))
        let Q (solve : Amp → Aux) := regularEnergyMeshLocal S.modes S.mesh
          (regularEnergyLocalQuotient S.probe S.cutoff (F solve) (regularEnergyNativeFree S))
        let selected (y : Amp) := shiftAuxFields x (A.solve t (DS.translate x y))
        (∀ᶠ τ in 𝓝 0, SmoothEnergy (y τ) ∧ ScalarOnly (DS.translate x (y τ)) ∧
          xNorm 6 (DS.translate x (y τ) - A.y t) < r) →
        (Q lift ∘ p =ᶠ[𝓝 0] Q selected ∘ p) ∧
        ∀ N : ℕ, (fun i : Fin N => rayCoeff i.val (Q lift ∘ p)) =
          (fun i : Fin N => rayCoeff i.val (Q selected ∘ p)) := by
  obtain ⟨lift,r,hr,hLift⟩ := regularEnergyPreparedScalar_gluedSolver_ball A t hC hd chart hNonzero T
  refine ⟨lift,r,hr,?_⟩
  intro s j S lo hi D L x hx p prepare y F Q selected hCurve
  have hQ : Q lift ∘ p =ᶠ[𝓝 0] Q selected ∘ p := by
    filter_upwards [hCurve] with τ hτ
    have hEq := hLift x hx (y τ) hτ.1 hτ.2.1 hτ.2.2
    have hF : F lift (S.project (S.modes.vector (p τ))) =
        F selected (S.project (S.modes.vector (p τ))) :=
      congrArg (fun a => Energy.action units (prepare (S.project (S.modes.vector (p τ)))) 0
        (dilatedAux L a)) hEq
    change regularEnergyLocalQuotient _ _ (F lift) _ (S.project (S.modes.vector (p τ))) =
      regularEnergyLocalQuotient _ _ (F selected) _ (S.project (S.modes.vector (p τ)))
    simp only [regularEnergyLocalQuotient, hF]
  exact ⟨hQ,fun N => funext fun i => rayCoeff_congr i.val hQ⟩

private theorem preparedScalar_mesh_coordinates {s : Schedule} {j : ℕ} (S : Stage s j)
    {lo hi L : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hL : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4) (x : Space3) :
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
    let y (p : EuclideanSpace ℂ (Fin S.modes.d)) :=
      dilatedEnergy L⁻¹ (prepare (S.project (S.modes.vector p)))
    let Y (p : EuclideanSpace ℂ (Fin S.modes.d)) := DS.translate x (y p)
    (∀ p, SmoothEnergy (y p)) ∧ ContDiff ℝ ∞ (fun p => coordinates 6 (Y p)) := by
  intro prepare y Y
  obtain ⟨hY,hCoords⟩ := regularEnergyAnnularInverse_mesh_coordinates S D hL
  refine ⟨hY,?_⟩
  have he (p : EuclideanSpace ℂ (Fin S.modes.d)) :
      translateMap x (coordinates 6 (y p)) = coordinates 6 (Y p) :=
    translateMap_coordinates x (hY p 6)
  have h : ContDiff ℝ ∞ (fun p => translateMap x (coordinates 6 (y p))) :=
    (translateMap x).contDiff.comp (hCoords 6)
  rwa [funext he] at h

/-- Centring the pulled-back free curve exactly at the entrance and
requiring a continuous mesh curve supplies the aperture
condition for the same literal quotient and all finite coefficient lists. -/
theorem regularEnergyPreparedScalar_fit_coefficients_curve
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (hNonzero : 0 < xNorm 6 (A.y t)) (T : ℝ) :
    ∃ lift : Amp → Aux, ∀ {s : Schedule} {j : ℕ} (S : Stage s j) {lo hi : ℝ}
      (D : RegularEnergyAnnularCubic units lo hi) (L : ℝ), L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 →
      ∀ x : Space3, ‖x‖ ≤ T →
      ∀ p : ℝ → EuclideanSpace ℂ (Fin S.modes.d),
        let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
        let y (τ : ℝ) := dilatedEnergy L⁻¹ (prepare (S.project (S.modes.vector (p τ))))
        let Y (τ : ℝ) := DS.translate x (y τ)
        let F (solve : Amp → Aux) (z : Amp) :=
          Energy.action units (prepare z) 0 (dilatedSolve L solve (prepare z))
        let Q (solve : Amp → Aux) := regularEnergyMeshLocal S.modes S.mesh
          (regularEnergyLocalQuotient S.probe S.cutoff (F solve) (regularEnergyNativeFree S))
        let selected (y : Amp) := shiftAuxFields x (A.solve t (DS.translate x y))
        Y 0 = A.y t → ContinuousAt p 0 →
        (∀ᶠ τ in 𝓝 0, ScalarOnly (Y τ)) →
        (Q lift ∘ p =ᶠ[𝓝 0] Q selected ∘ p) ∧
        ∀ N : ℕ, (fun i : Fin N => rayCoeff i.val (Q lift ∘ p)) =
          (fun i : Fin N => rayCoeff i.val (Q selected ∘ p)) := by
  obtain ⟨lift,r,hr,hLift⟩ := regularEnergyPreparedScalar_fit_coefficients_ball A t hC hd chart hNonzero T
  refine ⟨lift,?_⟩
  intro s j S lo hi D L hL x hx p prepare y Y F Q selected h₀ hCont hCurve
  obtain ⟨hSmooth,hCoords⟩ := preparedScalar_mesh_coordinates S D hL x
  have hY : ∀ᶠ τ in 𝓝 0, SmoothEnergy (Y τ) :=
    .of_forall fun τ => smoothEnergy_translate (hSmooth (p τ)) x
  have hPhase : ContinuousAt (fun τ => coordinates 6 (Y τ)) 0 :=
    hCoords.continuous.continuousAt.comp hCont
  have hNear := preparedScalar_eventual_aperture (A.lift t).2.1 h₀ hY hPhase hr
  exact hLift S D L x hx p (by
    filter_upwards [hCurve,hNear] with τ hτ hnear
    exact ⟨hSmooth (p τ),hτ,hnear⟩)

/-- The selected physical energy is genuinely C^n on a scalar input
curve centred at the entrance, with smooth completed order-six coordinates. -/
theorem regularEnergyPreparedScalar_selectedAction_curve_contDiffAt
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (Y : ℝ → Amp) (n : ℕ) (h₀ : Y 0 = A.y t)
    (hY : ∀ᶠ τ in 𝓝 0, SmoothEnergy (Y τ) ∧ ScalarOnly (Y τ))
    (hSix : ContDiffAt ℝ n (fun τ => coordinates 6 (Y τ)) 0) :
    ContDiffAt ℝ n (fun τ => Energy.action units (Y τ) 0 (A.solve t (Y τ))) 0 := by
  obtain ⟨ε,hε,lo,hi,hlo,hhi,lift,hLift,hChart⟩ :=
    regularEnergySelectedPhaseSixGraph A t hC (n+1) (Nat.succ_ne_zero n)
  obtain ⟨r,hr,hSmall⟩ := regularEnergyPreparedScalar_smallIncrement_ball A t hd chart hε
  let η (τ : ℝ) := coordinates 6 (Y τ) - coordinates 6 (A.y t)
  have hη : ContDiffAt ℝ n η 0 := hSix.sub contDiffAt_const
  have h₂ : ContDiffAt ℝ n (fun τ => coordinates 2 (Y τ)) 0 := by
    have hL : ContDiff ℝ n (scaleBase : Phase →L[ℝ] Phase) := scaleBase.contDiff
    have h := hL.contDiffAt.comp 0 (hL.contDiffAt.comp 0
      (hL.contDiffAt.comp 0 (hL.contDiffAt.comp 0 hSix)))
    apply h.congr_of_eventuallyEq
    filter_upwards [hY] with τ hτ
    dsimp only [Function.comp_apply]
    rw [coordinates_lower (hτ.1 3),coordinates_lower (hτ.1 4),
      coordinates_lower (hτ.1 5),coordinates_lower (hτ.1 6)]
  let R := min d (min r ε)
  have hR : 0 < R := lt_min hd (lt_min hr hε)
  have hNear := preparedScalar_eventual_aperture (A.lift t).2.1 h₀
    (hY.mono fun _ h => h.1) hSix.continuousAt hR
  obtain ⟨ρ,hρ,hOn⟩ := Metric.eventually_nhds_iff_ball.mp (hY.and hNear)
  have hMaps : MapsTo η (ball (0 : ℝ) ρ) (ball 0 ε) := by
    intro τ hτ
    have h := hOn τ hτ
    rw [mem_ball, dist_zero_right, show η τ = coordinates 6 (Y τ) - coordinates 6 (A.y t) from rfl,
      ← coordinates_sub (h.1.1 6) ((A.lift t).2.1 6)]
    exact (coordinates_norm_le_xNorm (x_sub (h.1.1 6) ((A.lift t).2.1 6))).trans_lt
      (h.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hData (τ : ℝ) (hτ : τ ∈ ball (0 : ℝ) ρ) :
      Energy.Stationary units (Y τ) 0 (A.solve t (Y τ)) ∧
      realizeAux (lift (η τ)) = A.solve t (Y τ) ∧
      ∀ p : Space3, let det := (fieldValues units (coordinates 2 (Y τ),lift (η τ)) p).metric.det
        lo ≤ det ∧ det ≤ hi := by
    have h := hOn τ hτ
    obtain ⟨v,hv,hEq⟩ := hSmall (Y τ) h.1.1 h.1.2
      (h.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hCoord : coordinates 6 (A.y t) + η τ = coordinates 6 (Y τ) := by
      dsimp only [η]
      abel
    exact hChart (Y τ) (η τ) (hMaps hτ) h.1.1 hCoord chart (h.2.trans_le (min_le_left _ _))
      ⟨v, by simpa only [mem_ball, dist_zero_right] using hv, hEq.symm⟩
  obtain ⟨V,hV,hVdiff⟩ := h₂.contDiffOn (le_refl _) (by simp)
  obtain ⟨W,hW,hWdiff⟩ := hη.contDiffOn (le_refl _) (by simp)
  let U := ball (0 : ℝ) ρ ∩ (V ∩ W)
  have hU : U ∈ 𝓝 (0 : ℝ) := inter_mem (ball_mem_nhds 0 hρ) (inter_mem hV hW)
  have hED := regularEnergyAction_contDiffOn units Y (fun τ => A.solve t (Y τ))
    (U := U) (lift ∘ η) (hVdiff.mono fun _ h => h.2.1)
    ((hLift.of_le (by exact_mod_cast Nat.le_succ n)).comp
      (hWdiff.mono fun _ h => h.2.2) (fun _ h => hMaps h.1))
    (fun τ hτ => ⟨(hOn τ hτ.1).1.1,(hData τ hτ.1).1,(hData τ hτ.1).2.1⟩) hlo hhi
    (fun τ hτ => (hData τ hτ.1).2.2)
  exact hED.contDiffAt hU

/-- The actual selected native quotient on a nonlinear prepared mesh
curve is C^n when the pullback is eventually scalar, is centred exactly,
has active dilation, and has a nonzero centre normalizer. -/
theorem regularEnergyPreparedScalar_selected_fit_curve_contDiffAt
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    {s : Schedule} {j : ℕ} (S : Stage s j) {lo hi L : ℝ}
    (D : RegularEnergyAnnularCubic units lo hi) (hScale : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4) (x : Space3)
    (p : ℝ → EuclideanSpace ℂ (Fin S.modes.d)) (n : ℕ) (hp : ContDiffAt ℝ n p 0) :
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
    let y (τ : ℝ) := dilatedEnergy L⁻¹ (prepare (S.project (S.modes.vector (p τ))))
    let Y (τ : ℝ) := DS.translate x (y τ)
    let F (z : Amp) := Energy.action units (prepare z) 0
      (dilatedSolve L (fun y => shiftAuxFields x (A.solve t (DS.translate x y))) (prepare z))
    Y 0 = A.y t → (∀ᶠ τ in 𝓝 0, ScalarOnly (Y τ)) →
    regularEnergyMeshLocal S.modes S.mesh (regularEnergyNormalization S.probe S.cutoff) (p 0) ≠ 0 →
    ContDiffAt ℝ n
      (regularEnergyMeshLocal S.modes S.mesh
        (regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)) ∘ p) 0 := by
  intro prepare y Y F h₀ hScalar hNonzero
  have hL : 0 < L := inv_pos.mp (lt_of_lt_of_le (by norm_num) hScale.1)
  obtain ⟨hSmooth,hCoords⟩ := preparedScalar_mesh_coordinates S D hScale x
  have hY : ∀ᶠ τ in 𝓝 0, SmoothEnergy (Y τ) ∧ ScalarOnly (Y τ) :=
    hScalar.mono fun τ hτ => ⟨smoothEnergy_translate (hSmooth (p τ)) x,hτ⟩
  have hSix : ContDiffAt ℝ n (fun τ => coordinates 6 (Y τ)) 0 :=
    (hCoords.of_le (by simp)).contDiffAt.comp 0 hp
  let H (τ : ℝ) := Energy.action units (Y τ) 0 (A.solve t (Y τ))
  have hF : ContDiffAt ℝ n (regularEnergyMeshLocal S.modes S.mesh F ∘ p) 0 := by
    have hAction : ContDiffAt ℝ n (fun τ => L * H τ) 0 := contDiffAt_const.mul
      (regularEnergyPreparedScalar_selectedAction_curve_contDiffAt A t hC hd chart Y n h₀ hY hSix)
    apply hAction.congr_of_eventuallyEq
    refine Filter.Eventually.of_forall fun τ => ?_
    let z := prepare (S.project (S.modes.vector (p τ)))
    let a := A.solve t (Y τ)
    have hAct := action_dilated hL units (y τ) (shiftAuxFields x a)
    have hz : dilatedEnergy L (y τ) = z := dilatedEnergy_inv hL z
    rw [hz] at hAct
    have hShift := regularEnergyPreparedScalar_action_translate units (Y τ) a x
    rw [show DS.translate (-x) (Y τ) = y τ by
      simpa only [Y,neg_neg] using regularEnergy_translate_cancel (-x) (y τ)] at hShift
    change Energy.action units z 0 (dilatedAux L (shiftAuxFields x a)) = L * H τ
    rw [hAct, hShift]
  let M := (regularEnergyMeshCoordinates S.modes S.mesh).restrictScalars ℝ
  have hModes (i : Fin S.count) : Amplitude (S.probe i) := (S.probes i).1.1
  have hSmooth (F : EuclideanSpace ℂ (Fin S.modes.d) → ℝ) (hF : ContDiff ℝ n F) :
      ContDiffAt ℝ n (F ∘ M ∘ p) 0 :=
    (hF.comp M.contDiff).contDiffAt.comp 0 hp
  have hPower : ContDiffAt ℝ n
      (regularEnergyMeshLocal S.modes S.mesh (regularEnergyProbePower S.probe) ∘ p) 0 := by
    rw [regularEnergyMeshLocal_eq_comp]
    exact hSmooth _ (regularEnergyProbePower_contDiff_modes S.modes hModes n)
  have hD : ContDiffAt ℝ n
      (regularEnergyMeshLocal S.modes S.mesh (regularEnergyNormalization S.probe S.cutoff) ∘ p) 0 := by
    rw [regularEnergyMeshLocal_eq_comp]
    exact hSmooth _ (regularEnergyNormalization_contDiff_modes S.modes hModes S.cutoffStep.2.1
      S.edgePositive S.cutoffStep.2.2.2.1 n)
  have hGate := (regularEnergyCutoffRatio_contDiff S.edgePositive (S.cutoffStep.2.1 n)
    S.cutoffStep.2.2.2.1).contDiffAt.comp 0 hPower
  have hFree : ContDiffAt ℝ n
      (regularEnergyMeshLocal S.modes S.mesh (regularEnergyNativeFree S) ∘ p) 0 :=
    ((regularEnergyNativeFree_contDiff S).of_le (by simp)).contDiffAt.comp 0 hp
  exact hGate.mul ((hF.sub hFree).div hD hNonzero)

end QG.Scalar.Fields
