import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarUniformNativeFit

/-! The literal scalar fit has nearby jets on a strict translated entrance aperture. -/

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (Schedule active r units)

open private preparedScalar_mesh_coordinates from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarUniformFit
open private regularEnergyPreparedScalar_action_translate from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarSmoothFit
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private dilatedEnergy_inv from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private regularEnergy_translate_sub regularEnergy_translate_cancel from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsTranslation
open private regularEnergyCutoffRatio_contDiff from QG.Scalar.Fields.Energy.Traces.RegularEnergyCompact

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private def orderSixToTwo : Phase →L[ℝ] Phase :=
  scaleBase ∘L scaleBase ∘L scaleBase ∘L scaleBase

private theorem orderSixToTwo_coordinates {Y : Amp} (hY : SmoothEnergy Y) :
    orderSixToTwo (coordinates 6 Y) = coordinates 2 Y := by
  rw [coordinates_lower (hY 3),coordinates_lower (hY 4),
    coordinates_lower (hY 5),coordinates_lower (hY 6)]
  rfl

/-- The completed action is smooth on an ambient order-six phase ball.
On every smooth scalar input of the prescribed size it reads the actual
selected energy. The input to the completed action is the full phase
coordinate, including the entrance. -/
theorem regularEnergyPreparedScalar_phaseAction_ball
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (n : ℕ) :
    ∃ R > (0 : ℝ), ∃ E : Phase → ℝ,
      ContDiffOn ℝ n E (ball (coordinates 6 (A.y t)) R) ∧
      ∀ Y : Amp, SmoothEnergy Y → ScalarOnly Y → xNorm 6 (Y - A.y t) < R →
        E (coordinates 6 Y) = Energy.action units Y 0 (A.solve t Y) := by
  obtain ⟨ε,hε,lo,hi,hlo,hhi,lift,hLift,hChart⟩ :=
    regularEnergySelectedPhaseSixGraph A t hC (n+1) (Nat.succ_ne_zero n)
  obtain ⟨r₀,hr₀,hSmall⟩ := regularEnergyPreparedScalar_smallIncrement_ball A t hd chart hε
  obtain ⟨F,hF,hEq⟩ := phaseAction_smooth_on_det_range units hlo hhi n
  let R := min d (min ε r₀)
  have hR : 0 < R := lt_min hd (lt_min hε hr₀)
  let p₀ := coordinates 6 (A.y t)
  let E (p : Phase) := F (orderSixToTwo p,lift (p-p₀))
  have hRε : R ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hMaps : MapsTo (fun p : Phase => p-p₀) (ball p₀ R) (ball 0 ε) := by
    intro p hp
    rw [mem_ball,dist_zero_right,← dist_eq_norm]
    exact (mem_ball.mp hp).trans_le hRε
  have hL : ContDiffOn ℝ n lift (ball 0 ε) := hLift.of_le (by exact_mod_cast Nat.le_succ n)
  have hComp := hL.comp (contDiff_id.sub contDiff_const).contDiffOn hMaps
  refine ⟨R,hR,E,hF.comp_contDiffOn (orderSixToTwo.contDiff.contDiffOn.prodMk hComp),?_⟩
  intro Y hY hs hNear
  let p := coordinates 6 Y
  let η := p-p₀
  have hη : η ∈ ball 0 ε := by
    rw [mem_ball,dist_zero_right,show η = coordinates 6 Y - coordinates 6 (A.y t) from rfl,
      ← coordinates_sub (hY 6) ((A.lift t).2.1 6)]
    exact (coordinates_norm_le_xNorm (x_sub (hY 6) ((A.lift t).2.1 6))).trans_lt
      (hNear.trans_le hRε)
  have hCoord : p₀ + η = p := by dsimp only [η]; abel
  obtain ⟨u,hu,hU⟩ := hSmall Y hY hs
    (hNear.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hStat,hRep,hBand⟩ :=
    hChart Y η hη hY hCoord chart (hNear.trans_le (min_le_left _ _))
      ⟨u,by simpa only [mem_ball,dist_zero_right] using hu,hU.symm⟩
  have hS : Energy.Stationary units Y 0 (realizeAux (lift η)) := hRep.symm ▸ hStat
  change F (orderSixToTwo (coordinates 6 Y),lift η) = _
  rw [orderSixToTwo_coordinates hY, hEq Y (lift η) hY
    (Energy.regularPoint_of_stationary hS hY) hS.defined hBand, hRep]

private theorem preparedScalar_xNorm_le_entrance {Y y : Amp} (hY : SmoothEnergy Y)
    (hy : SmoothEnergy y) :
    ‖coordinates 6 Y - coordinates 6 y‖ ≤ xNorm 6 (Y-y) := by
  rw [← coordinates_sub (hY 6) (hy 6)]
  exact coordinates_norm_le_xNorm (x_sub (hY 6) (hy 6))

private theorem preparedScalar_mesh_action_model_eq
    (A : Continuation g J) (t : ℝ)
    {s : Schedule} {j : ℕ} (S : Stage s j) {lo hi L : ℝ}
    (D : RegularEnergyAnnularCubic units lo hi) (hScale : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4)
    (x : Space3) (E : Phase → ℝ) {e : ℝ}
    (hE : ∀ Y : Amp, SmoothEnergy Y → ScalarOnly Y → xNorm 6 (Y - A.y t) < e →
      E (coordinates 6 Y) = Energy.action units Y 0 (A.solve t Y)) :
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
    let y (p : EuclideanSpace ℂ (Fin S.modes.d)) :=
      dilatedEnergy L⁻¹ (prepare (S.project (S.modes.vector p)))
    let Y (p : EuclideanSpace ℂ (Fin S.modes.d)) := DS.translate x (y p)
    let selected (z : Amp) := shiftAuxFields x (A.solve t (DS.translate x z))
    let F (z : Amp) := Energy.action units (prepare z) 0 (dilatedSolve L selected (prepare z))
    ∀ p, ScalarOnly (Y p) → xNorm 6 (Y p - A.y t) < e →
      regularEnergyMeshLocal S.modes S.mesh F p = L * E (coordinates 6 (Y p)) := by
  intro prepare y Y selected F p hp hNear
  have hL : 0 < L := inv_pos.mp (lt_of_lt_of_le (by norm_num) hScale.1)
  obtain ⟨hSmooth,_⟩ := preparedScalar_mesh_coordinates S D hScale x
  let z := prepare (S.project (S.modes.vector p))
  let a := A.solve t (Y p)
  have hAct := action_dilated hL units (y p) (shiftAuxFields x a)
  have hz : dilatedEnergy L (y p) = z := dilatedEnergy_inv hL z
  rw [hz] at hAct
  have hShift := regularEnergyPreparedScalar_action_translate units (Y p) a x
  rw [show DS.translate (-x) (Y p) = y p by
    simpa only [Y,neg_neg] using regularEnergy_translate_cancel (-x) (y p)] at hShift
  change Energy.action units z 0 (dilatedAux L (shiftAuxFields x a)) = _
  rw [hAct,hShift,hE _ (smoothEnergy_translate (hSmooth p) x) hp hNear]

/-- A strict aperture and a positive normalizer suffice for genuine nearby
scalar curve jets. The prepared centre may differ from the entrance. -/
theorem regularEnergyPreparedScalar_selected_fit_contDiffAt_aperture
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (n : ℕ) :
    ∃ e > (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j) {lo hi L : ℝ}
      (D : RegularEnergyAnnularCubic units lo hi) (_hScale : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4)
      (x : Space3) (p : ℝ → EuclideanSpace ℂ (Fin S.modes.d)), ContDiffAt ℝ n p 0 →
      let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
      let y (τ : ℝ) := dilatedEnergy L⁻¹ (prepare (S.project (S.modes.vector (p τ))))
      let Y (τ : ℝ) := DS.translate x (y τ)
      let F (z : Amp) := Energy.action units (prepare z) 0
        (dilatedSolve L (fun y => shiftAuxFields x (A.solve t (DS.translate x y))) (prepare z))
      xNorm 6 (Y 0 - A.y t) < e → (∀ᶠ τ in 𝓝 0, ScalarOnly (Y τ)) →
      0 < regularEnergyMeshLocal S.modes S.mesh (regularEnergyNormalization S.probe S.cutoff) (p 0) →
      ContDiffAt ℝ n
        (regularEnergyMeshLocal S.modes S.mesh
          (regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)) ∘ p) 0 := by
  obtain ⟨e,he,E,hE,hEq⟩ := regularEnergyPreparedScalar_phaseAction_ball A t hC hd chart n
  refine ⟨e,he,?_⟩
  intro s j S lo hi L D hScale x p hp prepare y Y F hNear hScalar hPositive
  obtain ⟨hSmooth,hCoords⟩ := preparedScalar_mesh_coordinates S D hScale x
  let C₆ (τ : ℝ) := coordinates 6 (Y τ)
  have hY (τ : ℝ) : SmoothEnergy (Y τ) := smoothEnergy_translate (hSmooth (p τ)) x
  have hSix : ContDiffAt ℝ n C₆ 0 := (hCoords.of_le (by simp)).contDiffAt.comp 0 hp
  have hBall : C₆ 0 ∈ ball (coordinates 6 (A.y t)) e := by
    rw [mem_ball,dist_eq_norm]
    exact (preparedScalar_xNorm_le_entrance (hY 0) (A.lift t).2.1).trans_lt hNear
  have hNorm : ContinuousAt (fun τ => xNorm 6 (Y τ - A.y t)) 0 := by
    have heq (τ : ℝ) : phaseXTwo (C₆ τ - coordinates 6 (A.y t)) = xNorm 6 (Y τ - A.y t) := by
      have hs := x_sub (hY τ 6) ((A.lift t).2.1 6)
      rw [show C₆ τ = coordinates 6 (Y τ) from rfl,← coordinates_sub (hY τ 6) ((A.lift t).2.1 6),
        phaseXTwo,← xNorm_sq hs,Real.sqrt_sq (xNorm_nonneg _ _)]
    have hDiff : ContinuousAt (fun τ => C₆ τ - coordinates 6 (A.y t)) 0 :=
      hSix.continuousAt.sub continuousAt_const
    rw [← funext heq]
    exact phaseXTwo_continuous.continuousAt.comp hDiff
  have hF : ContDiffAt ℝ n (regularEnergyMeshLocal S.modes S.mesh F ∘ p) 0 := by
    have h : ContDiffAt ℝ n (fun τ => L * E (C₆ τ)) 0 :=
      contDiffAt_const.mul ((hE.contDiffAt (isOpen_ball.mem_nhds hBall)).comp 0 hSix)
    apply h.congr_of_eventuallyEq
    filter_upwards [hScalar,hNorm.eventually_lt_const hNear] with τ hs hτ
    exact preparedScalar_mesh_action_model_eq A t S D hScale x E hEq (p τ) hs hτ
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
  exact hGate.mul ((hF.sub hFree).div hD hPositive.ne')

end QG.Scalar.Fields
