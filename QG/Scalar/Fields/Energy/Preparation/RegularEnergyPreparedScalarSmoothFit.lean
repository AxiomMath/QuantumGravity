import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarFit

/-! Actual differentiability of the selected fit restricted to scalar rays. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (Schedule units)

open private dilatedEnergy_inv from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private regularEnergy_translate_cancel from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsTranslation
open private regularEnergyCutoffRatio_contDiff from QG.Scalar.Fields.Energy.Traces.RegularEnergyCompact

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem regularEnergyPreparedScalar_action_translate
    (c : Constants) (u : Amp) (a : Aux) (x : Space3) :
    Energy.action c (DS.translate (-x) u) 0 (shiftAuxFields x a) = Energy.action c u 0 a := by
  simp only [Energy.action, Energy.functional, Energy.source, Pi.zero_apply, add_zero, sub_self,
    integral_zero, bulk_eq_canonicalPart, lapse_eq_canonicalPart, shift_eq_canonicalPart,
    baseDensityValues_shift, baseDensityRates_shift]
  rw [integral_add_right_eq_self (μ := volume)
    (fun r => canonicalBulkPart c (baseDensityValues c u a r) (baseDensityRates c u a r)) x,
    integral_add_right_eq_self (μ := volume)
    (fun r => canonicalLapsePart c (baseDensityValues c u a r) (baseDensityRates c u a r)) x]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_add_right_eq_self (μ := volume)
    (fun r => canonicalShiftPart (baseDensityValues c u a r) (baseDensityRates c u a r) i) x

private theorem regularEnergyPreparedScalar_selectedAction_normalized
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    {w : Amp} (hw : SmoothEnergy w) (hs : ScalarOnly w) (hNorm : xNorm 6 w ≤ 1)
    (n : ℕ) (hn : n ≠ 0) :
    ContDiffAt ℝ n (fun τ : ℝ =>
      Energy.action units (A.y t + τ • w) 0 (A.solve t (A.y t + τ • w))) 0 := by
  obtain ⟨ε,hε,lo,hi,hlo,hhi,lift,hLift,hChart⟩ := regularEnergySelectedPhaseSixGraph A t hC n hn
  let Y (τ : ℝ) := A.y t + τ • w
  let η (τ : ℝ) := τ • coordinates 6 w
  have hCentre := (A.lift t).2.1
  have hY (τ : ℝ) : SmoothEnergy (Y τ) := fun m => x_add (hCentre m) (x_smul τ (hw m))
  have hCoord (m : ℕ) (τ : ℝ) :
      coordinates m (A.y t) + τ • coordinates m w = coordinates m (Y τ) := by
    rw [show Y τ = A.y t + τ • w from rfl, coordinates_add (hCentre m) (x_smul τ (hw m)),
      coordinates_smul τ (hw m)]
  have hη : ContDiff ℝ n η := contDiff_id.smul contDiff_const
  have hY₂ : ContDiff ℝ n (fun τ => coordinates 2 (Y τ)) := by
    rw [← funext (hCoord 2)]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hFree : ∀ᶠ τ in 𝓝 (0 : ℝ), xNorm 6 (Y τ - A.y t) < min d ε := by
    have hCont : ContinuousAt (fun τ : ℝ => |τ| * xNorm 6 w) 0 :=
      continuous_abs.continuousAt.mul continuousAt_const
    have hzero : |(0 : ℝ)| * xNorm 6 w < min d ε := by
      simpa only [abs_zero, zero_mul] using lt_min hd hε
    filter_upwards [hCont.eventually_lt_const hzero] with τ hτ
    simpa only [Y, add_comm (A.y t), add_sub_cancel_right, xNorm_smul τ (hw 6)] using hτ
  have hSmall := regularEnergyPreparedScalar_smallIncrement A t hd chart hw hs hNorm hε
  obtain ⟨r,hr,hOn⟩ := Metric.eventually_nhds_iff_ball.mp (hFree.and hSmall)
  have hData (τ : ℝ) (hτ : τ ∈ ball (0 : ℝ) r) :
      Energy.Stationary units (Y τ) 0 (A.solve t (Y τ)) ∧
      realizeAux (lift (η τ)) = A.solve t (Y τ) ∧
      ∀ p : Space3, let det := (fieldValues units (coordinates 2 (Y τ),lift (η τ)) p).metric.det
        lo ≤ det ∧ det ≤ hi := by
    have h := hOn τ hτ
    have hRel : coordinates 6 (Y τ) - coordinates 6 (A.y t) = η τ := by rw [← hCoord, add_sub_cancel_left]
    have hηball : η τ ∈ ball 0 ε := by
      rw [mem_ball, dist_zero_right, ← hRel, ← coordinates_sub (hY τ 6) (hCentre 6)]
      exact (coordinates_norm_le_xNorm (x_sub (hY τ 6) (hCentre 6))).trans_lt
        (h.1.trans_le (min_le_right _ _))
    obtain ⟨v,hv,hvEq⟩ := h.2
    rw [hRel] at hvEq
    exact hChart (Y τ) (η τ) hηball (hY τ) (hCoord 6 τ) chart
      (h.1.trans_le (min_le_left _ _)) ⟨v, by simpa only [mem_ball, dist_zero_right] using hv, hvEq.symm⟩
  have hMaps : MapsTo η (ball (0 : ℝ) r) (ball 0 ε) := by
    intro τ hτ
    rw [mem_ball, dist_zero_right, show η τ = coordinates 6 (Y τ) - coordinates 6 (A.y t) by
      rw [← hCoord, add_sub_cancel_left], ← coordinates_sub (hY τ 6) (hCentre 6)]
    exact (coordinates_norm_le_xNorm (x_sub (hY τ 6) (hCentre 6))).trans_lt
      ((hOn τ hτ).1.trans_le (min_le_right _ _))
  have hAction := regularEnergyAction_contDiffOn units Y (fun τ => A.solve t (Y τ))
    (U := ball (0 : ℝ) r) (lift ∘ η) hY₂.contDiffOn (hLift.comp hη.contDiffOn hMaps)
    (fun τ hτ => ⟨hY τ,(hData τ hτ).1,(hData τ hτ).2.1⟩) hlo hhi
    (fun τ hτ => (hData τ hτ).2.2)
  exact hAction.contDiffAt (ball_mem_nhds 0 hr)

/-- The selected zero-source action is genuinely (C^n) at the centre of
every smooth scalar-only affine ray, for each finite order (n). -/
theorem regularEnergyPreparedScalar_selectedAction_contDiffAt
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    {w : Amp} (hw : SmoothEnergy w) (hs : ScalarOnly w) (n : ℕ) :
    ContDiffAt ℝ n (fun τ : ℝ =>
      Energy.action units (A.y t + τ • w) 0 (A.solve t (A.y t + τ • w))) 0 := by
  let M := max 1 (xNorm 6 w)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let w' := M⁻¹ • w
  have hw' : SmoothEnergy w' := fun m => x_smul _ (hw m)
  have hs' : ScalarOnly w' := by
    filter_upwards [hs] with k hk
    intro i j
    simp only [w', Pi.smul_apply, hk i j, smul_zero]
  have hn' : xNorm 6 w' ≤ 1 := by
    rw [show w' = M⁻¹ • w from rfl, xNorm_smul _ (hw 6), abs_of_pos (inv_pos.mpr hM),
      ← div_eq_inv_mul, div_le_iff₀ hM, one_mul]
    exact le_max_right _ _
  let H (τ : ℝ) := Energy.action units (A.y t + τ • w') 0 (A.solve t (A.y t + τ • w'))
  have hH : ContDiffAt ℝ n H 0 :=
    (regularEnergyPreparedScalar_selectedAction_normalized A t hC hd chart hw' hs' hn'
      (n + 1) (Nat.succ_ne_zero n)).of_le (by simp)
  let S (τ : ℝ) := τ * M
  have hS : ContDiffAt ℝ n S 0 := contDiffAt_id.mul contDiffAt_const
  have h0 : S 0 = 0 := zero_mul _
  have hMS (τ : ℝ) : S τ • w' = τ • w := by
    rw [show S τ = τ * M from rfl, show w' = M⁻¹ • w from rfl, smul_smul, mul_assoc,
      mul_inv_cancel₀ hM.ne', mul_one]
  have hH' : ContDiffAt ℝ n H (S 0) := by rwa [h0]
  have hCompose := hH'.comp 0 hS
  simpa only [Function.comp_def, H, hMS] using hCompose

/-- The literal native selected quotient has genuine finite Taylor
coefficients along each smooth prepared mesh ray on which the pulled-back
free data are scalar affine and the centre normalizer is nonzero. -/
theorem regularEnergyPreparedScalar_selected_fit_contDiffAt
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    {s : Schedule} {j : ℕ} (S : Stage s j) {lo hi L : ℝ}
    (D : RegularEnergyAnnularCubic units lo hi) (hL : 0 < L) (x : Space3)
    {w : Amp} (hw : SmoothEnergy w) (hs : ScalarOnly w)
    (p : ℝ → EuclideanSpace ℂ (Fin S.modes.d)) (n : ℕ) (hp : ContDiffAt ℝ n p 0) :
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
    let F (z : Amp) := Energy.action units (prepare z) 0
      (dilatedSolve L (fun y => shiftAuxFields x (A.solve t (DS.translate x y))) (prepare z))
    (∀ᶠ τ in 𝓝 (0 : ℝ), DS.translate x (dilatedEnergy L⁻¹
      (prepare (S.project (S.modes.vector (p τ))))) = A.y t + τ • w) →
    regularEnergyMeshLocal S.modes S.mesh (regularEnergyNormalization S.probe S.cutoff) (p 0) ≠ 0 →
    ContDiffAt ℝ n
      (regularEnergyMeshLocal S.modes S.mesh
        (regularEnergyLocalQuotient S.probe S.cutoff F (regularEnergyNativeFree S)) ∘ p) 0 := by
  intro prepare F hRay hNonzero
  let H (τ : ℝ) := Energy.action units (A.y t + τ • w) 0 (A.solve t (A.y t + τ • w))
  have hF : ContDiffAt ℝ n (regularEnergyMeshLocal S.modes S.mesh F ∘ p) 0 := by
    have hAction : ContDiffAt ℝ n (fun τ => L * H τ) 0 := contDiffAt_const.mul
      (regularEnergyPreparedScalar_selectedAction_contDiffAt A t hC hd chart hw hs n)
    apply hAction.congr_of_eventuallyEq
    filter_upwards [hRay] with τ hτ
    let z := prepare (S.project (S.modes.vector (p τ)))
    let y := dilatedEnergy L⁻¹ z
    let a := A.solve t (DS.translate x y)
    have hAct := action_dilated hL units y (shiftAuxFields x a)
    have hz : dilatedEnergy L y = z := dilatedEnergy_inv hL z
    rw [hz] at hAct
    have hShift := regularEnergyPreparedScalar_action_translate units (DS.translate x y) a x
    rw [show DS.translate (-x) (DS.translate x y) = y by
      simpa only [neg_neg] using regularEnergy_translate_cancel (-x) y] at hShift
    change Energy.action units z 0 (dilatedAux L (shiftAuxFields x a)) = L * H τ
    rw [hAct, hShift]
    dsimp only [a, H]
    rw [show DS.translate x y = A.y t + τ • w from hτ]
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
