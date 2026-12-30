import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearGraph
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixRegularity
import QG.Scalar.Geometry.MassVariation.MassRayActionVariation

/-! Action differentiability near radial entrances, including tensor free data. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

open private regularEnergyLowerAuxiliary regularEnergyLowerAuxiliary_affine
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearGraph
open private scalarMetric_eq from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixRegularity
open private regularPoint_of_auxiliary_two from QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalSecant
open private exists_uniform_pos_of_cobounded_end from QG.Scalar.Geometry.MassVariation.MassRayMargin
open private phaseValueCoordinates phaseValueCoordinates_apply
  from QG.Scalar.Geometry.MassVariation.MassRayPhaseAction
open private nativeAuxiliaryIncrement_add from QG.Scalar.Geometry.MassVariation.MassRayActionVariation
open private phaseSixAuxiliary_zero from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixResidual

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- A single order-six ball about the actual radial entrance gives strict
metric and lapse margins for represented endpoints with tensor data. -/
theorem continuation_phaseSix_regular_ball
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) :
    ∃ r > (0 : ℝ), ∀ (Y : Amp) (z : StrongPhaseSixParameter), ‖z‖ < r →
      SmoothEnergy Y → coordinates 6 (A.y t) + z.1 = coordinates 6 Y →
      Energy.RegularPoint units Y (phaseSixAuxiliary (A.a t) z) ∧
      ∀ f ∈ auxFields (phaseSixAuxiliary (A.a t) z), ContDiff ℝ 2 f := by
  have hy := (A.lift t).2.1
  have hstat := (A.lift t).2.2.2.2.2.1
  have hf (q : AuxiliarySlot) := hstat.regular _ (auxiliarySlot_mem _ q)
  let H (q : AuxiliarySlot) (x : Space3) := 1 + auxiliarySlot (A.a t) q x
  have hEnd (q : AuxiliarySlot) : Tendsto (H q) (Bornology.cobounded Space3) (𝓝 1) := by
    simpa only [H, add_zero] using tendsto_const_nhds.add (hf q).2.1
  have hCont (q : AuxiliarySlot) : Continuous (H q) :=
    continuous_const.add ((hf q).1 0).continuous
  have hPos (x : Space3) : 0 < H (false, none) x := by
    have h := (hstat.margins x).1.2 (x := Finsupp.single (0 : Axis) (1 : ℝ)) (by simp)
    rw [scalarMetric_eq (A.lift t).1] at h
    simpa [H, Matrix.smul_apply, auxiliarySlot] using h
  obtain ⟨m, hm, hmx⟩ := exists_uniform_pos_of_cobounded_end zero_lt_one
    (hCont (false, none)) hPos (hEnd (false, none))
  obtain ⟨l, hl, hlx⟩ := exists_uniform_pos_of_cobounded_end zero_lt_one
    (hCont (true, none)) (fun x => (hstat.margins x).2.1) (hEnd (true, none))
  obtain ⟨C, hC, hvalue⟩ := phaseSix_physical_values_difference_le
  obtain ⟨d, hd, hmetric⟩ := small_metric_bounds
  let e := min l (d * m)
  have he : 0 < e := lt_min hl (mul_pos hd hm)
  refine ⟨e / (C + 1), div_pos he (by positivity), fun Y z hz hY hcoord => ?_⟩
  let b := phaseSixAuxiliary (A.a t) z
  have hSmall : C * ‖z‖ < e := by
    calc
      C * ‖z‖ ≤ (C + 1) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < e := by
        rw [mul_comm]
        exact (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hz
  have hRef : coordinates 6 (A.y t) + (0 : StrongPhaseSixParameter).1 =
      coordinates 6 (A.y t) := by simp
  have hNear (x : Space3) :
      ‖(baseDensityValues units Y b x).coords -
        (baseDensityValues units (A.y t) (A.a t) x).coords‖ < e := by
    have h := hvalue hy hY hy (continuation_centre_value_spatialJetMemLp A t) z 0 hcoord hRef x
    rw [phaseSixAuxiliary_zero, sub_zero] at h
    exact h.trans_lt hSmall
  have hSmooth : ∀ f ∈ auxFields b, ContDiff ℝ 2 f := by
    intro f hf'
    obtain ⟨q, rfl⟩ := mem_auxFields_iff.mp hf'
    change ContDiff ℝ 2 (auxiliarySlot (phaseSixAuxiliary (A.a t) z) q)
    rw [phaseSixAuxiliary_slot]
    exact ((hf q).1 2).add (nativeAuxiliaryIncrement_dirichlet z.2 q).1
  refine ⟨regularPoint_of_auxiliary_two hY hSmooth (fun x => ?_), hSmooth⟩
  let V := (baseDensityValues units Y b x).coords -
    (baseDensityValues units (A.y t) (A.a t) x).coords
  let M := spatialMetric units Y b x
  let N : Mat3 := (H (false, none) x)⁻¹ • M
  have hP : spatialMetric units (A.y t) (A.a t) x = H (false, none) x • (1 : Mat3) :=
    scalarMetric_eq (A.lift t).1 (A.a t) x
  have hSym : M.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [M, spatialMetric, Matrix.of_apply]
    rw [(Energy.tensor_fields_symm hY i j).1, show kr i j = kr j i by simp [kr, eq_comm]]
  have hn (i j : Axis) : ‖N i j - kr i j‖ < d := by
    have hent : ‖M i j - spatialMetric units (A.y t) (A.a t) x i j‖ < e := by
      change ‖V.1 i j‖ < e
      exact ((norm_le_pi_norm (V.1 i) j).trans
        ((norm_le_pi_norm V.1 i).trans (norm_fst_le V))).trans_lt (hNear x)
    rw [hP, Matrix.smul_apply, Matrix.one_apply, ← kr] at hent
    have heq : N i j - kr i j =
        (H (false, none) x)⁻¹ * (M i j - H (false, none) x * kr i j) := by
      change (H (false, none) x)⁻¹ * M i j - kr i j = _
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (hPos x).ne', one_mul]
    rw [heq, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (hPos x).le), ← div_eq_inv_mul]
    exact (div_lt_iff₀ (hPos x)).mpr ((hent.trans_le (min_le_right _ _)).trans_le
      (mul_le_mul_of_nonneg_left (hmx x) hd.le))
  have hNm : N.PosDef := by
    have h := (hmetric N (hSym.smul _) hn).1.add
      (Matrix.PosDef.one.smul (by norm_num : 0 < (2 : ℝ)⁻¹))
    simpa only [sub_add_cancel] using h
  constructor
  · simpa only [N, smul_smul, mul_inv_cancel₀ (hPos x).ne', one_smul] using hNm.smul (hPos x)
  · have hlam : ‖b.2.1 x - (A.a t).2.1 x‖ < e := by
      change ‖V.2.1‖ < e
      exact ((norm_fst_le V.2).trans (norm_snd_le V)).trans_lt (hNear x)
    rw [Real.norm_eq_abs] at hlam
    have hlt := (abs_lt.mp hlam).1
    have hlBound : l ≤ 1 + (A.a t).2.1 x := hlx x
    linarith only [hlt, hlBound, min_le_left l (d*m)]

/-- Near any represented ray with regular points and a common positive
determinant band, the action is differentiable in independent free and
auxiliary directions. The free data may include tensor components. -/
theorem strongRay_action_differentiableAt_of_regular_band
    {y w : Amp} {a : Aux} (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (U : AuxiliarySlot → ScalarCompletion 6)
    (hU : ∀ q x, dirichletValue 4 (U q) x = auxiliarySlot a q x)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hReg : ∀ᶠ z in 𝓝 (0 : StrongRayParameter),
      Energy.RegularPoint units (y + z.1 • w) (strongRayAuxiliary a z) ∧
      ∀ x : Space3,
        let D := (baseDensityValues units (y + z.1 • w) (strongRayAuxiliary a z) x).metric.det
        m ≤ D ∧ D ≤ M) :
    DifferentiableAt ℝ (fun z : StrongRayParameter =>
      Energy.action units (y + z.1 • w) 0 (strongRayAuxiliary a z)) 0 := by
  obtain ⟨F, hF, hEq⟩ := phaseAction_smooth_on_det_range units hm hM 1
  let Y (z : StrongRayParameter) := y + z.1 • w
  let p (z : StrongRayParameter) := regularEnergyLowerAuxiliary (U + z.2)
  let P (z : StrongRayParameter) : FieldInput := (coordinates 2 y + z.1 • coordinates 2 w, p z)
  have hP : ContDiff ℝ 1 P := by
    refine (contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk ?_
    have hLower : ContDiff ℝ 1 (⇑regularEnergyLowerAuxiliary) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := AuxiliarySlot → ScalarCompletion 6)
        (F := Auxiliary 2) regularEnergyLowerAuxiliary
    exact hLower.comp (contDiff_const.add contDiff_snd)
  have HEq : (fun z => F (P z)) =ᶠ[𝓝 (0 : StrongRayParameter)]
      (fun z => Energy.action units (Y z) 0 (strongRayAuxiliary a z)) := by
    filter_upwards [hReg] with z ⟨hPoint, hDet⟩
    have hY : SmoothEnergy (Y z) := fun n => x_add (hy n) (x_smul _ (hw n))
    have hp : realizeAux (p z) = strongRayAuxiliary a z :=
      regularEnergyLowerAuxiliary_affine U z.2 (0 : Phase) hU
    have hCoord : P z = (coordinates 2 (Y z), p z) := by
      simp only [P, Y, coordinates_add (hy 2) (x_smul z.1 (hw 2)), coordinates_smul z.1 (hw 2)]
    have hField (x : Space3) :
        (phaseValueCoordinates units (P z)) x =
          (baseDensityValues units (Y z) (strongRayAuxiliary a z) x).coords := by
      rw [phaseValueCoordinates_apply, hCoord, fieldValues_eq_baseDensityValues units hY, hp]
    have hFin : Energy.finite units (Y z) 0 (strongRayAuxiliary a z) := by
      apply zeroSource_finite_of_bounded_values units (Y z) (strongRayAuxiliary a z)
        (R := ‖phaseValueCoordinates units (P z)‖) hm
      · simpa only [← hField] using (phaseValueCoordinates units (P z)).continuous
      · intro x
        rw [← hField]
        exact (phaseValueCoordinates units (P z)).norm_coe_le_norm x
      · exact fun x => (hDet x).1
      · intro i
        have he := fieldRate_ae units hY (p z) i
        rw [hp] at he
        exact (Lp.memLp _).ae_eq he
    have hBand (x : Space3) :
        m ≤ (fieldValues units (coordinates 2 (Y z), p z) x).metric.det ∧
          (fieldValues units (coordinates 2 (Y z), p z) x).metric.det ≤ M := by
      rw [fieldValues_eq_baseDensityValues units hY, hp]
      exact hDet x
    rw [hCoord, hEq (Y z) (p z) hY (hp.symm ▸ hPoint) (hp.symm ▸ hFin) hBand, hp]
  exact ((hF.comp hP).differentiable one_ne_zero).differentiableAt.congr_of_eventuallyEq HEq.symm

/-- The physical action is differentiable at every represented free and
auxiliary center in one order-six aperture, in any smooth free ray and
independent order-six auxiliary directions. -/
theorem continuation_phaseSix_rebased_action_differentiableAt
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) :
    ∃ r > (0 : ℝ), ∀ {y w : Amp}, SmoothEnergy y → SmoothEnergy w →
      ∀ u : StrongPhaseSixParameter, ‖u‖ < r →
      coordinates 6 (A.y t) + u.1 = coordinates 6 y →
      DifferentiableAt ℝ (fun z : StrongRayParameter =>
        Energy.action units (y + z.1 • w) 0
          (strongRayAuxiliary (phaseSixAuxiliary (A.a t) u) z)) 0 := by
  obtain ⟨r₁, hr₁, hReg⟩ := continuation_phaseSix_regular_ball A t
  obtain ⟨r₂, hr₂, m, M, hm, hM, hBand⟩ :=
    continuationCentre_phaseSixStrongResidual_on_compact A (K := {t}) isCompact_singleton 1
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro y w hy hw u hu hcoord
  let a := phaseSixAuxiliary (A.a t) u
  obtain ⟨U, hU⟩ := continuation_centre_auxiliary_dirichletValue A t
  have hSlots (q : AuxiliarySlot) (x : Space3) :
      dirichletValue 4 ((U + u.2) q) x = auxiliarySlot a q x := by
    rw [show a = phaseSixAuxiliary (A.a t) u from rfl, phaseSixAuxiliary_slot,
      nativeAuxiliaryIncrement_slot, Pi.add_apply, Pi.add_apply,
      map_add, BoundedContinuousFunction.add_apply, hU]
  apply strongRay_action_differentiableAt_of_regular_band hy hw (U + u.2) hSlots hm hM
  let p (z : StrongRayParameter) : StrongPhaseSixParameter :=
    (u.1 + z.1 • coordinates 6 w, u.2 + z.2)
  have hp : Continuous p := (continuous_const.add (continuous_fst.smul continuous_const)).prodMk
    (continuous_const.add continuous_snd)
  have hp₀ : p 0 = u := by simp [p]
  have hNear : ∀ᶠ z in 𝓝 (0 : StrongRayParameter), p z ∈ ball 0 (min r₁ r₂) :=
    hp.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [hp₀, mem_ball, dist_zero_right]; exact hu))
  filter_upwards [hNear] with z hz
  have hz' : ‖p z‖ < min r₁ r₂ := by simpa only [mem_ball, dist_zero_right] using hz
  let Y := y + z.1 • w
  have hY : SmoothEnergy Y := fun n => x_add (hy n) (x_smul z.1 (hw n))
  have hCoord : coordinates 6 (A.y t) + (p z).1 = coordinates 6 Y := by
    change _ + (u.1 + z.1 • coordinates 6 w) = coordinates 6 (y + z.1 • w)
    rw [← add_assoc, hcoord, coordinates_add (hy 6) (x_smul z.1 (hw 6)), coordinates_smul z.1 (hw 6)]
  have hAux : phaseSixAuxiliary (A.a t) (p z) = strongRayAuxiliary a z := by
    simp only [a, p, phaseSixAuxiliary, strongRayAuxiliary, nativeAuxiliaryIncrement_add, add_assoc]
  have hR := (hReg Y (p z) (hz'.trans_le (min_le_left _ _)) hY hCoord).1
  rw [hAux] at hR
  refine ⟨hR, fun x => ?_⟩
  have h := (hBand t (mem_singleton t)).1 (p z) (ball_subset_ball (min_le_right _ _) hz) x
  dsimp only at h
  have hOf (v : DensityValues) : DensityValues.ofCoords v.coords = v := by cases v; rfl
  rw [phaseSixCompletedValue_eq (A.lift t).2.1 hY
    (continuation_centre_value_spatialJetMemLp A t) hCoord x, hOf, hAux] at h
  exact h

end QG.Scalar.Geometry.Dirichlet
