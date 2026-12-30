import QG.Scalar.Laboratory.Communication.Controllers.FrameHighExit
import QG.Scalar.Measurements.Laboratory.SelectedInsertion
import QG.Scalar.Laboratory.Communication.Controllers.FrameError
import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation

/-! Test the adjoint read against the full cut subspace. The
enlarged low column can depend jointly on all forty positions. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab
open private FrameL2 from QG.Scalar.Laboratory.Communication.Controllers.FrameTranslation
open private frame_highSet_measurable from QG.Scalar.Laboratory.Communication.Controllers.FrameHighExit
open private QG.Scalar.Microscopic.ClockAnalysisDilation.mask QG.Scalar.Microscopic.ClockAnalysisDilation.maskValue_ae
  from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation
open private QG.Scalar.Laboratory.frame_inner_toLp from QG.Scalar.Laboratory.Controls.LabFrameColumnComparison

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c : Constants} {x : Realized c} {j : ℕ}

private def readMomentum (D : Labels x j) (v : x.H.E) : FrameL2 x :=
  frameFourier x j ((QG.Scalar.Laboratory.labels_atFrame_plancherel D v).1.toLp _)

private theorem readMomentum_pair (D : Labels x j) (hj : 2 ≤ j) (z v : x.H.E) :
    ⟪readMomentum D z, readMomentum D v⟫_ℂ = ⟪D.U z, D.U v⟫_ℂ := by
  rw [readMomentum, readMomentum, LinearIsometryEquiv.inner_map_map, QG.Scalar.Laboratory.frame_inner_toLp]
  exact QG.Scalar.Laboratory.labels_atFrame_pairing_of_sq_norm D (fun y => (QG.Scalar.Laboratory.labels_atFrame_plancherel D y).1)
    (fun y => (QG.Scalar.Laboratory.labels_atFrame_plancherel D y).2.trans (QG.Scalar.Laboratory.labels_momentum_sq_eq_selected D y hj)) z v

private theorem readMomentum_orthogonal {D : Labels x j} (hj : 2 ≤ j)
    {u : Forty → x.H.E} {b : x.H.E} (h : highColumn D u b) (z : x.H.E) :
    ⟪readMomentum D z, frameFourier x j (h.1.toLp u) - readMomentum D b⟫_ℂ = 0 := by
  rw [inner_sub_right, readMomentum_pair D hj, selected_of_highColumn h,
    QG.Scalar.Laboratory.labels_selection_symmetric, selected_of_highColumn h, readMomentum,
    LinearIsometryEquiv.inner_map_map, QG.Scalar.Laboratory.frame_inner_toLp, h.2 z, sub_self]

private def highRegion (c : Constants) (j : ℕ) : Set Forty :=
  {p | highSupport c j p ∧ ‖(freeTotal c.hbar p).2‖ ≤ c.mass / 2}

private theorem highRegion_measurable : MeasurableSet (highRegion c j) :=
  frame_highSet_measurable

private def crop (x : Realized c) (j : ℕ) (Q : Op x.H) : FrameL2 x →L[ℂ] FrameL2 x :=
  (QG.Scalar.Microscopic.ClockAnalysisDilation.mask (H := x.H) (highRegion_measurable (c := c) (j := j))).comp
    (Q.compLpL 2 volume)

private theorem crop_ae (Q : Op x.H) (v : FrameL2 x) :
    ⇑(crop x j Q v) =ᵐ[volume] (highRegion c j).indicator (fun p => Q (v p)) := by
  have h : ⇑(crop x j Q v) =ᵐ[volume] (highRegion c j).indicator (Q.compLpL 2 volume v) :=
    QG.Scalar.Microscopic.ClockAnalysisDilation.maskValue_ae (H := x.H) _ highRegion_measurable
  filter_upwards [h, Q.coeFn_compLpL v] with p hp hq
  by_cases hmem : p ∈ highRegion c j <;> simp [hp, hq, hmem]

private theorem crop_orthogonal (D : Labels x j) (hj : 2 ≤ j) (Q : Op x.H)
    (hE : ∀ z, x.F.energy.P (Iic (c.mass / 2)) (Q z) = Q z)
    (hN : ∀ z, x.F.number.P (Iic ((j^2 : ℕ) : ℝ)) (Q z) = Q z)
    (r : FrameL2 x) (hr : ∀ z, ⟪readMomentum D z, r⟫_ℂ = 0) :
    ∀ v : FrameL2 x, ⟪crop x j Q v, r⟫_ℂ = 0 := by
  refine Lp.induction ENNReal.ofNat_ne_top (fun v => ⟪crop x j Q v, r⟫_ℂ = 0) ?_ ?_
    (isClosed_eq ((crop x j Q).continuous.inner continuous_const) continuous_const)
  · intro z s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    let g := (s ∩ highRegion c j).indicator (fun _ => (1 : ℂ))
    have hg : MemLp g 2 volume := memLp_indicator_const _
      (hs.inter highRegion_measurable).nullMeasurableSet _ (.inr
        (lt_of_le_of_lt (measure_mono inter_subset_left) hμs).ne)
    have hs' (p : Forty) (hp : g p ≠ 0) : p ∈ highRegion c j :=
      (Set.mem_of_indicator_ne_zero hp).2
    obtain ⟨v, _, hv⟩ := exists_selectedScalarInsertion D hj g hg hs' (Q z) (hE z) (hN z)
    have hEq : crop x j Q (indicatorConstLp 2 hs hμs.ne z) = readMomentum D v := by
      apply Lp.ext
      filter_upwards [crop_ae (j := j) Q (indicatorConstLp 2 hs hμs.ne z),
        show ⇑(indicatorConstLp 2 hs hμs.ne z) =ᵐ[volume] s.indicator (fun _ => z) from
          indicatorConstLp_coeFn, (frameFourier_atFrame D v).trans hv]
        with p hp hZ hV
      rw [hp, readMomentum, hV]
      by_cases h₁ : p ∈ s <;> by_cases h₂ : p ∈ highRegion c j <;> simp [hZ, h₁, h₂, g]
    rw [hEq, hr]
  · intro f g hf hg _ hf' hg'
    rw [map_add, inner_add_left, hf', hg', add_zero]

private theorem closer_to_read (D : Labels x j) (hj : 2 ≤ j) (Q : Op x.H)
    (hE : ∀ z, x.F.energy.P (Iic (c.mass / 2)) (Q z) = Q z)
    (hN : ∀ z, x.F.number.P (Iic ((j^2 : ℕ) : ℝ)) (Q z) = Q z)
    {u : Forty → x.H.E} {b : x.H.E} (h : highColumn D u b) :
    let v := frameFourier x j (h.1.toLp u)
    sectionMass u - ENNReal.ofReal (‖b‖^2) ≤ ENNReal.ofReal (‖v - crop x j Q v‖^2) := by
  intro v
  let B := readMomentum D b
  let r := v - B
  have hr : ∀ z, ⟪readMomentum D z, r⟫_ℂ = 0 := readMomentum_orthogonal hj h
  have hPerp : ⟪B - crop x j Q v, r⟫_ℂ = 0 := by
    rw [inner_sub_left, crop_orthogonal D hj Q hE hN r hr v, hr b, sub_zero]
  have hB : ‖B‖^2 = ‖b‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ) b,
      readMomentum_pair D hj, selected_of_highColumn h]
  have hLoss : ‖v‖^2 = ‖b‖^2 + ‖r‖^2 := by
    conv_lhs => rw [show v = B+r by dsimp [r]; abel]
    rw [norm_add_sq (𝕜 := ℂ), hB, hr b]
    simp
  have hNear : ‖r‖^2 ≤ ‖v - crop x j Q v‖^2 := by
    rw [show v - crop x j Q v = (B - crop x j Q v) + r by dsimp [r]; abel,
      norm_add_sq (𝕜 := ℂ), hPerp]
    simp
  rw [sectionMass_eq h.1, ← (frameFourier x j).norm_map (h.1.toLp _),
    ← ENNReal.ofReal_sub _ (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hLoss, hNear])

/-- The loss of the exact selected high column is bounded by the
squared Lebesgue mass outside the high support and the error of any
bounded low approximation with range inside the two prescribed cuts. -/
theorem selected_projection_loss (D : Labels x j) (hj : 2 ≤ j) (Q : Op x.H)
    (hE : ∀ z, x.F.energy.P (Iic (c.mass / 2)) (Q z) = Q z)
    (hN : ∀ z, x.F.number.P (Iic ((j^2 : ℕ) : ℝ)) (Q z) = Q z)
    {u : Forty → x.H.E} {b : x.H.E} (h : highColumn D u b) :
    let v := frameFourier x j (h.1.toLp u)
    sectionMass u - ENNReal.ofReal (‖b‖^2) ≤
      (∫⁻ p in {p : Forty | highSupport c j p ∧ ‖(freeTotal c.hbar p).2‖ ≤ c.mass / 2}ᶜ,
        ENNReal.ofReal (‖v p‖ ^ 2)) + ENNReal.ofReal (‖v - Q.compLpL 2 volume v‖^2) := by
  intro v
  have hLoss := closer_to_read D hj Q hE hN h
  refine hLoss.trans ?_
  let z := v - crop x j Q v
  let w := v - Q.compLpL 2 volume v
  change ENNReal.ofReal (‖z‖^2) ≤ _ + ENNReal.ofReal (‖w‖^2)
  have hNorm (f : FrameL2 x) :
      ENNReal.ofReal (‖f‖^2) = ∫⁻ p, ENNReal.ofReal (‖f p‖^2) := by
    simpa only [Lp.toLp_coeFn, sectionMass] using (sectionMass_eq (Lp.memLp f)).symm
  have hm : MeasurableSet (highRegion c j) := highRegion_measurable
  rw [hNorm z, hNorm w, ← lintegral_add_compl _ hm, add_comm]
  apply add_le_add
  · apply lintegral_mono_ae
    apply (ae_restrict_iff' hm.compl).mpr
    filter_upwards [Lp.coeFn_sub v (crop x j Q v), crop_ae (j := j) Q v] with p hp hc hnot
    simp only [z, hp, Pi.sub_apply, hc, indicator_of_notMem (show p ∉ highRegion c j from hnot), sub_zero, le_refl]
  · refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := highRegion c j)) le_rfl)
    apply lintegral_mono_ae
    apply (ae_restrict_iff' hm).mpr
    filter_upwards [Lp.coeFn_sub v (crop x j Q v), crop_ae (j := j) Q v,
      Lp.coeFn_sub v (Q.compLpL 2 volume v), Q.coeFn_compLpL v] with p hp hc hw hq hmem
    simp only [z, w, hp, hw, Pi.sub_apply, hq, hc, indicator_of_mem hmem, le_refl]

end QG.Scalar.Measurements.Laboratory
