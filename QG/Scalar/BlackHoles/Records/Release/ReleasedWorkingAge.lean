import QG.Scalar.BlackHoles.Records.Release.ReleasedArrivalCutoff

/-! The exact working-age restriction and its late-age omission cost. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.RecordTape
open QG.Canonical.BH.Driven QG.Canonical.ReleasedColumn
open QG.Scalar.Barriers
open QG.Witness (pairNorm)

namespace QG.Scalar.Records

open private ofReal_norm_sq_L2 from QG.Scalar.BlackHoles.Records.Release.ReleasedArrivalComparison

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M₀ : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M₀ A i h d ε C δ}
variable {r : Q.Settings}

private abbrev Modes := ↥(joinOnlyPart Q)

/-- The scale and endpoint depend only on the attached mass label.
Age and centre redating leave them fixed. -/
def releaseWorkingAges : Set ReleaseIndex :=
  {z | z.2.1 / M z.1.1 ∈ Set.Icc 0 (last z.1.1 + 2)}

/-- The upper-age complement, in the requested release integration coordinates. -/
def releaseLateAges : Set ReleaseIndex :=
  {z | last z.1.1 + 2 < z.2.1 / M z.1.1}

private theorem releaseMass_measurable : Measurable (fun z : ReleaseIndex => M z.1.1) := by
  unfold M BH.total prompt
  fun_prop

private theorem releaseRatio_measurable : Measurable (fun z : ReleaseIndex => z.2.1 / M z.1.1) :=
  (measurable_fst.comp measurable_snd).div releaseMass_measurable

private theorem releaseEndpoint_measurable : Measurable (fun z : ReleaseIndex => last z.1.1 + 2) := by
  simp only [last]
  exact (measurable_const.mul (releaseMass_measurable.pow_const _)).add measurable_const

theorem measurableSet_releaseWorkingAges : MeasurableSet releaseWorkingAges :=
  (measurableSet_le measurable_const releaseRatio_measurable).inter
    (measurableSet_le releaseRatio_measurable releaseEndpoint_measurable)

theorem measurableSet_releaseLateAges : MeasurableSet releaseLateAges :=
  measurableSet_lt releaseEndpoint_measurable releaseRatio_measurable

theorem mem_releaseWorkingAges_iff (t : ℝ) (z : ReleaseIndex) :
    z ∈ releaseWorkingAges ↔ workingAge (atAge z.1 t z.2.1 z.2.2) z.2.1 := Iff.rfl

private theorem releaseValid_mass_pos {l : Tag} (hv : QG.Canonical.BH.valid B.clock.s l) :
    0 < M l := by
  have hr : 0 < BH.r l.1 := by unfold BH.r; positivity
  have hb : 0 < total l := (mul_pos (by norm_num : (0:ℝ) < 0.45) hr).trans_le hv.2.1.1
  have hp : prompt l ≤ 1/16 := min_le_right _ _
  exact mul_pos hb (by linarith)

/-- The literal positive entrance already removes every negative age.
No small-age or derivative hypothesis is used. -/
theorem arrivalReleasedSection_eq_zero_of_negativeAge (I : QG.Canonical.BH.Inputs B)
    (R : ℝ) (hR : 0 < R) (t : ℝ) (v : x.H.E) (z : ReleaseIndex)
    (hz : z.2.1 / M z.1.1 < 0) :
    arrivalReleasedSection I R hR t v z = 0 := by
  unfold arrivalReleasedSection incidentTransferInput
  dsimp only
  split
  · rename_i hAdmit
    have hM : 0 < M z.1.1 := releaseValid_mass_pos hAdmit.1
    have hSpeed : 0 < clockSpeed B.clock.s z.1.1.1 := by
      unfold clockSpeed gain BH.r
      positivity
    have hsize : 0 < B.clock.s.h z.1.1.1 :=
      ((B.clock.s.slow B.clock.s.h (by simp)).2.2 z.1.1.1)
    have hr : 0 < BH.r z.1.1.1 := by unfold BH.r; positivity
    have hΔ : 0 < Δ B.clock.s z.1.1.1 := by
      unfold Δ
      positivity
    have hu : 0 < z.2.1 := (mul_pos_iff_of_pos_left hSpeed).mp
      ((mul_pos (by norm_num : (0:ℝ) < 3) hΔ).trans hAdmit.2.1)
    exact ((div_pos hu hM).not_gt hz).elim
  · simp

/-- On all ages the positive release is fibrewise isometric. On its
admitted branch the physical squared density equals the original
pre-Fourier coefficient density of the same incident vacuum projection. -/
theorem arrivalReleasedSection_norm_sq (I : QG.Canonical.BH.Inputs B)
    (R : ℝ) (hR : 0 < R) (t : ℝ) (v : x.H.E) (z : ReleaseIndex) :
    let q := z.1
    let u := z.2.1
    let X := z.2.2
    let l := atAge q t u X
    let P := I.released.placement R
    ‖arrivalReleasedSection I R hR t v z‖ ^ 2 =
      if QG.Canonical.BH.valid B.clock.s l ∧
          3*Δ B.clock.s l.1 < clockSpeed B.clock.s l.1*u ∧ selected l ∧ q.2.1 = true then
        let entered := Canonical.BH.analysed B.clock B.Y.Z l.1 (total l) l.2.2.1 (I.released.line R t v l.1) u
        ‖(P.source l.1 (total l) l.2.2.1).read (I.read.vac entered) (q, X)‖ ^ 2
      else 0 := by
  simp only [arrivalReleasedSection, incidentTransferInput, LinearIsometry.norm_map]
  split
  · simp only [pairNorm, I.released.sourceCoordinates]
    rw [show ‖x.o‖ = 1 from QG.Cutoffs.vacuumNorm x.D, mul_one]
  · simp

set_option maxHeartbeats 2500000 in
/-- The missing lower ages contribute exactly zero. On the actual
placement measure the upper-age squared mass pays the entire
working-age restriction of the weighted capped removal. -/
theorem releasedCappedRemoval_workingAge_error (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (S : Op (Register (Modes (Q := Q)))) (I : QG.Canonical.BH.Inputs B)
    (hR : 0 < R) (v : Letters.E) (m : ℕ)
    (hTransfer : I.released.transfers R hR (loadTime R) (arrival A i R h v) m)
    {budget : ℝ} (hbudget : 0 ≤ budget)
    (hTail :
      let ν := ((I.released.placement R).labelMeasure.prod volume : Measure ReleaseIndex)
      let g := arrivalReleasedSection I R hR (loadTime R) (arrival A i R h v)
      (∫⁻ z in releaseLateAges, ENNReal.ofReal (‖g z‖ ^ 2) ∂ν) ≤ ENNReal.ofReal budget) :
    let ν := ((I.released.placement R).labelMeasure.prod volume : Measure ReleaseIndex)
    let g := arrivalReleasedSection I R hR (loadTime R) (arrival A i R h v)
    ∃ hin : MemLp (releaseWorkingAges.indicator g) 2 ν,
      let full := releasedArrivalTarget I hR m v hTransfer
      let cut := I.released.fourier R true (hin.toLp (releaseWorkingAges.indicator g))
      (∑ a, ‖S (releasedCappedRemoval V U I full a - releasedCappedRemoval V U I cut a)‖ ^ 2) ≤
        (‖S‖ ^ 2 * V.oldReceipt.cap) * budget := by
  intro ν g
  obtain ⟨hin, hout, hCut⟩ :=
    releasedCappedRemoval_indicator_error V U S I hR v m hTransfer measurableSet_releaseWorkingAges
  refine ⟨hin, hCut.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  apply (ENNReal.ofReal_le_ofReal_iff hbudget).mp
  rw [ofReal_norm_sq_L2]
  refine le_trans ?_ hTail
  rw [← lintegral_indicator measurableSet_releaseLateAges]
  apply lintegral_mono_ae
  filter_upwards [hout.coeFn_toLp] with z hz
  rw [hz]
  by_cases hU : z ∈ releaseLateAges
  · have hNot : z ∉ releaseWorkingAges := fun hw => hU.not_ge hw.2
    rw [indicator_of_mem hNot, indicator_of_mem hU]
  · rw [indicator_of_notMem hU]
    by_cases hW : z ∈ releaseWorkingAges
    · simp [indicator_of_notMem (notMem_compl_iff.mpr hW)]
    · have hzNeg : z.2.1 / M z.1.1 < 0 := by
        by_contra! hPos
        exact hW ⟨hPos, le_of_not_gt hU⟩
      rw [indicator_of_mem hW, arrivalReleasedSection_eq_zero_of_negativeAge I R hR _ _ z hzNeg]
      simp

end QG.Scalar.Records
