import QG.Scalar.Scattering.Delay.FieldColumnForward
import QG.Scalar.Scattering.Delay.FieldColumnDual
import QG.Scalar.Scattering.Delay.DelayStarColumns
import QG.Scalar.Scattering.Reserves.PhysicalAxialCuts

/-! Field transport of the masked raw and star columns in the delay pair chart. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialDelay LogMass

open QG.Scalar.Binding.BindingSourceFubini (indicatorL2 indicatorL2_ae)
open private indicatorL2Linear from QG.Scalar.Scattering.Reserves.PhysicalAxialCuts
open private indicator_norm_le from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle
open private SpectatorRest spectatorRestVolume memLp_spectatorRestWave
  from QG.Scalar.Scattering.Radial.RadialSpectator
open private lowerClock_screenedColumns lowerClock_cartesianReturn_memLp
  from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private lowerClock_restInputCLM from QG.Scalar.Scattering.LowerClock.LowerClockRestInput
open private LowerClockCartesianL2 lowerClock_cartesianRow
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private fieldRestPhase_ae from QG.Scalar.Scattering.Delay.FieldRestReturn
open private activeRestSet activeRestSet_measurable delayMaskedSpectatorRestWave_indicator
  from QG.Scalar.Scattering.Delay.DelayStarMask
open private maskedStarRestLp from QG.Scalar.Scattering.Delay.DelayStarPhase
open private spectatorRestReturn_memLp from QG.Scalar.Scattering.Delay.DelayStarReturn
open private maskedRestInputCLM screenedRestReturnCLM screenedRestStarCLM
  rawActiveColumnsCLM rawActiveColumnsCLM_eq starActiveColumnsCLM starActiveColumnsCLM_eq
  from QG.Scalar.Scattering.Delay.DelayStarColumns
open private rawActiveColumns starActiveColumns
  from QG.Scalar.Scattering.Delay.DelayStarForms
open private AllActiveColumns from QG.Scalar.Scattering.Delay.DelayStarQuartic

variable {c : Constants} {x : Realized c}
set_option autoImplicit false
set_option maxHeartbeats 850000

private abbrev DelayRestL2 (n : ℕ) := Lp ℂ 2 (spectatorRestVolume 0 n)

private def delayRestMask (c : Constants) (ϑ : Cutoff) (W : Windows) (n : ℕ) :
    DelayRestL2 n →L[ℂ] DelayRestL2 n :=
  let h := activeRestSet_measurable c ϑ W n
  (indicatorL2Linear h).mkContinuous 1 fun u => by
    change ‖indicatorL2 h u‖ ≤ 1 * ‖u‖
    simpa only [one_mul] using indicator_norm_le h u

private theorem delayRestMask_adjoint (c : Constants) (ϑ : Cutoff) (W : Windows) (n : ℕ) :
    (delayRestMask c ϑ W n).adjoint = delayRestMask c ϑ W n := by
  apply IsSelfAdjoint.adjoint_eq
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  let h := activeRestSet_measurable c ϑ W n
  change ⟪indicatorL2 h u, v⟫_ℂ = ⟪u, indicatorL2 h v⟫_ℂ
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [indicatorL2_ae h u, indicatorL2_ae h v] with z hu hv
  rw [hu, hv]
  by_cases hz : z ∈ activeRestSet c ϑ W n <;> simp [hz]

private theorem delayRestMask_phase (c : Constants) (ϑ : Cutoff) (W : Windows) {n : ℕ}
    (π : SignedPhasePartition (2+n)) (t : ℝ) (u : DelayRestL2 n) :
    delayRestMask c ϑ W n (fieldRestPhase c ϑ (m := 0) π t u) =
      fieldRestPhase c ϑ (m := 0) π t (delayRestMask c ϑ W n u) := by
  let h := activeRestSet_measurable c ϑ W n
  let U := fieldRestPhase c ϑ (m := 0) (n := n) π t
  change indicatorL2 h (U u) = U (indicatorL2 h u)
  apply Lp.ext
  filter_upwards [indicatorL2_ae h (U u), indicatorL2_ae h u,
    fieldRestPhase_ae c ϑ (m := 0) (n := n) π t u,
    fieldRestPhase_ae c ϑ (m := 0) (n := n) π t (indicatorL2 h u)]
    with z hleft hcut hphase hright
  rw [hleft, hright, hcut]
  by_cases hz : z ∈ activeRestSet c ϑ W n
  · rw [indicator_of_mem hz, indicator_of_mem hz]
    exact hphase
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]

private def delayScreenedMask (c : Constants) (ϑ : Cutoff) (W : Windows) (n : ℕ) :
    lowerClock_screenedColumns 0 n →L[ℂ] lowerClock_screenedColumns 0 n := by
  let h := activeRestSet_measurable c ϑ W n
  refine (ContinuousLinearMap.pi fun i : Spins 2 => (delayRestMask c ϑ W n).comp
    ((ContinuousLinearMap.proj i).comp (lowerClock_screenedColumns 0 n).subtypeL)).codRestrict _ ?_
  intro u
  have he (i : Spins 2) : delayRestMask c ϑ W n (u.val i) = (fieldRestCut h u).val i := by
    apply Lp.ext
    exact (indicatorL2_ae h (u.val i)).trans (fieldRestCut_ae h u i).symm
  change (fun i => delayRestMask c ϑ W n (u.val i)) ∈ lowerClock_screenedColumns 0 n
  rw [funext he]
  exact (fieldRestCut h u).property

private theorem delayScreenedMask_input (ϑ : Cutoff) (W : Windows) (n : ℕ) (a : Spins n)
    (v : x.H.E) :
    delayScreenedMask c ϑ W n (lowerClock_restInputCLM ϑ 0 n a v) =
      maskedRestInputCLM ϑ W n a v := by
  let h := activeRestSet_measurable c ϑ W n
  let u := lowerClock_restInputCLM ϑ 0 n a v
  apply Subtype.ext
  funext i
  change indicatorL2 h (u.val i) = maskedStarRestLp ϑ W n v a i
  apply Lp.ext
  filter_upwards [indicatorL2_ae h (u.val i), (memLp_spectatorRestWave ϑ 0 n v a i).coeFn_toLp,
    (delayMaskedSpectatorRestWave_memLp ϑ W n v a i).coeFn_toLp] with z hcut hu hv
  rw [hcut, show maskedStarRestLp ϑ W n v a i z = _ from hv,
    congrFun (delayMaskedSpectatorRestWave_indicator ϑ W n v a i) z]
  by_cases hz : z ∈ activeRestSet c ϑ W n
  · rw [indicator_of_mem hz, indicator_of_mem hz]
    exact hu
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]

private def delayScreenedTransform (c : Constants) (ϑ : Cutoff) (W : Windows) (n : ℕ) (star : Bool) :
    lowerClock_screenedColumns 0 n →L[ℂ] lowerClock_screenedColumns 0 n :=
  match star with
  | true => (screenedRestStarCLM ϑ n).comp (delayScreenedMask c ϑ W n)
  | false => delayScreenedMask c ϑ W n

private def delayRestTransform (c : Constants) (ϑ : Cutoff) (W : Windows) (n : ℕ) (star : Bool) :
    DelayRestL2 n →L[ℂ] DelayRestL2 n :=
  match star with
  | true => (fieldRestWidth ϑ none 0 n).comp (delayRestMask c ϑ W n)
  | false => delayRestMask c ϑ W n

private theorem delayScreenedTransform_apply (c : Constants) (ϑ : Cutoff) (W : Windows)
    (n : ℕ) (star : Bool) (u : lowerClock_screenedColumns 0 n) (i : Spins 2) :
    (delayScreenedTransform c ϑ W n star u).val i = delayRestTransform c ϑ W n star (u.val i) := by
  cases star <;> rfl

private def fieldDelayColumn (x : Realized c) (ϑ : Cutoff) (W : Windows) {n : ℕ}
    (a : Spins n) (i : Spins 2) (star : Bool) :
    x.H.E →L[ℂ] LowerClockCartesianL2 0 n :=
  (lowerClock_cartesianRow c ϑ 0 n i).comp
    ((delayScreenedTransform c ϑ W n star).comp (lowerClock_restInputCLM ϑ 0 n a))

private theorem delayCartesianRow_eq (c : Constants) (ϑ : Cutoff) (n : ℕ)
    (u : lowerClock_screenedColumns 0 n) (i : Spins 2) :
    lowerClock_cartesianRow c ϑ 0 n i u = screenedRestReturnCLM c ϑ n u i := by
  apply Lp.ext
  exact (lowerClock_cartesianReturn_memLp c ϑ 0 n u.val u.property i).coeFn_toLp.trans
    (spectatorRestReturn_memLp c ϑ n u.val u.property i).coeFn_toLp.symm

private def fieldDelayColumns (ϑ : Cutoff) (W : Windows) (n : ℕ) (star : Bool) (v : x.H.E) :
    AllActiveColumns n :=
  match star with
  | true => starActiveColumns ϑ W n v
  | false => rawActiveColumns W n v

private theorem fieldDelayColumn_apply (x : Realized c) (ϑ : Cutoff) (W : Windows) {n : ℕ}
    (a : Spins n) (i : Spins 2) (star : Bool) (v : x.H.E) :
    fieldDelayColumn x ϑ W a i star v = fieldDelayColumns ϑ W n star v a i := by
  have h := delayScreenedMask_input ϑ W n a v
  rw [fieldDelayColumn, comp_apply, comp_apply, delayCartesianRow_eq]
  cases star
  · rw [delayScreenedTransform, h]
    exact congrFun (congrFun (rawActiveColumnsCLM_eq ϑ W n v) a) i
  · change screenedRestReturnCLM c ϑ n
      (screenedRestStarCLM ϑ n (delayScreenedMask c ϑ W n (lowerClock_restInputCLM ϑ 0 n a v))) i = _
    rw [h]
    exact congrFun (congrFun (starActiveColumnsCLM_eq ϑ W n v) a) i

private theorem fieldDelayColumn_forward (x : Realized c) (ϑ : Cutoff) (W : Windows) {n : ℕ}
    (a : Spins n) (i : Spins 2) (star out : Bool) :
    FieldAction out (fieldFamilies x) (fieldPackets c 0 n) (fieldDelayColumn x ϑ W a i star) := by
  refine fieldColumnForward x ϑ (m := 0) (n := n) a i out (delayScreenedTransform c ϑ W n star)
    (delayRestTransform c ϑ W n star) (delayScreenedTransform_apply c ϑ W n star) ?_
  intro π _ u
  let B := delayRestMask c ϑ W n
  let U := fieldRestPhase c ϑ (m := 0) (n := n) π
  have h (t : ℝ) (w : DelayRestL2 n) : B (U t w) = U t (B w) :=
    delayRestMask_phase c ϑ W π t w
  cases star
  · refine ⟨B u, ?_⟩
    change Tendsto (fun t => B (U t u) - U t (B u)) (times out) (𝓝 0)
    simp only [h, sub_self]
    exact tendsto_const_nhds
  · obtain ⟨v, hv⟩ := fieldRestPhase_width c ϑ (w := none) trivial (m := 0) (n := n) π out (B u)
    refine ⟨v, hv.congr fun t => ?_⟩
    change fieldRestWidth ϑ none 0 n (U t (B u)) - U t v =
      fieldRestWidth ϑ none 0 n (B (U t u)) - U t v
    rw [h]

private theorem fieldDelayColumn_dual (x : Realized c) (ϑ : Cutoff) (W : Windows) {n : ℕ}
    (a : Spins n) (i : Spins 2) (star out : Bool) :
    FieldAction out (fieldPackets c 0 n) (fieldFamilies x) (fieldDelayColumn x ϑ W a i star).adjoint := by
  refine fieldColumnDual x ϑ (m := 0) (n := n) a i out (delayScreenedTransform c ϑ W n star)
    (delayRestTransform c ϑ W n star) (delayScreenedTransform_apply c ϑ W n star) ?_
  intro π _ u
  let B := delayRestMask c ϑ W n
  let U := fieldRestPhase c ϑ (m := 0) (n := n) π
  have h (t : ℝ) (w : DelayRestL2 n) : B (U t w) = U t (B w) :=
    delayRestMask_phase c ϑ W π t w
  cases star
  · refine ⟨B u, ?_⟩
    change Tendsto (fun t => B.adjoint (U t u) - U t (B u)) (times out) (𝓝 0)
    have hB : B.adjoint = B := delayRestMask_adjoint c ϑ W n
    simp only [hB, h, sub_self]
    exact tendsto_const_nhds
  · obtain ⟨v, hv⟩ := fieldRestPhase_width c ϑ (w := none) trivial (m := 0) (n := n) π out u
    let S := fieldRestWidth ϑ none 0 n
    have hB : B.adjoint = B := delayRestMask_adjoint c ϑ W n
    have hS : S.adjoint = -S := fieldRestWidth_adjoint ϑ none 0 n
    have hv' : Tendsto (fun t => -(S (U t u) - U t v)) (times out) (𝓝 0) := by
      simpa only [neg_zero] using hv.neg
    have hn := (B.continuous.tendsto 0).comp hv'
    rw [map_zero] at hn
    refine ⟨B (-v), hn.congr fun t => ?_⟩
    change B (-(S (U t u) - U t v)) = (S.comp B).adjoint (U t u) - U t (B (-v))
    rw [adjoint_comp, hB, hS, comp_apply, neg_apply, ← h, ← map_sub]
    apply congrArg B
    rw [map_neg (U t)]
    abel

end QG.Scalar.Scattering
