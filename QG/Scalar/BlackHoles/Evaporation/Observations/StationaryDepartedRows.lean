import QG.Scalar.BlackHoles.Evaporation.Observations.StationaryBalanceTotalCut
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationarySlotRows

/-! Close the departed stationary rows under physical total-energy and clock cuts. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.ScalarModel.BH.IdleLaw (Shape41 mate)
open QG.Canonical.PolygonView (arm)
open QG.Canonical.BH.IdleLaw (Feed Live Opening polygonMeasure)
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Evaporation

open QG.Scalar.Microscopic.PhysicalPolygonRead (Coefficients baseCharge rowMask)
open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (rowMaskCLM rowMaskCLM_ae)
open QG.Scalar.Microscopic.PhysicalPolygonPackedMate (mirror_volume reflectBase)
open QG.Scalar.Microscopic.PhysicalPolygonCoefficientReflection (flipCharge reflect reflect_ae)
open QG.Scalar.Microscopic.PhysicalOrderedFocusedRange (Fibre)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (ClockFree Windows)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (Family)
open QG.Scalar.Microscopic.PhysicalStationarySlotRows (slotRows signedCoefficient)
open QG.Scalar.Integration (registeredStationaryCoefficient)
open private residualEnergy_wave from QG.Scalar.BlackHoles.Evaporation.Observations.StationaryBalanceTotalCut
open private clockFockSectors from QG.Scalar.BlackHoles.Evaporation.Observations.BalanceClockSpectrum
open private reflectBase_preserving from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPackedMate
open private shellNeg_preserving from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonMate
open private flipCharge_measurable from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCoefficientReflection
open private fibreSpace fibreSpace_isClosed clockSpace mem_clockSpace_iff
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationarySlotRows

set_option autoImplicit false
set_option maxHeartbeats 900000

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {threshold : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f threshold F}
    {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : Opening B s}
    {S T : Set (ℝ × Four)}

private theorem residualEnergy_norm_le {V : Set ℝ} (hV : MeasurableSet V) (v : x.H.E) :
    ‖x.F.energy.P V v‖ ≤ ‖v‖ := by
  let A := x.F.energy
  let : IsFiniteMeasure (A.law v) := A.finite v
  have h := measureReal_mono (μ := A.law v) (subset_univ V)
  rw [A.mass _ _ hV, A.mass _ _ MeasurableSet.univ, A.unit, one_apply_eq_self] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- The actual residual section of a measurable joint cut is a contraction
on the original polygon coefficient space. -/
def residualTotalClockCLM (hS : MeasurableSet S) : Coefficients P →L[ℂ] Coefficients P :=
  LinearMap.mkContinuous
    { toFun := residualTotalClockCoefficient hS
      map_add' := fun U V => by
        apply Lp.ext
        filter_upwards [residualTotalClockCoefficient_ae hS (U + V), Lp.coeFn_add U V,
          Lp.coeFn_add (residualTotalClockCoefficient hS U) (residualTotalClockCoefficient hS V),
          residualTotalClockCoefficient_ae hS U, residualTotalClockCoefficient_ae hS V]
          with q hq hUV hsum hU hV
        simp only [hq, hsum, Pi.add_apply, hU, hV, residualTotalClockRow, hUV, map_add]
      map_smul' := fun a U => by
        apply Lp.ext
        filter_upwards [residualTotalClockCoefficient_ae hS (a • U), Lp.coeFn_smul a U,
          Lp.coeFn_smul a (residualTotalClockCoefficient hS U), residualTotalClockCoefficient_ae hS U]
          with q hq hU hsmul hcut
        simp only [hq, hsmul, RingHom.id_apply, Pi.smul_apply, hcut, residualTotalClockRow, hU,
          map_smul] }
    1 fun U => by
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [residualTotalClockCoefficient_ae hS U] with q hq
      change ‖residualTotalClockCoefficient hS U q‖ ≤ ‖U q‖
      rw [hq, residualTotalClockRow]
      exact residualEnergy_norm_le (residualTotalClockEvent_measurable (c := c) hS q) (U q)

theorem residualTotalClockCLM_univ (U : Coefficients P) :
    residualTotalClockCLM MeasurableSet.univ U = U := by
  apply Lp.ext
  filter_upwards [residualTotalClockCoefficient_ae MeasurableSet.univ U] with q hq
  change residualTotalClockCoefficient MeasurableSet.univ U q = U q
  rw [hq, residualTotalClockRow]
  change x.F.energy.P univ (U q) = U q
  rw [x.F.energy.unit, one_apply_eq_self]

theorem residualTotalClockCLM_inter (hS : MeasurableSet S) (hT : MeasurableSet T)
    (U : Coefficients P) :
    residualTotalClockCLM hS (residualTotalClockCLM hT U) =
      residualTotalClockCLM (hS.inter hT) U := by
  apply Lp.ext
  filter_upwards [residualTotalClockCoefficient_ae hS (residualTotalClockCLM hT U),
    residualTotalClockCoefficient_ae hT U, residualTotalClockCoefficient_ae (hS.inter hT) U]
    with q hSU hTU hSTU
  change residualTotalClockCoefficient hS (residualTotalClockCLM hT U) q =
    residualTotalClockCoefficient (hS.inter hT) U q
  have hTq : residualTotalClockCLM hT U q = residualTotalClockRow x T U q := hTU
  rw [hSU, hSTU, residualTotalClockRow, hTq, residualTotalClockRow, residualTotalClockRow]
  have h := x.F.energy.inter _ _ (residualTotalClockEvent_measurable (c := c) hS q)
    (residualTotalClockEvent_measurable (c := c) hT q)
  exact (DFunLike.congr_fun h (U q)).symm

theorem rowMask_residualTotalClockCLM {C : Set Four} (hC : MeasurableSet C)
    (hS : MeasurableSet S) (U : Coefficients P) :
    rowMaskCLM hC (residualTotalClockCLM hS U) =
      residualTotalClockCLM hS (rowMaskCLM hC U) := by
  apply Lp.ext
  filter_upwards [rowMaskCLM_ae hC (residualTotalClockCLM hS U), rowMaskCLM_ae hC U,
    residualTotalClockCoefficient_ae hS U, residualTotalClockCoefficient_ae hS (rowMaskCLM hC U)]
    with q hleft hmask hcut hright
  change rowMaskCLM hC (residualTotalClockCLM hS U) q =
    residualTotalClockCoefficient hS (rowMaskCLM hC U) q
  have hSq : residualTotalClockCLM hS U q = residualTotalClockRow x S U q := hcut
  rw [hleft, hright, residualTotalClockRow, hmask]
  by_cases hq : baseCharge q ∈ C
  · simp only [rowMask, ite_eq_left hq, hSq, residualTotalClockRow]
  · simp only [rowMask, ite_eq_right hq, map_zero]

private theorem residualEnergy_mate {V : Set ℝ} (hV : MeasurableSet V) (v : x.H.E) :
    mate x (x.F.energy.P V v) = x.F.energy.P V (mate x v) := by
  apply (clockFockSectors x).ext
  intro n
  filter_upwards [QG.Scalar.Binding.vacancyFock_wave_mate x.F x.θ.boundary.symmetry (x.F.energy.P V v) n,
    QG.Scalar.Binding.vacancyFock_wave_mate x.F x.θ.boundary.symmetry v n,
    (shellNeg_preserving n).quasiMeasurePreserving.ae (residualEnergy_wave hV v n),
    residualEnergy_wave hV (mate x v) n] with k hleft hmate hneg hright
  funext j
  have he : (freeTotal c.hbar (-k)).1 = (freeTotal c.hbar k).1 := by
    simp only [freeTotal_time, Pi.neg_apply, norm_neg]
  change x.F.wave n (mate x (x.F.energy.P V v)) k j =
    x.F.wave n (x.F.energy.P V (mate x v)) k j
  change x.F.wave n (mate x (x.F.energy.P V v)) k = _ at hleft
  change x.F.wave n (mate x v) k = _ at hmate
  rw [congrFun hleft j, hright j, congrFun hmate j]
  change conj (x.F.wave n (x.F.energy.P V v) (-k) j) =
    if (freeTotal c.hbar k).1 ∈ V then conj (x.F.wave n v (-k) j) else 0
  rw [hneg j, he]
  split <;> simp

def flipTotalClock (q : ℝ × Four) : ℝ × Four := (q.1, flipCharge q.2)

theorem flipTotalClock_measurable : Measurable flipTotalClock :=
  measurable_fst.prodMk (flipCharge_measurable.comp measurable_snd)

theorem reflect_residualTotalClockCLM
    (hm : MeasurePreserving P.polygonChart.mirror (volume : Measure Shape41) volume)
    (hS : MeasurableSet S) (U : Coefficients P) :
    reflect hm (residualTotalClockCLM hS U) =
      residualTotalClockCLM (flipTotalClock_measurable hS) (reflect hm U) := by
  apply Lp.ext
  filter_upwards [reflect_ae hm (residualTotalClockCLM hS U), reflect_ae hm U,
    (reflectBase_preserving hm).quasiMeasurePreserving.ae (residualTotalClockCoefficient_ae hS U),
    residualTotalClockCoefficient_ae (flipTotalClock_measurable hS) (reflect hm U)]
    with q hleft hU hcut hright
  change reflect hm (residualTotalClockCLM hS U) q =
    residualTotalClockCoefficient (flipTotalClock_measurable hS) (reflect hm U) q
  let R := reflectBase P.polygonChart.mirror
  have hSq : residualTotalClockCLM hS U (R q) = residualTotalClockRow x S U (R q) := hcut
  rw [hleft, hSq, hright, residualTotalClockRow, residualTotalClockRow, hU]
  have hEvent : residualTotalClockEvent c S (R q) =
      residualTotalClockEvent c (flipTotalClock ⁻¹' S) q := rfl
  rw [hEvent]
  exact residualEnergy_mate (residualTotalClockEvent_measurable (flipTotalClock_measurable hS) q)
    (U (R q))

section Rows

variable {b : Radius} {p : Body.Calibration b} (A : Family B) (key : Live B)
    (G : Feed p (A.table.atKey key))

local notation "O" => A.table.atKey key

private def totalClockRows (z : Slot) : Submodule ℂ (Coefficients O) :=
  Submodule.span ℂ {V | ∃ (S : Set (ℝ × Four)) (hS : MeasurableSet S) (U : Coefficients O),
    U ∈ slotRows A key G z ∧ V = residualTotalClockCLM hS U}

/-- Saturate each departed slot by joint cuts on its existing packed
coefficient law. Resident spaces are the original closed spaces. -/
def stationaryDepartedRows : Slot → Submodule ℂ (Coefficients O)
  | .resident i m k => slotRows A key G (.resident i m k)
  | .departed i date => (totalClockRows A key G (.departed i date)).topologicalClosure

theorem stationaryDepartedRows_closed (z : Slot) :
    IsClosed (stationaryDepartedRows A key G z : Set (Coefficients O)) := by
  cases z <;> exact Submodule.isClosed_topologicalClosure _

theorem slotRows_le_stationaryDepartedRows (z : Slot) :
    slotRows A key G z ≤ stationaryDepartedRows A key G z := by
  intro U hU
  cases z with
  | resident => exact hU
  | departed =>
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨univ, MeasurableSet.univ, U, hU, (residualTotalClockCLM_univ U).symm⟩)

theorem signedCoefficient_mem_stationaryDepartedRows (z : Slot) (sign : Bool) (v : x.H.E) :
    signedCoefficient A key G z sign v ∈ stationaryDepartedRows A key G z := by
  apply slotRows_le_stationaryDepartedRows
  cases sign with
  | false => exact QG.Scalar.Microscopic.PhysicalStationarySlotRows.coefficient_mem_slotRows A key G z v
  | true =>
    exact QG.Scalar.Microscopic.PhysicalStationarySlotRows.reflect_mem_slotRows A key G z
      (QG.Scalar.Microscopic.PhysicalStationarySlotRows.coefficient_mem_slotRows A key G z v)

theorem residualTotalClockCoefficient_mem_stationaryDepartedRows
    (i : Fin 3) (date : Option ℕ) (hS : MeasurableSet S) {U : Coefficients O}
    (hU : U ∈ stationaryDepartedRows A key G (.departed i date)) :
    residualTotalClockCoefficient hS U ∈ stationaryDepartedRows A key G (.departed i date) := by
  let z : Slot := .departed i date
  have h : MapsTo (residualTotalClockCLM hS) (totalClockRows A key G z : Set (Coefficients O))
      (totalClockRows A key G z) := by
    change totalClockRows A key G z ≤
      (totalClockRows A key G z).comap (residualTotalClockCLM hS).toLinearMap
    apply Submodule.span_le.mpr
    rintro V ⟨T, hT, U, hU, rfl⟩
    change residualTotalClockCLM hS (residualTotalClockCLM hT U) ∈ totalClockRows A key G z
    rw [residualTotalClockCLM_inter]
    exact Submodule.subset_span ⟨S ∩ T, hS.inter hT, U, hU, rfl⟩
  exact h.closure (residualTotalClockCLM hS).continuous hU

theorem rowMask_mem_stationaryDepartedRows (z : Slot) {C : Set Four} (hC : MeasurableSet C)
    {U : Coefficients O} (hU : U ∈ stationaryDepartedRows A key G z) :
    rowMaskCLM hC U ∈ stationaryDepartedRows A key G z := by
  cases z with
  | resident => exact QG.Scalar.Microscopic.PhysicalStationarySlotRows.mask_mem_slotRows A key G _ C hC hU
  | departed i date =>
    let z : Slot := .departed i date
    have h : MapsTo (rowMaskCLM hC) (totalClockRows A key G z : Set (Coefficients O))
        (totalClockRows A key G z) := by
      change totalClockRows A key G z ≤ (totalClockRows A key G z).comap (rowMaskCLM hC).toLinearMap
      apply Submodule.span_le.mpr
      rintro V ⟨S, hS, U, hU, rfl⟩
      change rowMaskCLM hC (residualTotalClockCLM hS U) ∈ totalClockRows A key G z
      rw [rowMask_residualTotalClockCLM]
      exact Submodule.subset_span ⟨S, hS, rowMaskCLM hC U,
        QG.Scalar.Microscopic.PhysicalStationarySlotRows.mask_mem_slotRows A key G z C hC hU, rfl⟩
    exact h.closure (rowMaskCLM hC).continuous hU

theorem reflect_mem_stationaryDepartedRows (z : Slot) {U : Coefficients O}
    (hU : U ∈ stationaryDepartedRows A key G z) :
    reflect (P := O) mirror_volume U ∈ stationaryDepartedRows A key G z := by
  cases z with
  | resident => exact QG.Scalar.Microscopic.PhysicalStationarySlotRows.reflect_mem_slotRows A key G _ hU
  | departed i date =>
    let z : Slot := .departed i date
    let R := reflect (P := O) mirror_volume
    have h : MapsTo R (totalClockRows A key G z : Set (Coefficients O))
        (totalClockRows A key G z) := by
      change totalClockRows A key G z ≤ (totalClockRows A key G z).comap R.toLinearMap
      apply Submodule.span_le.mpr
      rintro V ⟨S, hS, U, hU, rfl⟩
      change reflect (P := O) mirror_volume (residualTotalClockCLM hS U) ∈ totalClockRows A key G z
      rw [reflect_residualTotalClockCLM (P := O) mirror_volume hS U]
      exact Submodule.subset_span ⟨flipTotalClock ⁻¹' S, flipTotalClock_measurable hS, R U,
        QG.Scalar.Microscopic.PhysicalStationarySlotRows.reflect_mem_slotRows A key G z hU, rfl⟩
    exact h.closure R.continuous hU

theorem stationaryDepartedRows_fibre (z : Slot) {U : Coefficients O}
    (hU : U ∈ stationaryDepartedRows A key G z) : Fibre z U := by
  cases z with
  | resident => exact QG.Scalar.Microscopic.PhysicalStationarySlotRows.slotRows_fibre A key G _ hU
  | departed i date =>
    let z : Slot := .departed i date
    apply (show stationaryDepartedRows A key G z ≤ fibreSpace O z from
      Submodule.topologicalClosure_minimal _ ?_ (fibreSpace_isClosed O z)) hU
    apply Submodule.span_le.mpr
    rintro _ ⟨S, hS, V, hV, rfl⟩
    have hF := QG.Scalar.Microscopic.PhysicalStationarySlotRows.slotRows_fibre A key G z hV
    filter_upwards [residualTotalClockCoefficient_ae hS V, hF] with q he hf hn
    apply hf
    intro hz
    apply hn
    change residualTotalClockCoefficient hS V q = 0
    rw [he, residualTotalClockRow, hz, map_zero]

theorem stationaryDepartedRows_clockFree (hw : Windows key.val G.bodies.C)
    (z : Slot) {U : Coefficients O} (hU : U ∈ stationaryDepartedRows A key G z) :
    ∀ᵐ q ∂polygonMeasure (O).frame.μ, ClockFree x key.val (U q) := by
  cases z with
  | resident => exact QG.Scalar.Microscopic.PhysicalStationarySlotRows.slotRows_clockFree A key G hw _ hU
  | departed i date =>
    let z : Slot := .departed i date
    apply (mem_clockSpace_iff U).1
    apply (show stationaryDepartedRows A key G z ≤ clockSpace O from
      Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker _)) hU
    apply Submodule.span_le.mpr
    rintro _ ⟨S, hS, V, hV, rfl⟩
    apply (mem_clockSpace_iff _).2
    exact (residualTotalClockRow_support hS (residualTotalClockCoefficient_ae hS V)
      (QG.Scalar.Microscopic.PhysicalStationarySlotRows.slotRows_fibre A key G z hV)
      (QG.Scalar.Microscopic.PhysicalStationarySlotRows.slotRows_clockFree A key G hw z hV)).2

/-- The original same-arm Gram suffices since every departed arm has
exactly one slot, and resident rows have their original spaces. -/
theorem stationaryDepartedRows_sameArm_orthogonal
    (hGram : ∀ z z' : Slot, z ≠ z' → arm z = arm z' →
      ∀ (C C' : Set Four) (hC : MeasurableSet C) (hC' : MeasurableSet C') (u v : x.H.E),
        ⟪rowMaskCLM hC (registeredStationaryCoefficient A key G z u),
          rowMaskCLM hC' (registeredStationaryCoefficient A key G z' v)⟫_ℂ = 0)
    {z z' : Slot} (hne : z ≠ z') (ha : arm z = arm z') :
    stationaryDepartedRows A key G z' ≤ (stationaryDepartedRows A key G z)ᗮ := by
  cases z <;> cases z'
  · exact QG.Scalar.Microscopic.PhysicalStationarySlotRows.slotRows_orthogonal A key G (hGram _ _ hne ha)
  · cases ha
  · cases ha
  · injection ha with hi hd
    subst_vars
    exact (hne rfl).elim

end Rows

end QG.Scalar.Evaporation
