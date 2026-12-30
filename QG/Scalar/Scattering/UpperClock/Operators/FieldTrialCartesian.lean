import QG.Scalar.Scattering.UpperClock.Operators.FieldTrialCartesianAssembly
import QG.Scalar.Scattering.UpperClock.Operators.FieldTrialCartesianPorts
import QG.Scalar.Scattering.UpperClock.Operators.FieldOperatorLimits

/-! Field actions of the installed zero-date Cartesian Wick series,
including its exact count windows and reversed kernel. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private trialFieldOrderedMomentum_measurable trialFieldSpinPort
  from QG.Scalar.Scattering.UpperClock.Operators.FieldTrialCartesianPorts
open private trialAnnularChangedLegMap compressRow
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow
open private trialUnchangedEnergy trialUnchangedEnergy_measurable
  trialCartesianAnnularRow trialCartesianAnnularRow_bound
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries
open private trialReverseSpinKernel_measurable trialReverseSpinKernel_bound trialReverseSpinKernel_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFock
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
  {m n : ℕ} {R C : ℝ}
  {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
  (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
  (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

local notation "τ[" s "," d "]" => trialChangedLegSpectators (trialAnnularSpectators V d) s
local notation "T[" s "," d "," o "," i "]" => spatialTrialSpectatorRow c τ[s,d]
  (trialUnchangedEnergy_measurable s d) hR (hmK o i) (hC o i) (hK o i) 0
local notation "P[" s "," d "," k "]" => fieldTrialPackets
  (Measure.prod τ[s,d] (volume : Measure (Shell k))) c (trialFieldOrderedMomentum_measurable s d k)

include hR hmK hC hK in
private theorem fieldTrialScalar (s d : ℕ) (o : Spins (m+2)) (i : Spins (n+2)) (out : Bool) :
    FieldAction out P[s,d,n+2] P[s,d,m+2] T[s,d,o,i] := by
  apply FieldAction.span
  rintro _ ⟨π,hp,u,rfl⟩
  rcases trialFieldScalarRow c τ[s,d] trialFieldSpectatorMomentum
    (trialFieldSpectatorMomentum_measurable s d)
    (trialUnchangedEnergy_measurable s d) hR (hmK o i) (hC o i) (hK o i) hp u with h | ⟨ρ,hρ,ht⟩
  · exact fieldClose_zero _ (h.mono_left (times_le_cocompact out))
  · have ho : (fun t => fieldPacketPhase _ c _ ρ t (T[s,d,o,i] u)) ∈ P[s,d,m+2] :=
      fieldTrialPackets_mem _ c _ hρ _
    have he : (fun t => T[s,d,o,i] (fieldPacketPhase _ c _ π t u)) =
        (fun t => fieldPacketPhase _ c _ ρ t (T[s,d,o,i] u)) := funext ht
    exact he.symm ▸ fieldClose_base out ho

set_option maxHeartbeats 800000 in
include hR hmK hC hK in
private theorem fieldTrialSlice_eq (s d : ℕ) (r : ℝ) :
    trialAnnularFockSlice x.F hV (m+2) (n+2) s d r
        (trialCartesianAnnularRow hV c hR hmK hC hK 0 s d) =
      (trialDividedLadderFactor r (m+2) (n+2) s : ℂ) •
        ∑ o : Spins (m+2), ∑ i : Spins (n+2),
          (trialFieldSpinPort x hV s d (m+2) o).adjoint.comp
            (T[s,d,o,i].comp (trialFieldSpinPort x hV s d (n+2) i)) := by
  let I (j : ℕ) := (trialAnnularChangedLegMap s d hV j).comp
    (trialAnnularFockLabelledInput x.F hV (s+j) d)
  let S (j : ℕ) := trialSpinComponentEquiv (I := Spins j)
    (Measure.prod τ[s,d] (volume : Measure (Shell j)))
  let T := spatialTrialSpinRow c τ[s,d] (trialUnchangedEnergy_measurable s d) hR hmK hC hK 0
  let A := spatialTrialActiveSpinRow c τ[s,d] (trialUnchangedEnergy_measurable s d) hR hmK hC hK 0
  unfold trialAnnularFockSlice trialCartesianAnnularRow trialAnnularChangedLegRow compressRow
  congr 1
  ext v : 1
  apply ext_inner_left ℂ
  intro w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  change ⟪I (m+2) w, A (I (n+2) v)⟫_ℂ = _
  have hinner := (S (m+2)).inner_map_map (I (m+2) w) (A (I (n+2) v))
  rw [← hinner]
  have he : S (m+2) (A (I (n+2) v)) = T (S (n+2) (I (n+2) v)) := by
    change S (m+2) ((S (m+2)).symm (T (S (n+2) (I (n+2) v)))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [he, PiLp.inner_apply]
  simp only [_root_.sum_apply, inner_sum,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  refine Finset.sum_congr rfl fun o _ => ?_
  change ⟪S (m+2) (I (m+2) w) o,
    spatialTrialSpinRow c τ[s,d] (trialUnchangedEnergy_measurable s d) hR hmK hC hK 0
      (S (n+2) (I (n+2) v)) o⟫_ℂ = _
  rw [spatialTrialSpinRow_apply, inner_sum]
  rfl

variable {r B : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B)

include hR hmK hC hK hr hB in
theorem fieldTrialCartesianFockSeries (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialCartesianFockSeries x.F hV c hR hmK hC hK hr hB 0) := by
  unfold trialCartesianFockSeries
  apply fieldAnnularSeries
  intro s d
  rw [fieldTrialSlice_eq x hV hR hmK hC hK]
  apply FieldAction.smul
  apply FieldAction.sum
  intro o _
  apply FieldAction.sum
  intro i _
  exact (fieldTrialSpinPort_actions x hV s d (m+2) o out).2.comp
    ((fieldTrialScalar (c := c) (V := V) hR hmK hC hK s d o i out).comp
      (fieldTrialSpinPort_actions x hV s d (n+2) i out).1)

include hR hmK hC hK hr hB in
/-- Both count windows act on the original physical Fock count, for any
bounded count switch with the stated bound. -/
theorem fieldTrialWindowedCartesianFockSeries (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hB f 0) := by
  unfold trialWindowedCartesianFockSeries
  let hW := fieldAnnularCountWindow x hV f r hf out
  exact (hW.mul (fieldTrialCartesianFockSeries x hV hR hmK hC hK hr hB out)).mul hW

include hR hmK hC hK hr hB in
theorem fieldTrialPairedWindowedFockRow (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialPairedWindowedFockRow x hV hR hmK hC hK hr hB f) := by
  unfold trialPairedWindowedFockRow
  exact (fieldTrialWindowedCartesianFockSeries x hV hR hmK hC hK hr hB f hf out).add
    (fieldTrialWindowedCartesianFockSeries x hV hR (trialReverseSpinKernel_measurable hmK)
      (trialReverseSpinKernel_bound hC) (trialReverseSpinKernel_support hK) hr hB f hf out)

end QG.Scalar.Scattering
