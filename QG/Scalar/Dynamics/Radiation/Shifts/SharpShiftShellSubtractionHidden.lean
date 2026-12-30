import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionRows
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionTransfer

/-! A combined-count tensor law suffices for the hidden row event. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open private position_join_left from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionTransfer
open private number_project_finiteCount from QG.Scalar.Integration.LocalTests.RegisteredVisibleHidden
open private spin_commutes_shell_event from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionRows

/-- The literal hidden operator acts after the total number projection.
Only the two incident regional counts need to fit under the same bound. -/
theorem shell_subtraction_hidden_commutes {c : Constants} {U : Set Space3}
    (hU : MeasurableSet U) {n : ℕ} {K : Op completedHilbert} (hK : ActsOnHidden c hU n K)
    {Y : Type} [MeasurableSpace Y] (O : SpinShellObservable Y) (hO : O.ignoresActive U)
    {F : Set Y} (hF : MeasurableSet F)
    (u : completedHilbert.E) (hu : finiteCount (base c) n u) :
    let P := (O.spectral completedSectors).P F
    P (K u) = K (P u) := by
  intro P
  let N : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  have hPC (k : ℕ) (v : completedHilbert.E) (hv : finiteCount (base c) k v) :
      finiteCount (base c) k (P v) := by
    let Q : Op completedHilbert := (base c).F.number.P (Iic (k : ℝ))
    have hQ : Commute P Q := spin_commutes_shell_event O hF ShellObservable.number measurableSet_Iic
    change (Q * P) v = P v
    rw [← hQ.eq]
    exact congrArg P hv
  have hEq : P * K * N = K * P * N := by
    apply ContinuousLinearMap.ext_on (join_dense (x := base c) hU)
    rintro _ ⟨v, w, hv, hw, rfl⟩
    let Q := ShellObservable.number.spectral completedSectors
    change P (K (N (join hU hv hw))) = K (P (N (join hU hv hw)))
    rw [show N (join hU hv hw) = _ from join_count hU hv hw n, map_sum K, map_sum P, map_sum P, map_sum K]
    refine Finset.sum_congr rfl fun k _ => ?_
    let hL := measurableSet_singleton (k.val : ℝ)
    let hR := measurableSet_Iic (a := ((n-k.val : ℕ) : ℝ))
    let hLeft := inRegion_project hv ShellObservable.number hL
    let hRight := inRegion_project hw ShellObservable.number hR
    let v₀ := Q.P {(k.val : ℝ)} v
    let w₀ := Q.P (Iic ((n-k.val : ℕ) : ℝ)) w
    have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
    have hv₀ : finiteCount (base c) k.val v₀ :=
      number_project_finiteCount c hL (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl)) _
    have hw₀ : finiteCount (base c) (n-k.val) w₀ :=
      number_project_finiteCount c hR Subset.rfl _
    obtain ⟨hOut, hRow⟩ := hK k.val hk v₀ w₀ hLeft hRight hv₀ hw₀
    obtain ⟨hPv, hP⟩ := position_join_left hU O hO hF hLeft hRight
    obtain ⟨hOut', hRow'⟩ := hK k.val hk (P v₀) w₀ hPv hRight (hPC _ _ hv₀) hw₀
    obtain ⟨hPv', hP'⟩ := position_join_left hU O hO hF hLeft hOut
    change P (K (join hU hLeft hRight)) = K (P (join hU hLeft hRight))
    rw [hRow, hP, hRow', hP']
  have he : P (K (N u)) = K (P (N u)) := DFunLike.congr_fun hEq u
  rw [show N u = u from hu] at he
  exact he

end QG.Scalar.Dynamics.Radiation
