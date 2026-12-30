import QG.Scalar.Fields.Occupation.FockSector
import QG.Scalar.Scattering.Products.FieldOneGroup
import QG.Scalar.Scattering.Transport.FieldRadialAction
import QG.Scalar.Scattering.DatedPackets.FieldWindowFlight
import QG.Scalar.Scattering.RadialRegistration

/-! The adjoint of a spin coordinate is supported on its shell, and a
single positive block dates that shell by the total spatial momentum. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)
open private orderedCount_wave_same from QG.Scalar.Scattering.Products.OrderedPower
open private oneGroup_phase from QG.Scalar.Scattering.Products.FieldOneGroup
open private fieldWindowFlight_adj from QG.Scalar.Scattering.DatedPackets.FieldWindowFlight
open private forward_conj_neg forward_conj_mul from QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase

set_option autoImplicit false

/-- The spin adjoint has exactly the occupation selected by the coordinate. -/
theorem groupSpin_count {k : ℕ} (i : Spins k) (u : SpinWave k) :
    orderedCount completedSectors k ((spinCoord completedSectors k i).adjoint u) =
      (spinCoord completedSectors k i).adjoint u := by
  let C := spinCoord completedSectors k i
  let P := orderedCount completedSectors k
  have hP : P.adjoint = P := orderedCount_adjoint completedSectors k
  have hC (v : completedHilbert.E) : C (P v) = C v := by
    apply Lp.ext
    filter_upwards [spinCoord_ae completedSectors (P v) i, spinCoord_ae completedSectors v i,
      orderedCount_wave_same completedSectors k v] with q hleft hright hcount
    exact hleft.trans ((congrFun hcount i).trans hright.symm)
  apply ext_inner_left ℂ
  intro v
  change ⟪v, P (C.adjoint u)⟫_ℂ = ⟪v, C.adjoint u⟫_ℂ
  rw [← P.adjoint_inner_left, hP, C.adjoint_inner_right, C.adjoint_inner_right, hC]

theorem groupSpin_low {k : ℕ} (i : Spins k) (u : SpinWave k) :
    (spinCoord completedSectors k i).adjoint u ∈ orderedLow completedSectors k :=
  orderedLow_of_count completedSectors le_rfl (groupSpin_count i u)

theorem groupSpin_zero {k : ℕ} (hk : 0 < k) (i : Spins k) (u : SpinWave k) :
    orderedCount completedSectors 0 ((spinCoord completedSectors k i).adjoint u) = 0 := by
  conv_lhs =>
    rw [← groupSpin_count i u, orderedCount_count, ite_eq_right (Nat.ne_of_lt hk)]

/-- One positive block covers all legs and is necessarily nonempty. -/
theorem groupSpin_one {k : ℕ} {π : SignedPhasePartition k} (h : FieldBlocks 1 π) :
    0 < k ∧ π = {(Finset.univ, false)} := by
  classical
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h.2.2
  have ha : a.1 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨b, hb, _⟩ := h.1.2.1 i
    simpa only [Finset.mem_singleton.mp hb.1] using hb.2
  have hPos := Finset.card_pos.mpr (h.1.1 a (Finset.mem_singleton_self _))
  have hSign := h.2.1 a (Finset.mem_singleton_self _)
  have hBlock : a = (Finset.univ, false) := Prod.ext ha hSign
  refine ⟨?_, by rw [hBlock]⟩
  simpa only [ha, Finset.card_univ, Fintype.card_fin] using hPos

/-- The one-block signed packet is spatial flight after taking the spin adjoint. -/
theorem groupSpin_flight {k : ℕ} (c : Constants) (i : Spins k) (u : SpinWave k) (t : ℝ) :
    (spinCoord completedSectors k i).adjoint
        (fieldPacketPhase volume c measurable_id {(Finset.univ, false)} t u) =
      fieldFlight (base c) t ((spinCoord completedSectors k i).adjoint u) := by
  classical
  let C := spinCoord completedSectors k i
  let F (s : ℝ) : Op completedHilbert := fieldFlight (base c) s
  let π : SignedPhasePartition k := {(Finset.univ, false)}
  let U := fieldPacketPhase volume c measurable_id π t
  have hAdj : (F t).adjoint = F (-t) := fieldWindowFlight_adj (x := base c) t
  have hCoord (v : completedHilbert.E) : U (C (F (-t) v)) = C v := by
    apply Lp.ext
    filter_upwards [fieldPacketPhase_ae volume c measurable_id π t (C (F (-t) v)),
      spinCoord_ae completedSectors (F (-t) v) i, spinCoord_ae completedSectors v i,
      fieldFlight_wave (base c) k v (-t)] with q hp hback hv hf
    rw [hp, hback, hv]
    let E := ‖(freeTotal c.hbar q).2‖
    have hPhase : signedPhaseFactor c π t (id q) = forward c.hbar t E :=
      oneGroup_phase c t q
    have hFlight : completedSectors.wave k (F (-t) v) q i =
        forward c.hbar (-t) E * completedSectors.wave k v q i := congrFun hf i
    have hMul : forward c.hbar t E * forward c.hbar (-t) E = 1 := by
      rw [← forward_conj_neg, mul_comm]
      exact forward_conj_mul c.hbar t E
    rw [hPhase, hFlight, ← mul_assoc, hMul, one_mul]
  change C.adjoint (U u) = F t (C.adjoint u)
  apply ext_inner_left ℂ
  intro v
  rw [C.adjoint_inner_right, ← (F t).adjoint_inner_left, hAdj, C.adjoint_inner_right]
  simpa only [hCoord v] using U.inner_map_map (C (F (-t) v)) u

end QG.Scalar.Integration.RegisteredSplitting
