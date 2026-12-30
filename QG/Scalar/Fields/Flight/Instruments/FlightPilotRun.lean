import QG.Scalar.Fields.Flight.Instruments.FlightOrderedRun
import QG.Scalar.Fields.Operators.StrongUnitaryComparison
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotFirstPhase

/-! Scaled pilot evolution relative to the installed zero-index run. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Recognition Boson Canonical.Stations
open QG.Scalar.Laboratory.NativePilotAdmission (firstPilotIndex firstPilot_hamiltonian firstPilot_propagator)
open QG.Scalar.Laboratory.NativePilotStrong (switchTrace_continuousOn)
open private xwait_inverse from QG.Scalar.Measurements.Survey.Apparatus.NativePilotStrong
open private tendsto_unitary_symm_apply from QG.Scalar.Fields.Operators.StrongUnitaryComparison

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Subtract the common scalar Hamiltonian using the installed first pilot.
The scaled relative evolution keeps only the pulled and cut drive. -/
theorem flight_pilot_run {c : Constants} {x : Realized c} {w : Field x} {l : ℝ}
    (hl : 0 < l) (z : Label) (A : Arm w l)
    (h : ∀ j, SwitchTrace (A.H j) (l*A.start) (l*A.stop)) (j : Fin A.P) :
    let E := fun s => (entrance w z l).trans (x.wait (l*s))
    let U := fun s => ((E A.start).trans (A.U j (l*s))).trans
      ((E A.start).trans (A.U (firstPilotIndex A) (l*s))).symm
    let G := fun s => (Complex.I * ((Real.sqrt j.val * A.h s : ℝ) : ℂ)) •
      pullOp (E s) (A.cut s * A.generator s * A.cut s)
    (∀ v, U A.start v = v) ∧
    (∀ v, ContinuousOn (fun s => U s v) (Icc A.start A.stop)) ∧
    ∀ s ∈ Ioo A.start A.stop, ∀ v, HasDerivAt (fun t => U t v) (G s (U s v)) s := by
  intro E U G
  let j₀ := firstPilotIndex A
  let F (s : ℝ) := (E A.start).trans (x.wait (l*s-l*A.start))
  let V (k : Fin A.P) (s : ℝ) := ((E A.start).trans (A.U k (l*s))).trans (F s).symm
  let B (k : Fin A.P) (s : ℝ) := (-Complex.I/c.hbar * (l : ℂ)) • pullOp (F s) (A.H k (l*s))
  have hWait (t : ℝ) : (x.wait t).symm = x.wait (-t) := by
    ext v
    apply (x.wait t).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    simpa only [sub_zero, zero_sub] using (xwait_inverse (x := x) 0 t v).symm
  have hF (s : ℝ) : F s = E s := by
    ext v
    change x.D.S.act (.wait (l*s-l*A.start))
        (x.D.S.act (.wait (l*A.start)) (entrance w z l v)) =
      x.D.S.act (.wait (l*s)) (entrance w z l v)
    rw [x.D.S.wait_add, sub_add_cancel]
  have hRun (k : Fin A.P) :
      (∀ v, V k A.start v = v) ∧
        (∀ v, ContinuousOn (fun s => V k s v) (Icc A.start A.stop)) ∧
        ∀ s ∈ Ioo A.start A.stop, ∀ v,
          HasDerivAt (fun t => V k t v) (B k s (V k s v)) s :=
    flight_ordered_run c hl A.forward.le x.wait (A.U k) (A.H k) (waitContinuous x.C)
      hWait (switchTrace_continuousOn (h k)) (A.flight k) (E A.start)
  have hU (s : ℝ) (v : x.H.E) : (V j₀ s).symm (V j s v) = U s v := by
    change ((E A.start).trans (A.U j₀ (l*s))).symm
        (F s ((F s).symm (((E A.start).trans (A.U j (l*s))) v))) = U s v
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hPhase (s : ℝ) (hs : s ∈ Icc A.start A.stop) (v : x.H.E) :
      V j₀ s v = cis (-(c.hbar⁻¹ * ∫ t in l*A.start..l*s, A.offset t)) • v := by
    have ht : l*s ∈ Icc (l*A.start) (l*A.stop) :=
      ⟨mul_le_mul_of_nonneg_left hs.1 hl.le, mul_le_mul_of_nonneg_left hs.2 hl.le⟩
    change (F s).symm (A.U j₀ (l*s) (E A.start v)) = _
    rw [firstPilot_propagator A hl ht, map_smul]
    exact congrArg (fun q : x.H.E =>
      cis (-(c.hbar⁻¹ * ∫ t in l*A.start..l*s, A.offset t)) • q) ((F s).symm_apply_apply v)
  have hDiff (s : ℝ) (u : x.H.E) : B j s u - B j₀ s u = G s u := by
    have hcoef :
        (-Complex.I/c.hbar * (l : ℂ)) *
          ((-c.hbar/l * Real.sqrt j.val * A.h s : ℝ) : ℂ) =
        Complex.I * ((Real.sqrt j.val * A.h s : ℝ) : ℂ) := by
      push_cast
      field_simp [ne_of_gt c.quantum, ne_of_gt hl]
    have ht : l*s/l = s := mul_div_cancel_left₀ s hl.ne'
    let k := -Complex.I/c.hbar * (l : ℂ)
    let e := E s
    change k • (F s).symm (A.H j (l*s) (F s u)) -
      k • (F s).symm (A.H j₀ (l*s) (F s u)) =
      (Complex.I * ((Real.sqrt j.val * A.h s : ℝ) : ℂ)) •
        e.symm ((A.cut s * A.generator s * A.cut s) (e u))
    rw [hF, ← smul_sub, ← map_sub, (A.force j (l*s)).1,
      show A.H j₀ (l*s) = A.offset (l*s) • (1 : Op x.H) from firstPilot_hamiltonian A _,
      ht, add_apply, add_sub_cancel_left, smul_apply, ← Complex.coe_smul, map_smul, smul_smul]
    rw [hcoef]
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [← hU, (V j₀ A.start).symm_apply_eq, (hRun j).1 v, (hRun j₀).1 v]
  · intro v s hs
    change Tendsto (fun t => U t v) (𝓝[Icc A.start A.stop] s) (𝓝 (U s v))
    rw [← hU s v]
    exact (unitary_tendsto_apply (U := fun t => (V j₀ t).symm) (V := (V j₀ s).symm)
      (tendsto_unitary_symm_apply (fun u => (hRun j₀).2.1 u s hs))
      ((hRun j).2.1 v s hs)).congr (fun t => hU t v)
  · intro s hs v
    have hInterior := Icc_mem_nhds hs.1 hs.2
    have hs' := Ioo_subset_Icc_self hs
    let y := V j s v
    let p := (V j₀ s).symm y
    have hDeriv := inverse_unitary_column_deriv (U := V j₀) (v := fun t => V j t v)
      (fun u => (((hRun j₀).2.1 u) s hs').continuousAt hInterior)
      ((hRun j₀).2.2 s hs p) ((hRun j).2.2 s hs v)
    have hy : V j₀ s (U s v) = y := by
      rw [← hU, LinearIsometryEquiv.apply_symm_apply]
    have hRate : (V j₀ s).symm (B j s y - B j₀ s (V j₀ s p)) = G s (U s v) := by
      have hp : V j₀ s p = y := (V j₀ s).apply_symm_apply y
      rw [hp, hDiff]
      apply (V j₀ s).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      calc
        G s y = G s (V j₀ s (U s v)) := congrArg (G s) hy.symm
        _ = V j₀ s (G s (U s v)) := by
          rw [hPhase s hs' (U s v), hPhase s hs' (G s (U s v)), map_smul]
    rw [hRate] at hDeriv
    exact hDeriv.congr_of_eventuallyEq (Eventually.of_forall fun t => (hU t v).symm)

end QG.Scalar.Fields
