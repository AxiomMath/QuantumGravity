import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPulseStability

/-! A bounded operator commuting with the free wait and the physical drive
commutes with the actual ordered solution at every prefix. -/

noncomputable section
open MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel

set_option autoImplicit false

theorem stationEvolved_commutes {c : Constants} {x : Realized c} {P : Apparatus x}
    {V : ℝ → Op P.H} {a b : ℝ} {U : ℝ → Unitary P.H P.H}
    (hU : Evolved P V a b U) {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ t ∈ Icc a b, ‖V t‖ ≤ B)
    (Q : Op P.H) (hFree : ∀ s, Commute Q (unitaryOp (P.free s)))
    (hDrive : ∀ s ∈ Icc a b, Commute Q (V s)) {t : ℝ} (ht : t ∈ Icc a b) :
    Commute Q (unitaryOp (U t)) := by
  apply ContinuousLinearMap.ext
  intro u
  let v (s : ℝ) := Q (U s u)
  let y (s : ℝ) := P.free (a - s) (U s u)
  have hfree (s : ℝ) (z : P.H.E) : Q (P.free s z) = P.free s (Q z) :=
    DFunLike.congr_fun (hFree s).eq z
  have hy : ContinuousOn y (Icc a b) := by
    have hp := intervalIntegral.continuousOn_primitive_interval'
      (hU.2.2 b ⟨hU.1, le_rfl⟩ u).1 left_mem_uIcc
    rw [uIcc_of_le hU.1] at hp
    exact (continuousOn_const.add (continuousOn_const.smul hp)).congr
      (fun s hs => (hU.2.2 s hs u).2)
  have hv : ContinuousOn (fun s => P.free (a - s) (v s)) (Icc a b) :=
    (Q.continuous.comp_continuousOn hy).congr (fun s _ => (hfree (a - s) (U s u)).symm)
  have hsolve (s : ℝ) (hs : s ∈ Icc a b) :
      IntervalIntegrable (fun r => P.free (a - r) (V r (v r))) volume a s ∧
      P.free (a - s) (v s) = Q u + (-Complex.I / c.hbar) •
        (∫ r in a..s, P.free (a - r) (V r (v r))) := by
    obtain ⟨hi, he⟩ := hU.2.2 s hs u
    let f (r : ℝ) := P.free (a - r) (V r (U r u))
    have hf : IntervalIntegrable f volume a s := hi
    have hEq : EqOn (fun r => Q (f r)) (fun r => P.free (a - r) (V r (v r))) (uIcc a s) := by
      intro r hr
      rw [uIcc_of_le hs.1] at hr
      change Q (P.free (a - r) (V r (U r u))) = P.free (a - r) (V r (Q (U r u)))
      rw [hfree]
      exact congrArg (P.free (a - r)) (DFunLike.congr_fun (hDrive r ⟨hr.1, hr.2.trans hs.2⟩).eq _)
    refine ⟨(show IntervalIntegrable (fun r => Q (f r)) volume a s from
      ⟨Q.integrable_comp hf.1, Q.integrable_comp hf.2⟩).congr (hEq.mono uIoc_subset_uIcc), ?_⟩
    have hmapped := congrArg Q he
    rw [map_add, map_smul, ← Q.intervalIntegral_comp_comm hf, intervalIntegral.integral_congr hEq, hfree] at hmapped
    exact hmapped
  have hzero := QG.Scalar.Binding.ReceiptPulseStability.endpoint_error P hU (Q u) v hB
    (le_refl (0 : ℝ)) hBound hv (fun s hs => (hsolve s hs).1)
    (fun s hs => by rw [(hsolve s hs).2, sub_self, norm_zero]) t ht
  have he : U t (Q u) = Q (U t u) := by
    apply sub_eq_zero.mp
    exact norm_le_zero_iff.mp (by simpa only [zero_mul] using hzero)
  exact he.symm

theorem stationPullOp_of_commutes {H : Hilbert} {Q : Op H} {U : Unitary H H}
    (h : Commute Q (unitaryOp U)) : pullOp U Q = Q := by
  apply ContinuousLinearMap.ext
  intro v
  change U.symm (Q (U v)) = Q v
  rw [show Q (U v) = U (Q v) from DFunLike.congr_fun h.eq v, LinearIsometryEquiv.symm_apply_apply]

end QG.Scalar.Measurements.Stations
