import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleTransport
import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingWait

noncomputable section
open Filter

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Dynamics.Einstein
open private ComovingPrice.through from QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingWait

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- A fixed unitary with a comoving price preserves the column price
in the dilated coordinates. -/
theorem ComovingPrice.column {U : Unitary x.H x.H} (hU : ComovingPrice x U)
    {s : ResponseScale} {p : ℕ → ℝ} {u : ℕ → x.H.E}
    (h : ScaleColumn x.F.energy s p u) :
    ScaleColumn x.F.energy s p
      (fun n => (x.F.scaling (s.L n)).symm (U (x.F.scaling (s.L n) (u n)))) := by
  refine ⟨h.1, fun m ε hε => ?_⟩
  obtain ⟨k, _, C, hC, hThrough⟩ := ComovingPrice.through hU m
  obtain ⟨D, hD, hInput⟩ := h.2 k ε hε
  refine ⟨C * D, mul_nonneg (zero_le_one.trans hC) hD, ?_⟩
  filter_upwards [s.range, h.1, hInput] with n hRange hp hInput j hj
  have hL : 0 ≤ s.L n := zero_le_one.trans (hRange.1.trans hRange.2)
  have hM : 0 ≤ D * s.L n ^ ε * p n := by positivity
  simpa only [mul_assoc] using hThrough hRange.1 hRange.2 hM hInput j hj

/-- The common entry identification preserves the paired prices in
both orientations. -/
theorem response_scale_entry (x : Realized c) (s : ResponseScale)
    (hF : ComovingPrice x x.J) (hB : ComovingPrice x x.J.symm) :
    let U := fun n => (x.F.scaling (s.L n)).trans (cutEntry x (s.L n)).symm
    ScaleTransport x.F.energy s U U := by
  intro U
  have hPair {V : Unitary x.H x.H} (hV : ComovingPrice x V)
      {p : ℕ → ℝ} {u v : ℕ → x.H.E} (h : ScalePair x.F.energy s p u v) :
      ScalePair x.F.energy s p
        (fun n => (x.F.scaling (s.L n)).symm (V (x.F.scaling (s.L n) (u n))))
        (fun n => (x.F.scaling (s.L n)).symm (V (x.F.scaling (s.L n) (v n)))) :=
    ⟨hV.column h.actual, hV.column h.ideal, by simpa only [map_sub] using hV.column h.gap⟩
  constructor
  · intro p u v h
    simpa only [U, cutEntry, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply]
      using hPair hB h
  · intro p u v h
    simpa only [U, cutEntry, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.trans_apply] using hPair hF h

end QG.Scalar.Fields
