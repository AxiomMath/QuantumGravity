import QG.Scalar.Measurements.Stations.Writing.StationWeylAxis
import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixGraph
import QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

/-! A physical Weyl axis on the actual total-occupation projection. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open QG.Canonical.StationFlags QG.Scalar.Fields

set_option autoImplicit false

open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
open private stationBoundedQuadrature_norm_le from QG.Scalar.Measurements.Stations.Writing.StationWeylAxis
open private stone_zero from QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

theorem stationGrazingAxis {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] (T : OscFrame w ι) (P : Op x.H)
    {K : ℝ} (hP : ∀ a z, P (T.V a z) =
      if (∑ i, (a i : ℝ)) ≤ K then T.V a z else 0)
    (j : AxisIndex ι) (t : ℝ) (v : x.H.E) :
    ‖w.W (t • axis T j) (P v) - P v‖ ≤ 2*((⌊K⌋₊:ℝ)+1)^2 * |t| * ‖v‖ := by
  let cap : ℕ := ⌊K⌋₊
  let accepted : Set (ι → ℕ) := {a | (∑ i, (a i : ℝ)) ≤ K}
  have hProjection : P = stationColumnProjection T.toColumns accepted := by
    apply onTotal (stationColumns_total T.toColumns)
    rintro ⟨a,z⟩
    change P (T.V a z) = stationColumnProjection T.toColumns accepted (T.V a z)
    rw [hP, stationColumnProjection_apply]
    by_cases ha : (∑ i, (a i : ℝ)) ≤ K
    · exact (ite_eq_left ha).trans (ite_eq_left (show a ∈ accepted from ha)).symm
    · exact (ite_eq_right ha).trans (ite_eq_right (show a ∉ accepted from ha)).symm
  have hPNorm : ‖P‖ ≤ 1 := hProjection.symm ▸ stationColumnProjection_norm _ _
  let R : Columns x.H (StationNumberLabel ι Empty) :=
    { rem := T.rem
      V := fun a => T.V a.1
      orthogonal := by
        intro a b hab
        exact T.orthogonal a.1 b.1 (fun h =>
          hab (Prod.ext h (funext fun e => e.elim)))
      total := by
        refine T.total.mono (Submodule.span_mono ?_)
        intro z hz
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hz
        exact Set.mem_iUnion.mpr ⟨(a, Empty.elim), ha⟩ }
  let B := stationBoundedQuadrature R cap j
  let k : ℝ := (Real.sqrt 2)⁻¹
  have hGraph : Graph (w.Φ (axis T j)).operator (P v) (k • B (P v)) := by
    apply stationGraph_onTotal (stationColumns_total T.toColumns) P (k • B.comp P) ?_ v
    rintro ⟨a,z⟩
    change Graph (w.Φ (axis T j)).operator (P (T.V a z)) (k • B (P (T.V a z)))
    rw [hP a z]
    split_ifs with ha
    · have hCap : a j.1 ≤ cap := Nat.le_floor
        ((Finset.single_le_sum (fun i _ => Nat.cast_nonneg (a i)) (Finset.mem_univ j.1)).trans ha)
      rw [show B (T.V a z) = stationBoundedQuadrature R cap j (R.V (a, Empty.elim) z) from rfl,
        stationBoundedQuadrature_apply, ite_eq_left hCap]
      rcases j with ⟨i, _ | _⟩
      · exact (T.numbers i a z).1
      · simpa only [k, R, QG.Canonical.StationFlags.axis, ite_true, ← Complex.coe_smul,
          Complex.ofReal_inv, smul_smul, div_eq_mul_inv, mul_comm Complex.I] using (T.numbers i a z).2
    · simp only [map_zero, smul_zero]
      exact graphMem.mpr ((w.Φ (axis T j)).operator.graph.zero_mem)
  have hValid : Amplitude (axis T j) := by
    rcases j with ⟨i, _ | _⟩
    · exact (T.skew.1 i).1
    · exact (T.skew.1 i).2
  have hStone := w.physical (axis T j) hValid
  have hMove := rareReturn_stone_move hStone hGraph 0 t
  rw [stone_zero hStone, sub_zero] at hMove
  have hPv : ‖P v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using
      (P.le_opNorm v).trans (mul_le_mul_of_nonneg_right hPNorm (norm_nonneg v))
  have hk : k ≤ 1 :=
    inv_le_one_of_one_le₀ ((Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num))
  have hBound : ‖k • B (P v)‖ ≤ 2 * ((cap : ℝ) + 1)^2 * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    calc
      _ ≤ ‖B (P v)‖ := mul_le_of_le_one_left (norm_nonneg _) hk
      _ ≤ ‖B‖ * ‖P v‖ := B.le_opNorm _
      _ ≤ _ := mul_le_mul (stationBoundedQuadrature_norm_le R cap j) hPv (norm_nonneg _) (by positivity)
  calc
    _ ≤ |t| * ‖k • B (P v)‖ := hMove
    _ ≤ |t| * (2 * ((cap : ℝ) + 1)^2 * ‖v‖) :=
      mul_le_mul_of_nonneg_left hBound (abs_nonneg t)
    _ = _ := by
      change _ = 2 * ((cap : ℝ) + 1)^2 * |t| * ‖v‖
      ring

end QG.Scalar.Measurements.Stations
