import QG.Scalar.BlackHoles.Records.Outgoing.OutgoingBodyWaitField
import QG.Scalar.BlackHoles.Records.Outgoing.HousingWeightedPin

/-! Move the occupied unshifted body row to the assignment's compressed
price without altering either side of its graph. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open QG.Canonical.BH.Driven
open QG.Scalar.Binding (RapidFixedPriceGraph)
open QG.Spectral (graphExists graphUnique)

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {j : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System w f j F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε C δ : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

private theorem outgoingBody_fixed_of_false_row {v : x.H.E} (hv : M.P false v = v) :
    M.fixed v = v := by
  have ht : M.P true * M.P false = 0 := by
    simpa only [star_mul, star_zero, (M.rows false).1.1.star_eq, (M.rows true).1.1.star_eq]
      using congrArg star M.distinct
  have hzero : M.P true v = 0 := by
    have he := DFunLike.congr_fun ht v
    change M.P true (M.P false v) = 0 at he
    simpa only [hv] using he
  have hm : M.moving * M.P true = M.moving := by
    simpa only [star_mul, (M.rows true).1.1.star_eq, M.reserved.1.1.star_eq]
      using congrArg star M.reserved.2
  have hmove : M.moving v = 0 := by
    have he := DFunLike.congr_fun hm v
    change M.moving (M.P true v) = M.moving v at he
    rw [hzero, map_zero] at he
    exact he.symm
  rw [M.pa, add_apply, sub_apply, hv, hzero, hmove, sub_zero, add_zero]

/-- The actual unshifted assignment row is a reducing subspace for the
common table. Compression keeps the vector and its full graph image. -/
theorem outgoingBody_compressedGraph_of_false_row {v y : x.H.E}
    (hv : M.P false v = v) (hg : Graph M.table.operator v y) :
    M.fixed v = v ∧ Graph M.compressed.operator v y := by
  have hv' := outgoingBody_fixed_of_false_row hv
  have hy : M.P false y = y := by
    have hp := QG.Scalar.Binding.FixedTableSpectrum.graph_project M.table (M.P false) (M.rows false).1.2
      (fun U hU => (M.spectral U hU false).1) hg
    rw [hv] at hp
    exact graphUnique hp hg
  obtain ⟨u, hu, hc⟩ := M.price v (graphExists.mpr ⟨y, hg⟩)
  rw [hv'] at hu
  have he := graphUnique hu hg
  rw [he, outgoingBody_fixed_of_false_row hy] at hc
  exact ⟨hv', hc⟩

/-- Exhaust the uniform compressed-price transfer on the actual coherent
outgoing columns. The original bare mass graph and the physical energy
graph use the same error, with the latter multiplied by the Planck mass. -/
theorem eventually_outgoingBody_trueGraph_of_compressedPrice
    (hrapid : RapidFixedPriceGraph x M.fixed M.compressed) (N : ℝ) (hN : 0 < N) :
    ∃ K > 0, ∀ᶠ R : ℝ in atTop,
      ∀ {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}
        (V : Run Q r) (q ρ : ℝ) (u : Q.load.H.E) (y : x.H.E),
        let v := x.J.symm (V.commands.row.leaving q ρ u)
        M.P false v = v → Graph M.table.operator v y →
        M.compressed.P (Icc (R / 2) (2 * R)) v = v →
        ∃ e, ‖e‖ ≤ K * R ^ (-N) * ‖u‖ ∧
          Graph (housingMassSpectrum x).operator (V.commands.row.leaving q ρ u) (x.J y + e) ∧
          Graph x.D.energy.operator (V.commands.row.leaving q ρ u) (c.mass • (x.J y + e)) := by
  obtain ⟨K, hK, hbound⟩ := eventually_housingBareComparison_of_fixedPrice M.fixed M.compressed hrapid N hN
  refine ⟨K, hK, hbound.mono ?_⟩
  intro R hR h ε C δ Q r V q ρ u y v hv hg hband
  obtain ⟨hv', hg'⟩ := outgoingBody_compressedGraph_of_false_row hv hg
  obtain ⟨z, hz, he⟩ := hR v y hv' hband hg'
  have hn : ‖v‖ = ‖u‖ := by dsimp only [v]; rw [x.J.symm.norm_map, LinearIsometry.norm_map]
  have hJ : x.J v = V.commands.row.leaving q ρ u := x.J.apply_symm_apply _
  refine ⟨z - x.J y, by simpa only [hn] using he, ?_, ?_⟩
  · rw [add_sub_cancel, ← hJ]
    exact hz
  · rw [add_sub_cancel, ← hJ]
    exact (housingMassSpectrum_graph x _ _).mp hz

/-- Keep the complete coherent outgoing column when the compressed price
bound applies only to its principal band. The discarded column is paid
in the actual bare image and original table image, at first graph order. -/
theorem outgoingBody_trueGraph_of_principalPrice (V : Run Q r) (q ρ : ℝ)
    (u : Q.load.H.E) (y : x.H.E) {Perr Terr : ℝ} (hPerr : 0 ≤ Perr)
    (hbase : ∀ v z : x.H.E, M.fixed v = v → M.compressed.P (Icc (R / 2) (2 * R)) v = v →
      Graph M.compressed.operator v z →
      ∃ w, Graph (housingMassSpectrum x).operator (x.J v) w ∧ ‖w - x.J z‖ ≤ Perr * ‖v‖)
    (extra :
      let v := x.J.symm (V.commands.row.leaving q ρ u)
      let P := M.compressed.P (Icc (R / 2) (2 * R))
      M.P false v = v ∧ Graph M.table.operator v y ∧ M.fixed (P v) = P v ∧
        ∃ w, Graph (housingMassSpectrum x).operator (x.J (v - P v)) w ∧ ‖w - x.J (y - P y)‖ ≤ Terr) :
    ∃ e, ‖e‖ ≤ Perr * ‖u‖ + Terr ∧
      Graph (housingMassSpectrum x).operator (V.commands.row.leaving q ρ u) (x.J y + e) ∧
      Graph x.D.energy.operator (V.commands.row.leaving q ρ u) (c.mass • (x.J y + e)) := by
  let v := x.J.symm (V.commands.row.leaving q ρ u)
  let U := Icc (R / 2) (2 * R)
  let P := M.compressed.P U
  have hU : MeasurableSet U := measurableSet_Icc
  have hPP : P * P = P := by change M.compressed.P U * M.compressed.P U = _; rw [← M.compressed.inter _ _ hU hU, inter_self]
  obtain ⟨hv, hg, hfixed, w', hw', he'⟩ := extra
  have hcompressed := (outgoingBody_compressedGraph_of_false_row hv hg).2
  have hg' : Graph M.compressed.operator (P v) (P y) := by
    apply QG.Scalar.Binding.FixedTableSpectrum.graph_project M.compressed P hPP _ hcompressed
    intro W hW
    change M.compressed.P U * M.compressed.P W = M.compressed.P W * M.compressed.P U
    rw [← M.compressed.inter _ _ hU hW, ← M.compressed.inter _ _ hW hU, inter_comm]
  have hpv : P (P v) = P v := DFunLike.congr_fun hPP v
  obtain ⟨w, hw, he⟩ := hbase _ _ hfixed hpv hg'
  have hvnorm : ‖v‖ = ‖u‖ := by dsimp only [v]; rw [x.J.symm.norm_map, LinearIsometry.norm_map]
  have hPnorm : ‖P v‖ ≤ ‖u‖ := ((fromSpectral M.compressed).toEvents.contract hU v).trans_eq hvnorm
  have hfield : x.J (P v) + x.J (v - P v) = V.commands.row.leaving q ρ u := by
    rw [← map_add, add_sub_cancel, x.J.apply_symm_apply]
  have hgphys : Graph (housingMassSpectrum x).operator (V.commands.row.leaving q ρ u) (w + w') := by
    rw [← hfield]
    exact graphMem.mpr ((housingMassSpectrum x).operator.graph.add_mem (graphMem.mp hw) (graphMem.mp hw'))
  let e := (w - x.J (P y)) + (w' - x.J (y - P y))
  have heq : x.J y + e = w + w' := by dsimp only [e]; rw [map_sub]; abel
  refine ⟨e, (norm_add_le _ _).trans ?_, by rw [heq]; exact hgphys, ?_⟩
  · exact add_le_add (he.trans (mul_le_mul_of_nonneg_left hPnorm hPerr)) he'
  · rw [heq]
    exact (housingMassSpectrum_graph x _ _).mp hgphys

end QG.Scalar.Records
