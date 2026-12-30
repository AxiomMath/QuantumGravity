import QG.Scalar.BlackHoles.Records.Outgoing.OutgoingBodyCompressedPrice
import QG.Scalar.BlackHoles.Records.Outgoing.OutgoingBodyBindingRate

/-! Rapid Hilbert tails with a polynomial second graph give rapid first-graph
tails for the actual rejected column, in both generator coordinates. -/

noncomputable section

open Set MeasureTheory QG.Spectral
open scoped InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open QG.Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {j : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System w f j F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε C δ : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

private theorem firstGraph_sq_le {H : Hilbert} {S : Spectrum H}
    {u y z : H.E} (hy : Graph S.operator u y) (hz : Graph S.operator y z) :
    ‖y‖ ^ 2 ≤ ‖u‖ * ‖z‖ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), symmetricPair (realSymmetric S measurable_id) hy hz]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

private theorem lowerGraph_of_rapid_higherGraph {H : Hilbert} {S : Spectrum H}
    {u y z : H.E} (hy : Graph S.operator u y) (hz : Graph S.operator y z)
    {R N k L D a : ℝ} (hR : 0 < R) (hL : 0 ≤ L) (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hu : ‖u‖ ≤ L * R ^ (-(2 * N + k)) * a) (hzz : ‖z‖ ≤ D * R ^ k * a) :
    ‖y‖ ≤ Real.sqrt (L * D) * R ^ (-N) * a := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    ‖y‖ ^ 2 ≤ ‖u‖ * ‖z‖ := firstGraph_sq_le hy hz
    _ ≤ (L * R ^ (-(2 * N + k)) * a) * (D * R ^ k * a) :=
      mul_le_mul hu hzz (norm_nonneg _) (by positivity)
    _ = (L * D) * (R ^ (-N) * R ^ (-N)) * (a * a) := by
      calc
        _ = (L * D) * (R ^ (-(2 * N + k)) * R ^ k) * (a * a) := by ring
        _ = _ := by
          rw [← Real.rpow_add hR, ← Real.rpow_add hR,
            show -(2 * N + k) + k = -N + -N by ring]
    _ = (Real.sqrt (L * D) * R ^ (-N) * a) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hL hD)]
      ring

/-- A second bare graph on the actual rejected column, and a second table
graph on the original column, yield the required first-graph residual.
The compressed cut is made on the table only. -/
theorem outgoingBody_rejectedGraph_of_secondGraphs (V : Run Q r) (q ρ : ℝ)
    (u : Q.load.H.E) (y : x.H.E) {N k L D T : ℝ} (hR : 0 < R)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (data :
      let v := x.J.symm (V.commands.row.leaving q ρ u)
      let P := M.compressed.P (Icc (R / 2) (2 * R))
      M.P false v = v ∧ Graph M.table.operator v y ∧
      ‖v - P v‖ ≤ L * R ^ (-(2 * N + k)) * ‖u‖ ∧
      (∃ z, Graph M.table.operator y z ∧ ‖z - P z‖ ≤ T * R ^ k * ‖u‖) ∧
      (∃ w z, Graph (housingMassSpectrum x).operator (x.J (v - P v)) w ∧
        Graph (housingMassSpectrum x).operator w z ∧ ‖z‖ ≤ D * R ^ k * ‖u‖)) :
    let v := x.J.symm (V.commands.row.leaving q ρ u)
    let P := M.compressed.P (Icc (R / 2) (2 * R))
    ∃ w, Graph (housingMassSpectrum x).operator (x.J (v - P v)) w ∧
      ‖w - x.J (y - P y)‖ ≤ (Real.sqrt (L * D) + Real.sqrt (L * T)) * R ^ (-N) * ‖u‖ := by
  let v := x.J.symm (V.commands.row.leaving q ρ u)
  let U := Icc (R / 2) (2 * R)
  let P := M.compressed.P U
  obtain ⟨hv, hy, hvn, ⟨z, hz, hzn⟩, w', z', hw', hz', hz'n⟩ := data
  have hy' : M.P false y = y := by
    have hp' := QG.Scalar.Binding.FixedTableSpectrum.graph_project M.table (M.P false)
      (M.rows false).1.2 (fun S hS => (M.spectral S hS false).1) hy
    rw [hv] at hp'
    exact graphUnique hp' hy
  have hg₁ := (outgoingBody_compressedGraph_of_false_row hv hy).2
  have hg₂ := (outgoingBody_compressedGraph_of_false_row hy' hz).2
  have hr₁ : Graph M.compressed.operator (v - P v) (y - P y) :=
    graphMem.mpr (M.compressed.operator.graph.sub_mem (graphMem.mp hg₁)
      (graphMem.mp (projectionGraph measurableSet_Icc freqMeas hg₁)))
  have hr₂ : Graph M.compressed.operator (y - P y) (z - P z) :=
    graphMem.mpr (M.compressed.operator.graph.sub_mem (graphMem.mp hg₂)
      (graphMem.mp (projectionGraph measurableSet_Icc freqMeas hg₂)))
  have hbare : ‖w'‖ ≤ Real.sqrt (L * D) * R ^ (-N) * ‖u‖ :=
    lowerGraph_of_rapid_higherGraph hw' hz' hR hL hD (norm_nonneg _)
      (by rwa [x.J.norm_map]) hz'n
  have htable : ‖y - P y‖ ≤ Real.sqrt (L * T) * R ^ (-N) * ‖u‖ :=
    lowerGraph_of_rapid_higherGraph hr₁ hr₂ hR hL hT (norm_nonneg _) hvn hzn
  refine ⟨w', hw', ?_⟩
  rw [add_mul, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hbare (by rwa [x.J.norm_map]))

/-- Add the logarithmic-bin and physical rates on the retained column to the
first-graph rate on the literal rejection. -/
theorem outgoingBody_trueGraph_of_binding_and_secondGraphs (V : Run Q r) (q ρ : ℝ)
    (u : Q.load.H.E) (y : x.H.E) {η N k L D T : ℝ} (hR : 0 < R)
    (hη : 0 ≤ η) (hL : 0 ≤ L) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hfixed : IsStarProjection M.fixed)
    (commutes : ∀ S, MeasurableSet S → Commute M.fixed (M.compressed.P S))
    (identifies : x.J = f.finalMap) (hMap : x.energyMap = f.particle.symm.trans f.radial)
    (preserves : ∀ i, ∀ k : Fin (QG.Scalar.Binding.BindingMesh.count i), ∀ v : x.H.E,
      M.fixed v = v → M.compressed.P (QG.Scalar.Binding.BindingMesh.bin i k) v = v →
      (QG.Scalar.Binding.normalizedOrdinaryKinetic x).P (QG.Scalar.Binding.BindingMesh.bin i k) (f.binding v) = f.binding v)
    (ordinary : ∀ v z : x.H.E, M.fixed v = v → M.compressed.P (Icc (R / 2) (2 * R)) v = v →
      (QG.Scalar.Binding.normalizedOrdinaryKinetic x).P
        (QG.Scalar.Binding.BindingMesh.bandHull (R / 2) (2 * R)) (f.binding v) = f.binding v →
      Graph (QG.Scalar.Binding.normalizedOrdinaryKinetic x).operator (f.binding v) z →
      let U := (f.placement.trans f.regular).trans f.radial
      ∃ y, Graph (QG.Scalar.Binding.normalizedOrdinaryKinetic x).operator (U (f.binding v)) y ∧
        ‖y - U z‖ ≤ η * ‖f.binding v‖)
    (data :
      let v := x.J.symm (V.commands.row.leaving q ρ u)
      let P := M.compressed.P (Icc (R / 2) (2 * R))
      M.P false v = v ∧ Graph M.table.operator v y ∧
      ‖v - P v‖ ≤ L * R ^ (-(2 * N + k)) * ‖u‖ ∧
      (∃ z, Graph M.table.operator y z ∧ ‖z - P z‖ ≤ T * R ^ k * ‖u‖) ∧
      (∃ w z, Graph (housingMassSpectrum x).operator (x.J (v - P v)) w ∧
        Graph (housingMassSpectrum x).operator w z ∧ ‖z‖ ≤ D * R ^ k * ‖u‖)) :
    ∃ e, ‖e‖ ≤ ((Real.exp (1 - R / 2) + η) +
        (Real.sqrt (L * D) + Real.sqrt (L * T)) * R ^ (-N)) * ‖u‖ ∧
      Graph (housingMassSpectrum x).operator (V.commands.row.leaving q ρ u) (x.J y + e) ∧
      Graph x.D.energy.operator (V.commands.row.leaving q ρ u) (c.mass • (x.J y + e)) := by
  have hbase (v z : x.H.E) (hv : M.fixed v = v)
      (hb : M.compressed.P (Icc (R / 2) (2 * R)) v = v) (hg : Graph M.compressed.operator v z) :=
    fixedPrice_graph_of_ordinary_binding x f M.fixed M.compressed
      hfixed commutes identifies hMap M.unmoved preserves (by positivity : 0 ≤ R / 2) hη ordinary hv hb hg
  have hr := outgoingBody_rejectedGraph_of_secondGraphs V q ρ u y hR hL hD hT data
  let v := x.J.symm (V.commands.row.leaving q ρ u)
  let P := M.compressed.P (Icc (R / 2) (2 * R))
  have hv : M.fixed v = v := (outgoingBody_compressedGraph_of_false_row data.1 data.2.1).1
  have hp : M.fixed (P v) = P v := by
    have he := DFunLike.congr_fun (commutes (Icc (R / 2) (2 * R)) measurableSet_Icc).eq v
    change M.fixed (P v) = P (M.fixed v) at he
    rwa [hv] at he
  obtain ⟨e, he, hg, hp'⟩ := outgoingBody_trueGraph_of_principalPrice V q ρ u y
    (show 0 ≤ Real.exp (1 - R / 2) + η by positivity) hbase ⟨data.1, data.2.1, hp, hr⟩
  refine ⟨e, ?_, hg, hp'⟩
  rwa [add_mul]

end QG.Scalar.Records
