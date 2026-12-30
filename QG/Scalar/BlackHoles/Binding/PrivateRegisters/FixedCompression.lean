import QG.Scalar.BlackHoles.Binding.PrivateRegisters.CompressedPriceBlock
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedRowProjections
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedSpectrumAssembly
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedTableDomain
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.GlobalTableSpectrum
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.NarrowPriceTransfer

/-! The canonical fixed compression on both marker copies and all scales.
The moving projection reduces the scale rows and may mix prices within a scale. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Spectral
open QG.Canonical.BindingRanges (Compression scale)
open scoped Classical Topology

namespace QG.Scalar.Binding.FixedCompression

open RowProjections GlobalTableSpectrum FixedRowProjections

/-- The measured rows and the supplied scale-preserving moving reserve. -/
structure Inputs {c : Constants} {b : Radius} (p : Body.Calibration b) (x : Realized c) (j : ℕ) where
  enclosure : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3:ℝ)) j
  moving : Op x.H
  project : Body.project moving
  below : aggregate x p (floor j) true * moving = moving
  scaleCommutes : ∀ m, Commute (row x p (floor j) m true) moving

variable {c : Constants} {b : Radius} {p : Body.Calibration b} {x : Realized c}
  {j : ℕ} (G : Inputs p x j)

abbrev Inputs.table : Spectrum x.H := GlobalTableSpectrum.spectrum p x G.enclosure

abbrev Inputs.fixed : Op x.H := aggregateFixed p x (floor j) G.moving

abbrev Inputs.fixedRow : ℕ → Op x.H := FixedRowProjections.fixed p x (floor j) G.moving

private abbrev enclosing (p : Body.Calibration b) (x : Realized c) (j m : ℕ) : Op x.H :=
  row x p (floor j) m false + row x p (floor j) m true

private abbrev tableBlock : ℕ → Op x.H := RowTableBlocks.tableBlock p x G.table (floor j)

private theorem leftProjection (m : ℕ) : IsStarProjection (row x p (floor j) m false) :=
  ⟨(rowProjection x p (floor j) m false).2, (rowProjection x p (floor j) m false).1⟩

private theorem rightProjection (m : ℕ) : IsStarProjection (row x p (floor j) m true) :=
  ⟨(rowProjection x p (floor j) m true).2, (rowProjection x p (floor j) m true).1⟩

include G in
private theorem cross (m : ℕ) : row x p (floor j) m false * row x p (floor j) m true = 0 :=
  rowApart x p (floor j) (pairwiseRows p x G.enclosure) (i := (m, false)) (j := (m, true)) (by simp)

include G in
private theorem enclosingProjection (m : ℕ) : IsStarProjection (enclosing p x j m) :=
  (leftProjection (p := p) (x := x) (j := j) m).add (rightProjection (p := p) (x := x) (j := j) m) (cross G m)

include G in
private theorem enclosingApart : Pairwise (fun i k => enclosing p x j i * enclosing p x j k = 0) := by
  intro i k hik
  have hoff (s t : Bool) : row x p (floor j) i s * row x p (floor j) k t = 0 :=
    rowApart x p (floor j) (pairwiseRows p x G.enclosure) (i := (i, s)) (j := (k, t))
      (fun h => hik (congrArg Prod.fst h))
  simp only [add_mul, mul_add, hoff, add_zero]

private theorem enclosingFixed (m : ℕ) : enclosing p x j m * G.fixedRow m = G.fixedRow m := by
  have hrev : row x p (floor j) m true * row x p (floor j) m false = 0 :=
    rowApart x p (floor j) (pairwiseRows p x G.enclosure) (i := (m, true)) (j := (m, false)) (by simp)
  have hleft : enclosing p x j m * row x p (floor j) m false = row x p (floor j) m false := by
    rw [add_mul, (leftProjection (p := p) (x := x) (j := j) m).isIdempotentElem, hrev, add_zero]
  have hright : enclosing p x j m * row x p (floor j) m true = row x p (floor j) m true := by
    rw [add_mul, (rightProjection (p := p) (x := x) (j := j) m).isIdempotentElem, cross G m, zero_add]
  change enclosing p x j m * (row x p (floor j) m false +
    (row x p (floor j) m true - row x p (floor j) m true * G.moving)) = G.fixedRow m
  rw [mul_add, mul_sub, ← mul_assoc, hleft, hright]
  rfl

private theorem table_reduces (i : ℕ) (v w : x.H.E) (h : Graph G.table.operator v w) :
    Graph G.table.operator (enclosing p x j i v) (enclosing p x j i w) := by
  apply FixedTableSpectrum.graph_project G.table (enclosing p x j i) (enclosingProjection G i).isIdempotentElem _ h
  intro K hS
  by_cases hi : (floor j) ≤ i
  · exact ((row_cuts p x G.enclosure hi false hS).1).add_left (row_cuts p x G.enclosure hi true hS).1
  · simp only [enclosing, rowBeforeStart x p (floor j) i (Nat.lt_of_not_ge hi), add_zero]
    exact Commute.zero_left _

private theorem table_graph (i : ℕ) (v : x.H.E) : Graph G.table.operator (enclosing p x j i v) (tableBlock G i v) :=
  RowTableBlocks.tableGraph p x _ (le_max_left 1024 j)
    (fun _ hi copy => cutsRow p x G.enclosure hi copy) i v

private theorem window_enclosing (i : ℕ) (hi : (floor j) ≤ i) : G.table.P (RowTableBlocks.window i) * enclosing p x j i = enclosing p x j i := by
  rw [mul_add]
  congr 1
  · exact RowTableBlocks.cut_window_row p x _ ((le_max_left 1024 j).trans hi) hi false (cutsRow p x G.enclosure hi false)
  · exact RowTableBlocks.cut_window_row p x _ ((le_max_left 1024 j).trans hi) hi true (cutsRow p x G.enclosure hi true)

private theorem project_fixed : Body.project G.fixed :=
  aggregateFixedProjection p x (floor j) G.moving G.project (pairwiseRows p x G.enclosure) G.below

private theorem project_row (m : ℕ) : Body.project (G.fixedRow m) :=
  fixedProjection p x (floor j) G.moving G.project (pairwiseRows p x G.enclosure) G.scaleCommutes m

private abbrev coordinatesData : FixedRowHilbertSum x.H where
  fixed := G.fixed
  row := G.fixedRow
  fixedProjection := ⟨(project_fixed G).2, (project_fixed G).1⟩
  rowProjection m := ⟨(project_row G m).2,
    (project_row G m).1⟩
  apart := fixedApart p x (floor j) G.moving G.project (pairwiseRows p x G.enclosure) G.scaleCommutes
  rowFixed := fixedBelow p x (floor j) G.moving G.project (pairwiseRows p x G.enclosure) G.scaleCommutes G.below
  rowSum := fixedSum p x (floor j) G.moving (pairwiseRows p x G.enclosure) G.below

private def admittedOp (i : ℕ) : Op ((coordinatesData G).block (some i)) :=
  CompressedPriceBlock.operator (G.fixedRow i) (project_row G i)
    (G.table.bounded (RowTableBlocks.blockSymbol i))

private def localOp (i : ℕ) : Op ((coordinatesData G).block (some i)) :=
  if floor j ≤ i then admittedOp G i else 0

private theorem local_adjoint (i : ℕ) : IsSelfAdjoint (localOp G i) := by
  by_cases hi : (floor j) ≤ i
  · rw [localOp, ite_eq_left hi]
    exact CompressedPriceBlock.operator_adjoint _ _
      (CompressedPriceBlock.block_selfAdjoint G.table ((le_max_left 1024 j).trans hi))
  · rw [localOp, ite_eq_right hi]
    exact star_zero _

/-- The price spectrum on the actual fixed rows and their orthogonal complement. -/
def spectrum : Spectrum x.H :=
  FixedSpectrumAssembly.spectrum (coordinatesData G) (localOp G) (local_adjoint G)

theorem blockSpectral (i : ℕ) {K : Set ℝ} (hK : MeasurableSet K) :
    Commute (G.fixedRow i) ((spectrum G).P K) :=
  FixedSpectrumAssembly.row_commutes (coordinatesData G) (localOp G) _ i hK


/-- A real moving reserve makes the whole fixed spectral compression
commute with the physical conjugate reflection. -/
theorem cut_mate (hmoving : Function.Commute G.moving x.θ.boundary.symmetry.mate)
    {U : Set ℝ} (hU : MeasurableSet U) :
    Function.Commute ((spectrum G).P U) x.θ.boundary.symmetry.mate := by
  let M := x.θ.boundary.symmetry
  let J := RowMate.mateOp M
  have hr (m : ℕ) : Function.Commute (G.fixedRow m) J :=
    RowMate.fixedRow_commutes p x (floor j) m G.moving hmoving
  have hfixed : Function.Commute G.fixed J := by
    intro v
    let apart := pairwiseRows p x G.enclosure
    have hf (w : x.H.E) : HasSum (fun i => G.fixedRow i w) (G.fixed w) :=
      fixedSum p x (floor j) G.moving apart G.below w
    exact (hf (J v)).unique (((hf v).mapL J).congr_fun fun i => hr i v)
  have hp (i : Option ℕ) : Function.Commute ((coordinatesData G).projection i) J := by
    cases i with
    | none =>
      intro v
      change J v - G.fixed (J v) = J (v - G.fixed v)
      rw [hfixed v, map_sub]
    | some m => exact hr m
  change Function.Commute ((spectrum G).P U) J
  apply FixedSpectrumAssembly.cut_mate _ _ _ J M.involutive M.anti hp _ hU
  intro m
  by_cases hm : floor j ≤ m
  · rw [localOp, ite_eq_left hm]
    let B := G.table.bounded (RowTableBlocks.blockSymbol m)
    have hb : Function.Commute B J :=
      GlobalTableSpectrum.bounded_mate p x G.enclosure
        (RowTableBlocks.blockSymbol_bb ((le_max_left 1024 j).trans hm)) (by
          intro e
          by_cases he : e ∈ RowTableBlocks.window m <;> simp [RowTableBlocks.blockSymbol, Recognition.freq, he])
    intro v
    apply Subtype.ext
    change G.fixedRow m (B (J v.val)) = J (G.fixedRow m (B v.val))
    rw [hb v.val, hr m]
  · rw [localOp, ite_eq_right hm]
    intro v
    change (0 : ((coordinatesData G).block (some m)).E) =
      FixedSpectrumAssembly.restrictMate (coordinatesData G) J (some m) (hp _) 0
    exact (map_zero _).symm

/-- Every compressed price cut commutes with the full fixed projection. -/
theorem fixedSpectral {K : Set ℝ} (hK : MeasurableSet K) :
    Commute G.fixed ((spectrum G).P K) := by
  apply ContinuousLinearMap.ext
  intro v
  have h₁ := (coordinatesData G).rowSum ((spectrum G).P K v)
  have h₂ := ((coordinatesData G).rowSum v).mapL ((spectrum G).P K)
  apply h₁.unique
  apply h₂.congr_fun
  intro i
  exact congrArg (fun Q : Op x.H => Q v) (blockSpectral G i hK).eq

/-- An ambient orthogonal projection that preserves the fixed rows and
commutes with the bounded table symbols reduces every compressed price cut. -/
theorem cut_commutes (Q : Op x.H) (hQ : IsStarProjection Q)
    (hrow : ∀ i, Commute (G.fixedRow i) Q)
    (htable : ∀ i, floor j ≤ i → Commute (G.table.bounded (RowTableBlocks.blockSymbol i)) Q)
    {U : Set ℝ} (hU : MeasurableSet U) :
    Commute ((spectrum G).P U) Q := by
  let D := coordinatesData G
  have hfixed : Commute G.fixed Q := by
    apply ContinuousLinearMap.ext
    intro v
    apply (D.rowSum (Q v)).unique
    apply ((D.rowSum v).mapL Q).congr_fun
    intro i
    exact congrArg (fun P : Op x.H => P v) (hrow i).eq
  have hP (i : Option ℕ) : Commute (D.projection i) Q := by
    cases i with
    | none => exact (Commute.one_left Q).sub_left hfixed
    | some i => exact hrow i
  apply FixedSpectrumAssembly.cut_commutes D (localOp G) (local_adjoint G) Q hQ hP _ hU
  intro i
  by_cases hi : floor j ≤ i
  · rw [localOp, ite_eq_left hi]
    let T := G.table.bounded (RowTableBlocks.blockSymbol i)
    show admittedOp G i * _ = _ * admittedOp G i
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    change G.fixedRow i (T (Q v.val)) = Q (G.fixedRow i (T v.val))
    calc
      _ = G.fixedRow i (Q (T v.val)) :=
        congrArg (G.fixedRow i) (congrArg (fun P : Op x.H => P v.val) (htable i hi).eq)
      _ = _ := congrArg (fun P : Op x.H => P (T v.val)) (hrow i).eq
  · rw [localOp, ite_eq_right hi]
    exact Commute.zero_left _

/-- The normalized rapid graph comparison supplies the assignment's narrow cut. -/
theorem narrow_of_rapid (rapid : RapidFixedPriceGraph x G.fixed (spectrum G)) :
    ∀ q > (0 : ℝ), ∀ᶠ m in atTop,
    ∀ s ∈ Set.Icc (m/2) (2*m), ∀ t ∈ Set.Icc (m/2) (2*m), s ≤ t → ∀ v,
      G.fixed v = v → (spectrum G).P (Set.Icc s t) v = v →
      let u := x.J v
      let a := m^(-q)
      ‖u - x.D.energy.P (Set.Icc (c.mass*(s-a)) (c.mass*(t+a))) u‖ ≤ a * ‖v‖ :=
  narrowPriceTransfer x G.fixed (spectrum G) (coordinatesData G).fixedProjection
    (fun _ hK => fixedSpectral G hK) rapid

theorem blockSpectrum (i : ℕ) : (spectrum G).P (RowTableBlocks.window i) * G.fixedRow i = G.fixedRow i := by
  by_cases hi : (floor j) ≤ i
  · apply FixedSpectrumAssembly.cut_fixes_row (coordinatesData G) (localOp G) _ i (RowTableBlocks.measurableSet_window i)
    have he : G.table.P (RowTableBlocks.window i) * G.fixedRow i = G.fixedRow i := by
      calc
        _ = G.table.P (RowTableBlocks.window i) * (enclosing p x j i * G.fixedRow i) := by rw [enclosingFixed G i]
        _ = G.fixedRow i := by rw [← mul_assoc, window_enclosing G i hi, enclosingFixed G i]
    have ho := CompressedPriceBlock.block_order G.table (G.fixedRow i) (project_row G i)
      ((le_max_left 1024 j).trans hi) he
    apply BoundedBlockSpectrum.boundedSpectrum_cut_Icc
    · rw [localOp, ite_eq_left hi]
      exact ho.1
    · rw [localOp, ite_eq_left hi]
      exact ho.2
  · have hz : G.fixedRow i = 0 := fixedBeforeStart p x (floor j) G.moving i (Nat.lt_of_not_ge hi)
    rw [hz, mul_zero]

private theorem local_value (v : x.H.E) (i : ℕ) :
    (localOp G i ((coordinatesData G).coordinates v (some i))).val = (G.fixedRow i * tableBlock G i * G.fixedRow i) v := by
  by_cases hi : (floor j) ≤ i
  · rw [localOp, ite_eq_left hi]
    change G.fixedRow i (G.table.bounded (RowTableBlocks.blockSymbol i) ((coordinatesData G).coordinates v (some i)).val) =
      G.fixedRow i (G.table.bounded (RowTableBlocks.blockSymbol i) (enclosing p x j i (G.fixedRow i v)))
    rw [(coordinatesData G).coordinates_some]
    have he := congrArg (fun Q : Op x.H => Q v) (enclosingFixed G i)
    change enclosing p x j i (G.fixedRow i v) = G.fixedRow i v at he
    rw [he]
  · rw [localOp, ite_eq_right hi]
    have hz : G.fixedRow i = 0 := fixedBeforeStart p x (floor j) G.moving i (Nat.lt_of_not_ge hi)
    rw [hz, mul_zero]
    rfl

/-- The maximal compressed graph is the strong sum of the actual projected table blocks. -/
theorem sumGraph (v w : x.H.E) :
    Graph (spectrum G).operator v w ↔ HasSum (fun i => (G.fixedRow i * tableBlock G i * G.fixedRow i) v) w := by
  rw [show (fun i => (G.fixedRow i * tableBlock G i * G.fixedRow i) v) = (fun i => (localOp G i ((coordinatesData G).coordinates v (some i))).val)
    from (funext (local_value G v)).symm]
  exact FixedSpectrumAssembly.sum_graph (coordinatesData G) (localOp G) _ v w

private theorem enclosing_apply_fixed (i : ℕ) (v : x.H.E) : enclosing p x j i (G.fixed v) = G.fixedRow i v := by
  have h := ((coordinatesData G).rowSum v).mapL (enclosing p x j i)
  have hs : HasSum (fun k => enclosing p x j i (G.fixedRow k v)) (enclosing p x j i (G.fixedRow i v)) := by
    apply hasSum_single i
    intro k hk
    have hz : enclosing p x j i * G.fixedRow k = 0 := by
      calc
        _ = enclosing p x j i * (enclosing p x j k * G.fixedRow k) := by rw [enclosingFixed G k]
        _ = 0 := by rw [← mul_assoc, enclosingApart G hk.symm, zero_mul]
    exact congrArg (fun Q : Op x.H => Q v) hz
  exact (h.unique hs).trans (congrArg (fun Q : Op x.H => Q v) (enclosingFixed G i))

/-- An ambient table-domain input has the table graph on its fixed projection
and the compressed graph on the original input, with the same value projected back. -/
theorem price (v : x.H.E) (hv : v ∈ G.table.operator.domain) :
    ∃ y, Graph G.table.operator (G.fixed v) y ∧ Graph (spectrum G).operator v (G.fixed y) := by
  obtain ⟨w, hw⟩ := graphExists.mp hv
  have hBound := fixedTableRowBound_of_window G.table (enclosing p x j) G.fixedRow (tableBlock G) (enclosingProjection G)
    (coordinatesData G).rowProjection (enclosingFixed G) (table_reduces G)
    (table_graph G) (floor j)
    (fun i hi => fixedBeforeStart p x (floor j) G.moving i hi)
    (fun i => scale i - 8 * (scale i) ^ (3 / 4 : ℝ)) (fun i => 4 * scale i)
    (show (0 : ℝ) ≤ 8 by norm_num)
    (fun i hi => fixedTable_canonical_window_endpoints (((by decide : 16 ≤ 1024).trans (le_max_left 1024 j)).trans hi))
    (window_enclosing G)
  have hy := fixedTableGraph_of_rowBound G.table G.fixed (enclosing p x j) G.fixedRow (tableBlock G) (enclosingProjection G)
    (enclosingApart G) (enclosingFixed G) (coordinatesData G).rowSum
    (table_reduces G) (table_graph G) (by norm_num) hBound hw
  refine ⟨_, hy, (sumGraph G _ _).2 ?_⟩
  apply ((coordinatesData G).rowSum _).congr_fun
  intro i
  have h₁ := table_reduces G i _ _ hy
  rw [enclosing_apply_fixed G i v] at h₁
  have h₂ := table_graph G i (G.fixedRow i v)
  rw [show enclosing p x j i (G.fixedRow i v) = G.fixedRow i v from
    congrArg (fun Q : Op x.H => Q v) (enclosingFixed G i)] at h₂
  have he : G.fixedRow i * enclosing p x j i = G.fixedRow i := by
    simpa only [star_mul, (enclosingProjection G i).isSelfAdjoint.star_eq,
      (project_row G i).1.star_eq] using
      congrArg star (enclosingFixed G i)
  have hz := congrArg (G.fixedRow i) (graphUnique h₁ h₂)
  change (G.fixedRow i * enclosing p x j i) _ = (G.fixedRow i * tableBlock G i * G.fixedRow i) v at hz
  rw [he] at hz
  exact hz.symm

variable {f : Factors x}

/-- The physical completion fields used by the fixed price assignment. -/
structure Completion (f : Factors x) where
  I₁ : Iso x.H x.H
  I₂ : Iso x.H x.H
  firstProjector : projector I₁ = 1 - G.fixed
  secondProjector : projector I₂ = 1 - pullOp f.binding.symm G.fixed
  binding : ∀ v, f.binding v = f.binding (G.fixed v) + I₂ (I₁.toContinuousLinearMap.adjoint v)
  unmoved : ∀ v, f.occupied (G.fixed v) = G.fixed v ∧ f.finalMap (G.fixed v) = f.stopped (G.fixed v)
  narrow : ∀ q > (0 : ℝ), ∀ᶠ m in atTop,
    ∀ s ∈ Set.Icc (m/2) (2*m), ∀ t ∈ Set.Icc (m/2) (2*m), s ≤ t → ∀ v,
      G.fixed v = v → (spectrum G).P (Set.Icc s t) v = v →
      let u := x.J v
      let a := m^(-q)
      ‖u - x.D.energy.P (Set.Icc (c.mass*(s-a)) (c.mass*(t+a))) u‖ ≤ a * ‖v‖

/-- The frozen body assignment on these rows, using the supplied physical completion. -/
def assignment (K : Completion G f) : Body.Assignment f p where
  first := (floor j)
  large := (by decide : 1 < 1024).trans_le (le_max_left _ _)
  P := aggregate x p (floor j)
  rows copy := ⟨aggregateProjection x p (floor j) copy, aggregateRange x p (floor j) copy⟩
  distinct := aggregateApart x p (floor j) (pairwiseRows p x G.enclosure) (by decide : false ≠ true)
  table := G.table
  spectral I hI copy := aggregate_cuts p x G.enclosure (pairwiseRows p x G.enclosure) copy hI
  moving := G.moving
  reserved := ⟨G.project, G.below⟩
  fixed := G.fixed
  pa := rfl
  compressed := spectrum G
  price := price G
  I₁ := K.I₁
  I₂ := K.I₂
  completion := ⟨K.firstProjector, K.secondProjector, K.binding⟩
  unmoved := K.unmoved
  narrow := K.narrow

/-- All row, cut and maximal graph fields of the frozen compression. -/
def compression (K : Completion G f) :
    Compression (assignment G K) where
  row := row x p (floor j)
  rowProjection := rowProjection x p (floor j)
  rowApart := rowApart x p (floor j) (pairwiseRows p x G.enclosure)
  rowBeforeStart := rowBeforeStart x p (floor j)
  rowRange := rowRange x p (floor j)
  rowSum := rowSum x p (floor j) (pairwiseRows p x G.enclosure)
  rowSpectral _m hi _I hI copy := row_cuts p x G.enclosure hi copy hI
  movingScale := G.scaleCommutes
  fixed := G.fixedRow
  fixed_eq := fun _ => rfl
  fixedProjection := project_row G
  fixedApart := (coordinatesData G).apart
  fixedSum := (coordinatesData G).rowSum
  fixedBelow := (coordinatesData G).rowFixed
  tableBlock := tableBlock G
  tableGraph := table_graph G
  blockSpectrum := blockSpectrum G
  blockSpectral m _ := blockSpectral G m
  sumGraph := sumGraph G

end QG.Scalar.Binding.FixedCompression
