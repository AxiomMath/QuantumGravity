import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionCappedRemoval
import QG.Spectral.SumGraph
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Algebra.Group.Submonoid.Membership

/-! Spectator count on the physical output rows of the weighted removal. -/

noncomputable section
open Filter MeasureTheory Set TopologicalSpace
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.PhysicalCorrectionSpectatorNumber
open ScalarModel Recognition QG.Spectral
open PhysicalCorrectionCappedRemoval

private theorem lp_separable {ι : Type*} [Countable ι] (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, SeparableSpace (E i)] :
    SeparableSpace (lp E 2) := by
  choose D hc hd using fun i => exists_countable_dense (E i)
  let S : Set (lp E 2) := ⋃ i, lp.single 2 i '' D i
  let C := AddSubmonoid.closure S
  have hSc : S.Countable := Set.countable_iUnion fun i => (hc i).image _
  let : Countable S := hSc.to_subtype
  have hCc : (C : Set (lp E 2)).Countable := by
    dsimp [C]
    rw [AddSubmonoid.closure_eq_mrange]
    exact Set.countable_range (FreeAddMonoid.lift ((↑) : S → lp E 2))
  refine ⟨⟨C, hCc, fun f => ?_⟩⟩
  change f ∈ (C.topologicalClosure : Set (lp E 2))
  have hs (i : ι) (a : E i) : lp.single 2 i a ∈ C.topologicalClosure :=
    closure_mono
      (fun _ hx => AddSubmonoid.subset_closure ((subset_iUnion (fun k => lp.single 2 k '' D k) i) hx))
      (mem_closure_image (lp.isometry_single (p := 2) i).continuous.continuousAt (hd i a))
  exact C.isClosed_topologicalClosure.mem_of_tendsto (lp.hasSum_single (by norm_num) f)
    (Eventually.of_forall fun s => AddSubmonoid.sum_mem _ fun i _ => hs i (f i))

private instance fibreSeparability (n : ℕ) : SeparableSpace (RemovalFibre n) := by
  have : SecondCountableTopology (RemovalFibre n) := by
    change SecondCountableTopology (Lp ℂ 2 ((Boson.Removal.dm 1).prod (Boson.Removal.dm n)))
    let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
    let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    let shell (m : ℕ) : MeasurableSpace.CountablyGenerated (Shell m) := BorelSpace.countablyGenerated
    let spins (m : ℕ) : MeasurableSpace.CountablyGenerated (Spins m) := by infer_instance
    let _ : MeasurableSpace.CountablyGenerated (Shell 1) := shell 1
    let _ : MeasurableSpace.CountablyGenerated (Shell n) := shell n
    let _ : MeasurableSpace.CountablyGenerated (Spins 1) := spins 1
    let _ : MeasurableSpace.CountablyGenerated (Spins n) := spins n
    let _ : MeasurableSpace.CountablyGenerated (Boson.Removal.Modes 1 × Boson.Removal.Modes n) := by
      change MeasurableSpace.CountablyGenerated ((Shell 1 × Spins 1) × (Shell n × Spins n))
      infer_instance
    let _ : MeasureTheory.IsSeparable ((Boson.Removal.dm 1).prod (Boson.Removal.dm n)) := by infer_instance
    let _ : SigmaFinite (Boson.Removal.dm 1) := by unfold Boson.Removal.dm; infer_instance
    let _ : SigmaFinite (Boson.Removal.dm n) := by unfold Boson.Removal.dm; infer_instance
    infer_instance
  infer_instance

abbrev outputHilbert : Hilbert := {E := RemovalSpace, separable := lp_separable RemovalFibre }

private theorem number_exists : ∃ S : Spectrum outputHilbert,
    ∀ s : Set ℝ, MeasurableSet s → ∀ (v : RemovalSpace) (n : ℕ),
      S.P s v n = if (n : ℝ) ∈ s then v n else 0 :=
  directSumSpectral (H := outputHilbert) (G := RemovalFibre) (LinearIsometryEquiv.refl ℂ RemovalSpace) (fun n => (n : ℝ))

/-- The count of the spectator alone, with the physical label unchanged. -/
def number : Spectrum outputHilbert := number_exists.choose

theorem number_projection (s : Set ℝ) (hs : MeasurableSet s) (v : RemovalSpace) (n : ℕ) :
    number.P s v n = if (n : ℝ) ∈ s then v n else 0 :=
  number_exists.choose_spec s hs v n

theorem number_nonnegative : number.nonnegative := by
  ext v : 1
  apply lp.ext
  funext n
  rw [number_projection _ measurableSet_Iio]
  simp [not_lt.mpr (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem number_graph {f : ℝ → ℂ} (hf : Measurable f) (v w : RemovalSpace) :
    ScalarModel.Graph (number.mult f) v w ↔ ∀ n, w n = f n • v n :=
  directSumGraph (H := outputHilbert) (S := number) (G := RemovalFibre)
    (U := LinearIsometryEquiv.refl ℂ RemovalSpace) (q := fun n => (n : ℝ)) number_projection hf v w

end QG.Scalar.Geometry.PhysicalCorrectionSpectatorNumber
