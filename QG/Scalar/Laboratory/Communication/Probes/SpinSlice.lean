import QG.Boson.Removal.Cost
import QG.Boson.Removal.Pair.Lift

/-! Insert the two prescribed spins into the product of the two
physical momentum measures. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Boson.Removal

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096


variable {d e : ℕ}

def spinSlice (s : Spins d) : Set (Modes d) := Prod.snd ⁻¹' {s}

def spinInclude (s : Spins d) (t : Spins e) (q : Shell d × Shell e) : Modes d × Modes e :=
  ((q.1,s), (q.2,t))

theorem spinSlice_measurable (s : Spins d) : MeasurableSet (spinSlice s) := by
  exact measurable_snd (measurableSet_singleton s)

theorem spinInclude_embedding (s : Spins d) (t : Spins e) :
    MeasurableEmbedding (spinInclude s t) := by
  exact ((MeasurableEquiv.refl (Shell d)).measurableEmbedding.prodMk_right s).prodMap
    ((MeasurableEquiv.refl (Shell e)).measurableEmbedding.prodMk_right t)

theorem spinSlice_measure (s : Spins d) :
    (dm d).restrict (spinSlice s) =
      Measure.map (fun q : Shell d => (q,s)) volume := by
  have hs : spinSlice s = Set.univ ×ˢ {s} := by
    ext x
    simp [spinSlice]
  rw [hs, dm, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_singleton,
    Measure.count_singleton, one_smul, Measure.prod_dirac]

theorem spinInclude_measure (s : Spins d) (t : Spins e) :
    ((dm d).prod (dm e)).restrict (spinSlice s ×ˢ spinSlice t) =
      Measure.map (spinInclude s t) volume := by
  rw [← Measure.prod_restrict, spinSlice_measure, spinSlice_measure, Measure.volume_eq_prod]
  exact Measure.map_prod_map volume volume measurable_prodMk_right measurable_prodMk_right

end QG.Scalar.Measurements.Laboratory
