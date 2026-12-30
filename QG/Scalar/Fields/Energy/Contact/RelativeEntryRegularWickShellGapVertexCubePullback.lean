import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCube
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Boundary-null changes on a cubical shell survive the physical pair and
spectator pullbacks. -/

noncomputable section

open Set Filter MeasureTheory MeasureTheory.Measure

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

set_option maxHeartbeats 1000000

/-- A physical Cartesian face has zero three-dimensional Lebesgue measure. -/
theorem wickVertexCube_coordinate_ae_ne (a : Axis) (c : ℝ) :
    ∀ᵐ k ∂(volume : Measure Space3), k a ≠ c := by
  exact (PiLp.volume_preserving_ofLp Axis).quasiMeasurePreserving.ae
    (Measure.ae_eval_ne (fun _ : Axis => (volume : Measure ℝ)) a c)

/-- The half-open mode restriction and the closed-cube coefficient chart use
the same Lebesgue representative up to faces. -/
theorem wickVertexHalfOpenCube_ae_closed (t : ℝ) (i : Axis → ℤ) :
    ∀ᵐ k ∂(volume : Measure Space3),
      k ∈ wickVertexHalfOpenCube t i ↔ k ∈ wickVertexClosedCube t i := by
  have hn := ae_all_iff.mpr (fun a : Axis => wickVertexCube_coordinate_ae_ne a (t * (i a + 1)))
  filter_upwards [hn] with k hk
  exact ⟨fun h a => ⟨(h a).1, (h a).2.le⟩,
    fun h a => ⟨(h a).1, (h a).2.lt_of_ne (hk a)⟩⟩

private theorem wickVertexModeMomentum_quasiMeasurePreserving {n : ℕ} (j : Fin n) :
    QuasiMeasurePreserving (fun x : Modes n => x.1 j) (dm n) volume := by
  exact (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n => (volume : Measure Space3)) j).comp quasiMeasurePreserving_fst

/-- For fixed occupation the exceptional sets in individual momentum modes
remain null under the occupation measure, with every spin retained. -/
theorem wickVertexCube_occupation_ae {E : Space3 → Prop}
    (hE : ∀ᵐ k ∂(volume : Measure Space3), E k) (n : ℕ) :
    ∀ᵐ x ∂dm n, ∀ j, E (x.1 j) :=
  ae_all_iff.mpr fun j => (wickVertexModeMomentum_quasiMeasurePreserving j).ae hE

/-- The two created momenta and the annihilated momentum in the actual
Cartesian contact chart. The latter is the total momentum variable of the
removed pair. -/
def wickVertexContactMomenta {m : ℕ} (p : RegularWickShellCoordinates m) : WickVertexMomenta :=
  ((regularPairChart p.2).1 0, (regularPairChart p.2).1 1, p.2.1)

theorem wickVertexContactMomenta_plane {m : ℕ} (p : RegularWickShellCoordinates m) :
    wickVertexContactMomenta p =
      wickVertexPlane ((regularPairChart p.2).1 0, (regularPairChart p.2).1 1) := by
  change (_, _, p.2.1) = (_, _, (regularPairChart p.2).1 0 + (regularPairChart p.2).1 1)
  rw [regularPairChart_total]

/-- A one-leg a.e. identity can be applied simultaneously at both removed
momenta and at their sum under the actual occupation contact measure.
In particular an outgoing face never creates a spurious boundary row. -/
theorem wickVertexCube_contact_ae {E : Space3 → Prop}
    (hE : ∀ᵐ k ∂(volume : Measure Space3), E k) (m : ℕ) :
    ∀ᵐ p ∂relativeEntry_wickShellMeasure m, ∀ j, E (wickVertexMomenta (wickVertexContactMomenta p) j) := by
  have hS : QuasiMeasurePreserving (fun p : RegularWickShellCoordinates m => p.2)
      (relativeEntry_wickShellMeasure m) (volume.prod regularPairFibreMeasure) :=
    quasiMeasurePreserving_snd
  have hR : QuasiMeasurePreserving (fun p : RegularWickShellCoordinates m => regularPairChart p.2)
      (relativeEntry_wickShellMeasure m) (dm 2) :=
    regularPairChart_preserving.quasiMeasurePreserving.comp hS
  have hP : QuasiMeasurePreserving (fun p : RegularWickShellCoordinates m => p.2.1)
      (relativeEntry_wickShellMeasure m) volume :=
    quasiMeasurePreserving_fst.comp hS
  filter_upwards [hR.ae (wickVertexCube_occupation_ae hE 2), hP.ae hE] with p hp htotal
  intro j
  fin_cases j
  · exact hp 0
  · exact hp 1
  · exact htotal

end QG.Scalar.Fields
