import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLift

/-! The canonical input packet labels are complex-scalable and total in their tested closure. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Canonical.ReleasedColumn
open scoped Classical

namespace QG.Scalar.Barriers.ApertureCoherentLift

open private packet_memLp from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLift

variable {F : Barrier} {E : QG.Canonical.Aperture.Family F} {l : Tag} {D : Set ℝ}
  (H : Harmonics)

/-- The one-particle input associated to a canonical packet. -/
def incidentLabel (p : ModeIndex × Wave) : Tested H l E D :=
  if hp : p ∈ incidentPackets l E D then column (incidentPoint H) ⟨p, hp⟩ else 0

theorem incidentLabel_eq (p : Packet E l D) :
    incidentLabel (E := E) (l := l) (D := D) H p.val = column (incidentPoint H) p := by
  unfold incidentLabel
  rw [dite_eq_left p.property]

theorem incidentLabel_total : Total (fun p : Packet E l D => incidentLabel (E := E) (l := l) (D := D) H p.val) := by
  have he : (fun p : Packet E l D => incidentLabel (E := E) (l := l) (D := D) H p.val) = column (incidentPoint H) :=
    funext (incidentLabel_eq H)
  rw [he]
  exact column_total _

theorem incidentLabel_saturation (z : ℂ) (p : Packet E l D) :
    ∃ q : Packet E l D, incidentLabel (E := E) (l := l) (D := D) H q.val = z • incidentLabel (E := E) (l := l) (D := D) H p.val := by
  have hsub : tsupport (z • p.val.2) ⊆ tsupport p.val.2 :=
    tsupport_smul_subset_right (fun _ => z) p.val.2
  have hpos : positiveBand (z • p.val.2) :=
    ⟨fun n => (p.property.2.1.1 n).const_smul z, p.property.2.1.2.1.smul_left,
      hsub.trans p.property.2.1.2.2⟩
  let q : Packet E l D := ⟨(p.val.1, z • p.val.2), p.property.1, hpos, hsub.trans p.property.2.2⟩
  refine ⟨q, ?_⟩
  calc
    incidentLabel (E := E) (l := l) (D := D) H q.val = column (incidentPoint H) q := incidentLabel_eq H q
    _ = z • column (incidentPoint H) p := by
      apply Subtype.ext
      change incidentPoint H q = z • incidentPoint H p
      apply Subtype.ext
      change ampLp (mode H p.val.1 (z • p.val.2)) = z • ampLp (mode H p.val.1 p.val.2)
      have hm : mode H p.val.1 (z • p.val.2) = z • mode H p.val.1 p.val.2 := by
        funext k i
        unfold mode
        change (z * p.val.2 ‖k‖) * _ / _ = z * (p.val.2 ‖k‖ * _ / _)
        ring
      exact (congrArg ampLp hm).trans (ampLp_smul z (aperture_mode_valid H p.val.1 (packet_memLp p)))
    _ = z • incidentLabel (E := E) (l := l) (D := D) H p.val := congrArg (z • ·) (incidentLabel_eq H p).symm

end QG.Scalar.Barriers.ApertureCoherentLift
