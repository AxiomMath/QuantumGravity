import QG.Scalar.Scattering.DatedPackets.DatedFlightMark
import QG.Scalar.Scattering.DatedPackets.DatedFlightMask
import QG.Scalar.Scattering.Products.OrderedIncident

/-! Low frequencies of both incident labels of the ordered recursion. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {A : Shear c}
    {n : ℕ} {j : Fin n → MarkKind}

private theorem datedFlight_single_band (p : Packets x) {R : ℝ} {g : Amp}
    (hg : Amplitude g) (hs : inBand 0 R g) :
    boundedEnergy x (c.hbar * R) (p.single g) := by
  obtain ⟨hd,_,he⟩ := datedFlight_single_mask p R hg
  refine he.trans ((single_eq_iff p hd hg).mpr ?_)
  filter_upwards [hs] with k hk
  by_cases h : ‖k‖ ≤ R
  · exact ite_eq_left h
  · exact (ite_eq_right h).trans (hk (fun h' => h h'.2)).symm

/-- Both occurrences of the physical incident label stay on the
original energy ball, uniformly in the date and the mark. -/
theorem datedFlight_inputs (z : Residues p f w) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (j : MarkKind) (t : ℝ) {R : ℝ} {g : Amp}
    (hg : Amplitude g) (hs : inBand 0 R g) :
    let u := freeFlight t (z.undo j g)
    boundedEnergy x (c.hbar * R) (p.single u) ∧
      boundedEnergy x (c.hbar * R) (markComplex j (orderedShift S) u) := by
  intro u
  have hu := incident_valid z j t hg
  have hb := incident_inBand z j t hg hs
  obtain ⟨hd,he⟩ := datedFlight_mark p S hF j hu
  refine ⟨datedFlight_single_band p hu hb, ?_⟩
  rw [show markComplex j (orderedShift S) u = _ from he]
  apply datedFlight_single_band p hd
  filter_upwards [hb] with k hk hout
  funext i
  simp only [hk hout, Pi.zero_apply, mul_zero]

end QG.Scalar.Scattering
