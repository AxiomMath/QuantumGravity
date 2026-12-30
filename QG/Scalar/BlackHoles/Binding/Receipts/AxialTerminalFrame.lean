import QG.Canonical.BlackHoles.Capture
import QG.Scalar.Fields.Operators.Ladders
import QG.Boson.LegActions

/-! Positive physical dilation preserves the five terminal canonical pairs.
The physical field's regular Weyl representation supplies their actual
number columns, with its full multiplicity. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson

namespace QG.Scalar.Binding.AxialTerminalFrame

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {L : QG.Canonical.BH.Strip B} {i : Bool} {R κ : ℝ}

/-- Dilation of canonical wave quadratures uses the original Fourier
Lebesgue pairing and preserves the exact skew constant. -/
theorem canonical_dilate {a : Frame5} (ha : canonical a) {d : ℝ} (hd : 0 < d) :
    canonical (fun j p => dilate d (a j p)) := by
  refine ⟨fun j => ⟨dilate_valid hd (ha.1 j).1, dilate_valid hd (ha.1 j).2⟩, ?_⟩
  intro j k
  simpa only [dilate_pair hd] using ha.2 j k

/-- On the installed Fock and shear boundary, the actual terminal odd
axes at any positive radius generate a physical oscillator frame. -/
theorem exists_frame (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (hR : 0 < R)
    (h : canonical (QG.Canonical.BH.oddAxes L i true κ)) :
    ∃ T : OscFrame w (Fin 5), ∀ j,
      T.q j = dilate (length c R) (QG.Canonical.BH.oddAxes L i true κ j false) ∧
      T.p j = dilate (length c R) (QG.Canonical.BH.oddAxes L i true κ j true) := by
  have hd : 0 < length c R :=
    mul_pos hR (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum))
  obtain ⟨T, hq, hp⟩ := Fields.oscillatorFrame a S b hx w (canonical_dilate h hd)
  exact ⟨T, fun j => ⟨congrFun hq j, congrFun hp j⟩⟩

end QG.Scalar.Binding.AxialTerminalFrame
