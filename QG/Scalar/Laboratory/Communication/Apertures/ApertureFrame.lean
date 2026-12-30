import QG.Scalar.Laboratory.Communication.Apertures.CoherentMeter
import QG.Scalar.Fields.Operators.Ladders
import QG.Scalar.Fields.Operators.MixedShift
import QG.Scalar.Laboratory.Controls.LabApertureProjection

/-! The measured aperture on the installed field uses the same normalized
amplitudes as the finite Fock projection. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.ApertureFrame

open ScalarModel ScalarModel.Lab Boson Canonical.InstalledSupply
open private pairAmp_modes from QG.Scalar.Fields.Operators.MixedShift

variable {c : Constants} {x : Realized c} (w : Field x)

/-- Prescribed resolved modes determine an aperture with their physical
quadratures, their exact finite Fock projection and a coherent meter. -/
theorem exists_aperture_of_modes (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (P : DS.Modes) {j : ℕ} {R : ℝ}
    (hR : 1 ≤ R) (tag : Fin P.d → Option (Fin 40)) (hTag : Function.Surjective tag)
    (hSlot : ∀ i, resolvedSlot c j R (P.b i) (tag i)) :
    ∃ Z : Aperture w j P.d,
      Z.f = P.b ∧ Z.tag = tag ∧ Z.R = R ∧ Z.P = QG.Scalar.Laboratory.labApertureProjection x P := by
  have hShift : Shift (modeQ ∘ P.b) (modeP ∘ P.b) := by
    refine ⟨fun i => ⟨amplitude_smul _ (P.valid i), amplitude_smul _ (P.valid i)⟩, ?_⟩
    intro i k
    simp only [Function.comp_apply]
    obtain ⟨hqq, hpp, hqp⟩ := pairAmp_modes (P.b i) (P.b k)
    rw [hqq, hpp, hqp, P.ortho]
    split_ifs <;> norm_num [Complex.div_im]
  obtain ⟨A, hq, hp⟩ := Fields.oscillatorFrame a S b hx w hShift
  obtain ⟨M, hM⟩ := CoherentMeter.exists_coherentMeter A
  refine ⟨{
    f := P.b
    tag := tag
    all := hTag
    R := R
    finite := ⟨hR, hSlot⟩
    basis := P.ortho
    P := QG.Scalar.Laboratory.labApertureProjection x P
    finitePlane := QG.Scalar.Laboratory.labApertureProjection_partialFock x P
    modes := A
    axes := fun i => ⟨congrFun hq i, (congrFun hp i).trans ?_⟩
    POVM := M
    measured := hM }, rfl, rfl, rfl, rfl⟩
  rw [Function.comp_apply, modeP, ← Complex.ofReal_inv, ← Complex.ofReal_neg,
    Complex.coe_smul]

end QG.Scalar.Measurements.Laboratory.ApertureFrame
