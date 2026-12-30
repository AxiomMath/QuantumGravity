import QG.Scalar.Laboratory.Controls.LabOpeningGauge
import QG.Scalar.Laboratory.Controls.LabJointPilots

/-! One full working-plane gauge transports both original pilot meters
and the physical and ordinary retained opening rows. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Witness

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {D : Ordinary A} {L : Pilot ι}

/-- Use a supplied full working-plane gauge for the joint pilot meters on
the original modes and preserve their exact ordinary coherent law. -/
theorem labWorkingGauge_jointPilotMeters (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (A : OscFrame w ι) (L : Pilot ι)
    (J : Unitary x.H x.H) (hJ : LabWorkingGauge A J) :
    ∃ P : LabJointPilotMeters A L, P.coupling = J ∧
      ∀ g : ValidAmp, P.ordinary.law (S.displacement g S.vac) =
        labPilotCoherentLaw (A.q ∘ L) g := by
  obtain ⟨M, hM, hLaw⟩ := labOrdinaryPilotDials_exists a S b hx A L
  have hLines (i : Fin 10) (t : ℝ) (v : x.H.E) :=
    (hJ (L i) t v).1
  exact ⟨⟨M, hM, labDials_carried M hM J hLines, J, carried J M, hLines⟩, rfl, hLaw⟩

/-- A single available physical shear gauge couples the original pilot
meters and supplies full working-line intertwining for the writers. -/
theorem labWorkingGauge_jointPilotMeters_exists [Fintype ι] (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (A : OscFrame w ι) (L : Pilot ι) :
    ∃ P : LabJointPilotMeters A L, LabWorkingGauge A P.coupling ∧
      ∀ g : ValidAmp, P.ordinary.law (S.displacement g S.vac) =
        labPilotCoherentLaw (A.q ∘ L) g := by
  obtain ⟨J, hJ⟩ := labWorkingGauge_exists a S b hx A
  obtain ⟨P, hP, hLaw⟩ := labWorkingGauge_jointPilotMeters a S b hx A L J hJ
  exact ⟨P, hP ▸ hJ, hLaw⟩

/-- For a comparator built on the supplied ordinary meter, this same
gauge carries all retained rows and their reverse adjoints. -/
theorem labWorkingGauge_jointPilotRows [Fintype ι] (P : LabJointPilotMeters A L)
    (hJ : LabWorkingGauge A P.coupling)
    {o : Opening A} {n : ℕ} {S t : ℝ} {tag : ℤ}
    (E : Compared D o P.physical n S tag t) (hE : E.meter = P.ordinary)
    (l : ScalarModel.Lab.Letter) (f : Flag) :
    carry P.coupling (E.row l f) = branch o l f ∧
      carry P.coupling (E.row l f).adjoint = (branch o l f).adjoint := by
  have hMeter : Transported E.meter P.physical.joint P.coupling := hE ▸ P.transport
  exact ⟨labWorkingGauge_compared_rows hJ E hMeter l f,
    labWorkingGauge_compared_adjoint_rows hJ E hMeter l f⟩

end QG.Scalar.Laboratory
