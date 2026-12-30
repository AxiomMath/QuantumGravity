import QG.Scalar.Laboratory.Communication.Apertures.BandVacuum
import QG.Scalar.Laboratory.Communication.WorkingSpace.BlockUnits
import QG.Scalar.Fields.Operators.Ladders
import QG.Scalar.Laboratory.Controls.LabCloseColumns

/-! Apply the ordinary high-packet read to the installed mixed frame,
retaining its exact low matrix unit. -/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Canonical.InstalledSupply Canonical.Timing
open OccupationSeries (matrixUnit)
open private Fields.packet_shift from QG.Scalar.Fields.Operators.MixedShift
open private QG.Scalar.Laboratory.labPacket_memLp from QG.Scalar.Laboratory.Controls.LabCloseColumns

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {j m order : ℕ} {ε : ℝ} {U : Canonical.Timing.StockBand A j ε}
  {F : Canonical.Spares.Frame U.D m}

/-- The physical position packet times any carrier vector belongs to the
same Lebesgue frame space used by the band read. -/
theorem packet_vector_memLp {H : Hilbert} (E : Envelopes) (j : ℕ) (v : H.E) :
    MemLp (fun X => packet E j X • v) 2 volume :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight v).comp_memLp' (QG.Scalar.Laboratory.labPacket_memLp E j)

/-- The mixed occupation column is the actual low matrix unit applied
after the ordinary high-packet read and the installed shear. -/
theorem BandReader.installed_matrixUnit_vacuum {S : Sectors x.H} {T : x.H.E →L[ℂ] FrameSpace x.H}
    (hT : BandReader x S j T) (P : Frame U F order)
    (σ : Shear c) (β : WhiteBasis) (hx : x.θ.boundary = σ.boundary S β)
    (hJ : x.J S.vac = x.o) (D : Columns x.H (Low ι m U.r → ℕ))
    (hD : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.Φ (Sum.elim P.q (modeQ ∘ P.clock) i)) (w.Φ (Sum.elim P.p (modeP ∘ P.clock) i)) i)
    (b : Low ι m U.r → ℕ) (a : Occupations ι m U.r) :
    matrixUnit P.toColumns (Sum.elim b (fun _ => 1)) a x.o =
      if a ∘ Sum.inr = 0 then matrixUnit D b (a ∘ Sum.inl)
        (x.J (T.adjoint ((packet_vector_memLp U.E j S.vac).toLp _))) else 0 := by
  let _ : Finite Preset := Fields.preset_finite
  let _ : Fintype (Clock U.r) := Fintype.ofFinite _
  let e := packetAmp c U.E j
  have hShift := Fields.packet_shift e (fun i => (P.packets i).1)
    (fun i => (P.packets i).2.1) P.distinctPackets
  obtain ⟨B, hB⟩ := Fields.ordinary_ladders σ S β hx w hShift
  have hQ (i : Fin 40) : Stone (w.freeΦ (modeQ (e i)))
      (fun t => S.displacement (t • modeQ (e i))) :=
    Fields.field_ordinary x σ S β hx w (hShift.1 i).1
  have hP (i : Fin 40) : Stone (w.freeΦ (modeP (e i)))
      (fun t => S.displacement (t • modeP (e i))) :=
    Fields.field_ordinary x σ S β hx w (hShift.1 i).2
  have hHigh := hT.packet_matrixUnit_vacuum (w := w) U.E P.packets P.distinctPackets
    B hQ hP hB (packet_vector_memLp U.E j S.vac) (a ∘ Sum.inr)
  have ha : Sum.elim (a ∘ Sum.inl) (a ∘ Sum.inr) = a := by
    funext i
    cases i <;> rfl
  have hBlock := block_matrixUnit P.toColumns D B (LinearIsometryEquiv.refl ℂ x.H.E) x.J.symm
    P.physicalLow hD P.ordinaryHigh hB b (a ∘ Sum.inl) (fun _ => 1) (a ∘ Sum.inr)
  rw [ha] at hBlock
  rw [hBlock]
  change matrixUnit D b (a ∘ Sum.inl)
      (x.J (matrixUnit B (fun _ => 1) (a ∘ Sum.inr) (x.J.symm x.o))) = _
  rw [← hJ, x.J.symm_apply_apply, hHigh]
  split_ifs
  · rfl
  · simp only [map_zero]

end QG.Scalar.Measurements.Laboratory
