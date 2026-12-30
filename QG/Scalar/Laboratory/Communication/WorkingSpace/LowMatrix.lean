import QG.Scalar.Laboratory.Communication.WorkingSpace.LowCommutant
import QG.Scalar.Fields.Operators.MixedLadders

/-! The corrected working, spare and clock axes of an installed frame give
ordinary-coordinate matrix units commuting with the exterior band. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.InstalledSupply OccupationSeries
open private corrected_vanish from QG.Scalar.Fields.Operators.MixedShift

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {j m order : ℕ} {ε : ℝ} {U : Canonical.Timing.StockBand A j ε}
  {F : Canonical.Spares.Frame U.D m}
  (σ : Shear c) (S : Sectors x.H) (β : WhiteBasis) (hx : x.θ.boundary = σ.boundary S β)
  (P : Frame U F order)

include hx

/-- Every full decomposition of the installed physical low axes yields
matrix units whose pullbacks commute with all exterior displacements. -/
theorem installed_low_matrixUnit_bandCommutes (D : Columns x.H (Low ι m U.r → ℕ))
    (hD : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.Φ (Sum.elim P.q (modeQ ∘ P.clock) i)) (w.Φ (Sum.elim P.p (modeP ∘ P.clock) i)) i)
    (b a : Low ι m U.r → ℕ) : BandCommutes S (lowRegion x) (pullOp x.J (matrixUnit D b a)) := by
  let _ : Finite Canonical.Timing.Preset := Fields.preset_finite
  let _ : Fintype (Clock U.r) := Fintype.ofFinite _
  have hLow (f : Amp) (hf : f ∈ Set.range (Sum.elim P.q (modeQ ∘ P.clock)) ∪
      Set.range (Sum.elim P.p (modeP ∘ P.clock))) :
      ∀ᵐ k ∂volume, k ∉ lowRegion x → f k = 0 :=
    (corrected_vanish P.cutoff.2.2.2 P.corrected f hf).mono fun k hk h => hk (not_lt.mp h)
  exact low_matrixUnit_bandCommutes σ S β hx w P.skew
    (fun i => hLow _ (Or.inl ⟨i, rfl⟩)) (fun i => hLow _ (Or.inr ⟨i, rfl⟩)) D hD b a

/-- One full decomposition carries the installed physical low ladders
and gives commuting pullbacks for every pair of low occupations. -/
theorem installed_low_matrixUnits_exists :
    ∃ D : Columns x.H (Low ι m U.r → ℕ),
      (∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E)
        (w.Φ (Sum.elim P.q (modeQ ∘ P.clock) i)) (w.Φ (Sum.elim P.p (modeP ∘ P.clock) i)) i) ∧
      ∀ b a, BandCommutes S (lowRegion x) (pullOp x.J (matrixUnit D b a)) := by
  let _ : Finite Canonical.Timing.Preset := Fields.preset_finite
  let _ : Fintype (Clock U.r) := Fintype.ofFinite _
  obtain ⟨D, hD⟩ := Fields.physical_ladders σ S β hx w P.skew
  exact ⟨D, hD, installed_low_matrixUnit_bandCommutes σ S β hx P D hD⟩

end QG.Scalar.Measurements.Laboratory
