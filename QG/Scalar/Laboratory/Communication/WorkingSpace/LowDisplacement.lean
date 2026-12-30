import QG.Scalar.Laboratory.Communication.WorkingSpace.LowCommutant
import QG.Scalar.Fields.Operators.MixedShift

/-! Physical displacements of low amplitudes commute with the exterior
in the ordinary coordinates of the band reader. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.InstalledSupply
open private low_line_commutes from QG.Scalar.Laboratory.Communication.WorkingSpace.LowCommutant
open private corrected_vanish from QG.Scalar.Fields.Operators.MixedShift
open private ampLp_finite_sum from QG.Scalar.Fields.Operators.ShiftPlane

/-- A physical displacement of a low-supported amplitude, pulled back by
the installed identification, commutes with every exterior displacement. -/
theorem low_displacement_bandCommutes {c : Constants} {x : Realized c}
    (σ : Shear c) (S : Sectors x.H) (β : WhiteBasis) (hx : x.θ.boundary = σ.boundary S β)
    (w : Field x) {g : Amp} (hg : Amplitude g)
    (hgLow : ∀ᵐ k ∂volume, k ∉ lowRegion x → g k = 0) :
    BandCommutes S (lowRegion x) (pullOp x.J (unitaryOp (w.W g))) := by
  intro f hf hfHigh v
  have hComm := low_line_commutes σ S β hx w hf hg hfHigh hgLow 1
  rw [one_smul] at hComm
  apply x.J.injective
  change x.J (x.J.symm (w.W g (x.J (S.displacement f v)))) =
    x.J (S.displacement f (x.J.symm (w.W g (x.J v))))
  simp only [x.J.apply_symm_apply, ← Fields.high_field_action σ S β hx w hf hfHigh]
  exact DFunLike.congr_fun hComm.symm.eq (x.J v)

/-- Every real combination of the installed working momenta gives a
physical displacement whose pullback commutes with the exterior. -/
theorem installed_working_displacement_bandCommutes {c : Constants} {x : Realized c}
    {w : Field x} {ι : Type} [Fintype ι] {A : OscFrame w ι} {j m order : ℕ} {ε : ℝ}
    {U : Canonical.Timing.StockBand A j ε} {F : Canonical.Spares.Frame U.D m}
    (σ : Shear c) (S : Sectors x.H) (β : WhiteBasis) (hx : x.θ.boundary = σ.boundary S β)
    (P : Frame U F order) (r : ι → ℝ) :
    BandCommutes S (lowRegion x) (pullOp x.J (unitaryOp (w.W (∑ i, r i • P.p (.inl i))))) := by
  have hAmp (i : ι) : Amplitude (r i • P.p (.inl i)) :=
    Fields.line_valid (P.skew.1 (.inl (.inl i))).2 (r i)
  have hAxis (i : ι) : ∀ᵐ k ∂volume, lowEdge x ≤ c.length * ‖k‖ → P.p (.inl i) k = 0 :=
    corrected_vanish P.cutoff.2.2.2 P.corrected _ (Or.inr ⟨.inl (.inl i), rfl⟩)
  apply low_displacement_bandCommutes σ S β hx w (ampLp_finite_sum Finset.univ _ hAmp).1
  filter_upwards [ae_all_iff.mpr hAxis] with k hk hOut
  change c.length * ‖k‖ < lowEdge x → False at hOut
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    change r i • P.p (.inl i) k = 0
    rw [hk i (not_lt.mp hOut), smul_zero]

end QG.Scalar.Measurements.Laboratory
