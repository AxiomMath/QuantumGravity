import QG.Scalar.Laboratory.Communication.WorkingSpace.LowCommutant
import QG.Scalar.Laboratory.Communication.Apertures.BandReader
import QG.Scalar.Laboratory.Communication.Offers.DatedRows
import QG.Scalar.Laboratory.Communication.WorkingSpace.WriterGraph
import QG.Scalar.Laboratory.Controls.LabOpeningLocality

/-! Opening rows on low-supported working axes, and their adjoints,
commute with the exterior in ordinary coordinates. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Canonical.InstalledSupply
open ScalarModel.Lab (Pilot Dials)
open private low_line_commutes from QG.Scalar.Laboratory.Communication.WorkingSpace.LowCommutant
open private labGraph_map from QG.Scalar.Laboratory.Controls.LabOrdinarySpectator
open private labOpeningAngle_trig_boundedBorel from QG.Scalar.Laboratory.Controls.LabOpeningAngleOperators

private theorem lowRows_pullOp_adjoint {H : Hilbert} (J : Unitary H H) (B : Op H) :
    pullOp J B.adjoint = (pullOp J B).adjoint := by
  have h (C : Op H) : pullOp J C = carry J.symm C := by
    apply ContinuousLinearMap.ext
    intro u
    change J.symm (C (J u)) = _
    rw [carryApply, LinearIsometryEquiv.symm_symm]
  rw [h, h, carryAdj]

private theorem opening_writer_commutes {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] (A' : OscFrame w ι) (W : Op x.H)
    (hW : WriterGraph.Supported A'.toColumns W) (J : Unitary x.H x.H)
    (hq : ∀ i (t : ℝ), Commute (unitaryOp J) (unitaryOp (w.W (t • A'.q i))))
    (hp : ∀ i (t : ℝ), Commute (unitaryOp J) (unitaryOp (w.W (t • A'.p i)))) :
    Commute (unitaryOp J) W := by
  have hD (i : ι) :
      ladderAt A'.toColumns J (w.Φ (A'.q i)) (w.Φ (A'.p i)) i := by
    intro a u
    exact ⟨labGraph_map (w.physical _ (A'.skew.1 i).1) (unitaryOp J) (hq i) (A'.numbers i a u).1,
      labGraph_map (w.physical _ (A'.skew.1 i).2) (unitaryOp J) (hp i) (A'.numbers i a u).2⟩
  obtain ⟨V, hV⟩ := QG.Scalar.Laboratory.labColumns_intertwine_of_ladders A'.toColumns A'.toColumns J A'.numbers hD
  obtain ⟨_, _, hAction⟩ := hW
  apply onTotal (QG.Scalar.Laboratory.labColumnTotal A'.toColumns)
  rintro ⟨a, u⟩
  change J (W (A'.V a u)) = W (J (A'.V a u))
  rw [hAction, hV, hV, hAction]

/-- Every row of the opening meter and writer and its adjoint commute, after
pullback, with all exterior ordinary displacements. The statement covers
the zero, acceptance, and rejection rows at every tag and scale. -/
theorem MeterWriter.rows_bandCommutes {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] (σ : Shear c) (S : Sectors x.H) (β : WhiteBasis)
    (hx : x.θ.boundary = σ.boundary S β) (A' : OscFrame w ι)
    (hq : ∀ i, ∀ᵐ k ∂volume, k ∉ lowRegion x → A'.q i k = 0)
    (hp : ∀ i, ∀ᵐ k ∂volume, k ∉ lowRegion x → A'.p i k = 0)
    {pilot : Pilot ι} (M : Dials A' pilot) (W : Iso x.H x.H)
    (hW : WriterGraph.Supported A'.toColumns W.toContinuousLinearMap)
    (tag : ℤ) (n : ℕ) (scale : ℝ) {R : Op x.H}
    (hR : R ∈ (MeterWriter.mk M.joint tag W).rows n scale) :
    BandCommutes S (lowRegion x) (pullOp x.J R) ∧
      BandCommutes S (lowRegion x) (pullOp x.J R.adjoint) := by
  have hPull : BandCommutes S (lowRegion x) (pullOp x.J R) := by
    intro f hf hfHigh v
    have hqComm (i : ι) (t : ℝ) : Commute (unitaryOp (w.W f)) (unitaryOp (w.W (t • A'.q i))) :=
      low_line_commutes σ S β hx w hf (A'.skew.1 i).1 hfHigh (hq i) t
    have hpComm (i : ι) (t : ℝ) : Commute (unitaryOp (w.W f)) (unitaryOp (w.W (t • A'.p i))) :=
      low_line_commutes σ S β hx w hf (A'.skew.1 i).2 hfHigh (hp i) t
    have hB : Commute (unitaryOp (w.W f)) R := by
      rcases hR with rfl | ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
      · exact Commute.zero_right _
      · have hWrite := opening_writer_commutes A' W.toContinuousLinearMap hW (w.W f) hqComm hpComm
        have hSin := QG.Scalar.Laboratory.labDials_bounded_commutes M (unitaryOp (w.W f)) (fun i => hqComm (pilot i))
          (labOpeningAngle_trig_boundedBorel n scale tag t Real.sin Real.continuous_sin Real.abs_sin_le_one)
        exact hWrite.mul_right hSin
      · exact QG.Scalar.Laboratory.labDials_bounded_commutes M (unitaryOp (w.W f)) (fun i => hqComm (pilot i))
          (labOpeningAngle_trig_boundedBorel n scale tag t Real.cos Real.continuous_cos Real.abs_cos_le_one)
    apply x.J.injective
    change x.J (x.J.symm (R (x.J (S.displacement f v)))) =
      x.J (S.displacement f (x.J.symm (R (x.J v))))
    simp only [x.J.apply_symm_apply, ← Fields.high_field_action σ S β hx w hf hfHigh]
    exact DFunLike.congr_fun hB.symm.eq (x.J v)
  refine ⟨hPull, ?_⟩
  rw [lowRows_pullOp_adjoint]
  exact hPull.adjoint

end QG.Scalar.Measurements.Laboratory
