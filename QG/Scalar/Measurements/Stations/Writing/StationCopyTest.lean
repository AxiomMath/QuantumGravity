import QG.Scalar.Laboratory.Dials.DialOrderedSector
import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Measurements.Stations.Writing.StationWeylCost

noncomputable section

open QG.ScalarModel QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private dialScreen_valid dialScreen_rep from QG.Scalar.Laboratory.Dials.DialOrderedSector

set_option autoImplicit false

/-- Pull a finite Weyl test back through a screen isometry and retain its
orthogonal residual, with the original bound on the pulled-back test. -/
theorem stationCopyTest (E : QG.Scalar.Laboratory.dialScreen →ₗᵢ[ℂ] QG.Scalar.Laboratory.dialScreen)
    {ι : Type} [Fintype ι] {f : ι → Amp} {R : ℝ} (hf : StationWeylTest f R) :
    ∃ (g : ι → Amp) (hg : StationWeylTest g R) (r : ι → QG.Scalar.Laboratory.dialScreen),
      (∀ i, (Geometry.amplitudePoint (hf.2.1 i) : QG.Scalar.Laboratory.dialScreen) =
        r i + E (Geometry.amplitudePoint (hg.2.1 i))) ∧
      ∀ i u, ⟪r i, E u⟫_ℂ = 0 := by
  let _ : CompleteSpace QG.Scalar.Laboratory.dialScreen :=
    (show IsClosed (QG.Scalar.Laboratory.dialScreen : Set RealFrameAmbient) from Fields.screen_closed).completeSpace_coe
  let T := E.toContinuousLinearMap
  let a (i : ι) : QG.Scalar.Laboratory.dialScreen := Geometry.amplitudePoint (hf.2.1 i)
  let b (i : ι) := T.adjoint (a i)
  let g (i : ι) := frameRep (b i : RealFrameAmbient)
  have hg (i : ι) : Amplitude (g i) := dialScreen_valid (b i)
  have hgPoint (i : ι) : (Geometry.amplitudePoint (hg i) : QG.Scalar.Laboratory.dialScreen) = b i :=
    Subtype.ext (dialScreen_rep (b i))
  have hTest : StationWeylTest g R := by
    refine ⟨hf.1, hg, ?_⟩
    intro w hw
    let v : QG.Scalar.Laboratory.dialScreen := Geometry.amplitudePoint hw
    let k := frameRep (E v : RealFrameAmbient)
    have hk : Amplitude k := dialScreen_valid (E v)
    have hkPoint : (Geometry.amplitudePoint hk : QG.Scalar.Laboratory.dialScreen) = E v :=
      Subtype.ext (dialScreen_rep (E v))
    have hPair (i : ι) : pairAmp (g i) w = pairAmp (f i) k := calc
      pairAmp (g i) w = ⟪(Geometry.amplitudePoint (hg i) : QG.Scalar.Laboratory.dialScreen), v⟫_ℂ :=
        (Geometry.amplitudePoint_inner (hg i) hw).symm
      _ = ⟪b i, v⟫_ℂ :=
        congrArg (fun z : QG.Scalar.Laboratory.dialScreen => ⟪z, v⟫_ℂ) (hgPoint i)
      _ = ⟪a i, E v⟫_ℂ := T.adjoint_inner_left v (a i)
      _ = ⟪a i, (Geometry.amplitudePoint hk : QG.Scalar.Laboratory.dialScreen)⟫_ℂ := by rw [hkPoint]
      _ = pairAmp (f i) k := Geometry.amplitudePoint_inner (hf.2.1 i) hk
    have hNorm : normAmp k = normAmp w := calc
      normAmp k = ‖ampLp k‖ := (ampLp_norm hk).symm
      _ = ‖E v‖ := congrArg norm (dialScreen_rep (E v))
      _ = ‖v‖ := E.norm_map v
      _ = normAmp w := ampLp_norm hw
    simp only [hPair]
    simpa only [hNorm] using hf.2.2 k hk
  refine ⟨g, hTest, fun i => a i - E (b i), ?_, ?_⟩
  · intro i
    change a i = a i - E (b i) + E (Geometry.amplitudePoint (hg i))
    rw [hgPoint, sub_add_cancel]
  · intro i u
    change ⟪a i - E (b i), E u⟫_ℂ = 0
    rw [inner_sub_left, E.inner_map_map]
    exact sub_eq_zero.mpr (T.adjoint_inner_left u (a i)).symm

end QG.Scalar.Measurements.Stations
