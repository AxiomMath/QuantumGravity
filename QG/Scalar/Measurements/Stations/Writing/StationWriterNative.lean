import QG.Scalar.Measurements.Stations.QuantumFields.StationWickPolynomial
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickNative

/-! Apply a uniform precut estimate to the physical writer on the actual incident algebra. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null QG.Recognition QG.Witness QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000


variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {d C : ℝ} {D : Diamond e d z} {H : Harmonics} {positive : Bool}

/-- Identify the whole native algebra before truncating the ports. -/
theorem stationWriter_whole (w : Field x) (V : Inverse H D positive C)
    (S : Sectors x.H) (b b' : WhiteBasis) (A : Shear c) (hx : x.θ.boundary = A.boundary S b')
    {L : ℝ} (hL : 0 < L) :
    whole w V L = generated (unitaryOp '' ((fun f => (stationWickPull_uncut A hL).weyl
      c.hbar (faceFockSectors x.F) b f) '' stationIncidentImage V)) := by
  unfold QG.Canonical.Null.whole QG.Canonical.Null.nativeAlgebra stationIncidentImage
  rw [Set.image_image, Set.image_image]
  apply congrArg generated
  apply Set.image_congr
  intro F hF
  exact stationWickNative_comoving x S b b' A hx w hL (V.norm F hF).1

/-- The threshold precedes the entire original contraction. The same
finite list gives a contractive polynomial at both endpoints, regardless
of how many entries are needed for the chosen writer. -/
theorem stationWriterChange_of_precut (w : Field x) (V : Inverse H D positive C)
    (S : Sectors x.H) (b b' : WhiteBasis) (A : Shear c) (hx : x.θ.boundary = A.boundary S b')
    (hPrecut : ∀ R ≥ (1 : ℝ), ∀ D' > (0 : ℝ), ∀ δ > (0 : ℝ),
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      ∀ (ι : Type) [Fintype ι] (r : ι → ℕ) (f : ι → Amp) (a : ι → ℂ),
        (∀ i, f i ∈ stationIncidentImage V) →
        let W := fun B => stationWickPolynomial B c.hbar (faceFockSectors x.F) b r f a
        let P := x.F.energy.P (Iic D')
        FaceWriterPrecut (H := x.H) (K := joint x.H ℕ) P (amplify ℕ P)
          (W (stationWickPull_uncut A hL)) (W (stationWickPull_high A hL R)) δ) :
    StationWriterChange w V A b := by
  intro R hR D' hD' δ hδ
  filter_upwards [hPrecut R hR D' hD' δ hδ] with L hCompare
  intro hL T hT hGen
  rw [stationWriter_whole w V S b b' A hx hL] at hGen
  let S' := faceFockSectors x.F
  let U := stationWickPull_uncut A hL
  let U' := stationWickPull_high A hL R
  obtain ⟨ι,hι,r,f,a,hf,hU,hClose⟩ := stationWickPolynomial_exists V U S' b T hT hGen x.o hδ
  let W := fun B => stationWickPolynomial B c.hbar S' b r f a
  refine ⟨W U,W U',hU,?_,hClose.le,hCompare hL ι r f a hf,stationWickPolynomial_entry V U' S' b r f a hf⟩
  exact (stationWickPolynomial_norm U' U c.hbar S' b r f a
    (fun i => stationIncidentImage_valid V _ (hf i))).trans_le hU

end QG.Scalar.Measurements.Stations
