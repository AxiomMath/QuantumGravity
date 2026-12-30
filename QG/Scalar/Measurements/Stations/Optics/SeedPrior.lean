import QG.Scalar.Measurements.Stations.Optics.PrescribedSeed
import QG.Scalar.Measurements.Stations.Rays.RadialClock
import QG.Scalar.Measurements.Survey.Apparatus.StationPriorGeometry

/-! Install the prescribed ball and its right inverses on a freely
shrinkable affine band at the crossing. -/

noncomputable section
open Set Metric QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ C : ℝ} {center : Param} {H : Harmonics}

/-- Any width up to b/24 fits around the nominal crossing at 5b/6. -/
def crossingBand (hb : 0 < b) {δ : ℝ} (hδ : δ ∈ Ioc 0 (b/24)) : Band :=
  ⟨5*b/6,δ,hδ.1,by linarith [hδ.2]⟩

theorem crossingBand_upper (hb : 0 < b) {δ : ℝ} (hδ : δ ∈ Ioc 0 (b/24)) :
    (crossingBand hb hδ).B ≤ 7*b/8 := by
  change 5*b/6 + δ ≤ _
  linarith [hδ.2]

namespace SeedBox

variable (B : SeedBox e hχ b τ center)

/-- The radial Einstein equation and the signed bracket put the whole
layer strictly inside the physical affine interval. -/
theorem rim_lower {θ : Param} (hθ : θ ∈ B.V) : 7*b/8 < (B.D θ).B := by
  obtain ⟨hb,hWide,d,_,h⟩ := B.spans
  have hT := B.tracks θ hθ
  obtain ⟨E,hs,hE,hG⟩ := hT.chart
  have hMono := hG.strictAnti (show (0 : ℝ) ∈ Ioo (-B.tube.ε) B.tube.ε by
    constructor <;> linarith) (show b/12 ∈ Ioo (-B.tube.ε) B.tube.ε by
    constructor <;> linarith) (by linarith)
  have hRim := ((h θ hθ).2.2.2.trans hMono).trans_eq hT.rim
  refine hRim.trans_le ?_
  rw [← (B.D θ).ends.2.1,← hE]
  exact (radial_clock_lower E hχ hs _ ⟨E.rim_pos.le,le_rfl⟩).2

/-- Keep the supplied inverses, the original open family and the common collar, disks and
time. Choose the physical affine band before the slots. -/
def prior (hτ : 0 < τ)
    (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8) : Prior e χ b H :=
  let base := stationPrior_of_signedSlab B.positive
    (V center (mem_closedBall_self B.positive.1.le)).strict.1 hτ B.affine.1 B.z B.D
    (fun θ hθ => (B.raw θ (B.covers hθ)).choose_spec.choose)
    (fun θ _ => B.slab θ) (fun θ hθ => B.affine.2 θ (B.covers hθ)) V B.rank
  {base with
    layer := I
    interior := by
      intro θ hθ
      refine (closure_minimal Ioo_subset_Icc_self isClosed_Icc).trans ?_
      intro u hu
      exact ⟨(sub_pos.mpr I.inside.2).trans_le hu.1,
        (hu.2.trans hI).trans_lt (B.rim_lower (B.covers hθ))⟩}

end SeedBox
end QG.Scalar.Measurements.Stations
