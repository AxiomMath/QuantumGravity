import QG.Scalar.Fields.Operators.MarkedCutLimit
import QG.Scalar.Measurements.Stations.Readout.StationPulledPlane

/-! Strong native Weyl limits on a completed face and its symplectic complement. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null QG.Scalar.Fields
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The comoving native algebra and its commutant supply unitary
approximants to the ordinary Weyl letters on their respective planes. -/
theorem stationNativeLimits {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b C : ℝ} {z : Label} {D : Diamond e b z}
    {H : Harmonics} {positive : Bool} (w : Field x) (V : Inverse H D positive C)
    (A : Set Profile) (hA : ∀ F ∈ A, completed D.B F)
    (B : Shear c) (T : Sectors x.H) (white : WhiteBasis)
    (hx : x.θ.boundary = B.boundary T white) :
    let M := fun L => nativeAlgebra w V L A
    (∀ᶠ L in atTop, generated (M L) = M L) ∧
      (∀ F ∈ A, ∃ U : ℝ → Unitary x.H x.H,
        (∀ᶠ L in atTop, unitaryOp (U L) ∈ M L) ∧
        ∀ v, Tendsto (fun L => U L v) atTop (𝓝 (x.F.D (V.f F) v))) ∧
      (∀ g : Amp, Amplitude g → (∀ F ∈ A, (pairAmp g (V.f F)).im = 0) →
        ∃ U : ℝ → Unitary x.H x.H,
          (∀ᶠ L in atTop, unitaryOp (U L) ∈ commutant (M L)) ∧
          ∀ v, Tendsto (fun L => U L v) atTop (𝓝 (x.F.D g v))) := by
  intro M
  let frame (L : ℝ) := (x.F.scaling L).trans x.J
  let W (g : Amp) (L : ℝ) : Unitary x.H x.H :=
    ((frame L).trans (w.W (dilate L g))).trans (frame L).symm
  let f (L : ℝ) (i : A) := dilate L (V.f i.1)
  have hAlg (L : ℝ) :
      M L = generated (Set.range fun i => pullOp (frame L) (unitaryOp (w.W (f L i)))) := by
    change generated (native w V L '' A) = _
    apply congrArg generated
    ext Q
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact ⟨⟨F, hF⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, i.2, rfl⟩
  have hOp (g : Amp) (L : ℝ) :
      unitaryOp (W g L) = pullOp (frame L) (unitaryOp (w.W (dilate L g))) := by
    ext v
    rfl
  have hPlane (L : ℝ) (hL : 0 < L) :=
    stationPulledPlane w (frame L) (f L)
      (fun i => dilate_valid hL (V.norm i.1 (hA i.1 i.2)).1)
  have hD : x.F.D = T.displacement := by
    unfold Realized.F
    rw [hx]
    rfl
  have hScaling : x.F.scaling = T.scaling := by
    unfold Realized.F
    rw [hx]
    rfl
  have hLimit (g : Amp) (hg : Amplitude g) (v : x.H.E) :
      Tendsto (fun L => W g L v) atTop (𝓝 (x.F.D g v)) := by
    rw [hD]
    refine (marked_cut_displacement_strong B T white hg v).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    change (T.scaling L).symm (B.W T white (dilate L g) (T.scaling L v)) =
      (x.F.scaling L).symm (x.J.symm (w.W (dilate L g) (x.J (x.F.scaling L v))))
    rw [hScaling, field_action x B T white hx w (dilate_valid hL hg), x.J.symm_apply_apply]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [hAlg L]
    exact (hPlane L hL).1
  · intro F hF
    refine ⟨W (V.f F), ?_, hLimit _ (V.norm F (hA F hF)).1⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [hOp, hAlg L]
    simpa only [one_smul] using (hPlane L hL).2.1 ⟨F, hF⟩ 1
  · intro g hg hPair
    refine ⟨W g, ?_, hLimit g hg⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [hOp, hAlg L]
    have hPair' (i : A) : (pairAmp (dilate L g) (f L i)).im = 0 := by
      change (pairAmp (dilate L g) (dilate L (V.f i.1))).im = 0
      rw [dilate_pair hL]
      exact hPair i.1 i.2
    simpa only [one_smul] using (hPlane L hL).2.2 (dilate L g) (dilate_valid hL hg) hPair' 1


end QG.Scalar.Measurements.Stations
