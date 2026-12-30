import QG.Scalar.Integration.Emission.RegisteredStationaryCoefficients

/-! Unused exit dates and invalid resident labels give zero coefficients
on the original stationary table. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH
open ScalarModel.BH.IdleLaw (dimension)
open QG.Canonical.BH.IdleLaw
open QG.Canonical.PolygonView (Shapes.liveWave)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (Family)
open QG.Scalar.Microscopic.PhysicalPolygonRead (Coefficients)
open QG.Scalar.Microscopic.PhysicalPolygonResidualCoefficients (CoefficientIdentity)
open QG.Scalar.Microscopic.PhysicalOrderedCoefficientMap (coefficientIdentity_unique)
open private packed_wave_congr polygon_nested_of_ae from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport

open private pair_zero_right from QG.Canonical.BlackHoles.KineticCut

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} (A : Family B)
  {radius : Radius} {cal : Body.Calibration radius}

local notation "Slot" => ScalarModel.BH.IdleLaw.Slot

private theorem zeroCoefficient_of_zeroContinued {s : Slot} (key : Live B)
    (G : Feed cal (A.table.atKey key)) (v : x.H.E)
    (hZero : ∀ g a q, fieldContinued G v g a s q = 0) :
    registeredStationaryCoefficient A key G s v = 0 := by
  let P := A.table.atKey key
  apply coefficientIdentity_unique G (registeredStationaryCoefficient_identity A key G s v)
  have hV := polygon_nested_of_ae
    (Lp.coeFn_zero x.H.E 2 (polygonMeasure P.frame.μ))
  have hR : ∀ᵐ q : Four ∂volume, G.recoil.fourier (0 : RecoilSpace x.H) q = 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero _ _ _
  have hSwap := (Measure.measurePreserving_swap (μ := (volume : Measure Space3))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hR
  filter_upwards [hV] with g hg
  refine ⟨fun _ => 0, fun a => (Lp.coeFn_zero _ _ _).trans (.of_forall fun q => (hZero g a q).symm), ?_⟩
  intro u
  filter_upwards [hg, Measure.ae_ae_of_ae_prod hSwap] with k hk hFourier
  have hWave : Canonical.BH.IdleLaw.waveCoefficient G u 0 k =ᵐ[volume] 0 := by
    filter_upwards [hFourier] with η hη
    simp [Canonical.BH.IdleLaw.waveCoefficient]
  filter_upwards [hk] with ζ hζ
  filter_upwards [hζ] with y hy
  change ⟪u,(0 : Coefficients P) (g,k,ζ,y)⟫_ℂ = _
  rw [show (0 : Coefficients P) (g,k,ζ,y) = 0 from hy, inner_zero_right]
  symm
  apply Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun d _ => ?_
  rw [packed_wave_congr s e hWave]
  cases s <;> simp [clockRadial, waveGram, Shapes.liveWave]

/-- For the departed slots, the exact terminal date projection kills
all columns beyond the original cubic date cutoff. -/
theorem registeredStationaryCoefficient_departed_zero (key : Live B)
    (G : Feed cal (A.table.atKey key)) (v : x.H.E) (i : Fin 3) (t : ℕ)
    (ht : (r key.val.1) ^ 3 < t) :
    registeredStationaryCoefficient A key G (.departed i (some t)) v = 0 := by
  apply zeroCoefficient_of_zeroContinued
  intro g a q
  have hZ := G.E.dates t ht
  simp [fieldContinued, travelling, moving, hZ, pair_zero_right]

/-- There is no coefficient at a resident label omitted by the literal
body level and dimension checks. -/
theorem registeredStationaryCoefficient_resident_zero (key : Live B)
    (G : Feed cal (A.table.atKey key)) (v : x.H.E) (i : Fin 2) (m k : ℕ)
    (h : ¬ (0 < m ∧ k < dimension (A.table.atKey key).d m)) :
    registeredStationaryCoefficient A key G (.resident i m k) v = 0 := by
  apply zeroCoefficient_of_zeroContinued
  intro g a q
  simp [fieldContinued, travelling, moving, h, pair_zero_right]

end QG.Scalar.Integration
