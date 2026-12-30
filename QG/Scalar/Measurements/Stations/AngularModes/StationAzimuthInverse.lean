import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCoordinates
import QG.Scalar.Measurements.Stations.Optics.StationInverseDegree
import QG.Scalar.Measurements.Stations.AngularModes.StationDegreeScale

/-! Inverse estimates for the residual of the azimuthal projection. -/

open Filter MeasureTheory
open QG.Boson QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

theorem stationAzimuth_inverse {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b C w L : ℝ} (I : Band) (hb : 0 < b) (hw : 0 < w) (hL : 0 < L) (hC : 0 < C) :
    ∃ R > (0:ℝ), ∀ {z : Label} {D : Canonical.Null.Diamond e b z} {H : Harmonics}
      (V : Canonical.Null.Inverse H D true C) {Y Z : Profile} {N Q η q v : ℝ} {g : Amp},
      energyDomain true D.B Y → energyDomain true D.B Z → V.f Y =ᵐ[volume] g →
      1 ≤ N → 0 ≤ Q → 0 ≤ η → q ≤ (η/N)^2 * Q → v ≤ (η/N)^2 * Q →
      halfNorm Z ^ 2 ≤ 2*L*q →
      (energyForm true D.B Z).toReal ≤ L/(w*(b/N))*q + L*(w*(b/N))/I.A^2*v →
      energyDomain true D.B (Y-Z) ∧ Amplitude (V.f (Y-Z)) ∧
        Canonical.StationSources.axisError b 1 (R*η*Real.sqrt Q) g (V.f (Y-Z)) := by
  obtain ⟨R,hR,hScale⟩ := stationDegreeScale I hb hw hL hC
  refine ⟨R,hR,?_⟩
  intro z D H V Y Z N Q η q v g hY hZ hg hN hQ hη hq hv hHalf hEnergy
  have hF : energyDomain true D.B (Y-Z) := faceEnergy_sub D.regular.2.2.2.2.2.2.1 hY hZ
  have hLinear : V.f (Y-Z) =ᵐ[volume] V.f Y - V.f Z := by
    simpa only [neg_one_smul, neg_add_eq_sub] using V.realLinear Z Y hZ.1 hY.1 (-1)
  have hTail : V.f Z =ᵐ[volume] g - V.f (Y-Z) := by
    filter_upwards [hg, hLinear] with k hk hLin
    change V.f Z k = g k - V.f (Y-Z) k
    rw [← hk, hLin, Pi.sub_apply, sub_sub_cancel]
  let weight (f : Amp) := weightedAmp f (fun k => Real.sqrt (b*‖k‖))
  have hWeighted : weight (V.f Z) =ᵐ[volume] weight (g - V.f (Y-Z)) :=
    hTail.mono fun _ he => by simp only [weight, weightedAmp, he]
  obtain ⟨hAmp,_,hNorm⟩ := V.norm Z hZ.1
  obtain ⟨hAmpW,_,hNormW⟩ := V.energy Z hZ
  obtain ⟨hBound,hBoundW⟩ := hScale hN hQ hη hq hv hHalf hEnergy hNorm hNormW
  refine ⟨hF,(V.norm (Y-Z) hF.1).1,?_⟩
  rw [Canonical.StationSources.axisError]
  simp only [mul_one]
  exact ⟨amplitude_of_ae_eq hAmp hTail, (normAmp_ae_eq hTail).symm.trans_le hBound,
    amplitude_of_ae_eq hAmpW hWeighted, (normAmp_ae_eq hWeighted).symm.trans_le hBoundW⟩

end QG.Scalar.Measurements.Stations
