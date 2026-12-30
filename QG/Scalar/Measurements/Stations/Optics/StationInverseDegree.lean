import QG.Scalar.Measurements.Stations.AngularModes.StationAxesTransfer
import QG.Canonical.Faces

/-! The canonical inverse bounds for the amplitude omitted by a degree cut. -/

open Filter MeasureTheory
open QG.Boson QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

theorem stationInverseDegree {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b C : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z} {H : Harmonics}
    (V : Canonical.Null.Inverse H D true C) {Y : Profile} (S : Finset ℕ)
    (hY : energyDomain true D.B Y)
    (hZ : energyDomain true D.B (fun m => if m.degree ∈ S then 0 else Y m))
    {g : Amp} (hg : V.f Y =ᵐ[volume] g) :
    let F : Profile := fun m => if m.degree ∈ S then Y m else 0
    let Z : Profile := fun m => if m.degree ∈ S then 0 else Y m
    let h := g - V.f F
    let u := weightedAmp h (fun k => Real.sqrt (b*‖k‖))
    energyDomain true D.B F ∧ Amplitude (V.f F) ∧ Amplitude h ∧
      normAmp h ≤ C*halfNorm Z ∧ Amplitude u ∧
      normAmp u ^ 2 ≤ C*(b*(energyForm true D.B Z).toReal) := by
  intro F Z h u
  have hFSub : F = Y - Z := by
    funext m t
    by_cases hm : m.degree ∈ S <;> simp [F, Z, hm]
  have hCompleted : completed D.B F := by
    rw [hFSub]
    exact QG.Scalar.Laboratory.completed_sub_profiles hY.1 hZ.1
  have hEnergy : energyForm true D.B F ≤ energyForm true D.B Y := by
    unfold energyForm
    apply ENNReal.tsum_le_tsum
    intro m
    by_cases hm : m.degree ∈ S <;> simp [F, hm]
  have hF : energyDomain true D.B F := by
    refine ⟨hCompleted, ?_, hEnergy.trans_lt hY.2.2⟩
    intro m
    by_cases hm : m.degree ∈ S
    · simpa only [F, ite_eq_left hm] using hY.2.1 m
    · simpa only [F, ite_eq_right hm, sub_self] using (hY.2.1 m).sub (hY.2.1 m)
  have hLinear : V.f F =ᵐ[volume] V.f Y - V.f Z := by
    simpa only [hFSub, neg_one_smul, neg_add_eq_sub] using V.realLinear Z Y hZ.1 hY.1 (-1)
  have hTail : V.f Z =ᵐ[volume] h := by
    filter_upwards [hg, hLinear] with k hk hLin
    change V.f Z k = g k - V.f F k
    rw [← hk, hLin, Pi.sub_apply, sub_sub_cancel]
  have hWeighted : weightedAmp (V.f Z) (fun k => Real.sqrt (b*‖k‖)) =ᵐ[volume] u :=
    hTail.mono fun _ he => by simp only [u, weightedAmp, he]
  obtain ⟨hAmp, _, hNorm⟩ := V.norm Z hZ.1
  obtain ⟨hAmpWeighted, _, hNormWeighted⟩ := V.energy Z hZ
  refine ⟨hF, (V.norm F hCompleted).1, amplitude_of_ae_eq hAmp hTail,
    (normAmp_ae_eq hTail).symm.trans_le hNorm, amplitude_of_ae_eq hAmpWeighted hWeighted, ?_⟩
  rwa [← normAmp_ae_eq hWeighted]

end QG.Scalar.Measurements.Stations
