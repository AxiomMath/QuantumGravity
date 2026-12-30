import QG.Scalar.Measurements.Stations.Variation.StationEquatorSource
import QG.Scalar.Measurements.Stations.Optics.StationInversePrior
import QG.Scalar.Fields.Operators.LabelDual
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

/-! Smoothness of every original compact dual and every held compact
column at the actual singleton mark, without an inverse regularity axiom. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Canonical.Stations QG.Scalar.Geometry
open QG.Scalar.Fields
open private smoothEnergy_congr amplitude_congr from QG.Scalar.Geometry.Spacetime.Restart
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 3072

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent} {χ : Test} {b L t σ : ℝ}
  {H : Harmonics} {P : Prior e χ b H} {z : Label} {D : Diamond e b z}

/-- All realizations of a given compact source have the same amplitude,
as tested by the physical labels at the original mark. -/
theorem stationDual_unique {K : Source} {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hf' : initialDual D K f) (hg' : initialDual D K g) : f =ᵐ[volume] g := by
  apply label_separates c hf hg
  intro v
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero c.quantum.ne') ((hf' v).symm.trans (hg' v))

private theorem stationEnergy_congr {f g : Amp} (c : Constants) (h : f =ᵐ[volume] g) :
    toEnergy c f =ᵐ[volume] toEnergy c g := by
  filter_upwards [h] with k hk
  simp only [toEnergy,weightedAmp,hk]

theorem StationEquatorFamily.regular (U : StationEquatorFamily D)
    {K : Source} (hK : CompleteSource D.g D.field D.slab K) {f : Amp}
    (hf : Amplitude f) (hdual : initialDual D K f) : SmoothEnergy (toEnergy c f) := by
  let J : StationSlabSource D := ⟨K,hK⟩
  have he := stationDual_unique hf (amplitude_neg (U.core J).2) hdual (U.dual J)
  have hE : toEnergy c f =ᵐ[volume] (-1 : ℝ) • U.v J := by
    refine (stationEnergy_congr c he).trans ?_
    filter_upwards [toEnergy_toAmp c (U.v J)] with k hk
    simp only [neg_one_smul,Pi.neg_apply,← hk]
    exact smul_neg _ _
  exact (smoothEnergy_congr hE).mpr (fun m => x_smul _ ((U.core J).1 m))

/-- Direct propagation of a smooth physical column, including both
endpoints of the public prior interval. -/
theorem stationPrior_direct_regular (hF : QG.Scalar.Integration.PilotBounds F e S) (θ : P.box)
    (ht : t ∈ Icc 0 P.time) {f : Amp} (hf : Amplitude f) (hs : SmoothEnergy (toEnergy c f)) :
    SmoothEnergy (toEnergy c ((S [(P.z θ.val,t)]).direct f)) := by
  obtain ⟨_,_,h⟩ := stationPrior_transport hF
  obtain ⟨K,T,hT,hI⟩ := stationPrior_interval hF θ
  let y := energyData c (P.z θ.val)
  let v := toEnergy c f
  let R := S [(P.z θ.val,t)]
  have hv : toAmp c v =ᵐ[volume] f := toAmp_toEnergy c f
  have hcore : AmpCore c v := ⟨hs,(amplitude_congr hv).mpr hf⟩
  have he : R.direct f =ᵐ[volume] toAmp c (F.tangent y v t) :=
    (boundedReal_congr R.continuous.1 hf hcore.2 hv.symm).trans (((h θ).1 t ht).2 v hcore)
  have ht' : |t| ≤ T := (abs_of_nonneg ht.1).trans_le (ht.2.trans hT)
  exact (smoothEnergy_congr ((stationEnergy_congr c he).trans
    (toEnergy_toAmp c (F.tangent y v t)))).mpr (hI.equation v hs t ht').1

/-- The original undilated column, with the same date, source and
direction as the supplied compact axis. -/
theorem stationCompactAxis_regular (hF : QG.Scalar.Integration.PilotBounds F e S) (θ : P.box)
    (hU : Nonempty (StationEquatorFamily (P.D θ.val))) (hL : 0 < L) (ht : t ∈ Icc 0 P.time)
    (a : Canonical.StationPlacement.CompactAxis (P.D θ.val) S L t σ) :
    SmoothEnergy (toEnergy c (dilate L⁻¹ a.axis)) := by
  obtain ⟨U⟩ := hU
  obtain ⟨K,f,hK,hf,hdual,he,_⟩ := a.source
  have h := stationPrior_direct_regular hF θ ht hf (U.regular hK.1 hf hdual)
  have hUndo := dilate_congr_amp (inv_pos.mpr hL) he
  rw [show dilate L⁻¹ (dilate L ((S [(P.z θ.val,t)]).direct f)) =
      (S [(P.z θ.val,t)]).direct f by
    simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) ((S [(P.z θ.val,t)]).direct f)] at hUndo
  exact (smoothEnergy_congr (stationEnergy_congr c hUndo)).mpr h

end QG.Scalar.Measurements.Stations
