import QG.Scalar.Measurements.Survey.Rim.StationGradientTime
import QG.Scalar.Measurements.Stations.Optics.StationVelocityPath
import QG.Scalar.Measurements.Stations.Optics.StationInversePath
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Geometry.Flow.TangentLaws
import QG.Scalar.Geometry.Spacetime.Restart
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations Set
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions

open Filter MeasureTheory QG.Scalar.Geometry.DifferenceProof
open scoped Topology

open private smooth_velocity from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFlightInsertions
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private l2_tendsto_ampLp from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private smoothEnergy_congr from QG.Scalar.Geometry.Spacetime.Restart
open private tangent_coordinates_congr from QG.Scalar.Geometry.Flow.TangentLaws

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent} {χ : Test} {b : ℝ}
  {H : Harmonics} {P : Prior e χ b H}

theorem stationPrior_inverseJets (hF : QG.Scalar.Integration.PilotBounds F e S) (θ : P.box)
    {f : Amp} (hf : Amplitude f) (hs : SmoothEnergy (toEnergy c f)) :
    let z := P.z θ.val
    let y := F.flow (energyData c z)
    let R := fun s => S [(z,s)]
    let v (s : ℝ) := vectorField (F.gradient.grad (y s))
    let q := toEnergy c f
    let A (s : ℝ) (u : Amp) := F.gradient.linearization (y s) u
    let D₁ (s : ℝ) (u : Amp) := gradientRate F (y s) (v s) u
    let D₂ (s : ℝ) := gradientSecondRate F (y s) (v s) (v s) (vectorField (A s (v s))) q
    let B (s : ℝ) := A s (vectorField (A s q))
    let B₁ (s : ℝ) := D₁ s (vectorField (A s q)) + A s (vectorField (D₁ s q))
    let V := fun p => toAmp c (vectorField p)
    let H₂ (s : ℝ) := V (B s) - V (D₁ s q)
    let H₃ (s : ℝ) := V (B₁ s) - V (D₂ s) - V (A s (toEnergy c (H₂ s)))
    let f₁ (s : ℝ) := stationInverseVelocity F (energyData c z) R s f
    let f₂ (s : ℝ) := (R s).inverse (H₂ s)
    let f₃ (s : ℝ) := (R s).inverse (H₃ s)
    ∀ t ∈ Ioo 0 P.time, Amplitude (f₁ t) ∧ Amplitude (f₂ t) ∧ Amplitude (f₃ t) ∧
      HasDerivAt (fun s => ampLp ((R s).inverse f)) (ampLp (f₁ t)) t ∧
      HasDerivAt (fun s => ampLp (f₁ s)) (ampLp (f₂ t)) t ∧
      HasDerivAt (fun s => ampLp (f₂ s)) (ampLp (f₃ t)) t := by
  intro z y R v q A D₁ D₂ B B₁ V H₂ H₃ f₁ f₂ f₃ t ht
  obtain ⟨K, T, hT, I⟩ := stationPrior_interval hF θ
  have ht' : t ∈ Ioo (-T) T :=
    ⟨(neg_nonpos.mpr (P.future.1.le.trans hT)).trans_lt ht.1, ht.2.trans_le hT⟩
  obtain ⟨hA, hD₁, hD₂, hB, hB₁, dA, dD₁, dB⟩ := stationGradientTime F I ht' hs
  have hAX (s : ℝ) (u : Amp) : X 2 (A s u) := F.gradient.linearization_X _ _
  have hD₁X (s : ℝ) : X 2 (D₁ s q) := F.gradient.jet_X _ _
  have hBX (s : ℝ) : X 2 (B s) := hAX s _
  have hV {p : Amp} (hp : X 2 p) : Amplitude (V p) := amplitude_velocity c hp
  have hInv (s : ℝ) {u : Amp} (hu : Amplitude u) : Amplitude ((R s).inverse u) :=
    mapValid (R s).continuous.2 hu

  have hFirst := stationPrior_derivative hF θ ht hf hs
  have df : HasDerivAt (fun s => ampLp ((R s).inverse f)) (ampLp (f₁ t)) t := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    refine (l2_tendsto_ampLp hFirst).congr' (Eventually.of_forall fun s => ?_)
    have hu := hInv (t + s) hf
    have hw := hInv t hf
    change ampLp (s⁻¹ • ((R (t+s)).inverse f - (R t).inverse f)) =
      s⁻¹ • (ampLp ((R (t+s)).inverse f) - ampLp ((R t).inverse f))
    rw [real_smul_amp, ampLp_smul _ (amplitude_sub hu hw), ampLp_sub hu hw]
    rfl

  have dVA : HasDerivAt (fun s => ampLp (V (A s q))) (ampLp (V (D₁ t q))) t :=
    stationVelocityPath_derivative (Eventually.of_forall fun s => hAX s q) (hD₁ 2) dA
  have dVD₁ : HasDerivAt (fun s => ampLp (V (D₁ s q))) (ampLp (V (D₂ t))) t :=
    stationVelocityPath_derivative (Eventually.of_forall hD₁X) (hD₂ 2) dD₁
  have dVB : HasDerivAt (fun s => ampLp (V (B s))) (ampLp (V (B₁ t))) t :=
    stationVelocityPath_derivative (Eventually.of_forall hBX) (hB₁ 2) dB

  -- The energy representative of the inner velocity gives precisely the second Hessian slot.
  have hEnergyA : toEnergy c (V (A t q)) =ᵐ[volume] vectorField (A t q) :=
    toEnergy_toAmp c _
  have hEnergyASmooth := (smoothEnergy_congr hEnergyA).mpr (smooth_velocity hA)
  have hLin : A t (toEnergy c (V (A t q))) = B t := by
    change F.gradient.linearization (y t) (toEnergy c (V (A t q))) =
      F.gradient.linearization (y t) (vectorField (A t q))
    simp only [PhaseGradient.linearization, tangent_coordinates_congr 2 hEnergyA]
  have dInvVA := stationPrior_inversePath hF θ ht (fun s => V (A s q))
    (Eventually.of_forall fun s => hV (hAX s q)) hEnergyASmooth (hV (hD₁ 2)) dVA
  change HasDerivAt (fun s => ampLp ((R s).inverse (V (A s q))))
    (ampLp ((R t).inverse (V (D₁ t q) - V (A t (toEnergy c (V (A t q))))))) t at dInvVA
  rw [hLin] at dInvVA

  have hInverseSub {u w : Amp} (hu : Amplitude u) (hw : Amplitude w) :
      ampLp ((R t).inverse (u - w)) = ampLp ((R t).inverse u) - ampLp ((R t).inverse w) := by
    rw [← ampLp_sub (hInv t hu) (hInv t hw)]
    exact ampLp_congr (hInv t (amplitude_sub hu hw))
      (amplitude_sub (hInv t hu) (hInv t hw)) (mapSub (R t).continuous.2 hu hw)
  have df₁ : HasDerivAt (fun s => ampLp (f₁ s)) (ampLp (f₂ t)) t := by
    have hFlip : -ampLp ((R t).inverse (V (D₁ t q) - V (B t))) = ampLp (f₂ t) := by
      change _ = ampLp ((R t).inverse (V (B t) - V (D₁ t q)))
      rw [hInverseSub (hV (hD₁ 2)) (hV (hB 2)), hInverseSub (hV (hB 2)) (hV (hD₁ 2)), neg_sub]
    apply (dInvVA.neg.congr_deriv hFlip).congr_of_eventuallyEq
    exact Eventually.of_forall fun s => ampLp_neg (hInv s (hV (hAX s q)))

  have h₂ (s : ℝ) : Amplitude (H₂ s) := amplitude_sub (hV (hBX s)) (hV (hD₁X s))
  have hEnergy₂ : toEnergy c (H₂ t) =ᵐ[volume] vectorField (B t) - vectorField (D₁ t q) := by
    have he : toEnergy c (H₂ t) = toEnergy c (V (B t)) - toEnergy c (V (D₁ t q)) := by
      funext k
      exact smul_sub _ _ _
    rw [he]
    exact (toEnergy_toAmp c (vectorField (B t))).sub (toEnergy_toAmp c (vectorField (D₁ t q)))
  have hEnergy₂Smooth : SmoothEnergy (toEnergy c (H₂ t)) :=
    (smoothEnergy_congr hEnergy₂).mpr (fun m => x_sub (smooth_velocity hB m) (smooth_velocity hD₁ m))
  have hRate₂ : Amplitude (V (B₁ t) - V (D₂ t)) := amplitude_sub (hV (hB₁ 2)) (hV (hD₂ 2))
  have dH₂ : HasDerivAt (fun s => ampLp (H₂ s)) (ampLp (V (B₁ t) - V (D₂ t))) t := by
    rw [ampLp_sub (hV (hB₁ 2)) (hV (hD₂ 2))]
    apply (dVB.sub dVD₁).congr_of_eventuallyEq
    exact Eventually.of_forall fun s => ampLp_sub (hV (hBX s)) (hV (hD₁X s))
  have df₂ : HasDerivAt (fun s => ampLp (f₂ s)) (ampLp (f₃ t)) t :=
    stationPrior_inversePath hF θ ht H₂ (Eventually.of_forall h₂) hEnergy₂Smooth hRate₂ dH₂
  have h₃ : Amplitude (H₃ t) := amplitude_sub hRate₂ (hV (hAX t (toEnergy c (H₂ t))))
  exact ⟨hFirst.1, hInv t (h₂ t), hInv t h₃, df, df₁, df₂⟩

end QG.Scalar.Measurements.Stations
