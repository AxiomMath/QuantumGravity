import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingImpulse
import QG.Scalar.Measurements.Stations.Variation.StationVaryDated
import QG.Scalar.Measurements.Survey.Apparatus.PilotReachedGrazingJets
import Mathlib.Analysis.Calculus.MeanValue

/-! The grazing impulse controlled by the relative registered transport. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set MeasureTheory
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations QG.Canonical.StationSources Metric
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.NativePilotAdmission (pilotGrazing_poweredDates)
open Geometry.DifferenceProof (mapValid mapSub normCongr)
open private installed_grazing_pair from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPhaseHessian

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The pulse error at the predicted seed and the relative velocity over the
actual prior interval control the signed impulse at the fitted seed. -/
theorem pilotGrazingImpulse_vary {c : Constants} {x : Realized c} {w : Field x}
    {e : QG.Canonical.Background x} {b τ : ℝ} {χ : Test} {hχ : Completion χ} {p : Param}
    {S : History → Tangent} {Φ : Geometry.EinsteinFlow c}
    (hΦ : QG.Scalar.Integration.PilotBounds Φ e S) (hS : Canonical.Linearizes e S) (hτ : 0 < τ)
    (B : SeedBox e hχ b τ p)
    (hSize : ∀ θ ∈ closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < stationVaryCap hΦ hS hτ) :
    ∃ K ≥ (1:ℝ), ∀ {C₀ : ℝ} (V : ∀ θ ∈ closedBall p B.r,
      Canonical.Null.Inverse Barriers.modes (B.D θ) true C₀) (I : Band) (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    ∀ {N : ℕ} {L C : ℝ} (T : PilotPlan w P N L C) (β : P.box)
      (i : Fin 6) (r : Record), pairedFlight S T i r →
    ∀ {y q : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w},
      T.sites i r = .grazing y q u date E →
    ∀ {ε : ℝ}, 0 ≤ ε → ∀ f : Amp, Amplitude f →
      Amplitude (weightedAmp f (fun k => 1+b*‖k‖)) →
    let a := T.arms i r
    let θ := (T.predict i r).val
    (∀ side t, t ∈ bumpDates u (date side) →
      normAmp (a.axis t - (S [(P.z θ,t)]).direct f) ≤ ε) →
    impulseBound (returnedAxis S P a β.val) a.h
      (K*(ε + normAmp (weightedAmp f (fun k => 1+b*‖k‖))*‖θ-β.val‖)) := by
  obtain ⟨D, hD, hVary⟩ := (stationVary_transport hΦ hS hτ).choose_spec.2 B hSize
  obtain ⟨A, hA, hRegistered⟩ := stationPrior_transport hΦ
  let M := max A (D * (τ/2))
  have hAM : A ≤ M := le_max_left _ _
  have hM : 0 ≤ M := zero_le_one.trans (hA.trans hAM)
  have hK : 1 ≤ 2*M := by linarith [hA.trans hAM]
  refine ⟨2*M, hK, ?_⟩
  intro C₀ V I hI P N L C T β i r hp y q u date E site ε hε f hf hfWeighted a θ hAxis
  let W := normAmp (weightedAmp f (fun k => 1+b*‖k‖))
  let Δ := ‖θ-β.val‖
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hΔ : 0 ≤ Δ := norm_nonneg _
  let U := stationVaryReturn S (P.z θ) (P.z β.val)
  have hU (t : ℝ) : Amplitude (U t f) :=
    mapValid (stationVaryReturn.bounded S _ _ t) hf
  have hPath := hVary θ (T.predict i r).property β.val β.property
  have hInitial : ampLp (U 0 f) = ampLp f := ampLp_congr (hU 0) hf (hPath.1 f hf)
  have hVelocity (s : ℝ) (hs : s ∈ Icc 0 P.time) :
      HasDerivAt (fun t => ampLp (U t f)) (deriv (fun t => ampLp (U t f)) s) s ∧
        ‖deriv (fun t => ampLp (U t f)) s‖ ≤ D*Δ*W := by
    obtain ⟨v, hv, hBound⟩ := hPath.2 f hf hfWeighted s hs
    have hv' : HasDerivAt (fun t => ampLp (U t f)) v s := hv
    rw [hv'.deriv]
    exact ⟨hv', hBound⟩
  have hRelative (t : ℝ) (ht : t ∈ Icc 0 P.time) :
      normAmp (U t f - f) ≤ (D*(τ/2))*(W*Δ) := by
    have hv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (hVelocity s hs).1.hasDerivWithinAt)
      (fun s hs => (hVelocity s (Ico_subset_Icc_self hs)).2) t ht
    rw [sub_zero, hInitial, ← ampLp_sub (hU t) hf, ampLp_norm (amplitude_sub (hU t) hf)] at hv
    calc
      _ ≤ D*Δ*W*t := hv
      _ ≤ D*Δ*W*(τ/2) :=
        mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (mul_nonneg hD.le hΔ) hW)
      _ = _ := by ring
  change impulseBound (returnedAxis S P a β.val) a.h ((2*M)*(ε+W*Δ))
  rw [mul_assoc]
  apply pilotGrazingImpulse hΦ T β i r hp site
    (mul_nonneg hM (add_nonneg hε (mul_nonneg hW hΔ))) f hf
  intro t ht
  obtain ⟨side, hSide⟩ : ∃ side, t ∈ bumpDates u (date side) := by
    by_contra hOutside
    push Not at hOutside
    have hZero (side : Bool) : u (t - date side) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun s => u (s - date side)) (hOutside side)
    have hPair := installed_grazing_pair (T := T) i r site
    apply ht
    rw [hPair.2.2.2.2]
    change u (t - date false) - u (t - date true) = 0
    rw [hZero false, hZero true, sub_self]
  have hTime : t ∈ Icc 0 P.time := Ioo_subset_Icc_self ((pilotGrazing_poweredDates site).2 side hSide)
  let R := S [(P.z β.val,t)]
  let fPred := (S [(P.z θ,t)]).direct f
  let g := returnedAxis S P a β.val t
  have hPred : Amplitude fPred := mapValid (S [(P.z θ,t)]).continuous.1 hf
  have hg : Amplitude g := mapValid R.continuous.2 (a.valid.2.2 t)
  have hSub : R.inverse (a.axis t - fPred) =ᵐ[volume] g - U t f :=
    mapSub R.continuous.2 (a.valid.2.2 t) hPred
  have hEndpoint : normAmp (g - U t f) ≤ A*ε := by
    rw [← normCongr hSub]
    exact (((hRegistered β).1 t hTime).1.2 _ (amplitude_sub (a.valid.2.2 t) hPred)).2.trans
      (mul_le_mul_of_nonneg_left (hAxis side t hSide) (zero_le_one.trans hA))
  change normAmp (g - f) ≤ M*(ε+W*Δ)
  calc
    _ ≤ normAmp (g - U t f) + normAmp (U t f - f) := by
      simpa only [← ampLp_sub hg (hU t), ← ampLp_sub (hU t) hf, ← ampLp_sub hg hf,
        ampLp_norm (amplitude_sub hg (hU t)), ampLp_norm (amplitude_sub (hU t) hf),
        ampLp_norm (amplitude_sub hg hf)] using
        norm_sub_le_norm_sub_add_norm_sub (ampLp g) (ampLp (U t f)) (ampLp f)
    _ ≤ A*ε + (D*(τ/2))*(W*Δ) := add_le_add hEndpoint (hRelative t hTime)
    _ ≤ M*(ε+W*Δ) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hAM hε)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hW hΔ))

end QG.Scalar.Measurements.Stations
