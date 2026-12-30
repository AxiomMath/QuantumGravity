import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingHessianOpen
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPhaseHessian

/-! The Hessian bound for the literal pair of grazing phases. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.Scalar.Geometry QG.Scalar.Laboratory.NativePilotAdmission QG.Canonical.StationSources
open QG.Scalar.Laboratory.PilotChordInverse QG.Scalar.Laboratory.PilotGrazingPhaseHessian
open QG.ScalarModel.Stations (Record)

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- Both grazing rows use one open chart, with the second derivative measured
in the left-arm carrier scale. -/
theorem pilotGrazingHessianPair {c : Constants} (F : EinsteinFlow c) {τ : ℝ} (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {w : Field x} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center),
    (∀ β ∈ closedBall center B.r, xNorm 6 (energyData c (B.z β)) < cap) →
    ∀ {S : History → Tangent}, QG.Scalar.Integration.PilotBounds F e S →
    ∀ {H : Harmonics} {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
      {I : Band} (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    ∀ (W : PilotGrazingInstalledCosts) {R : ℝ}, 0 ≤ R →
    ∀ {A : ℝ}, 1 ≤ A → ∃ M ≥ (1:ℝ), ∀ {N : ℕ} {L C : ℝ} (T : PilotPlan w P N L C), 0 < L → R ≤ C →
    ∀ (r : Record) (l : Fin 3), 0 < l.val →
    T.K (rightArm l) ≤ A * T.K (leftArm l) →
    (∀ i ∈ ({leftArm l,rightArm l} : Finset (Fin 6)), 1 ≤ T.K i ∧
      ∃ (y p : ℝ → Space3) (u : ℝ → ℝ) (date : Bool → ℝ) (E : Bool → BumpFrame w),
        T.sites i r = .grazing y p u date E ∧
        (∀ side, GrazingTensorHigh (E side) (T.K i) W.high ∧
          GrazingTensorInfrared (E side) (T.K i) W.infrared) ∧
        ∃ f : Amp, Amplitude f ∧ normAmp f ≤ R ∧
          ∀ side t, t ∈ bumpDates u (date side) →
          (E side).coefficients t = Canonical.PilotSettings.coordinates
            ((E side).q (T.K i)) ((E side).p (T.K i))
            ((S [(P.z (T.predict i r).val,t)]).direct f)) →
    let g := phasePair S T r (leftArm l) (rightArm l)
    ∀ β ∈ domain T l r, DifferentiableAt ℝ g β ∧ DifferentiableAt ℝ (fderiv ℝ g) β ∧
      ‖fderiv ℝ (fderiv ℝ g) β‖ ≤ M*(T.K (leftArm l))^2 := by
  obtain ⟨cap, hcap, openChart⟩ := pilotGrazingHessianOpen F hτ
  refine ⟨cap, hcap, ?_⟩
  intro x w e χ hχ b center B hSize S hF H C₀ V I hI P W R hR A hA
  obtain ⟨O, hO, hCover, M₀, hM₀, hOpen⟩ := openChart (w := w) B hSize hF V hI W hR
  have hM₀nonneg := zero_le_one.trans hM₀
  have hA2 : 1 ≤ A^2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hA 2
  let M := 4 * M₀ * A^2
  have hM : 1 ≤ M := by
    calc
      1 ≤ (4 : ℝ) * 1 * 1 := by norm_num
      _ ≤ M := by dsimp only [M]; gcongr
  refine ⟨M, hM, ?_⟩
  intro N L C T hL hRC r l hl carrier installed g β hβ
  have reached : domain T l r ⊆ O := fun _ hz => hCover hz.1
  have hK : 0 ≤ T.K (leftArm l) :=
    zero_le_one.trans (installed (leftArm l) (by simp)).1
  have rows (i : Fin 6) (hi : i ∈ ({leftArm l, rightArm l} : Finset (Fin 6))) :
      let f := fun z => Canonical.Stations.phase S P (T.arms i r) z
      ∀ z ∈ O, DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ (fderiv ℝ f) z ∧
        ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ 4 * M₀ * (T.K i)^2 := by
    obtain ⟨hKi, y, p, u, date, E, site, bounds, f, hf, hfR, hMatch⟩ := installed i hi
    intro phaseRow z hz
    obtain ⟨hd, hdd, _, hSecond⟩ := hOpen T hL hRC i r hKi site bounds f hf hfR hMatch z hz
    exact ⟨hd, hdd, hSecond.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩
  simpa only [M, max_eq_right hA2] using
    grazing_phasePair_hessian (S := S) r hl hK carrier hM₀nonneg hO reached rows hβ

end QG.Scalar.Measurements.Stations
