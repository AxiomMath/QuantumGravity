import QG.Scalar.Fields.Newton.Evolution.HighMenuJets
import QG.Scalar.Fields.Newton.Evolution.HighSolvedUnit
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuImage

/-! A single laboratory extension for both the order-one and the shrinking signed
histories. Its choice precedes the entrance menu, the duration and the physical incident
list. `sp:II:dy:selected`. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open Canonical.CellRegion (scale)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)

include ha hWide hAngular

/-- The reached position uses the actual clamped endpoint, including
at moving signed dates. The same image works at every strength. -/
theorem high_solved_menu :
    ∃ G : ℕ → Set RealFrameAmbient → Set RealFrameAmbient,
    (∀ n H, TotallyBounded H → TotallyBounded (G n H)) ∧
    ∃ δ > (0:ℝ), ∀ {L s : ℕ → ℝ} {x p : ℕ → Amp} {B : ℕ → Finset ℕ} {τ : ℝ}
      {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp},
      Tendsto L atTop atTop → MiddleInput (fun _ => 1) x → 0 ≤ τ →
      (∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ L n*xNorm 0 (toEnergy c (x n))^2) →
      (∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
        (L n*xNorm 0 (toEnergy c (x n))^2) (B n)) →
      (∀ᶠ n in atTop, ∃ hl : 0 < L n,
        HighSolvedArc S trial hl (B n) (x n) τ (y n) (z n) (grad n)) →
      (∀ᶠ n in atTop, (1+(τ+1))*xNorm 6 (toEnergy c (x n)) ≤ δ) →
      (∀ᶠ n in atTop, |s n| ≤ τ ∧ p n = toAmp c (z n (s n))) →
      BroadLabImage G L x p := by
  obtain ⟨r₀,D,hr₀,hD,I,hJets⟩ := high_menu_jets S trial ha hWide hAngular
  have ha₀ := S.blocks.a_pos
  let ρ := (orbit_menu_germ c ha₀).choose
  have hρ : 0 < ρ := (orbit_menu_germ c ha₀).choose_spec.1
  let r := min (min 1 r₀) (min ((1/2)/D) ρ)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hOne : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr' : r ≤ r₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hScale : r ≤ ρ := (min_le_right _ _).trans (min_le_right _ _)
  have hSmall : D*r ≤ 1/2 :=
    (le_div_iff₀' hD).mp ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨G,hG,hImage⟩ := orbit_menu_image ha₀ S.design trial.stages hr hOne hD.le hSmall hScale
    (fun {_} hl => highTrialRow S.design trial.stages hl) (high_menu_reading S trial)
    I (hJets hr')
  obtain ⟨δ,hδ,hBound⟩ := high_solved_unit_control S trial ha hWide hAngular
    (show 0 < r/128 by positivity)
  refine ⟨G,hG,δ,hδ,?_⟩
  intro L s x p B τ y z grad hL hx hτ hFloor hLive hArc hSize hExit
  obtain ⟨K,_,hEst⟩ := hBound hL hx hτ hFloor hLive hArc hSize
  have hMass := mul_pos (planck_pos c) ha₀
  have hScales := hL.eventually (high_live_scales hMass (max S.blocks.trialPower I))
  have hLarge := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)).comp hL).eventually_ge_atTop 1
  let l (n : ℕ) := max (L n) 1
  have hl (n : ℕ) : 0 < l n := zero_lt_one.trans_le (le_max_right _ _)
  have he : l =ᶠ[atTop] L := (hL.eventually_ge_atTop 1).mono fun _ hn => max_eq_left hn
  have hTop := hL.congr' he.symm
  have hPath : ∀ᶠ n in atTop, y n 0 = toEnergy c (x n) ∧ (∀ t, SmoothEnergy (y n t)) ∧
      solves 2 (grad n) (toEnergy c (x n)) (y n) τ := by
    filter_upwards [hArc] with n hn
    obtain ⟨_,H⟩ := hn
    exact ⟨H.initial,H.smooth,H.solution.1,
      fun t ht => H.solution.2 t (abs_le.mp ((abs_le.mpr ht).trans (lt_add_one _).le))⟩
  have hEqBank {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (B : Finset ℕ) (e : a = b) :
      highBank S trial ha B = highBank S trial hb B := by
    subst b
    rfl
  have h : BroadLabImage G l x p := by
    refine hImage (s := s) (B := B) (K := K) hTop hl hx.valid hx.weighted ?_ hPath ?_ ?_
    · filter_upwards [he,hArc,hScales,hFloor,hLive] with n he' hn hS hF hB
      rw [he']
      exact ⟨hB.card hMass,hS hn.choose_spec.incident.2 hF hB⟩
    · filter_upwards [he,hArc,hEst,hLarge,hFloor] with n he' hn hN hOne' hF t ht
      obtain ⟨hln,H⟩ := hn
      obtain ⟨hSix,hThree,hLow⟩ := hN t (ht.trans (lt_add_one _).le)
      obtain ⟨hSmooth,hGrad⟩ := H.gradient t
      refine ⟨hSix,?_,hSmooth,hThree,hLow,?_⟩
      · have hLower := (H.collar t).1
        rw [H.agree t ht] at hLower
        rw [he',← xNorm_zero_eq_normAmp]
        have hMin := le_trans (show 1 ≤ L n^(99/100:ℝ) from hOne') hF
        linarith only [hMin,hLower]
      · rw [← hEqBank (hl n) hln (B n) he'] at hGrad
        exact hGrad
    · filter_upwards [hArc,hExit] with n h e
      rw [e.2,h.choose_spec.agree (s n) e.1]
      exact ⟨e.1,rfl⟩
  filter_upwards [h,he] with n hn he'
  simpa only [he'] using hn

end QG.Scalar.Fields
