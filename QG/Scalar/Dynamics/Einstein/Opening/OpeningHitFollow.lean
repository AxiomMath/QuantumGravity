import QG.Scalar.Laboratory.Newton.Probes.NewtonHitMotion
import QG.Scalar.Dynamics.Einstein.Opening.OpeningHitScale
import QG.Scalar.Dynamics.Einstein.Opening.OpeningLocalTests

/-! Position on both actual partial opening trajectories at the meeting scale. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition QG.Spectral QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private colour_count_error_mono from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoad

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ℕ → Op completedHilbert} {D : Bool → NewtonLocalGroup c}
    {C : ℝ} {near : ℕ → Op completedHilbert}

/-- An entrance detector and the prepared dyadic estimates give both
position tests at the moving count cutoff along each partial trajectory. -/
theorem opening_hit_follow {G : ℕ → Set (Op completedHilbert)}
    (hG : ∀ j P, P ∈ G j → IsStarProjection P)
    (ready : ∀ᶠ j : ℕ in atTop, NewtonHitPrepared c s visible stage K D (G j) j (near j))
    (hC : 0 ≤ C) (hidden : ∀ i, Hidden c visible (K i) C)
    (pos : Position c first near) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 65) f) ≤ L^(1/4 : ℝ) →
      (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + L^(-1/100 : ℝ) ≤ 1 →
      let d := L * normAmp (toEnergy c f)^2
      L^(99/100 : ℝ) ≤ d → d ≤ L →
      ∀ v : completedHilbert.E, ‖v‖ ≤ 1 →
      (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) →
      let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
      (∀ j, d/8 ≤ c.mass*r j ∧ c.mass*r j ≤ 8*d →
        ∃ P ∈ G j, ‖u - P u‖ ≤ (L^8)⁻¹) →
      OpeningLocalPosition c s visible first stage K near D d u := by
  obtain ⟨j₀, prepared⟩ := eventually_atTop.mp ready
  have transfer := eventually_all.mpr fun i : Bool =>
    newton_hit_replace s (stage := stage) hC (hidden i) pos D i
  obtain ⟨d₀, move⟩ := eventually_atTop.mp transfer
  obtain ⟨Q, _, hFlight⟩ := newton_ray_count_pair D (A := 2) zero_lt_two
  filter_upwards [opening_hit_scale c j₀, hFlight,
    newton_ray_initial_count_scaled (c := c) completedSectors (D := 1) le_rfl,
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop Q,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99/100)).eventually_ge_atTop (max 2 d₀)]
    with L scale flight start hL hLarge hMeet
  intro f hf hw h65 hMean d hdLo hdHi v hv hvGraph u choose
  have hTwo : 2 ≤ d := (le_max_left _ _).trans (hMeet.trans hdLo)
  have hd₀ : d₀ ≤ d := (le_max_right _ _).trans (hMeet.trans hdLo)
  have hd : 0 < d := zero_lt_two.trans_le hTwo
  have hL₀ := zero_lt_one.trans_le hL
  have hPrice : (L^8)⁻¹ ≤ (d^8)⁻¹ :=
    inv_anti₀ (pow_pos hd 8) (pow_le_pow_left₀ hd.le hdHi 8)
  have h18 : normAmp (weightAmp (labelWeight 18) f) ≤ 1 * L^(1/4 : ℝ) := by
    simpa only [one_mul] using newton_ray_weight hf hw h65 (m := 18) (by decide)
  have hStart := start hf hw h18 (show
      (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + 1 ≤ 2 by
    linarith only [hMean, Real.rpow_nonneg hL₀.le (-1/100 : ℝ)]) hvGraph
  have hu : ‖u‖ ≤ 1 := by simpa only [u, LinearIsometryEquiv.norm_map] using hv
  let n := ⌈d^4⌉₊
  have hn : 16 ≤ n := by
    have hSixteen : (16 : ℝ) ≤ d^4 := by
      simpa only [show (2 : ℝ)^4 = 16 by norm_num] using
        pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) hTwo 4
    exact_mod_cast hSixteen.trans (Nat.le_ceil (d^4))
  have hCut : ⌈Q*L^2⌉₊ ≤ n := by
    apply Nat.ceil_mono
    calc
      Q*L^2 ≤ L*L^2 := mul_le_mul_of_nonneg_right hLarge (sq_nonneg _)
      _ = L^3 := by ring
      _ ≤ L^((99/100 : ℝ)*4) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = (L^(99/100 : ℝ))^4 := by rw [← Real.rpow_mul_natCast hL₀.le]; norm_num
      _ ≤ d^4 := pow_le_pow_left₀ (Real.rpow_nonneg hL₀.le _) hdLo 4
  intro i F T a t ht w j hj hWindow N _ x hx
  have hTime : |-1/c.hbar*t| ≤ c.hbar⁻¹ := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans_eq
      (by rw [abs_div, abs_neg, abs_one, abs_of_pos c.quantum, one_div])
  obtain ⟨late, _, _, _, cap, cost, _⟩ := scale hdLo hdHi j hWindow
  have hCap : n+1 ≤ ⌊(r j)^5⌋₊ :=
    (Nat.add_le_add_right (Nat.ceil_mono (pow_le_pow_left₀ hd.le hdHi 4)) 1).trans cap
  obtain ⟨P,hP,hInput⟩ := choose j hWindow
  obtain ⟨R,hR,hRQ,hReplacement,accurate⟩ :=
    prepared j late n ⟨hn,hCap⟩ i P hP _ hTime
  let y := (D i).flow (-1/c.hbar*t) a
  let count : Spectrum completedHilbert := (base c).F.number
  have hCount : ‖y - newtonHitQ n y‖ ≤ 3*(d^8)⁻¹ := calc
    _ ≤ ‖y - count.P (Iic (⌈Q*L^2⌉₊ : ℝ)) y‖ :=
      colour_count_error_mono count (Nat.cast_le.mpr hCut) y
    _ ≤ 3*(L^8)⁻¹ := flight u hu hStart i hTime
    _ ≤ _ := mul_le_mul_of_nonneg_left hPrice (by norm_num)
  have hCost := cost.trans hPrice
  refine move d hd₀ i d j hj _ P R u (hG _ _ hP) hR hRQ hu (hInput.trans hPrice) hCount
    (hReplacement.trans (mul_le_mul_of_nonneg_left hCost zero_le_two)) ?_ x hx
  intro b
  have h := accurate d hWindow b
  exact ⟨h.1.trans hCost, h.2.1.trans hCost, h.2.2.trans hCost⟩

end QG.Scalar.Dynamics.Einstein
