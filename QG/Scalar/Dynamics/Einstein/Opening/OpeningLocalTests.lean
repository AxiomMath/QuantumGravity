import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayTests
import QG.Scalar.Dynamics.Einstein.Opening.OpeningCountGap
import QG.Scalar.Dynamics.Einstein.Opening.OpeningCountPair
import QG.Scalar.Dynamics.Einstein.Opening.OpeningVisible

/-! Local tests at the meeting scale along the actual opening orbit. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The two position tests on the actual partial local orbits use the
energy and number cuts at the meeting scale. -/
def OpeningLocalPosition (c : Constants) (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (K : Bool → ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (D : Bool → NewtonLocalGroup c) (d : ℝ) (u : completedHilbert.E) : Prop :=
  let E : Spectrum completedHilbert := (base c).F.energy
  let P := E.P (newtonColourBand d 10)
  let n := ⌈d^4⌉₊
  ∀ i : Bool,
    let F := (D i).row n
    let T := newtonColourVisible c visible stage (K i) d n
    let a := if i then (D false).flow (-1/c.hbar) u else u
    ∀ t ∈ Icc (0 : ℝ) 1,
      let w := newtonLocalCut c d d ((D i).flow (-1/c.hbar*t) a)
      ∀ j ≥ first, d/8 ≤ c.mass*r j ∧ c.mass*r j ≤ 8*d →
        let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
        (∃ x, N (P x) ≠ 0) → ∀ x, x = w ∨ x = N w →
          let y := (F - T) x
          ‖near j x - x‖ ≤ (d^7)⁻¹ ∧ ‖near j y - y‖ ≤ d⁻¹/2

variable {c : Constants} {s : Schedule} {visible first : ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {C : ℝ} {N q j₀ : ℕ} {ε : ℝ} {W : Canonical.RadialDelay.Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c}

local notation "windowStage" => (fun i : ℕ => W.stage (r i))

/-- The count and soft-leg estimates at the incident scale supply all
three local tests at the meeting scale, for both colours and all partial times. -/
theorem opening_local_tests (rotation : NewtonLocalRotation Z D)
    (spectators : ∀ i, NewtonRaySpectators c visible (K i))
    (pos : Position c first near) (hC : 0 ≤ C)
    (hidden : ∀ i, Hidden c visible (K i) C)
    (raw : ∀ i, Raw c visible first windowStage (K i) (H i) C)
    (rows : NewtonRaySum Z H) {J : ℝ} (hJ : 0 < J) :
    ∀ᶠ L : ℝ in atTop, ∀ {A : ℝ}, L^(-1/100 : ℝ) ≤ A → A ≤ 1 →
      ∀ {f : Amp}, Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 65) f) ≤ L^(1/4 : ℝ) →
      (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + L^(-1/100 : ℝ) ≤ A →
      let d := L * normAmp (toEnergy c f)^2
      L^(99/100 : ℝ) ≤ d → d ≤ L → A*L^2 ≤ J*openingSubtractionLoad c W d →
      ∀ {v : completedHilbert.E}, (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8 : ℝ))) v = v →
      ‖v‖ ≤ 1 → (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) →
      let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
      OpeningLocalPosition c s visible first windowStage K near D d u →
      ∀ i, NewtonLocalTests c s visible first windowStage (K i) (H i) near (D i) d d
        (if i then (D false).flow (-1/c.hbar) u else u) := by
  obtain ⟨Q, hQ, flight⟩ := opening_count_pair D
  have hCap : 0 < Q*J+2 := by positivity
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  have hStageArg : Tendsto (fun d : ℝ => d/(8*c.mass)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have hLoad : ∀ᶠ d : ℝ in atTop, 1 ≤ openingSubtractionLoad c W d := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), (W.unbounded.comp hStageArg).eventually_ge_atTop 1]
      with d hd hStage
    have hWeight : 1 ≤ (W.stage (d/(8*c.mass)) : ℝ)^(23/32 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hStage) (by norm_num)
    exact (one_le_pow₀ hd (n := 2)).trans (le_mul_of_one_le_left (sq_nonneg d) hWeight)
  have errors := eventually_all.mpr fun i => newton_ray_errors (stage := windowStage) hC (hidden i) pos (D i)
  have rawError := eventually_all.mpr fun i => newton_ray_raw_error hC (raw i) (D i)
  obtain ⟨d₀, atMeeting⟩ := eventually_atTop.mp
    ((opening_guarded_rows rotation spectators hC hidden hCap).and
      (errors.and (rawError.and ((newton_ray_raw rotation rows (b := 1) (B := 1) one_pos one_pos).and hLoad))))
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop Q,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99/100)).eventually_ge_atTop d₀,
    flight, opening_count_gap (c := c) completedSectors (D := 1) le_rfl,
    newton_ray_leg_cut c, newton_ray_vacuum_pair rotation (B := 1) one_pos]
    with L hL hLarge hMeet move start cut preserve
  intro A hALower hAUpper f hf hw h65 ha d hdLower hdUpper hCountLoad v hv hvN hvG u tests i t ht
  have hL₀ := zero_lt_one.trans_le hL
  have hd₀ := (Real.rpow_pos_of_pos hL₀ _).trans_le hdLower
  have hA₀ := (Real.rpow_pos_of_pos hL₀ _).trans_le hALower
  obtain ⟨hGuard, applyError, bound, read, hLoad⟩ := atMeeting d (hMeet.trans hdLower)
  have hStart := start hf hw (by
    simpa only [one_mul] using newton_ray_weight hf hw h65 (m := 18) (by decide)) ha hvG
  have hu : ‖u‖ ≤ 1 := by simpa only [u, LinearIsometryEquiv.norm_map] using hvN
  have hTime : |-1/c.hbar*t| ≤ c.hbar⁻¹ := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans_eq
      (by rw [abs_div, abs_neg, abs_one, abs_of_pos c.quantum, one_div])
  have hPrice : (L^8)⁻¹ ≤ (d^8)⁻¹ :=
    inv_anti₀ (pow_pos hd₀ 8) (pow_le_pow_left₀ hd₀.le hdUpper 8)
  have hCount := (move hALower hAUpper u hu hStart i hTime).trans
    (mul_le_mul_of_nonneg_left hPrice (by norm_num : (0 : ℝ) ≤ 3))
  obtain ⟨z, hz, hSoft⟩ := cut hf hw h65 v hv hvN
  obtain ⟨k, hk, hCeil, hFloor, y, hy, hVac⟩ :=
    preserve hd₀ (by simpa only [one_mul] using hdUpper) hz hSoft i (-1/c.hbar*t)
  have hn : ⌈Q*(A*L^2)⌉₊ ≤ ⌈d^4⌉₊ := by
    apply Nat.ceil_mono
    calc
      _ ≤ L * (1*L^2) := mul_le_mul hLarge (mul_le_mul_of_nonneg_right hAUpper (sq_nonneg L))
        (mul_nonneg hA₀.le (sq_nonneg L)) hL₀.le
      _ = L^3 := by ring
      _ ≤ L^((99/100 : ℝ)*4) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = (L^(99/100 : ℝ))^4 := by rw [← Real.rpow_mul_natCast hL₀.le]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hL₀.le _) hdLower 4
  have hBudget : (⌈Q*(A*L^2)⌉₊ : ℝ) + 1 ≤ (Q*J+2)*openingSubtractionLoad c W d := by
    calc
      _ ≤ Q*(A*L^2) + 2 := by
        linarith only [Nat.ceil_lt_add_one (mul_nonneg hQ.le (mul_nonneg hA₀.le (sq_nonneg L)))]
      _ ≤ Q*(J*openingSubtractionLoad c W d) + 2*openingSubtractionLoad c W d := add_le_add
        (mul_le_mul_of_nonneg_left hCountLoad hQ.le)
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hLoad (by norm_num : (0 : ℝ) ≤ 2))
      _ = _ := by ring
  have hRadius : d^(183/256 : ℝ) ≤ (2 : ℝ)^(k*k) :=
    (Real.rpow_le_rpow hd₀.le hdUpper (by norm_num)).trans hFloor
  dsimp only [NewtonColourTests]
  intro j hj hWindow hActive x hx
  obtain ⟨hNear, hDiff⟩ := tests i t ht j hj hWindow hActive x hx
  obtain ⟨hX, w, hErr, hW, hBand, hFixed⟩ :=
    newton_ray_placement c s j k (d := d) hn hCount (hy.trans hPrice) hVac x hx
  obtain ⟨hP, hM, hPF, hMF, hPT, hMT, _⟩ :=
    hGuard i j hWindow hk hCeil hn hBudget hW hBand hFixed
  have hw := finiteCount_mono hn hW
  obtain ⟨right, left⟩ := applyError i d j hj x w hX hw hErr hP hM hPF hMF hPT hMT hNear hDiff
  have hRaw := read (by rw [one_mul] : 1*d ≤ d) (by rw [one_mul] : d ≤ 1*d)
    i j hWindow hk hRadius hw hBand hFixed
  exact ⟨right, bound i j hj x w hX hw hErr hRaw, left⟩

end QG.Scalar.Dynamics.Einstein
