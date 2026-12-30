import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervals
import QG.Scalar.Dynamics.Einstein.Opening.OpeningForceInterval
import QG.Scalar.Dynamics.Einstein.Opening.OpeningGrowth
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSpeedSupport
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleLabels
import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourUniform

/-! The physical interval budget propagates through the signed opening arc. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open Canonical.RadialDelay (Windows legEnergy)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open QG.Scalar.Integration.RegisteredQuiet (scaleCost)
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ : ℕ} {W : Windows}
    {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {δ a : ℝ} {j : ℕ → ℕ}
    {z : Bool} {L b : ℕ → ℝ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}

/-- At arbitrary selected signed dates, the interval price increases by at most
one copy of the uniform forcing allowance. -/
theorem OpeningArc.intervals (h : OpeningArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hL : Tendsto L atTop atTop) (hx : OpeningIntervals c L x)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {s : ℕ → ℝ}
    (hs : ∀ n, s n ∈ Icc (-1:ℝ) 1) :
    OpeningIntervals c (L ∘ φ) (fun n => f (φ n) (s n)) := by
  obtain ⟨K, hK, hStart⟩ := hx
  refine ⟨K+1, by positivity, ?_⟩
  filter_upwards [hφ.eventually h.motion, hφ.eventually hStart,
    (hL.comp hφ).eventually (opening_force_interval C hw)] with n hMotion hStart hForce
  obtain ⟨hn, M, T, hRet, hMotion⟩ := hMotion
  intro lo hi hlo hOrder hHi hWidth
  let S := (legEnergy c) ⁻¹' Icc lo hi
  have hS : MeasurableSet S := measurableSet_Icc.preimage (by unfold legEnergy; fun_prop)
  let g (q : ℝ) := openingSpeed C w δ a (j (φ n)) M T hn (h.valid (φ n) q)
  let u (q : ℝ) := openingForce C w δ a (j (φ n)) M T hn (h.valid (φ n) q)
  have hg (q : ℝ) := opening_speed_support C w δ a (j (φ n)) M T hn
    (h.valid (φ n) q) (h.weighted (φ n) q)
  have hu (q : ℝ) := opening_force_valid C w δ a (j (φ n)) M T hn
    (h.valid (φ n) q) (h.weighted (φ n) q)
  have hMove := opening_energy_indicator c hS (A := L (φ n)^(-1/200:ℝ))
    (zero_lt_one.trans_le hn) (f := f (φ n)) (g := g) (u := u)
    (h.valid (φ n)) (fun q => h.weighted (φ n) q 1)
    (fun q _ => (hg q).1) (fun q _ => (hg q).2.1 1)
    (fun q _ => (hu q).1) (fun q _ => (hu q).2 1)
    (fun q hq => (hMotion q hq).2 1)
    (fun q _ => opening_speed_diagonal C w δ a (j (φ n)) M T hn (h.valid (φ n) q))
    (fun q hq => hForce hn δ a (j (φ n)) z M T hRet (h.valid (φ n) q)
      (h.weighted (φ n) q) (hMotion q hq).1 lo hi hlo hOrder hHi hWidth) (s n) (hs n)
  rw [h.start] at hMove
  calc
    _ ≤ normAmp (S.indicator (toEnergy c (x (φ n)))) + L (φ n)^(-1/200:ℝ) := hMove
    _ ≤ K*L (φ n)^(-1/200:ℝ) + L (φ n)^(-1/200:ℝ) :=
      add_le_add (hStart lo hi hlo hOrder hHi hWidth) le_rfl
    _ = _ := by rw [Function.comp_apply, add_mul, one_mul]

private theorem opening_interval_stage_price (W : Windows) {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ l : ℝ in atTop, K*l^(-1/200:ℝ) ≤ 1/(1+(W.stage l:ℝ))^4 := by
  have hK₁ : 0 < K+1 := by positivity
  have hCost : ∀ᶠ l : ℝ in atTop, scaleCost l ^ 4 ≤ (1/(K+1))*l^(1/200:ℝ) := by
    simpa only [mul_one] using scaleCost_pow_eventually_le one_pos
      (by norm_num : (0:ℝ) < 1/200) (one_div_pos.mpr hK₁) 4
  filter_upwards [W.slow, eventually_ge_atTop (1:ℝ), hCost] with l hStage hl hCost
  have hl₀ := zero_lt_one.trans_le hl
  let d : ℝ := 1+(W.stage l:ℝ)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hLog : Real.log (1+l) ≤ Real.log (2+l) :=
    Real.log_le_log (by positivity) (by linarith)
  have hStageCost : d ≤ scaleCost l := by
    dsimp only [d, scaleCost]
    linarith
  have hDen : d^4 ≤ (1/(K+1))*l^(1/200:ℝ) :=
    (pow_le_pow_left₀ hd.le hStageCost 4).trans hCost
  apply (le_div_iff₀ (pow_pos hd 4)).mpr
  calc
    _ ≤ (K*l^(-1/200:ℝ))*((1/(K+1))*l^(1/200:ℝ)) :=
      mul_le_mul_of_nonneg_left hDen (by positivity)
    _ = (K/(K+1))*(l^(-1/200:ℝ)*l^(1/200:ℝ)) := by ring
    _ ≤ 1 := by
      rw [← Real.rpow_add hl₀]
      norm_num
      exact (div_le_iff₀ hK₁).mpr (by linarith)

/-- The signed opening arc supplies Theorem 4's label and interval bounds along every
sequence of selected dates. -/
theorem OpeningArc.labels (h : OpeningArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hL : Tendsto L atTop atTop) (hx : OpeningIntervals c L x)
    (hIn : MiddleInput b x) (hb : Tendsto b atTop (𝓝 0)) {t : ℝ} (ht : |t| ≤ 1) :
    BroadColourLabels c W L t (fun n s => toEnergy c (f n s)) := by
  intro φ hφ s hs
  have hs' (n : ℕ) : s n ∈ Icc (-1:ℝ) 1 :=
    uIcc_subset_Icc (by norm_num : (0:ℝ) ∈ Icc (-1) 1) (abs_le.mp ht) (hs n)
  obtain ⟨hLabels, hInfra, _⟩ := (h.input hIn hφ hs').labels (c := c) (hL.comp hφ) (hb.comp hφ)
  obtain ⟨K, hK, hPrice⟩ := h.intervals hw hL hx hφ hs'
  refine ⟨hLabels, ?_, hInfra⟩
  filter_upwards [hPrice, (hL.comp hφ).eventually (opening_interval_stage_price W hK)]
    with n hn hStage lo hi hlo hOrder hHi hWidth
  exact (hn lo hi hlo hOrder hHi hWidth).trans hStage

end QG.Scalar.Dynamics.Einstein
