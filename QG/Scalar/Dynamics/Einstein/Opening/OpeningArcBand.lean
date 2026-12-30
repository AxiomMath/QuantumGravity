import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcRotation
import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalGraph
import QG.Scalar.Dynamics.Einstein.Opening.OpeningCountLoad

/-! A single count allowance for all dates on the profiled arc. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering
open Canonical.RadialDelay (Windows)
open QG.Geometry (freeEnergy)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {L b : ℕ → ℝ} {W : Windows} {ρ : ℝ}

theorem opening_large_floor (c : Constants) (hL : Tendsto L atTop atTop)
    (hp : ∀ n, 0 < L n) (hb : Tendsto b atTop (𝓝 0))
    (hρ : 0 < ρ) (hr : ∀ n, openingRadius W ρ (L n) < b n)
    (hStage : ∀ᶠ n in atTop, 1 ≤ (W.stage (L n*(b n)^2/(16*c.mass)):ℝ)^(23/32:ℝ)*(b n)^2) :
    ∀ᶠ n in atTop, let d := L n*(b n)^2
      L n^(-1/100:ℝ) ≤ (b n/2)^2 ∧ L n^(-1/100:ℝ) ≤ b n ∧
      L n^(99/100:ℝ) ≤ d ∧ d ≤ L n ∧
      1 ≤ (W.stage (d/(8*c.mass)):ℝ)^(23/32:ℝ)*(b n)^2 := by
  have hZero : subpower atTop L (fun _ => 0) 0 := fun ε _ =>
    Eventually.of_forall fun n => by rw [abs_zero]; exact Real.rpow_nonneg (hp n).le _
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  filter_upwards [opening_floor_prices W hρ hL hZero,hStage,hL.eventually_ge_atTop 1,
    hb.eventually_le_const zero_lt_one,(opening_meeting_scale W hL hb hρ hr).2]
    with n h hs hl hb₁ hd d
  have hLow := (Real.rpow_le_rpow_of_exponent_le hl
    (show (-1/100:ℝ) ≤ -1/10000 by norm_num)).trans (h (hr n)).2.1
  have hbp := (opening_radius_pos W hρ (L n)).trans (hr n)
  have hle : (b n/2)^2 ≤ b n := by nlinarith
  have hnn : 0 ≤ d := mul_nonneg (hp n).le (sq_nonneg _)
  have hInc := W.increasing (div_le_div_of_nonneg_left hnn (by positivity : 0 < 8*c.mass)
    (by linarith : 8*c.mass ≤ 16*c.mass))
  exact ⟨hLow,hLow.trans hle,(Real.rpow_le_rpow_of_exponent_le hl (by norm_num)).trans hd.1,
    hd.2,hs.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hInc) (by norm_num)) (sq_nonneg _))⟩

variable {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {δ a : ℝ} {j : ℕ → ℕ} {i : Bool} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}
    {u : ℕ → Label} {hp : ∀ n, 0 < L n}

/-- The count constant is chosen before the date. The mean and the
physical coefficient use the same label as the displacement. -/
theorem OpeningArc.band (h : OpeningArc C w δ a j i L x f)
    (hx : MiddleInput b x) (hrot : OpeningRotation (lateShear c) hp b u
      (fun n => toEnergy c (x n))) {m : ℕ} (z : Fin m → Label)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n)
    (hρ : 0 < ρ) (hr : ∀ n, openingRadius W ρ (L n) < b n)
    (hStage : ∀ᶠ n in atTop, 1 ≤ (W.stage (L n*(b n)^2/(16*c.mass)):ℝ)^(23/32:ℝ)*(b n)^2) :
    ∃ J > (0:ℝ), ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 1) →
      ∀ᶠ n in atTop, OpeningBand c W J (L n) (L n*(b n)^2) (f n (q n)) := by
  have hb₀ (n : ℕ) := (hu n).2.2
  have floor := opening_large_floor c hL hp hb hρ hr hStage
  have slow : ∀ᶠ n in atTop, L n^(-1/100:ℝ) ≤ (b n)^2 :=
    floor.mono fun n hn => hn.1.trans (by nlinarith)
  obtain ⟨J,hJ,load⟩ := hx.count_load c hL hb hb₀ slow
  refine ⟨J,hJ,?_⟩
  intro q hq
  have hTime (n : ℕ) : q n ∈ Icc (-1:ℝ) 1 := by
    have ht := hq n
    rw [uIcc_of_le zero_le_one] at ht
    exact ⟨(by norm_num : (-1:ℝ) ≤ 0).trans ht.1,ht.2⟩
  have rot := h.rotation hx hb₀ hrot hTime
  have sq := opening_norm_square hb₀ (fun n => (hu n).2.1) rot.1 (rot.close z hb hu 0)
  obtain ⟨D,_,hD⟩ := (h.input hx tendsto_id hTime).size 65
  have hSmall := (hb.const_mul D).eventually_le_const (by rw [mul_zero]; exact zero_lt_one)
  filter_upwards [floor,load,h.growth 1,sq.2 (1/4000) (by norm_num),hD,hSmall,
    hL.eventually_ge_atTop 1] with n hf hl hg hSq hSize hs hLarge
  have hValid := h.valid n (q n)
  have hWeight := h.weighted n (q n)
  obtain ⟨A,_,hA,hMean,hGuard⟩ := hl hValid (hWeight 1) (hg _ (hTime n))
  have hd : 0 ≤ L n*(b n)^2 := mul_nonneg (hp n).le (sq_nonneg _)
  have hEnergy : Amplitude (toEnergy c (f n (q n))) := by
    have h₀ := rot.1 n 0
    change Amplitude (fun k => ScalarModel.bracket k ^ (0 : ℕ) • toEnergy c (f n (q n)) k) at h₀
    simpa only [pow_zero,one_smul] using h₀
  refine ⟨hValid,hWeight,hEnergy,hf.1.trans ?_,
    hSize.trans (hs.trans (Real.one_le_rpow hLarge (by norm_num))),?_,
    A,hA,hMean,hGuard _ (by linarith only [hd]) hf.2.2.2.2,?_⟩
  · nlinarith only [(abs_le.mp hSq).1,sq_nonneg (b n)]
  · rw [← mul_sub,abs_mul,abs_of_pos (hp n)]
    exact (mul_le_mul_of_nonneg_left hSq (hp n).le).trans_eq (by ring)
  · intro hHigh
    rw [mul_div_cancel_left₀ _ (hp n).ne'] at hHigh
    exact hGuard _ (by linarith only [hd]) hHigh

end QG.Scalar.Dynamics.Einstein
