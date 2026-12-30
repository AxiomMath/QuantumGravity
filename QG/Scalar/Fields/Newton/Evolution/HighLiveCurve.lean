import QG.Scalar.Fields.Newton.Evolution.HighLiveRaw
import QG.Scalar.Fields.Newton.Activation.HighShellCurve
import QG.Scalar.Fields.Newton.Cubic.HighOrbitLabels
import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryKick

/-! Uniform date and column assumptions on the retained live dyads. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Dynamics.Radiation
open Canonical.CellRegion (scale)
open QG.Scalar.Dynamics.Einstein (MiddleInput)
open QG.Scalar.Laboratory (newton_energy_label)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Testing every date selection gives an eventual bound uniform in the date. -/
private theorem high_live_uniform_date {P : ℕ → ℝ → Prop}
    (h : ∀ s : ℕ → ℝ, ∀ᶠ n in atTop, P n (s n)) : ∀ᶠ n in atTop, ∀ s, P n s := by
  classical
  let s (n : ℕ) : ℝ := if bad : ∃ t, ¬ P n t then bad.choose else 0
  filter_upwards [h s] with n hn
  intro t
  by_contra ht
  have bad : ∃ u, ¬ P n u := ⟨t, ht⟩
  exact bad.choose_spec (by simpa only [s, dite_eq_left bad] using hn)

private theorem high_live_weight_tendsto {x : ℕ → Amp} {b : ℕ → ℝ}
    (hx : MiddleInput (fun n => |b n|) x) (hb : Tendsto b atTop (𝓝 0)) (p : ℕ) :
    Tendsto (fun n => normAmp (weightAmp (labelWeight p) (x n))) atTop (𝓝 0) := by
  obtain ⟨D, _, hD⟩ := hx.size p
  refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) hD ?_
  simpa only [abs_zero, mul_zero] using hb.abs.const_mul D

private theorem high_live_energy_tendsto (c : Constants) {x : ℕ → Amp} {b : ℕ → ℝ}
    (hx : MiddleInput (fun n => |b n|) x) (hb : Tendsto b atTop (𝓝 0)) (p : ℕ) :
    Tendsto (fun n => xNorm p (toEnergy c (x n))) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _)
    (.of_forall fun n => (newton_energy_label c p (hx.valid n) (hx.weighted n (p+1))).2) ?_
  simpa only [mul_zero] using (high_live_weight_tendsto hx hb (p+1)).const_mul (Real.sqrt c.hbar)

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
  {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ} {i : ℕ → ℕ}
  (hW : TrialOnsets S.design.windows)
  (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x)
  (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
    (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
  (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
    (L n*xNorm 0 (toEnergy c (x n))^2) (B n) ∧ i n ∈ B n)

include hW hL hFloor hLive

/-- Bounded incident strengths use the actual moving stage radius.
No decay of the individual label norms is needed. -/
theorem high_orbit_curve {I : Set ℝ} {y : ℕ → ℝ → Amp}
    (hBound : ∀ᶠ n in atTop, |b n| ≤ 1)
    (hCap : ∀ᶠ n in atTop, xNorm 0 (toEnergy c (x n))^2 ≤ 2)
    (hSmall : ∀ᶠ n in atTop, ∀ s, xNorm 2 (y n s) ≤ Real.sqrt (c.mass*S.blocks.a) / 4)
    (hEntry : ∀ s : ℕ → ℝ, BroadEntry c L b (fun n => toAmp c (y n (s n))))
    (hPath : ∀ᶠ n in atTop, ∀ s,
      SmoothEnergy (y n s) ∧ Amplitude (toAmp c (y n s)) ∧
        L n*xNorm 0 (y n s)^2 ∈ Icc (31/32*(L n*xNorm 0 (toEnergy c (x n))^2))
          (33/32*(L n*xNorm 0 (toEnergy c (x n))^2)))
    (hContinuous : ∀ᶠ n in atTop,
      Continuous (fun s => ampLp (toAmp c (y n s))) ∧
        ∀ p, Continuous (fun s => ampLp (weightAmp (labelWeight p) (toAmp c (y n s))))) :
    HighShellCurve c S.design.windows S.blocks.a I L (fun n => scale (i n)) y ∧
    (∀ᶠ n in atTop, ∀ s ∈ I, L n^(99/100:ℝ)/4 ≤ L n*xNorm 0 (y n s)^2) ∧
    (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ s : ℕ → ℝ, (∀ᶠ n in atTop, s n ∈ I) →
      BroadIntervals c S.design.windows (L ∘ φ) (fun n => y (φ n) (s n))) := by
  have hScale := high_orbit_scale S hW hL hFloor hLive hCap
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [hPath, hContinuous, hScale, hSmall, hL.eventually_ge_atTop 0]
      with n hPath hContinuous hn hSmall hl
    refine ⟨fun s => ⟨(hPath s).1, (hPath s).2.1⟩,
      fun s p => (hEntry (fun _ => s)).input.weighted n p,
      hContinuous.1, hContinuous.2, hSmall, ?_⟩
    intro s
    have hNear := hn.2 _ (hPath s).2.2
    have hPos : 0 ≤ L n*xNorm 0 (y n s)^2 := mul_nonneg hl (sq_nonneg _)
    constructor <;> linarith only [hNear.1, hNear.2, hPos]
  · intro p
    filter_upwards [high_orbit_weight hL hBound hEntry S.design.windows p, hScale] with n hw hn
    exact fun s _ => (hw s).trans (add_le_add_left hn.1.stageLower 1)
  · filter_upwards [hPath, hFloor, hL.eventually_ge_atTop 0] with n hp hf hl
    intro s _
    have hMoved := (hp s).2.2.1
    have hPower : 0 ≤ L n^(99/100:ℝ) := Real.rpow_nonneg hl _
    linarith only [hMoved, hf.2, hPower]
  · intro φ hφ s _
    exact (high_orbit_labels hL hBound hEntry
      (hPath.mono fun _ hn t => ⟨(hn t).1,(hn t).2.1⟩) S.design.windows hφ s).2

omit hW hL hFloor hLive in
theorem high_live_cap (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x) :
    ∀ᶠ n in atTop, xNorm 0 (toEnergy c (x n))^2 ≤ 2 := by
  filter_upwards [(high_live_energy_tendsto c hx.input hb 0).eventually_le_const zero_lt_one]
    with n hn
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2).trans (by norm_num)

include hb hx

/-- Every point of a shrinking arc meets the two-edge hypotheses. -/
theorem high_live_curve {I : Set ℝ} {y : ℕ → ℝ → Amp}
    (hEntry : ∀ s : ℕ → ℝ, BroadEntry c L b (fun n => toAmp c (y n (s n))))
    (hPath : ∀ᶠ n in atTop, ∀ s,
      SmoothEnergy (y n s) ∧ Amplitude (toAmp c (y n s)) ∧
        L n*xNorm 0 (y n s)^2 ∈ Icc (31/32*(L n*xNorm 0 (toEnergy c (x n))^2))
          (33/32*(L n*xNorm 0 (toEnergy c (x n))^2)))
    (hContinuous : ∀ᶠ n in atTop,
      Continuous (fun s => ampLp (toAmp c (y n s))) ∧
        ∀ p, Continuous (fun s => ampLp (weightAmp (labelWeight p) (toAmp c (y n s))))) :
    HighShellCurve c S.design.windows S.blocks.a I L (fun n => scale (i n)) y ∧
    (∀ᶠ n in atTop, ∀ s ∈ I, L n^(99/100:ℝ)/4 ≤ L n*xNorm 0 (y n s)^2) ∧
    (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ s : ℕ → ℝ, (∀ᶠ n in atTop, s n ∈ I) →
      BroadIntervals c S.design.windows (L ∘ φ) (fun n => y (φ n) (s n))) := by
  have hMass : 0 < c.mass*S.blocks.a :=
    mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) S.blocks.a_pos
  have hRadius : 0 < Real.sqrt (c.mass*S.blocks.a) / 4 :=
    div_pos (Real.sqrt_pos.mpr hMass) (by norm_num)
  have hSmall : ∀ᶠ n in atTop, ∀ s, xNorm 2 (y n s) ≤ Real.sqrt (c.mass*S.blocks.a) / 4 := by
    apply high_live_uniform_date
    intro s
    refine ((high_live_energy_tendsto c (hEntry s).input hb 2).eventually_le_const hRadius).mono ?_
    intro n hn
    exact (Geometry.xNorm_eq_of_ae 2 (toEnergy_toAmp c (y n (s n)))).symm.trans_le hn
  exact high_orbit_curve S hW hL hFloor hLive (hb.abs.eventually_le_const (by simp))
    (high_live_cap hb hx) hSmall hEntry hPath hContinuous

/-- The incident energy label itself satisfies the shell-curve hypotheses
on any time set when held constant in the date. -/
theorem high_live_constant (I : Set ℝ) :
    HighShellCurve c S.design.windows S.blocks.a I L (fun n => scale (i n)) (fun n _ => toEnergy c (x n)) := by
  refine (high_live_curve S hW hL hb hx hFloor hLive (I := I)
    (y := fun n _ => toEnergy c (x n)) (fun _ => QG.Scalar.Dynamics.Einstein.orbit_entry_energy hx) ?_
    (.of_forall fun _ => ⟨continuous_const,fun _ => continuous_const⟩)).1
  filter_upwards [(hx.labels hL hb S.design.windows).1.smooth,hL.eventually_ge_atTop 0]
    with n hs hl s
  have hd : 0 ≤ L n*xNorm 0 (toEnergy c (x n))^2 := mul_nonneg hl (sq_nonneg _)
  exact ⟨hs.1,hs.2,by constructor <;> linarith only [hd]⟩

end QG.Scalar.Fields
