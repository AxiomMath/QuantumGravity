import QG.Scalar.Fields.Newton.Activation.HighSelectedRaw
import QG.Scalar.Fields.Newton.Evolution.HighLiveShell
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry

/-! The same retained Taylor and Gram operators work throughout a
small relative neighbourhood of the actual incident energy. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion QG.Scalar.Dynamics.Radiation
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order xNorm_zero_eq_normAmp)
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ} {i : ℕ → ℕ}
    (hW : TrialOnsets S.design.windows)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n) ∧ i n ∈ B n)

include hW hL hFloor hLive

/-- The dyadic bounds use just the incident free energy. -/
theorem high_orbit_scale
    (hCap : ∀ᶠ n in atTop, xNorm 0 (toEnergy c (x n))^2 ≤ 2) :
    ∀ᶠ n in atTop, let d := L n*xNorm 0 (toEnergy c (x n))^2
      HighNearScale S.design.windows (L n) (i n) ∧
      ∀ d' ∈ Icc (31/32*d) (33/32*d),
        d'/2 ≤ c.mass*S.blocks.a*scale (i n) ∧ c.mass*S.blocks.a*scale (i n) ≤ 2*d' := by
  have ha : 0 < c.mass*S.blocks.a :=
    mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) S.blocks.a_pos
  filter_upwards [hL.eventually (high_near_scale hW ha zero_lt_one 0 0),hFloor,hLive,
    hL.eventually_gt_atTop 0,hCap] with n price hf hl hp hSize
  intro d
  have hd : 0 < d := (Real.rpow_pos_of_pos hp _).trans_le hf.2
  have move (d' : ℝ) (h : d' ∈ Icc (31/32*d) (33/32*d)) :=
    (hl.1.move hd h).1 (i n) hl.2
  refine ⟨?_,move⟩
  have hm := move d ⟨by linarith,by linarith⟩
  exact (price _ hSize (by rw [one_mul]; exact hf.1.le)
    ((div_le_self (Real.rpow_nonneg hp.le _) (by norm_num : (1:ℝ) ≤ 4)).trans hf.2)
    (i n) (by change d/4 ≤ _; linarith only [hm.1,hd])
    (by change _ ≤ 4*d; linarith only [hm.2,hd])).2.2

include hb hx

/-- Uniform scales on a dyad chosen from the shrinking incident list. -/
theorem high_live_scale :
    ∀ᶠ n in atTop, let d := L n*xNorm 0 (toEnergy c (x n))^2
      HighNearScale S.design.windows (L n) (i n) ∧
      ∀ d' ∈ Icc (31/32*d) (33/32*d),
        d'/2 ≤ c.mass*S.blocks.a*scale (i n) ∧ c.mass*S.blocks.a*scale (i n) ≤ 2*d' := by
  apply high_orbit_scale S hW hL hFloor hLive
  have hy := (hx.labels hL hb S.design.windows).1
  filter_upwards [hy.smooth,hy.small.eventually_le_const zero_lt_one] with n hs hSize
  have he : xNorm 0 (toEnergy c (x n)) ≤ 1 := by
    rw [xNorm_zero_eq_normAmp]
    exact (amplitude_norm_of_order (hs.1 1)).2.trans hSize
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2).trans (by norm_num)

include trial in
/-- At the incident centre both edge expansions apply to every retained
dyad, including general weighted inputs for the response calculation. -/
theorem high_live_raw {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highStageRate old (highRawCost c S.blocks.a bits ℓ) j ≤ |rate j|)
    {q : ℝ} (edge : q = 1 ∨ q = 2) (hq : 1 ≤ q) :
    let j n := S.design.windows.stage (scale (i n))
    let op n := highEdgeOps c S.blocks.a_pos bits ℓ (j n) (scale (i n)) hq
    let w n f := newtonDyadWick S.design S.blocks.a (fun k => bits k) ℓ f (L n) (i n) q
    let y (n : ℕ) (_ : ℝ) := toEnergy c (x n)
    (∃ U Q, HighExpansion c univ L y (fun n => (op n).1) (fun n f => (w n f).1) U Q) ∧
    (∃ U Q, HighExpansion c univ L y (fun n => (op n).2.1) (fun n f => (w n f).2.1) U Q) ∧
    (∃ U Q, HighExpansion c univ L y (fun n => (op n).2.2) (fun n f => (w n f).2.2) U Q) := by
  intro j op w y
  have h := high_live_scale S hW hL hb hx hFloor hLive
  refine And.imp HighJet.expansion (And.imp HighJet.expansion HighJet.expansion) ?_
  refine high_selected_raw S trial windows hRate hL (h.mono fun _ hn => hn.1)
    (y := y) ?_ univ edge hq
  filter_upwards [h,(hx.labels hL hb S.design.windows).1.smooth,hL.eventually_gt_atTop 0]
    with n hn hs hl
  refine ⟨fun _ => hs,?_,continuous_const (y := ampLp (toAmp c (toEnergy c (x n)))),?_⟩
  · intro s m
    apply (amplitude_congr _).mpr (hx.input.weighted n m)
    exact (toAmp_toEnergy c (x n)).mono fun k hk => by simp only [weightAmp,y,hk]
  · intro s
    let d := L n*xNorm 0 (toEnergy c (x n))^2
    have hd : 0 ≤ d := mul_nonneg hl.le (sq_nonneg _)
    have hm := (hn.2 d ⟨by linarith,by linarith⟩).1
    change d ≤ _
    linarith only [hm]

end QG.Scalar.Fields
