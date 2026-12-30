import QG.Scalar.Fields.Newton.Angular.HighShareDirectional
import QG.Scalar.Fields.Newton.Angular.HighShareEdge
import QG.Scalar.Fields.Newton.Activation.HighSelectedEstimate

/-! The two signed copies have identical limiting first variations.
Their difference removes the oscillating lower-edge correction. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open Boson Recognition
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

private abbrev E := ↥freeSpace

/-- Restrict the signed phase to its radial line. A fixed multiple
of the absolute strength controls both norms on the whole chart. -/
private theorem share_pair_chart {v : ℕ → E} {x : E} (hv : Tendsto v atTop (𝓝 x))
    (ρ : ℕ → ℝ) :
    ∃ D ≥ (1:ℝ), ∃ T : ℕ → ℝ →L[ℝ] E, (∀ n, T n 1 = ρ n • v n) ∧
      ∀ᶠ n in atTop, ∀ z : ℝ, ‖z‖ ≤ 12 →
        weakNorm (T n z) ≤ D * |ρ n| ∧ ‖T n z‖ ≤ D * |ρ n| := by
  let D := 12 * (‖weakHilbert x‖ + ‖x‖ + 1)
  let T (n : ℕ) := ContinuousLinearMap.toSpanSingleton ℝ (ρ n • v n)
  have hD : 1 ≤ D := by
    dsimp only [D]
    linarith only [norm_nonneg x,norm_nonneg (weakHilbert x)]
  refine ⟨D,hD,T,fun n => one_smul ℝ (ρ n • v n),?_⟩
  filter_upwards [hv.norm.eventually_le_const (lt_add_one _),
    ((weakHilbert.continuous.tendsto x).comp hv).norm.eventually_le_const (lt_add_one _)]
    with n hStrong hWeak z hz
  have budget (w : ℝ) (hw : 0 ≤ w) (h : w ≤ ‖weakHilbert x‖ + ‖x‖ + 1) :
      ‖z‖ * (|ρ n| * w) ≤ D * |ρ n| := by
    rw [mul_comm |ρ n| w,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hz h hw (by norm_num)) (abs_nonneg _)
  change ‖weakHilbert (z • (ρ n • v n))‖ ≤ _ ∧ ‖z • (ρ n • v n)‖ ≤ _
  rw [map_smul,map_smul,norm_smul,norm_smul,norm_smul,norm_smul,Real.norm_eq_abs (ρ n)]
  change ‖weakHilbert (v n)‖ ≤ _ at hWeak
  exact ⟨budget _ (norm_nonneg _) (by linarith only [hWeak,norm_nonneg x]),
    budget _ (norm_nonneg _) (by linarith only [hStrong,norm_nonneg (weakHilbert x)])⟩

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    {L ρ : ℕ → ℝ} {i : ℕ → ℕ} (hL : ∀ n, 0 < L n) (hit : Tendsto i atTop atTop)
    (hi : ∀ n, S.blocks.trialPower ≤ i n)
    (hs : ∀ n, 1 ≤ L n / scale (i n))
    (hCap : ∀ n, L n / scale (i n) ≤ (4*c.length^2/c.mass/(S.blocks.a/8)) *
      (S.design.windows.stage (scale (i n)):ℝ)^2)
    (hℓ : ∀ n, L n / scale (i n) ≤ ℓ (S.design.windows.stage (scale (i n))))
    {v : ℕ → E} {x : E} (hv : Tendsto v atTop (𝓝 x))
    (hρ : ∀ᶠ n in atTop, ρ n ≠ 0) (ht : Tendsto ρ atTop (𝓝 0))
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ : Tendsto (fun n => L n / scale (i n) * (ρ n)^2) atTop (𝓝 σ))
    (hShell : ∀ᶠ n in atTop, L n / scale (i n) * strongFree (ρ n • v n) ≤ 2*(c.mass*S.blocks.a))

include ha hWide hit hs hCap hℓ hv hρ ht hσ₀ hσ hShell

/-- Normalize by the signed strength before taking the limit.
The reserve and gate error has the additional inverse-height gain. -/
theorem high_share_pair :
    let j n := S.design.windows.stage (scale (i n))
    let hj n : trial.stages.first ≤ j n := (trial.stages.onset (i n) (hi n)).choose
    let W n := trial.stages.words ⟨j n,hj n⟩
    let pair n := highPhysicalPair S.design S.fit.region.profiles S.blocks.a (i n) (hL n)
      (trial.stages.start.trans (hj n)) (trial.stages.lower _ (hj n)) (trial.stages.upper _ (hj n))
      (trial.stages.widths _ (hj n)) (W n).saturation (W n).slack
    NewtonFirstLimit v (fun n y => (ρ n)⁻¹ * pair n (ρ n • y))
      (c.mass⁻¹ ^ 2 * (σ^3 * (strongFree x ^ 2 * highCubic c x)))
      (c.mass⁻¹ ^ 2 • (σ^3 • highMassGradient c x)) := by
  intro j hj W pair
  let K := 4*c.length^2/c.mass/(S.blocks.a/8)
  have hk := planck_pos c
  have hl : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hA := S.blocks.a_pos
  have hK : 0 < K := by dsimp only [K]; positivity
  let s n := L n / scale (i n)
  let b n := (bits (j n):ℝ)
  let H n := trialOrderedHeight (b n)
  have hr (n : ℕ) : 0 < scale (i n) := by unfold scale; positivity
  have hh (n : ℕ) : 1 ≤ H n := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  have hjt : Tendsto j atTop atTop := S.design.windows.unbounded.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hit)
  have hbt : Tendsto b atTop atTop := trial.unbounded.comp hjt
  let P := trial.stages
  have h₃ n := P.start.trans (hj n)
  have hb n := P.lower (j n) (hj n)
  have hbj n := P.upper (j n) (hj n)
  have hw n := P.widths (j n) (hj n)
  let z (n : ℕ) (q : ℝ) (y : E) := newtonOrderedPoint (fun k =>
    highPhaseOrdered c S.fit.region.profiles (j n) q (hr n) (hL n) (hh n) k y)
  let w (n : ℕ) (q : ℝ) (y : E) := newtonPhysicalEdge c S.blocks.a (h₃ n)
    (hb n) (hbj n) (hw n) (newtonPhaseDilation (div_pos (hL n) (hr n)) y) q
  let copy (n : ℕ) (q : ℝ) (y : E) := newtonOrderedCopyValue c S.blocks.a (j n) (b n)
    (W n).saturation (W n).slack (z n q y) (w n q y)
  let mass (n : ℕ) (q : ℝ) (y : E) := c.mass⁻¹ ^ 2 *
    ((1 - 3*Real.exp (-(j n:ℝ))) * (W n).saturation.eval (w n q y).1)
  let sine (n : ℕ) (y : E) := trialOrderedSineSymbol S.blocks.a (z n 1 y)^2
  have hPair : ∀ᶠ n in atTop, (∀ q, 1 ≤ q → NewtonKernelPair (copy n q)) ∧
      NewtonKernelPair (sine n) := by
    have hPhase := high_phase_row S.design P trial.width (high_flight_size ha)
      (min_le_right _ _) (min_le_left _ _)
    filter_upwards [hit.eventually hPhase] with n hn
    obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := hn (hL n) (hs n)
    exact h
  obtain ⟨D,hD,T,hT,hChart⟩ := share_pair_chart hv ρ
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨r,C,hr₀,hC,hJet⟩ := high_directional_pair ℝ c 0 hA
    (half_pos hσ₀) (show 0 < (σ+1)*D^2 by positivity) trial.positive P.positive
  have hScale : Tendsto (fun n => s n * (D * |ρ n|)^2) atTop (𝓝 (σ*D^2)) := by
    apply (hσ.mul_const (D^2)).congr
    intro n
    dsimp only [s]
    rw [mul_pow,sq_abs]
    ring
  have hLate := (ht.abs.const_mul D).eventually_le_const
    (by simpa only [abs_zero,mul_zero] using hr₀ : D*|(0:ℝ)| < r)
  have hI := (hScale.eventually (Icc_mem_nhds
    ((half_lt_self hσ₀).trans_le (le_mul_of_one_le_right hσ₀.le (one_le_pow₀ hD)))
    (mul_lt_mul_of_pos_right (lt_add_one σ) (sq_pos_of_pos hD₀))))
  have hBounds : ∀ᶠ n in atTop,
      (∀ q, 1 ≤ q → HighDirectionalJets 0 1 (T n) (D*|ρ n|)
        (fun y => copy n q y - mass n q y) (C*(D*|ρ n|/H n))) ∧
      HighDirectionalJets 0 1 (T n) (D*|ρ n|) (sine n) C := by
    filter_upwards [hjt.eventually hJet,hbt.eventually_ge_atTop 1,hChart,hLate,hI,hShell,hρ]
      with n jets hb₁ hc hSmall hBand hShellN hn
    have hPoint : s n * strongFree (T n 1) ≤ 2*(c.mass*S.blocks.a) := by
      rw [hT]
      exact hShellN
    exact (jets S.design S.fit.region.profiles (i n) rfl (hL n) (h₃ n) (hb n) (hbj n) (hw n)
      hb₁ (W n) (trial.controls _) (T n) 1 (by simp) (mul_pos hD₀ (abs_pos.mpr hn)) le_rfl
      hSmall (fun t h => (hc t h).1) (fun t h => (hc t h).2) (hs n) (hℓ n)
      (hCap n) hBand hPoint).2
  let val := c.mass⁻¹ ^ 2 * (σ^3 * (strongFree x ^ 2 * highCubic c x))
  let grad := c.mass⁻¹ ^ 2 • (σ^3 • highMassGradient c x)
  have hCopy (q : ℝ) (hq : 1 ≤ q) :
      NewtonFirstLimit v (fun n y => (ρ n)⁻¹ * copy n q (ρ n • y)) val grad := by
    refine high_share_directional_copy (m := fun n => mass n q) hD hC hρ
      (.of_forall hT) (hPair.mono fun _ h => h.1 q hq) (high_share_height hbt) ?_
      (hBounds.mono fun _ h => h.1 q hq)
    exact high_share_edge c hq hA (mul_pos P.positive (pow_pos hA 3)) hK j h₃ hjt
      (fun n => ℓ (j n)) s b hs hCap hℓ
      ((hjt.eventually hWide).mono fun _ h => (le_max_right _ _).trans h)
      hb hbj hbt hv hρ ht hσ₀ hσ (fun n => (W n).saturation) (fun n => (W n).saturation_zero)
      (fun n k hk y hy => by simpa only [P,physicalReserveData,mul_assoc] using (W n).saturation_jets k hk y hy)
  have h₁ := hCopy 1 le_rfl
  have hDiff := h₁.sub (hCopy 2 (by norm_num))
  rw [sub_self,sub_self] at hDiff
  have hOsc := high_share_directional_zero hD hC hρ (.of_forall hT)
    (hPair.mono fun _ h => h.2) hDiff (hBounds.mono fun _ h => h.2)
  have hSum := h₁.add (hOsc.const_mul (1/7))
  simp only [mul_zero,smul_zero,add_zero] at hSum
  apply high_share_congr hSum
  exact .of_forall fun n => .of_forall fun y => by
    change _ = (ρ n)⁻¹ * (copy n 1 (ρ n • y) + 1/7 * sine n (ρ n • y) *
      (copy n 1 (ρ n • y) - copy n 2 (ρ n • y)))
    ring

end QG.Scalar.Fields
