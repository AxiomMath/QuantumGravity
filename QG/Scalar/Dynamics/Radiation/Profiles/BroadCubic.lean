import QG.Scalar.Dynamics.Radiation.Profiles.BroadMissed
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadDyads
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadNear
import QG.Scalar.Integration.Experiments.RegisteredNewtonRows

/-! Three-halves bounds on the actual finite Newton rows. Both masks,
the free energy compression and the choice of indices are uniform. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a)

theorem broad_high_of_total {x : Realized c} {h A : ℝ} {v : x.H.E}
    (hv : boundedEnergy x A v) : BroadHighCap x h A v := by
  intro n
  filter_upwards [(boundedEnergy_iff (x := x) A v).mp hv n] with k hk σ hσ
  have hE : (freeTotal c.hbar k).1 ≤ A := le_of_not_gt fun h => hσ (by rw [hk h]; rfl)
  rw [freeTotal_time] at hE
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hE
  split
  · exact le_rfl
  · exact mul_nonneg c.quantum.le (norm_nonneg _)

/-- Include both sides of the mask on the masked row. A finite subset
covers the raw, local and common restrictions by the choice of indices. -/
def broadNewtonSum (D : ℝ) (j : ℕ) (masked : Bool) (I : Finset ℕ) : Op completedHilbert :=
  ∑ i ∈ I, let P := if masked then Y.mask j i else 1
           P * Z.window.datedShell completedSectors (Y.U D) i * P

private theorem broad_newton_sum {l h A R : ℝ} (hl : 1 ≤ l) (hR : 1 ≤ R)
    (hsum : ∀ (s : Finset ℕ), (∀ i ∈ s, (2:ℝ)^(Z.window.d+i) ≤ l^(102/100:ℝ)) →
      ∀ (v : ℕ → completedHilbert.E) (B : ℝ), 0 ≤ B →
        (∀ i ∈ s, ‖v i‖ ≤ l^(-98/100:ℝ)*B) → ‖∑ i ∈ s, v i‖ ≤ l^(-97/100:ℝ)*B)
    {D : ℝ} (j : ℕ) (masked : Bool) (I : Finset ℕ)
    (hi : ∀ i ∈ I, (2:ℝ)^(Z.window.d+i) ≤ l^(102/100:ℝ))
    (hprice : ∀ i ∈ I, ∀ {u}, BroadHighCap (base c) h A u →
      ‖Z.window.datedShell completedSectors (Y.U D) i u‖ ≤
        l^(-98/100:ℝ)*R^(3/2:ℝ)*‖u‖)
    {v : completedHilbert.E} (hv : BroadHighCap (base c) h A v) :
    ‖broadNewtonSum Y D j masked I v‖ ≤ l^(-97/100:ℝ)*R^(3/2:ℝ)*‖v‖ := by
  have h₀ := zero_le_one.trans hl
  have h₁ := zero_le_one.trans hR
  unfold broadNewtonSum
  erw [sum_apply, mul_assoc]
  refine hsum I hi _ _ (by positivity) ?_
  intro i hii
  let P : Op completedHilbert := if masked then Y.mask j i else 1
  have hP : NewtonColourMask c P := by
    cases masked
    · exact NewtonColourMask.one c
    · exact Y.masks j i
  have hp : BroadHighCap (base c) h A (P v) := by
    cases masked
    · exact hv
    · let M (n : ℕ) (k : Shell n) :=
        ((newtonColourGlobal c W₀ Ec δ a (r j) (r (Z.window.d+i)) (Z.window.J i)).value n k : ℂ)
      exact hv.mask (P := Y.mask j i) M (Y.profiles j i)
  change ‖P (Z.window.datedShell completedSectors (Y.U D) i (P v))‖ ≤ _
  rw [← mul_assoc]
  exact ((hP.contract _).trans (hprice i hii hp)).trans
    (mul_le_mul_of_nonneg_left (hP.contract v) (by positivity))

/-- The smooth displacement misses these shells. Its incident high energy
cap suffices for the entire masked sum. -/
theorem broad_newton_missed :
    ∀ᶠ l : ℝ in atTop, ∀ {D R : ℝ}, 0 ≤ D → 1 ≤ R → ∀ j masked (I : Finset ℕ),
      (∀ i ∈ I, (2:ℝ)^(Z.window.d+i) ≤ l^(98/100:ℝ)) →
      ∀ {v}, BroadHighCap (base c) (l^(1/100:ℝ)/l) (l^(1/100:ℝ)*R/l) v →
      ‖broadNewtonSum Y D j masked I v‖ ≤ l^(-97/100:ℝ)*R^(3/2:ℝ)*‖v‖ := by
  filter_upwards [eventually_ge_atTop (1:ℝ),broad_near_sum completedHilbert Z.window.d,
    broad_dated_missed Y.windows (profile_spec c).1 (profile_edges c).1 (profile_edges c).2]
    with l hl sum price
  intro D R hD hR j masked I hi v hv
  have hcut := Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (98/100:ℝ) ≤ 102/100)
  exact broad_newton_sum Y hl hR sum j masked I (fun i hii => (hi i hii).trans hcut)
    (fun i hii => price hD hR i (hi i hii)) hv

/-- Uncontracted local cubic through the near shells. No count bound
on arbitrarily soft particles enters the right side. -/
theorem broad_newton_incident :
    ∀ᶠ l : ℝ in atTop, ∀ {D R : ℝ}, 0 ≤ D → 1 ≤ R → ∀ j masked (I : Finset ℕ),
      (∀ i ∈ I, (2:ℝ)^(Z.window.d+i) ≤ l^(102/100:ℝ)) →
      ∀ {v}, boundedEnergy (base c) (R/l) v →
      ‖broadNewtonSum Y D j masked I v‖ ≤ l^(-97/100:ℝ)*R^(3/2:ℝ)*‖v‖ := by
  obtain ⟨K,hK,price⟩ := broad_dated_cap Y.windows (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2
  filter_upwards [eventually_ge_atTop (1:ℝ),broad_near_sum completedHilbert Z.window.d,
    broad_near_price c K hK] with l hl sum bound
  intro D R hD hR j masked I hi v hv
  refine broad_newton_sum Y hl hR sum j masked I hi ?_ (broad_high_of_total (h := 0) hv)
  intro i hii u hu
  let s := (2:ℝ)^(Z.window.d+i)
  have hs : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hj := Z.window.stage i
  have hlen := (wickVertexDyadic_stagePrice hs hj.1 hj.2).1
  have he : 0 < c.hbar/(24*s*wickVertexDyadicStageLength (Z.window.J i)) :=
    div_pos c.quantum (by positivity [zero_lt_one.trans_le hs,zero_lt_one.trans_le hlen])
  have hr := div_nonneg (zero_le_one.trans hR) (zero_le_one.trans hl)
  exact (price hD hr i he hu).trans
    (mul_le_mul_of_nonneg_right (bound hs (hi i hii) hj.1 hj.2 hR) (norm_nonneg _))

end QG.Scalar.Dynamics.Radiation
