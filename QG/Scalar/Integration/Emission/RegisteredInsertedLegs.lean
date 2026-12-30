import QG.Scalar.Integration.Emission.RegisteredHighLegs
import QG.Scalar.BlackHoles.Binding.MovingFibres.HardLargeCarrier

/-! The largest-leg ratio on the actual ordered polygon chart tends to
zero on both allowed residual branches. The bound is independent of the
number of unused levels, sectors, frames, shapes and reversal. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical Canonical.PolygonView
open QG.Scalar.Binding.HardLarge (insert_energy frequency_nonneg chart_energy_le)

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {c : Constants} {b : Radius} {s : IdleLaw.Setting} {ε : ℝ}
  {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}

private theorem reserve_margin (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      s.2.1 ∈ Icc (0.45 * r j) (2.1 * r j) →
      2 * reserve s < ε * (0.1 * r j) ∧ r j ^ (9/20:ℝ) < ε * (0.1 * r j) := by
  have hlog : Tendsto (fun m : ℝ => (Real.sqrt (Real.log m))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hlog.eventually_lt_const (show (0:ℝ) < ε/50 by positivity))
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hpower : Tendsto (fun R : ℝ => R ^ (-11/20:ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (y := 11/20) (by norm_num)
  filter_upwards [hr.eventually_ge_atTop (M/0.45),
    hr.eventually (hpower.eventually_lt_const (show (0:ℝ) < ε/10 by positivity))]
    with j hlarge hsmall
  intro s _ hs
  have hj : 0 < r j := by unfold r; positivity
  have hmass : M ≤ s.2.1 := ((div_le_iff₀' (by norm_num : (0:ℝ) < 0.45)).mp hlarge).trans hs.1
  have hpos := (mul_pos (by norm_num : (0:ℝ) < 0.45) hj).trans_le hs.1
  constructor
  · have hb := mul_lt_mul_of_pos_left (hM _ hmass) hpos
    have hu := mul_le_mul_of_nonneg_right hs.2 hε.le
    rw [reserve, div_eq_mul_inv]
    linarith only [hb, hu, mul_pos hj hε]
  · have ht := mul_lt_mul_of_pos_right hsmall hj
    have hp : (r j) ^ (-11/20:ℝ) * r j = (r j) ^ (9/20:ℝ) := by
      rw [show (9/20:ℝ) = -11/20 + 1 by norm_num, Real.rpow_add hj, Real.rpow_one]
    rw [hp] at ht
    linarith only [ht]

private theorem insert_leg_lt {odd : Bool} {a : Row} {n : ℕ} {k : Shell n}
    (ha : a ∈ A.domain odd) {L : ℝ} (hc : a.energy < L)
    (hr : ∀ i, frequency c (k i) < L) (i : Fin (16 + scalarCount odd + n)) :
    frequency c (insertMomenta c odd (A.momenta a) k i) < L := by
  let y : Shell (16 + scalarCount odd) := Fin.addCases
    (fun j => c.length⁻¹ • (A.momenta a).1 j) (fun _ => c.length⁻¹ • (A.momenta a).2)
  have he := insert_energy ha c k
  change (∑ j, frequency c (Fin.addCases y k j)) = a.energy + Body.energy c k at he
  rw [Fin.sum_univ_add] at he
  simp only [Fin.addCases_left, Fin.addCases_right] at he
  have hy : (∑ j, frequency c (y j)) = a.energy := add_right_cancel he
  change frequency c (Fin.addCases y k i) < L
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.addCases_left]
    exact (Finset.single_le_sum (f := fun j => frequency c (y j))
      (fun j _ => frequency_nonneg c (y j)) (Finset.mem_univ j)).trans_lt (hy.trans_lt hc)
  · rw [Fin.addCases_right]
    exact hr j

theorem eventually_inserted_legs (p : Body.Calibration b) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {s : IdleLaw.Setting}
      {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}
      {odd : Bool} {a : Row} {n : ℕ} {k : Shell n} {σ : Spins n} {initial : ℕ} {e τ C : ℝ},
      s.1 = j → s.2.1 ∈ Icc (0.45 * r j) (2.1 * r j) → a ∈ A.domain odd →
      C ≤ r j ^ (1/10:ℝ) → τ ≤ 1/2048 → EmissionRest.Allowed c p s initial e τ C k σ →
      let w := insertMomenta c odd (A.momenta a) k
      ∀ i, frequency c (w i) < ε * Body.energy c w := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_high_legs p hε)
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hr.eventually_ge_atTop (9:ℝ),
    hr.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).eventually_ge_atTop M),
    reserve_margin hε] with j hj hfloor hlow
  intro c s μ shape A odd a n k σ initial e τ C hs hmass ha hC hτ h
  subst j
  have hpos : 0 < s.2.1 := by linarith only [hmass.1, hj]
  have hres : 0 ≤ reserve s := div_nonneg hpos.le (Real.sqrt_nonneg _)
  have he : 0 ≤ a.energy := (div_nonneg hres (by norm_num : (0:ℝ) ≤ 2)).trans (A.regular odd a ha).2.1.1
  have hle : ε * Body.energy c k ≤ ε * Body.energy c (insertMomenta c odd (A.momenta a) k) := by
    rw [insert_energy ha]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left he) hε.le
  rcases h with hlo | ⟨m, _, hm, hhi⟩
  · obtain ⟨hc, hl⟩ := hlow s rfl hmass
    have hbase := (mul_le_mul_of_nonneg_left hlo.2.1.1 hε.le).trans hle
    exact insert_leg_lt ha (((A.regular odd a ha).2.1.2.trans_lt hc).trans_le hbase)
      (fun i => ((hlo.2.2.2 i).trans_lt hl).trans_le hbase)
  · obtain ⟨hc, hl⟩ := hM _ (le_trans hfloor hm.le) hm hC hτ hhi
    have hcarrier := chart_energy_le ha hj hmass
    exact insert_leg_lt ha ((lt_of_le_of_lt (by linarith only [hcarrier, hj]) hc).trans_le hle)
      (fun i => (hl i).trans_le hle)

end QG.Scalar.Integration.RegisteredEmission
