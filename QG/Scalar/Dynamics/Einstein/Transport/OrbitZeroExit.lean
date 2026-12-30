import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedFaces
import QG.Scalar.Dynamics.Einstein.Transport.OrbitBounds
import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleTransfer

/-! Vanishing marked exits and their classical charges. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields
open QG.Scalar.Geometry (energyData_zero followTakeSucc regularMark xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order)
open private flux_budget from QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleTransfer

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {U : Set History} (hU : Canonical.GoodFamily e U) {d h : ℕ → History}
    (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n))
include hU hd hm

/-- Small data at a marked restart yield vanishing weighted norm at
the next prefix, including when the restart is beyond the last wait. -/
theorem marked_follow_take_succ_xNorm_tendsto_zero (i : ℕ)
    (hZero : Tendsto (fun n => xNorm 6 (Canonical.restart e (h n) i)) atTop (𝓝 0)) :
    ∀ m, Tendsto (fun n => xNorm m (Canonical.follow e ((h n).take (i+1)))) atTop (𝓝 0) := by
  apply marked_follow_xNorm_tendsto_zero e hU hd (fun n => marked_take (hm n) (i+1))
  apply tendsto_order.2
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (Real.sqrt_nonneg _), ?_⟩
  intro ε hε
  have hBound₁ := e.positive.2.2.2.1
  have hBound : 0 < e.bound := zero_lt_one.trans_le hBound₁
  let η := (ε / 2) / e.bound
  have hη : 0 < η := div_pos (half_pos hε) hBound
  filter_upwards [hZero.eventually_lt_const hη] with n hn
  by_cases hi : i < (h n).length
  · have hRegular := regularMark e (regular_of_goodFamily e hU (hd n)) (hm n)
    obtain ⟨hy, δ, hδ, hSize, hWait⟩ := regular_restart e hRegular hi
    have hMin : min δ η ∈ Ioc 0 e.small :=
      ⟨lt_min hδ.1 hη, (min_le_left _ _).trans hδ.2⟩
    have hWait' : |waitTime (h n) i| ≤ e.time / min δ η :=
      hWait.trans (div_le_div_of_nonneg_left e.positive.2.2.1.le hMin.1 (min_le_left _ _))
    have he := e.evolution _ (min δ η) hy (le_min hSize hn.le) hMin
    have hs := (he.1.2 _ (abs_le.mp hWait')).2.1
    rw [followTakeSucc e hi]
    calc
      _ ≤ xNorm 6 (Canonical.segment e (h n) i (waitTime (h n) i)) :=
        (amplitude_norm_of_order (hs 6)).2
      _ ≤ e.bound * min δ η := (he.2.2 _ hWait').1
      _ ≤ e.bound * η := mul_le_mul_of_nonneg_left (min_le_right _ _) hBound.le
      _ = ε / 2 := by
        dsimp only [η]
        rw [mul_div_cancel₀ _ hBound.ne']
      _ < ε := half_lt_self hε
  · have hLength := Nat.le_of_not_gt hi
    have hEq : Canonical.restart e (h n) i = Canonical.follow e ((h n).take (i+1)) := by
      rw [Canonical.restart, List.getElem?_eq_none hLength, Option.getD_none, energyData_zero,
        add_zero, List.take_of_length_le hLength,
        List.take_of_length_le (hLength.trans (Nat.le_succ i))]
    rw [hEq] at hn
    have hs := (mark_bound e hU (hd n) (marked_take (hm n) (i+1))).1
    exact ((amplitude_norm_of_order (hs 6)).2.trans_lt hn).trans_le
      ((div_le_self (half_pos hε).le hBound₁).trans (half_le_self hε.le))

/-- Energy and flux vanish along a sequence of marks whose amplitude
norm tends to zero. -/
theorem marked_follow_charges_tendsto_zero
    (hZero : Tendsto (fun n => normAmp (Canonical.follow e (h n))) atTop (𝓝 0)) :
    Tendsto (fun n => (e.E (Canonical.follow e (h n)), flux (Canonical.follow e (h n))))
      atTop (𝓝 0) := by
  let y (n : ℕ) := Canonical.follow e (h n)
  have hy (n : ℕ) : SmoothEnergy (y n) := (mark_bound e hU (hd n) (hm n)).1
  have hSize := marked_follow_xNorm_tendsto_zero e hU hd hm hZero 2
  have hEnergy : Tendsto (fun n => e.E (y n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hUpper := hSize.const_mul e.bound
    rw [mul_zero] at hUpper
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hUpper
    filter_upwards [hSize.eventually_lt_const e.positive.1] with n hn
    have hPrice := (e.analytic (y n) ⟨hy n 2, hn⟩).2.1
    exact (le_add_of_nonneg_right (xNorm_nonneg _ _)).trans
      (by simpa only [Real.norm_eq_abs] using hPrice)
  have hFlux : Tendsto (fun n => flux (y n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hSquare : Tendsto (fun n => xNorm 2 (y n) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hSize.pow 2
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => flux_budget (hy n 2)) hSquare
  exact hEnergy.prodMk_nhds hFlux

end QG.Scalar.Dynamics.Einstein
