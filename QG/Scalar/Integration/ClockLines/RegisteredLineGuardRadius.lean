import QG.Canonical.BlackHoles.RegularEnergy
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMomentum
import QG.Scalar.Fields.Occupation.FockSector
import QG.Scalar.Scattering.Collision.Generators.Core

/-! The sharp guard forces large rounded price outside the physical momentum ball. -/

noncomputable section

open Asymptotics Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition

namespace QG.Scalar.Integration.RegisteredClockBlocks

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

private theorem guardEnergy_ge_two (b : Guard.Cut x s J)
    {n : ℕ} {k : Shell n} (hk : Guard.sharp c s b.base J k) : 2 ≤ Guard.A c k := by
  have hr : 1 ≤ r s.floor := one_le_pow₀ (by norm_num)
  exact (show (2 : ℝ) ≤ 2 * r s.floor by linarith).trans (b.high.2.1.trans hk.1)

/-- Uniformly over all guards with the prescribed weight, outside the ball of radius `r j / 100`, the sharp guard and logarithmic
weight separation give a rounded price above the full band. -/
theorem eventually_guardRadius_price {w : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hw : w =o[atTop] Real.log) :
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
      (b : Guard.Cut x s J), b.w = w → ∀ n (k : Shell n), Guard.sharp c s b.base J k →
      r j / 100 < ‖Body.momentum c k‖ → 3 * r j ≤ κ * (Guard.A c k / b.w (Guard.A c k)) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hw.bound hκ)
  have hLog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hRate : Tendsto (fun j : ℕ => (10 * Real.log 2) * r j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
      (mul_pos (by norm_num) hLog₂)
  filter_upwards [hRate.eventually_ge_atTop T] with j hj c x J s b hb n k hGuard hOutside
  let a := Guard.A c k
  have ha₂ : 2 ≤ a := guardEnergy_ge_two b hGuard
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha₂
  have hLogLe : Real.log 2 ≤ Real.log a := Real.log_le_log (by norm_num) ha₂
  have hLog : 0 < Real.log a := hLog₂.trans_le hLogLe
  have hR : 0 ≤ r j / 100 := by unfold r; positivity
  have hMomentum : ‖Body.momentum c k‖ * (1000 * Real.log a) ≤ a :=
    (le_div_iff₀ (mul_pos (by norm_num) hLog)).mp hGuard.2.2.1
  have hLarge : T ≤ a := hj.trans (calc
    _ = (r j / 100) * (1000 * Real.log 2) := by ring
    _ ≤ (r j / 100) * (1000 * Real.log a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogLe (by norm_num)) hR
    _ ≤ ‖Body.momentum c k‖ * (1000 * Real.log a) :=
      mul_le_mul_of_nonneg_right hOutside.le (by positivity)
    _ ≤ a := hMomentum)
  have hwPos : 0 < b.w a := zero_lt_one.trans_le (b.slow.2.1 a)
  have hWeight : b.w a ≤ κ * Real.log a := by
    have ht := hT a hLarge
    rw [← hb] at ht
    simpa only [Real.norm_of_nonneg hwPos.le, Real.norm_of_nonneg hLog.le] using ht
  calc
    3 * r j ≤ 1000 * ‖Body.momentum c k‖ := by linarith
    _ ≤ a / Real.log a := (le_div_iff₀ hLog).mpr (calc
      _ = ‖Body.momentum c k‖ * (1000 * Real.log a) := by ring
      _ ≤ a := hMomentum)
    _ ≤ κ * (a / b.w a) := by
      rw [← mul_div_assoc]
      exact (div_le_div_iff₀ hLog hwPos).mpr (calc
        a * b.w a ≤ a * (κ * Real.log a) := mul_le_mul_of_nonneg_left hWeight ha.le
        _ = (κ * a) * Real.log a := by ring)

/-- On the part of the first projection killed by the low-momentum cut, the
rounded law is supported on prices above the band. -/
theorem eventually_guardRoundedLaw_lower {w : ℝ → ℝ}
    {κ : ℝ} (hκ : 0 < κ) (hw : w =o[atTop] Real.log) :
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
      (d : Canonical.BH.Compression x J s), d.guard.w = w → ∀ v : x.H.E, d.P v = v →
      QG.Scalar.Binding.RowMomentum.cut x (Metric.closedBall 0 (r j / 100)) v = 0 →
      ∀ᵐ a ∂d.guard.a.law v, 3 * r j ≤ κ * (a / d.guard.w a) := by
  classical
  filter_upwards [eventually_guardRadius_price hκ hw] with j hj c x J s d hd v hP hQ
  have hPrice := hj d.guard hd
  let E : Set ℝ := {a | 3 * r j ≤ κ * (a / d.guard.w a)}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (measurable_const.mul (measurable_id.div d.guard.slow.1.measurable))
  change ∀ᵐ a ∂d.guard.a.law v, a ∈ E
  apply ae_iff.mpr
  apply (lawZero d.guard.a hE.compl v).mpr
  apply Scattering.wave_extensionality x.F
  intro n
  have hFirst := d.projected.2.2.2.2 v n
  rw [hP] at hFirst
  have hCut := QG.Scalar.Binding.RowMomentum.cut_wave x (S := Metric.closedBall 0 (r j / 100))
    measurableSet_closedBall n v
  rw [hQ] at hCut
  have hz : x.F.wave n 0 =ᵐ[volume] 0 :=
    Fields.wave_zero ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩ n
  filter_upwards [d.guard.roundedSum Eᶜ hE.compl n v, hFirst, d.guard.region.2.2 v n, hCut, hz] with k hRounded hFirst hGuard hCut hZero
  by_cases hA : Guard.A c k ∈ E
  · funext σ
    have hZeroσ : x.F.wave n 0 k σ = 0 := congrFun hZero σ
    rw [hRounded σ, ite_eq_right (show Guard.A c k ∉ Eᶜ from fun h => h hA), hZeroσ]
  · have hWave : x.F.wave n v k = 0 := by
      by_cases hSharp : Guard.sharp c s d.guard.base J k
      · have hBall : Body.momentum c k ∈ Metric.closedBall 0 (r j / 100) := by
          by_contra h
          have hOutside : r j / 100 < ‖Body.momentum c k‖ := by
            simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using h
          exact hA (hPrice n k hSharp hOutside)
        exact (hCut.trans (ite_eq_left hBall)).symm.trans hZero
      · rw [hFirst, hGuard, ite_eq_right hSharp, ite_self]
    funext σ
    have hZeroσ : x.F.wave n 0 k σ = 0 := congrFun hZero σ
    have hWaveσ : x.F.wave n v k σ = 0 := congrFun hWave σ
    rw [hRounded σ, ite_eq_left (show Guard.A c k ∈ Eᶜ from hA), hWaveσ, hZeroσ]

end QG.Scalar.Integration.RegisteredClockBlocks
