import QG.Scalar.BlackHoles.Barriers.RadialWaves.HorizonFactor
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Continuation

/-! Analytic horizon factors for the scalar and odd equations. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Barriers

/-- With the Taylor order large enough, every positive step up to `k / 8`
passes the Frobenius test at the regular singular point. -/
theorem frobeniusCheck_origin_small {k a c : ℝ} (hk : 0 < k) (ha : 0 ≤ a) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ h : ℝ, 0 < h → h ≤ k / 8 → FrobeniusCheck k 0 a c h N := by
  let C := frobeniusCoefficients k 0 a c
  let T := k / 6
  let bound (v : ℝ) := (C.p2 + ‖C.q1‖ * v + |C.u0| * v ^ 2) * T +
    (1 + ‖C.q2‖ * v + C.angular * v ^ 2) * T ^ 2 + 2 * v * T ^ 3
  have hcont : Continuous bound := by
    unfold bound
    fun_prop
  have hlim : Tendsto (fun j : ℕ => C.majorant j T) atTop (𝓝 (bound 0)) := by
    have hinv : Tendsto (fun j : ℕ => (j : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine (hcont.continuousAt.tendsto.comp hinv).congr fun j => ?_
    simp only [Function.comp_apply, bound, FrobeniusCoefficients.majorant,
      FrobeniusCoefficients.majorant0, FrobeniusCoefficients.majorantPrev,
      FrobeniusCoefficients.majorantPrev2, div_eq_mul_inv, inv_pow]
  have hstrict : bound 0 < C.p1 := by
    dsimp [bound, C, T, frobeniusCoefficients]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, zero_mul, one_mul]
    nlinarith [sq_pos_of_pos hk]
  obtain ⟨j, hj, hjBound⟩ := ((eventually_ge_atTop 2).and (hlim.eventually_lt_const hstrict)).exists
  refine ⟨j + 1, by omega, fun h hh h_le => ?_⟩
  simp only [FrobeniusCheck]
  change C.majorant (j + 1 - 1) (4 * h / 3) < C.p1
  rw [Nat.add_sub_cancel]
  refine lt_of_le_of_lt ?_ hjBound
  have ht : 4 * h / 3 ≤ T := by dsimp [T]; linarith
  have ht₀ : 0 ≤ 4 * h / 3 := by positivity
  have hp2 : 0 ≤ C.p2 := by dsimp [C, frobeniusCoefficients]; positivity
  have hangular : 0 ≤ C.angular := ha
  unfold FrobeniusCoefficients.majorant
  gcongr
  · unfold FrobeniusCoefficients.majorant0
    positivity
  · unfold FrobeniusCoefficients.majorantPrev
    positivity
  · unfold FrobeniusCoefficients.majorantPrev2
    positivity

theorem horizonFactor_exists_nonpolar {s : Species} {l : ℕ} {k : ℝ}
    (hs : s ≠ .polar) (hk : 0 < k) (u : Jost s l k) : Nonempty (HorizonFactor u) := by
  let a := centrifugal l
  let c := radialCorrection s / 2
  let d := (frobeniusCoefficients k 0 a c).originCoefficients
  let scaled (r : ℝ) : ℂ := ↑(k * (r - 2))
  let f (r : ℝ) := frobeniusSeries d (scaled r)
  have ha : 0 ≤ a := by dsimp [a, centrifugal]; positivity
  obtain ⟨N, hN, hcheck⟩ := frobeniusCheck_origin_small (c := c) hk ha
  obtain ⟨hrec, _⟩ := frobenius_origin_coefficients (a := a) (c := c) hk
  have hK : 0 < k / 8 := by positivity
  have htail := frobenius_tailStep_of_check hk (le_refl (0 : ℝ)) ha hK hN hrec
    (hcheck (k / 8) hK le_rfl)
  obtain ⟨A, _, hA⟩ := frobenius_scaled_bound_all hK htail
  have hF : AnalyticOnNhd ℝ f (Ioo 1.98 2.1) := by
    intro r hr
    have hcoord : AnalyticAt ℝ scaled r :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
    have hdist : ‖scaled r‖ < 4 * (k / 8) / 3 := by
      rw [show ‖scaled r‖ = |k * (r - 2)| from Complex.norm_real _, abs_mul, abs_of_pos hk]
      have hlower : 1.98 < r := hr.1
      have hupper : r < 2.1 := hr.2
      have hsmall : |r - 2| < 1 / 6 := abs_lt.mpr ⟨by linarith, by linarith⟩
      calc
        k * |r - 2| < k * (1 / 6) := mul_lt_mul_of_pos_left hsmall hk
        _ = _ := by ring
    have hA' : AnalyticAt ℝ (frobeniusSeries d) (scaled r) :=
      (frobenius_analytic (by positivity : 0 < 4 * (k / 8) / 3) hA hdist).restrictScalars
    exact hA'.comp hcoord
  let value (r : ℝ) := if r < 2.1 then f r else
    u.χ (tortoise r) / cis (k * tortoise r)
  refine ⟨⟨value, hF.congr isOpen_Ioo (fun r hr => (ite_eq_left hr.2).symm), ?_⟩⟩
  intro r hr
  by_cases hright : r < 2.1
  · have hh : 0 < k * (r - 2) := mul_pos hk (sub_pos.mpr hr)
    have hle : k * (r - 2) ≤ k / 8 := by
      calc
        k * (r - 2) ≤ k * (1 / 8) := mul_le_mul_of_nonneg_left (by linarith) hk.le
        _ = _ := by ring
    have hd := propagate_origin hs u hk hh hN (hcheck (k * (r - 2)) hh hle)
    have hcoord : atScaled k (k * (r - 2)) = tortoise r := by
      unfold atScaled
      rw [mul_div_cancel_left₀ _ hk.ne']
      congr 1
      ring
    have hval := hd.1
    change u.χ (atScaled k (k * (r - 2))) =
      cis (k * atScaled k (k * (r - 2))) * f r at hval
    rw [hcoord] at hval
    simpa only [value, ite_eq_left hright] using hval
  · have hcis : cis (k * tortoise r) ≠ 0 := by
      intro h
      have hc := norm_cis (k * tortoise r)
      rw [h, norm_zero] at hc
      exact zero_ne_one hc
    rw [show value r = u.χ (tortoise r) / cis (k * tortoise r) from ite_eq_right hright, mul_comm,
      div_mul_cancel₀ _ hcis]

end QG.Scalar.Barriers
