import QG.Scalar.Measurements.Survey.Estimation.StationForceRim
import QG.Scalar.Measurements.Survey.Rim.PilotRimUniformBound
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimVariation

/-! A rapid integrated force-test cost for the installed stationary rim pulse. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations
open QG.ScalarModel.Stations (Record)
open scoped Classical Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1300000

open QG.ScalarModel.Stations (frequency gridScale levels)
open private rimWindow_variation_data from QG.Scalar.Measurements.Survey.Apparatus.PilotRimVariation

private theorem rimLevelRoot_lower
    {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {b : ℝ} {χ : Test} {P : Prior e χ b Barriers.modes} {N : ℕ} {L C : ℝ}
    (hC : 1 ≤ C) (hN₁ : 1 ≤ (N:ℝ)) (hN₂ : 2*C ≤ (N:ℝ))
    (T : PilotPlan w P N L C) (i : Fin 6) (r : Record)
    {f : TT} {y p : Space3} (hs : T.sites i r = .rim f y p) :
    (N:ℝ)/Real.sqrt (2*C) ≤ Real.sqrt (T.arms i r).P := by
  let n := (N:ℝ)
  let q := n^4*gridScale N/T.K i
  have hn : 0 < n := zero_lt_one.trans_le hN₁
  have hCPos : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨hi, hLevel, _, _, _, _⟩ := rimWindow_variation_data i r hs
  have hP : (T.arms i r).P = ⌊q⌋₊ := by
    simpa only [q, n, levels, ite_eq_left hi] using hLevel
  have hWindow := (T.limits.2.2 i r).2.2
  have hCarrier : n^(25/24:ℝ)/C ≤ T.K i ∧ T.K i ≤ C*n^(25/24:ℝ) := by
    exact ⟨by simpa only [frequency, ite_eq_left hi] using hWindow.2.1,
      by simpa only [frequency, ite_eq_left hi] using hWindow.2.2.1⟩
  have hK : 0 < T.K i := (div_pos (Real.rpow_pos_of_pos hn _) hCPos).trans_le hCarrier.1
  have hNum : n^4*gridScale N = n^(95/24:ℝ) := by
    rw [← Real.rpow_natCast, show gridScale N = n^(-1/24:ℝ) from rfl, ← Real.rpow_add hn]
    congr 1
    norm_num
  have hq : n^2/C ≤ q := calc
    _ ≤ n^(35/12:ℝ)/C := div_le_div_of_nonneg_right
      (by simpa only [Real.rpow_two] using
        (Real.rpow_le_rpow_of_exponent_le hN₁ (show (2:ℝ) ≤ 35/12 by norm_num))) hCPos.le
    _ = n^(95/24:ℝ)/(C*n^(25/24:ℝ)) := by
      rw [div_mul_eq_div_div, div_right_comm, ← Real.rpow_sub hn]
      congr 2
      norm_num
    _ ≤ q := by
      dsimp only [q]
      rw [hNum]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hn.le _) hK hCarrier.2
  have hq₂ : 2 ≤ q := by
    refine le_trans ((le_div_iff₀ hCPos).2 ?_) hq
    rw [pow_two]
    exact hN₂.trans (le_mul_of_one_le_right hn.le (show 1 ≤ n from hN₁))
  have hFloor : q/2 ≤ ((T.arms i r).P : ℝ) := by
    have h := Nat.lt_floor_add_one q
    rw [← hP] at h
    linarith
  have hLower : n^2/(2*C) ≤ ((T.arms i r).P : ℝ) := calc
    _ = (n^2/C)/2 := by rw [div_mul_eq_div_div, div_right_comm]
    _ ≤ q/2 := div_le_div_of_nonneg_right hq zero_le_two
    _ ≤ _ := hFloor
  simpa only [Real.sqrt_div (sq_nonneg n), Real.sqrt_sq hn.le] using Real.sqrt_le_sqrt hLower

theorem stationForceRimRate (D : Canonical.PilotSettings.Design) {A H C : ℝ}
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hC : 1 ≤ C) :
    ∃ δ : ℕ → ℝ, (∀ N, 0 < δ N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {b : ℝ} {χ : Test} {P : Prior e χ b Barriers.modes} {L : ℝ}
    {S : History → Tangent},
    ∀ (T : PilotPlan w P N L C), T.design = D →
    ∀ (β : P.box) (F : Sectors x.H), x.F = F.fock c.hbar →
    ∀ (i : Fin 6) (r : Record), (∃ f y p, T.sites i r = .rim f y p) →
    let a := T.arms i r
    let g := returnedAxis S P a β.val
    Continuous (stationForceVector g a.h) →
    (∫ t in a.start..a.stop, |a.h t|) ≤ H →
    (∀ t ∈ tsupport a.h, normAmp (g t) ≤ A) →
    2*A^2*(∫ t in a.start..a.stop, |a.h t|) ≤ D.saturationRadius-1 →
    ∃ ε ≥ 0, StationForceTest S T β F i r ε ∧
      Real.sqrt a.P * ε * (∫ t in a.start..a.stop, |a.h t|) ≤ δ N := by
  obtain ⟨B, hB, rimTest⟩ := stationForceRim D
  let R := Real.sqrt (2*C)
  have hR : 0 < R := Real.sqrt_pos.mpr (by linarith)
  let good (N : ℕ) (δ : ℝ) : Prop :=
    ∀ {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {b : ℝ} {χ : Test} {P : Prior e χ b Barriers.modes} {L : ℝ}
    {S : History → Tangent},
    ∀ (T : PilotPlan w P N L C), T.design = D →
    ∀ (β : P.box) (F : Sectors x.H), x.F = F.fock c.hbar →
    ∀ (i : Fin 6) (r : Record), (∃ f y p, T.sites i r = .rim f y p) →
    let a := T.arms i r
    let g := returnedAxis S P a β.val
    Continuous (stationForceVector g a.h) →
    (∫ t in a.start..a.stop, |a.h t|) ≤ H →
    (∀ t ∈ tsupport a.h, normAmp (g t) ≤ A) →
    2*A^2*(∫ t in a.start..a.stop, |a.h t|) ≤ D.saturationRadius-1 →
    ∃ ε ≥ 0, StationForceTest S T β F i r ε ∧
      Real.sqrt a.P * ε * (∫ t in a.start..a.stop, |a.h t|) ≤ δ
  refine pilotRim_choose_rapid_bound good ?_ ?_
  · intro N s t hs hst c x w e b χ P L S T hD β F hF i r hSite a g hContinuous hM hAxis hRadius
    obtain ⟨ε, hε, hTest, hCost⟩ :=
      hs (S := S) T hD β F hF i r hSite hContinuous hM hAxis hRadius
    exact ⟨ε, hε, hTest, hCost.trans hst⟩
  · intro m
    let j := m+1
    let J := B*pilotGaussianJet (j+1)*A^(j+1)
    have hJ : 0 ≤ J := by dsimp only [J, pilotGaussianJet]; positivity
    refine ⟨J*H*R^m, by positivity, ?_⟩
    have hEventually : ∀ᶠ N : ℕ in atTop, max 1 (2*C) ≤ (N:ℝ) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
    filter_upwards [hEventually] with N hN
    intro c x w e b χ P L S T hD β F hF i r hSite a g hContinuous hM hAxis hRadius
    let n := (N:ℝ)
    let s := Real.sqrt a.P
    let M := ∫ t in a.start..a.stop, |a.h t|
    let ε := J/s^j
    have hn₁ : 1 ≤ n := (le_max_left _ _).trans hN
    have hn : 0 < n := zero_lt_one.trans_le hn₁
    have hs : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr a.levels_positive)
    have hε : 0 ≤ ε := by dsimp only [ε]; positivity
    refine ⟨ε, hε, rimTest (S := S) T hD β F hF i r hSite hContinuous A hA hAxis hRadius j, ?_⟩
    obtain ⟨f, y, p, hRim⟩ := hSite
    have hSqrt : n/R ≤ s := rimLevelRoot_lower hC hn₁ ((le_max_right _ _).trans hN) T i r hRim
    have hPow : n^m/R^m ≤ s^m := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) hSqrt _
    change s * ε * M ≤ J*H*R^m/n^m
    calc
      _ ≤ s*ε*H := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = J*H/s^m := by
        dsimp only [ε, j]
        rw [pow_succ]
        field_simp
      _ ≤ J*H/(n^m/R^m) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hPow
      _ = _ := by rw [div_div_eq_mul_div]

end QG.Scalar.Measurements.Stations
