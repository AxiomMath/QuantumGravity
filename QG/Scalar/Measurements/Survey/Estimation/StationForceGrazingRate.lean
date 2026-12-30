import QG.Scalar.Measurements.Survey.Estimation.StationForceGrazingTest
import QG.Scalar.Measurements.Survey.Rim.PilotRimUniformBound
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingVariation

/-! A single rapid integrated error for the installed grazing force test. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.StationFlags
open QG.Canonical.Stations QG.Canonical.StationSources
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.NativePilotAdmission (grazingQuadratureVector)
open scoped Classical Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1400000

open QG.Scalar.Geometry.DifferenceProof (mapValid)
open private grazingScale_data from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingVariation
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm

private theorem forceGrazingScales {A C : ℝ} (hA : 0 ≤ A) (hC : 2*A^6+4 ≤ C)
    {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (hpFloor : p = ⌊(N:ℝ)^(7/4:ℝ)⌋₊) :
    let n := (N:ℝ)
    let d := A^2*Real.sqrt p
    let gap := C*p-2-2*A^2*d^2
    (p:ℝ) ≤ gap ∧ Real.sqrt p ≤ n ∧
    1+d+2*A*Real.sqrt (C*p) ≤ (1+A^2+2*A*Real.sqrt C)*n ∧
    2*(C*n^(3/4:ℝ))*(1+d)/gap ≤ (4*C*(1+A^2))*n^(-1/8:ℝ) := by
  intro n d gap
  have hn₂ : 2 ≤ n := by
    change (2:ℝ) ≤ (N:ℝ)
    exact_mod_cast hN
  have hn₁ : 1 ≤ n := by linarith
  have hn : 0 < n := by linarith
  have hC₀ : 0 ≤ C := by linarith [pow_nonneg hA 6]
  have hp₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have hp₁ : 1 ≤ (p:ℝ) := Nat.one_le_cast.mpr hp
  have hm : 2 ≤ n^(7/4:ℝ) := hn₂.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn₁ (show (1:ℝ) ≤ 7/4 by norm_num))
  have hFloorUpper : (p:ℝ) ≤ n^(7/4:ℝ) := by
    dsimp only [n]
    rw [hpFloor]
    exact Nat.floor_le (Real.rpow_nonneg hn.le _)
  have hFloorLower : n^(7/4:ℝ)/2 ≤ (p:ℝ) := by
    have h : n^(7/4:ℝ) < (p:ℝ) + 1 := by
      dsimp only [n]
      rw [hpFloor]
      exact Nat.lt_floor_add_one _
    linarith
  have hSqrt : Real.sqrt p ≤ n^(7/8:ℝ) := by
    refine (Real.sqrt_le_sqrt hFloorUpper).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le]
    congr 1
    norm_num
  have hRootScale : 1 ≤ n^(7/8:ℝ) := Real.one_le_rpow hn₁ (by norm_num)
  have hSqrtN : Real.sqrt p ≤ n := hSqrt.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn₁ (show (7/8:ℝ) ≤ 1 by norm_num))
  have hdSq : d^2 = A^4*(p:ℝ) := by
    dsimp only [d]
    rw [mul_pow, ← pow_mul, Real.sq_sqrt hp₀.le]
  have hGap : (p:ℝ) ≤ gap := by
    dsimp only [gap]
    rw [hdSq]
    nlinarith only [mul_le_mul_of_nonneg_right hC hp₀.le, hp₁]
  have hA₂ : 0 ≤ A^2 := sq_nonneg _
  have hCsqrt : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
  refine ⟨hGap, hSqrtN, ?_, ?_⟩
  · rw [Real.sqrt_mul hC₀]
    calc
      _ ≤ n+A^2*n+2*A*(Real.sqrt C*n) := by
        dsimp only [d]
        exact add_le_add (add_le_add hn₁ (mul_le_mul_of_nonneg_left hSqrtN hA₂))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSqrtN hCsqrt) (by positivity))
      _ = _ := by ring
  · have hNumer : 2*(C*n^(3/4:ℝ))*(1+d) ≤
        2*(C*n^(3/4:ℝ))*((1+A^2)*n^(7/8:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [add_mul, one_mul]
      exact add_le_add hRootScale (mul_le_mul_of_nonneg_left hSqrt hA₂)
    calc
      _ ≤ (2*(C*n^(3/4:ℝ))*((1+A^2)*n^(7/8:ℝ)))/gap :=
        div_le_div_of_nonneg_right hNumer (hp₀.le.trans hGap)
      _ ≤ (2*(C*n^(3/4:ℝ))*((1+A^2)*n^(7/8:ℝ)))/(n^(7/4:ℝ)/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (hFloorLower.trans hGap)
      _ = (4*C*(1+A^2)) * ((n^(3/4:ℝ)*n^(7/8:ℝ))/n^(7/4:ℝ)) := by
        rw [div_div_eq_mul_div]
        ring
      _ = _ := by
        rw [← Real.rpow_add hn, ← Real.rpow_sub hn]
        congr 2
        norm_num

theorem stationForceGrazingRate {A C : ℝ} (hA : 1 ≤ A) (hC : 2*A^6+4 ≤ C) :
    ∃ δ : ℕ → ℝ, (∀ N, 0 < δ N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {b : ℝ} {χ : Test} {P : Prior e χ b Barriers.modes} {L : ℝ}
    {S : History → Tangent},
    ∀ (T : PilotPlan w P N L C) (β : P.box) (F : Sectors x.H), x.F = F.fock c.hbar →
    ∀ (i : Fin 6) (r : Record) {y p u date E}, T.sites i r = .grazing y p u date E →
    let a := T.arms i r
    let g := returnedAxis S P a β.val
    Continuous (stationForceVector g a.h) →
    (∫ t in a.start..a.stop, |a.h t|) ≤ A →
    (∀ side t, t ∈ bumpDates u (date side) →
      let G := pilotBandAxes (S [(P.z β.val,t)]) (E side) (T.K i)
      (∀ j, Amplitude (G j)) ∧ stationSynthesisBound G A ∧
        ‖grazingQuadratureVector ((E side).coefficients t)‖ ≤ A ∧ normAmp (g t) ≤ A) →
    ∃ ε ≥ 0, StationForceTest S T β F i r ε ∧
      Real.sqrt a.P * ε * (∫ t in a.start..a.stop, |a.h t|) ≤ δ N := by
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hC₀ : 0 ≤ C := by linarith [pow_nonneg hA₀ 6]
  let D := 1+A^2+2*A*Real.sqrt C
  let R := 4*C*(1+A^2)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  let good (N : ℕ) (δ : ℝ) : Prop :=
    ∀ {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {b : ℝ} {χ : Test} {P : Prior e χ b Barriers.modes} {L : ℝ}
    {S : History → Tangent},
    ∀ (T : PilotPlan w P N L C) (β : P.box) (F : Sectors x.H), x.F = F.fock c.hbar →
    ∀ (i : Fin 6) (r : Record) {y p u date E}, T.sites i r = .grazing y p u date E →
    let a := T.arms i r
    let g := returnedAxis S P a β.val
    Continuous (stationForceVector g a.h) →
    (∫ t in a.start..a.stop, |a.h t|) ≤ A →
    (∀ side t, t ∈ bumpDates u (date side) →
      let G := pilotBandAxes (S [(P.z β.val,t)]) (E side) (T.K i)
      (∀ j, Amplitude (G j)) ∧ stationSynthesisBound G A ∧
        ‖grazingQuadratureVector ((E side).coefficients t)‖ ≤ A ∧ normAmp (g t) ≤ A) →
    ∃ ε ≥ 0, StationForceTest S T β F i r ε ∧
      Real.sqrt a.P * ε * (∫ t in a.start..a.stop, |a.h t|) ≤ δ
  refine pilotRim_choose_rapid_bound good ?_ ?_
  · intro N s t hs hst c x w e b χ P L S T β F hF i r y p u date E hSite a g hContinuous hM hAxes
    obtain ⟨ε, hε, hTest, hCost⟩ :=
      hs (S := S) T β F hF i r hSite hContinuous hM hAxes
    exact ⟨ε, hε, hTest, hCost.trans hst⟩
  · intro m
    let k := 8*(m+2)
    obtain ⟨B, hB, grazingTest⟩ := stationForceGrazingTest k A hA₀
    refine ⟨A*B*D*R^k, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
    intro c x w e b χ P L S T β F hF i r y p u date E hs a g hContinuous hM hAxes
    let n := (N:ℝ)
    let d := A^2*Real.sqrt a.P
    let gap := C*(a.P:ℝ)-2-2*A^2*d^2
    let factor := 1+d+2*A*Real.sqrt (C*a.P)
    let ratio := 2*(C*n^(3/4:ℝ))*(1+d)/gap
    let ε := B*(factor*ratio^k)
    let M := ∫ t in a.start..a.stop, |a.h t|
    have hn : 0 < n := Nat.cast_pos.mpr (by omega)
    have hd : 0 ≤ d := by dsimp only [d]; positivity
    have hM₀ : 0 ≤ M := intervalIntegral.integral_nonneg a.forward.le fun _ _ => abs_nonneg _
    have hLevel := (grazingScale_data i r hs).2.1
    obtain ⟨hGap, hRoot, hFactor, hRatio⟩ :=
      forceGrazingScales hA₀ hC hN a.levels_positive hLevel
    have hGapPos : 0 < gap := (Nat.cast_pos.mpr a.levels_positive).trans_le hGap
    have hGapTest : 2*A^2*d^2 < C*a.P-2 := sub_pos.mp hGapPos
    have hRatio₀ : 0 ≤ ratio := by dsimp only [ratio]; positivity
    have hε : 0 ≤ ε := by dsimp only [ε, factor]; positivity
    have hWindow := grazingWindow_data T i r hs
    have hSupport : tsupport a.h ⊆ bumpDates u (date false) ∪ bumpDates u (date true) := by
      change tsupport (T.arms i r).h ⊆ _
      rw [hWindow.2.1.2.2.2.2]
      exact tsupport_sub (fun s => u (s-date false)) (fun s => u (s-date true))
    have hg (t : ℝ) : Amplitude (g t) :=
      mapValid (S [(P.z β.val,t)]).continuous.2 (a.valid.2.2 t)
    obtain ⟨hPath, _, _⟩ :=
      stationForceIntegral g a.h a.forward.le hg a.valid.2.1 hContinuous
    have hForce (s : ℝ) : ‖stationForceVector g a.h s‖ ≤ A*|a.h s| := by
      by_cases ht : s ∈ tsupport a.h
      · have hgNorm : normAmp (g s) ≤ A := by
          rcases hSupport ht with hLeft | hRight
          · exact (hAxes false s hLeft).2.2.2
          · exact (hAxes true s hRight).2.2.2
        rw [stationForceVector, norm_smul, Complex.norm_real, ampLp_norm (hg s),
          Real.norm_eq_abs, mul_comm (|a.h s|)]
        exact mul_le_mul_of_nonneg_right hgNorm (abs_nonneg _)
      · have hz : a.h s = 0 := image_eq_zero_of_notMem_tsupport ht
        simp [stationForceVector, hz]
    have hAbs : Continuous (fun s => |a.h s|) := (a.valid.1 0).continuous.abs
    have hPrefix (t : ℝ) (ht : t ∈ tsupport a.h) :
        Real.sqrt a.P * normAmp (stationForceDisplacement S P β a t) ≤ d := by
      have hTime := a.valid.2.1 ht
      have hPrefixNorm : normAmp (stationForceDisplacement S P β a t) ≤ A^2 := by
        have hValid : Amplitude (stationForceDisplacement S P β a t) := (hPath t).1
        rw [← ampLp_norm hValid,
          show ampLp (stationForceDisplacement S P β a t) =
            stationForcePrefix g a.h a.start t from (hPath t).2.1]
        calc
          _ ≤ ∫ s in a.start..t, ‖stationForceVector g a.h s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hTime.1
          _ ≤ ∫ s in a.start..t, A*|a.h s| :=
            intervalIntegral.integral_mono_on hTime.1 (hContinuous.norm.intervalIntegrable _ _)
              ((continuous_const.mul hAbs).intervalIntegrable _ _) (fun s _ => hForce s)
          _ = A*(∫ s in a.start..t, |a.h s|) := intervalIntegral.integral_const_mul A _
          _ ≤ A*M := mul_le_mul_of_nonneg_left
            (intervalIntegral.integral_mono_interval le_rfl hTime.1 hTime.2
              (ae_of_all _ fun s => abs_nonneg (a.h s)) (hAbs.intervalIntegrable _ _)) hA₀
          _ ≤ A^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hM hA₀
      dsimp only [d]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hPrefixNorm (Real.sqrt_nonneg _)
    refine ⟨ε, hε, grazingTest (S := S) T β F hF i r hs hContinuous hAxes d hd hPrefix hGapTest, ?_⟩
    have hεBound : ε ≤ B*((D*n)*(R*n^(-1/8:ℝ))^k) := by
      dsimp only [ε]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hFactor
        (pow_le_pow_left₀ hRatio₀ hRatio _) (pow_nonneg hRatio₀ _) (by positivity)) hB
    have hDecay : n*n*(n^(-1/8:ℝ))^k = (n^m)⁻¹ := by
      have hex : (-1/8:ℝ)*(k:ℝ) = -((m+2:ℕ):ℝ) := by
        dsimp only [k]
        push_cast
        ring
      rw [← Real.rpow_mul_natCast hn.le, hex, Real.rpow_neg hn.le, Real.rpow_natCast, pow_add, pow_two n]
      field_simp
    change Real.sqrt a.P * ε * M ≤ (A*B*D*R^k)/n^m
    calc
      _ ≤ n*(B*((D*n)*(R*n^(-1/8:ℝ))^k))*A :=
        mul_le_mul (mul_le_mul hRoot hεBound hε hn.le) hM hM₀ (by positivity)
      _ = (A*B*D*R^k) * (n*n*(n^(-1/8:ℝ))^k) := by rw [mul_pow]; ring
      _ = _ := by rw [hDecay, div_eq_mul_inv]

end QG.Scalar.Measurements.Stations
