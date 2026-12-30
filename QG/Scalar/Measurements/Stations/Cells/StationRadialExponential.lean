import QG.Scalar.Measurements.Stations.Cells.StationRadialTranslate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Smooth translation of compactly supported data after exponential weighting. -/

open scoped BoundedContinuousFunction ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private noncomputable def stationRadialExponentialJet (L : ℝ) (f : ℕ → ℝ × ℝ → ℝ) :
    ℕ → ℕ → ℝ × ℝ → ℝ
  | 0, b, p => Real.exp (L*p.1) * f b p
  | i+1, b, p =>
      L * stationRadialExponentialJet L f i b p + stationRadialExponentialJet L f i (b+1) p

/-- An exponential time weight preserves the finite regularity of translation in the uniform norm. -/
theorem stationRadialExponential {d : ℕ} {f : ℕ → ℝ × ℝ → ℝ}
    (hs : ∀ i ≤ d, Continuous (f i) ∧ HasCompactSupport (f i))
    (hd : ∀ i < d, ∀ t x : ℝ, HasDerivAt (fun s => f i (s,x)) (f (i+1) (t,x)) t)
    (L : ℝ) :
    ∃ g : ℝ → ((ℝ × ℝ) →ᵇ ℝ), ContDiff ℝ (↑d : WithTop ℕ∞) g ∧
      ∀ t : ℝ, ∀ p : ℝ × ℝ, g t p = Real.exp (L*(p.1+t)) * f 0 (p.1+t,p.2) := by
  let F := stationRadialExponentialJet L f
  have hregular {i b : ℕ} (hib : i+b ≤ d) :
      Continuous (F i b) ∧ HasCompactSupport (F i b) := by
    induction i generalizing b with
    | zero =>
      have hb : b ≤ d := by simpa only [Nat.zero_add] using hib
      change Continuous (fun p : ℝ × ℝ => Real.exp (L*p.1) * f b p) ∧
        HasCompactSupport (fun p : ℝ × ℝ => Real.exp (L*p.1) * f b p)
      exact ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul (hs b hb).1,
        (hs b hb).2.mul_left⟩
    | succ i ih =>
      have h₁ := ih (b := b) (by omega)
      have h₂ := ih (b := b+1) (by omega)
      change Continuous (fun p => L * F i b p + F i (b+1) p) ∧
        HasCompactSupport (fun p => L * F i b p + F i (b+1) p)
      exact ⟨(continuous_const.mul h₁.1).add h₂.1, h₁.2.mul_left.add h₂.2⟩
  have hderiv {i b : ℕ} (hib : i+b < d) (t x : ℝ) :
      HasDerivAt (fun s => F i b (s,x)) (F (i+1) b (t,x)) t := by
    induction i generalizing b with
    | zero =>
      have hb : b < d := by simpa only [Nat.zero_add] using hib
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (L*s)) (L * Real.exp (L*t)) t := by
        simpa only [mul_one, mul_comm (Real.exp (L*t)) L] using ((hasDerivAt_id' t).const_mul L).exp
      simpa only [F, stationRadialExponentialJet, mul_assoc] using hexp.fun_mul (hd b hb t x)
    | succ i ih =>
      have h₁ := ih (b := b) (by omega)
      have h₂ := ih (b := b+1) (by omega)
      exact (h₁.const_mul L).fun_add h₂
  obtain ⟨g, hg, hval⟩ := stationRadialTranslate (d := d) (f := fun i => F i 0)
    (fun i hi => hregular (i := i) (b := 0) (by simpa only [Nat.add_zero] using hi))
    (fun i hi t x => hderiv (i := i) (b := 0) (by simpa only [Nat.add_zero] using hi) t x)
  exact ⟨g, hg, hval⟩


end QG.Scalar.Measurements.Stations
