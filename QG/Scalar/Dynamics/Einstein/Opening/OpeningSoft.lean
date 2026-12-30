import QG.Scalar.Dynamics.Einstein.Opening.SoftParticle
import QG.Scalar.Dynamics.Einstein.Opening.SoftCentre
import QG.Scalar.Dynamics.Einstein.Opening.ColumnPrice
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRadius

/-! The unprofiled opening on shrinking finite-plane rays. The
physical radial estimate requires the smallness test at stage L^5.
Its numerator is chosen after the normalized direction bound. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields Radiation QG.Geometry
open QG.Scalar.Geometry (lower_X)
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {F : Factors x} {S : Sectors x.H}
    {win : Canonical.RadialDelay.Windows} {L b : ℕ → ℝ} {u : ℕ → Label} {v : ℕ → x.H.E}

/-- The unprofiled change to the particle centre in `sp:II:relative`. Outside the indicated
segment one can extend the centre by the original ray. Only the restricted column is used.
-/
def OpeningSoft (F : Factors x) (S : Sectors x.H) (win : Canonical.RadialDelay.Windows)
    (L b : ℕ → ℝ) (u : ℕ → Label) (v : ℕ → x.H.E) : Prop :=
  ∃ (y : ℕ → Amp) (ρ : ℝ) (A : ℕ → ℝ), 0 < ρ ∧ subpower atTop L A 0 ∧
    (∀ n, SmoothEnergy (y n)) ∧
    (∀ j : ℕ, ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      xNorm j (y n - energyData c (b n • u n)) ≤ δ * b n) ∧
    (∀ᶠ n in atTop, b n ≤ openingRadius win ρ (L n) →
      Amplitude (toAmp c (y n)) ∧ normAmp (toAmp c (y n)) ≤ A n * b n) ∧
    JointColumn x.F.energy L (fun n => if b n ≤ openingRadius win ρ (L n)
      then (fittedFrame F S (L n) 1 (y n)).symm (v n) else 0)

private theorem soft_stage {y : Amp} {ε K ρ l a : ℝ}
    (hε : 0 < ε) (hK : 0 ≤ K) (hy : X 2 y) (hSize : xNorm 2 y ≤ K * a)
    (ha : a ≤ openingRadius win ρ l) (hρ : ρ ≤ Real.sqrt ε / (1+K)) :
    xNorm 1 y ^ 2 * (1 + (win.stage (l^5) : ℝ)) ≤ ε := by
  let d := 1 + (win.stage (l^5) : ℝ)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hLo := (lower_X (n := 1) (by decide) hy).2.trans hSize
  have hStep : xNorm 1 y * Real.sqrt d ≤ Real.sqrt ε := by
    calc
      _ ≤ K * (ρ / Real.sqrt d) * Real.sqrt d :=
        mul_le_mul_of_nonneg_right (hLo.trans (mul_le_mul_of_nonneg_left ha hK)) (Real.sqrt_nonneg _)
      _ = K * ρ := by rw [mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hd).ne']
      _ ≤ K * (Real.sqrt ε / (1+K)) := mul_le_mul_of_nonneg_left hρ hK
      _ ≤ Real.sqrt ε := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith only [Real.sqrt_nonneg ε]
  have h := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hStep 2
  rwa [mul_pow,Real.sq_sqrt hd.le,Real.sq_sqrt hε.le] at h

theorem OpeningSoft.price {m : ℕ} (z : Fin m → Label)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n)
    (h : OpeningSoft F S win L b u v) (hPrice : SoftParticlePrice F S win.stage) :
    ∃ (ρ : ℝ) (y : ℕ → Amp) (A : ℕ → ℝ), 0 < ρ ∧ subpower atTop L A 0 ∧
      (∀ᶠ n in atTop, (L n)⁻¹ ≤ b n → b n ≤ openingRadius win ρ (L n) →
        ParticleColumn F S (L n) (b n) (y n) (y n) (normAmp (y n)^2) (v n) (A n)) ∧
      ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
        |normAmp (y n)^2 - (einsteinChart c).energy (b n • u n)| ≤ δ * (b n)^2 := by
  obtain ⟨y,ρ,A,hρ,hA,hy,hClose,hAmp,hCol⟩ := h
  obtain ⟨⟨M,hM,hY⟩,⟨K,hK,hBound⟩,hScalar⟩ := relative_soft_centre c z hb hu hy hClose
  obtain ⟨ε,hε,hPrice⟩ := hPrice
  obtain ⟨k,hIns⟩ := hPrice M hM
  obtain ⟨B,hB,hGraph⟩ := hCol.price hL k
  let τ := min ρ (Real.sqrt ε / (1+K))
  have hτ : 0 < τ := lt_min hρ (by positivity)
  have hK' : subpower atTop L (fun _ => 2*K) 0 := by
    intro ξ hξ
    simpa only [zero_add,Function.comp_def] using
      ((tendsto_rpow_atTop hξ).comp hL).eventually_ge_atTop |2*K|
  let P (n : ℕ) := |B n| + |(|2*K| + |A n|)|
  refine ⟨τ,y,P,hτ,subpower_zero_add hL hB (subpower_zero_add hL hK' hA),?_,hScalar⟩
  filter_upwards [hL.eventually hIns,hBound,hAmp,hGraph] with n hI hn ha hg hFloor hCap
  have hρn : b n ≤ openingRadius win ρ (L n) := hCap.trans
    (div_le_div_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
  obtain ⟨hValid,hLabel⟩ := ha hρn
  obtain ⟨z,hz,hzN⟩ := hg.2
  rw [ite_eq_left hρn] at hz
  have hP : B n ≤ P n := (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  refine hI hFloor (hg.1.trans hP) (hy n) (hY n) hValid
    (soft_stage hε hK (hy n 2) hn hCap (min_le_right _ _)) ?_ ⟨z,hz,hzN.trans hP⟩
  have hCost : 2*K + A n ≤ P n := (add_le_add (le_abs_self _) (le_abs_self _)).trans
    ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  exact le_trans (by linarith only [hn,hLabel] :
    xNorm 2 (y n) + normAmp (toAmp c (y n)) + xNorm 2 (y n) ≤ (2*K+A n)*b n)
    (mul_le_mul_of_nonneg_right hCost (hu n).2.2.le)

end QG.Scalar.Dynamics.Einstein
