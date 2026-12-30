import QG.Scalar.Fields.Returns.Closing.RareReturnClosingMapRemainder
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairInstalled

/-! Add the two carried errors to the original signed closing budget. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
open private radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

variable {c : Constants} {x : Realized c}

private theorem closing_strength_square_le {L b : ℝ} (hL : 0 < L) :
    b^2 ≤ |b|/L + |b| * (L*b^2) := by
  have hb : 0 ≤ |b| := abs_nonneg _
  rcases le_total (L*|b|) 1 with h | h
  · have h' : |b| ≤ 1/L := (le_div_iff₀ hL).mpr (by rwa [mul_comm])
    calc
      b^2 = |b| * |b| := by rw [← sq_abs, pow_two]
      _ ≤ |b|/L := by simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left h' hb
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · calc
      b^2 ≤ (L*|b|)*b^2 := le_mul_of_one_le_left (sq_nonneg _) h
      _ = |b| * (L*b^2) := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The restored free remainder and displaced bare pair satisfy their two exact terms of
the closing comparison. The hypotheses supply the clock residual about the chosen centre
and its match to the single. -/
theorem rareReturn_closing_nonlinear_of_clock_vacuum
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hsz : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) (L b : ℕ → ℝ) (hsmall : SmallSignal L b)
    (hcount : Tendsto (countScale L b) atTop (𝓝 0))
    (single : x.H.E) (C : ℝ) (I : ℕ → ℝ) (hI : subpower atTop L I 0)
    (hCarry : ∃ p M : ℝ, 0 ≤ M ∧ ∀ {l : ℝ}, 1 ≤ l → ∀ {v y : x.H.E},
      let D := (x.F.scaling l).symm
      Graph (x.F.energy.power p) (D v) y →
        x.F.energy.graphBound (1/2) (D (x.energyMap (x.J v))) (M*‖y‖))
    (hClockVac : ∀ᶠ n in atTop,
      let t := L n*T
      let g := L n • dilate (L n) (amplitude c.hbar z)
      let q := freeFlight t g
      let P := rareReturn_closing_restoreDisplacement A S z T (L n) (b n)
      let Y := A.W S B (-((b n : ℂ) • q)) (x.F.free t (A.W S B ((b n : ℂ) • g) S.vac))
      let D := (x.F.scaling (L n)).symm
      let V := (x.J.trans x.energyMap).trans D
      let d := closingPulse c T z hz
      let exit := D (x.energyMap (exitRun w d (L n) (b n) x.o))
      let s := countScale L b n
      let phase := rareReturn_centeredFreePhase A S B z T (L n) (b n)
      let pair := D.symm (rareReturn_centeredFreeColumn A S B z T (L n))
      ∃ (centre : x.H.E) (Kclock Kvac : ℝ),
        x.F.energy.graphBound (1/2) (phase⁻¹ • exit - V (phase⁻¹ • Y) -
          (b n : ℂ) • (rareReturn_exitDerivative w d (L n) - V pair) - centre) Kclock ∧
        x.F.energy.graphBound (1/2) (V (P S.vac) + centre - x.F.o - (s : ℂ) • single) Kvac ∧
        Kclock + Kvac ≤ C*s^2 + |I n| * (|b n| / L n + |b n| * s)) :
    ∃ J : ℕ → ℝ, subpower atTop L J 0 ∧ ∀ᶠ n in atTop,
      RareReturnClosingNonlinearPhysical w A S B z hz T (L n) (b n) single C (J n) := by
  obtain ⟨p, M, hM, hCarry⟩ := hCarry
  have hL : ∀ᶠ n in atTop, 1 ≤ L n := hsmall.1.eventually (eventually_ge_atTop _)
  obtain ⟨Em, hEm, hMap⟩ := rareReturn_closing_map_price_of_scaled_carry A S B hF hx
    z hz hsz T L b hsmall hcount ⟨p, M, hM, hL.mono (fun _ hl _ hy => hCarry hl hy)⟩
  obtain ⟨Ep, hEp, hPair⟩ := rareReturn_closing_pair_price_of_scaled_carry A S B hF hx
    z hz hsz T L b hsmall hcount ⟨p, M, hM, hL.mono (fun _ hl _ hy => hCarry hl hy)⟩
  let J n := |I n| + |Ep n| + 2*|Em n|
  have hAbs {F : ℕ → ℝ} (hF : subpower atTop L F 0) :
      subpower atTop L (fun n => |F n|) 0 := by
    intro ε hε
    simpa only [abs_abs] using hF ε hε
  have hTwo : subpower atTop L (fun _ => (2 : ℝ)) 0 :=
    fun ε hε => hsmall.1.eventually ((radialSubpower_const 2) ε hε)
  have hEmAbs (n : ℕ) : abs (2 * abs (Em n)) = 2 * abs (Em n) :=
    abs_of_nonneg (by positivity)
  have hIEpAbs (n : ℕ) : abs (abs (I n) + abs (Ep n)) = abs (I n) + abs (Ep n) :=
    abs_of_nonneg (by positivity)
  have hJ : subpower atTop L J 0 := by
    simpa only [J, hIEpAbs, hEmAbs] using
      subpower_zero_add hsmall.1 (subpower_zero_add hsmall.1 hI hEp)
        (closing_pair_subpower_mul hsmall.1 hTwo (hAbs hEm))
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hL, hMap, hPair, hClockVac] with n hLn hMapₙ hPairₙ hCV
  obtain ⟨centre, Kclock, Kvac, hClock, hVac, hBudget⟩ := hCV
  let s := countScale L b n
  let A₀ := |b n|/L n + |b n| * s
  let Kmap := Em n * (b n^2 + |b n| * s)
  let Kpair := Ep n * s
  have hLp := zero_lt_one.trans_le hLn
  have hs : 0 ≤ s := mul_nonneg hLp.le (sq_nonneg _)
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have hRateM : Kmap ≤ 2*|Em n| * A₀ := by
    calc
      _ ≤ |Em n| * (b n^2 + |b n| * s) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Em n| * (A₀ + A₀) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have h₁ : b n^2 ≤ A₀ := closing_strength_square_le hLp
        have h₂ : |b n| * s ≤ A₀ := le_add_of_nonneg_left (by positivity)
        exact add_le_add h₁ h₂
      _ = _ := by ring
  have hRateP : |b n| * Kpair ≤ |Ep n| * A₀ := by
    calc
      _ = Ep n * (|b n| * s) := by dsimp only [Kpair]; ring
      _ ≤ |Ep n| * A₀ :=
        mul_le_mul (le_abs_self _) (le_add_of_nonneg_left (by positivity)) (by positivity) (abs_nonneg _)
  refine ⟨centre, Kclock, Kvac, Kpair, Kmap, ?_, hClock, hVac, hPairₙ, ?_⟩
  · exact hMapₙ
  · change Kclock + Kvac + |b n| * Kpair + Kmap ≤ C*s^2 + |J n| * A₀
    have hJ : 0 ≤ J n := by dsimp only [J]; positivity
    rw [abs_of_nonneg hJ]
    calc
      _ ≤ C*s^2 + |I n| * A₀ + |Ep n| * A₀ + 2*|Em n| * A₀ :=
        add_le_add (add_le_add hBudget hRateP) hRateM
      _ = _ := by dsimp only [J]; ring

end QG.Scalar.Fields
