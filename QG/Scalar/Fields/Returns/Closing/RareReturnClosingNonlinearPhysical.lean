import QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearIdeal
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRare

/-! The physical comparison after the positive-phase free remainder has
been paid on the same two-kick word. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- The comoving first column of the positive-phase free word at zero. -/
def rareReturn_centeredFreeColumn (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (z : Label) (T L : ℝ) : x.H.E :=
  deriv (fun β => vacuumPositive S.vac (rareReturn_centeredFreeWord A S B z T L β)) 0

/-- The four installed bounds on the actual reached remainder, compensated
clock, displaced vacuum and displaced bare pair, with the common phase
and column determined by the positive-phase free word. -/
def RareReturnClosingNonlinearPhysical (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (z : Label) (hz : Annular (amplitude c.hbar z))
    (T L b : ℝ) (single : x.H.E) (C I : ℝ) : Prop :=
  let t := L*T
  let g := L • dilate L (amplitude c.hbar z)
  let q := freeFlight t g
  let τ := -1 / c.hbar
  let X := configuration ((A.form (shift q)).drift (-τ)) +
    freeFlight t (configuration ((A.form (shift g)).drift τ))
  let P := S.displacement (((b^2 : ℝ) : ℂ) • X)
  let Y := A.W S B (-((b : ℂ) • q)) (x.F.free t (A.W S B ((b : ℂ) • g) S.vac))
  let D := (x.F.scaling L).symm
  let V := (x.J.trans x.energyMap).trans D
  let d := closingPulse c T z hz
  let exit := D (x.energyMap (exitRun w d L b x.o))
  let s := L*b^2
  let phase := rareReturn_centeredFreePhase A S B z T L b
  let pair := D.symm (rareReturn_centeredFreeColumn A S B z T L)
  let R := P.symm (phase⁻¹ • Y) - (S.vac + (b : ℂ) • pair)
  ∃ (centre : x.H.E) (Kclock Kvac Kpair Kmap : ℝ),
    x.F.energy.graphBound (1/2) (V (P R) - D R) Kmap ∧
    x.F.energy.graphBound (1/2) (phase⁻¹ • exit - V (phase⁻¹ • Y) -
      (b : ℂ) • (rareReturn_exitDerivative w d L - V pair) - centre) Kclock ∧
    x.F.energy.graphBound (1/2) (V (P S.vac) + centre - x.F.o - (s : ℂ) • single) Kvac ∧
    x.F.energy.graphBound (1/2) (V (P pair) - V pair) Kpair ∧
    Kclock + Kvac + |b| * Kpair + Kmap ≤ C*s^2 + |I| * (|b| / L + |b| * s)

/-- The positive-phase free estimate supplies the phase, the exact bare
two-particle column and the free graph price for the registered comparison.
The installed derivative is kept in the compensated clock defect. -/
theorem rareReturn_closing_comparison_of_nonlinear_physical
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hscalar : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) (L b : ℕ → ℝ) (hsmall : SmallSignal L b)
    (hcount : Tendsto (countScale L b) atTop (𝓝 0))
    (single : x.H.E) (C : ℝ) (I : ℕ → ℝ)
    (hPhysical : ∀ᶠ n in atTop,
      RareReturnClosingNonlinearPhysical w A S B z hz T (L n) (b n) single C (I n)) :
    ∃ E : ℕ → ℝ, subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
      RareReturnClosingComparison w A S B z hz T (L n) (b n) single C (E n) (I n) := by
  obtain ⟨E, hE, hIdeal⟩ :=
    rareReturn_closing_nonlinear_positive_ideal A S B hx z hz hscalar T L b hsmall hcount
  refine ⟨E, hE, ?_⟩
  filter_upwards [hIdeal, hPhysical, hsmall.1.eventually (eventually_gt_atTop 0)]
    with n hIdealₙ hPhysicalₙ hL
  obtain ⟨a, hWave, hWave₀, hDeriv, hR⟩ := hIdealₙ
  have ha : rareReturn_centeredFreeColumn A S B z T (L n) = a := hDeriv.deriv
  obtain ⟨centre, Kclock, Kvac, Kpair, Kmap, hMap, hClock, hVac, hPair, hBudget⟩ := hPhysicalₙ
  let phase := rareReturn_centeredFreePhase A S B z T (L n) (b n)
  refine ⟨phase, rareReturn_centeredFreeColumn A S B z T (L n), centre, Kclock, Kvac, Kpair, Kmap,
    rareReturn_centeredFreePhase_norm A S B z T (L n) (b n), ?_, ?_, ?_,
    hMap, hClock, hVac, hPair, hBudget⟩
  · rw [ha]
    exact hWave
  · rw [ha]
    exact hWave₀
  · obtain ⟨_, y, hy, hyN⟩ := hR (b n) le_rfl
    refine ⟨y, ?_, ?_⟩
    · have hVacuum : ((S.fock c.hbar).scaling (L n)).symm S.vac = S.vac :=
        (S.scaling (L n)).symm_apply_eq.mpr (S.scaling_vac hL).symm
      rw [hF, ha]
      simp only [LinearIsometryEquiv.symm_symm, map_sub, map_add, map_smul, hVacuum,
        LinearIsometryEquiv.symm_apply_apply]
      change Graph ((S.fock c.hbar).energy.power (1/2))
        (phase⁻¹ • rareReturn_centeredFreeWord A S B z T (L n) (b n) -
          (S.vac + (b n : ℂ) • a)) y
      rw [rareReturn_centeredFreePhase_apply A S B z T (L n) (b n)]
      exact hy
    · exact hyN.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

end QG.Scalar.Fields
