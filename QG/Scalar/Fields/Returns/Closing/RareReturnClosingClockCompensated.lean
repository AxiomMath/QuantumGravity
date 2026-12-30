import QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearPhysical
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonPair

/-! The physical clock identity with the canonical free phase and bare pair. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

private theorem closing_clock_pair_eq (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (hscalar : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) {L : ℝ} (hL : 0 < L) {pair : x.H.E} :
    let t := L*T
    let g := L • dilate L (amplitude c.hbar z)
    let q := freeFlight t g
    let D := (x.F.scaling L).symm
    let τ := -1 / c.hbar
    HasDerivAt (fun β : ℝ => D
      ((A.form (shift q)).quadraticPart.action S B ((-τ)*β)
        (x.F.free t ((A.form (shift g)).quadraticPart.action S B (τ*β) S.vac)))) (D pair) 0 →
    pair = D.symm (rareReturn_centeredFreeColumn A S B z T L) := by
  intro t g q D τ hPair
  obtain ⟨a, _, _, _, _, _, _, _, ha, ha₀, _, hDeriv, _⟩ :=
    rareReturn_centered_free_positive_derivative A S B hx z hz hscalar T hL
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
  have hColumn : rareReturn_centeredFreeColumn A S B z T L = a := hDeriv.deriv
  apply D.injective
  rw [LinearIsometryEquiv.apply_symm_apply, hColumn]
  exact rareReturn_closing_match_free_pair A S B hx z hz hscalar T hL hPair ha ha₀

/-- The exact signed clock identity on the physical exit, written with the
same positive phase and restored bare pair as the nonlinear comparison. -/
theorem rareReturn_closing_clock_compensated_identity {f : Factors x}
    (hAssigned : Assigned x f) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hscalar : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) {L : ℝ} (hL : 0 < L) :
    let t := L*T
    let g := L • dilate L (amplitude c.hbar z)
    let q := freeFlight t g
    let U := x.J.trans x.energyMap
    let D := (x.F.scaling L).symm
    let V := U.trans D
    let W₁ (b : ℝ) := A.W S B ((b : ℂ) • g)
    let W₂ (b : ℝ) := A.W S B (-((b : ℂ) • q))
    let Δ (u : x.H.E) := D (x.F.free t (U u) - U (x.F.free t u))
    let pair := D.symm (rareReturn_centeredFreeColumn A S B z T L)
    let opening := deriv (fun β => W₁ β S.vac) 0
    HasDerivAt (fun β => W₁ β S.vac) opening 0 ∧
    rareReturn_exitDerivative w (closingPulse c T z hz) L = V pair + Δ opening ∧
    ∀ (b : ℝ) (source centre : x.H.E),
      let phase := rareReturn_centeredFreePhase A S B z T L b
      let Y := W₂ b (x.F.free t (W₁ b S.vac))
      let exit := D (x.energyMap (exitRun w (closingPulse c T z hz) L b x.o))
      let r := W₁ b S.vac - S.vac - (b : ℂ) • opening
      let close (u : x.H.E) := phase⁻¹ • V (W₂ b (V.symm u))
      phase⁻¹ • exit - V (phase⁻¹ • Y) -
        (b : ℂ) • (rareReturn_exitDerivative w (closingPulse c T z hz) L - V pair) - centre =
        (close source + (b : ℂ) • (close (Δ opening) - Δ opening) - centre) +
          close (Δ r - source) := by
  intro t g q U D V W₁ W₂ Δ pair opening
  obtain ⟨a, v, ha, _, hv, hDeriv, hIdentity⟩ :=
    rareReturn_closing_compensated_wait_identity hAssigned w A S B hx z hz T hL
  have hp : v = pair := closing_clock_pair_eq A S B hx z hz hscalar T hL hv
  have ha' : opening = a := ha.deriv
  rw [ha']
  subst v
  refine ⟨ha, hDeriv, ?_⟩
  intro b source centre phase Y exit r close
  have hSplit : Δ (W₁ b S.vac - S.vac) = source + (b : ℂ) • Δ a + (Δ r - source) := by
    simp only [r, Δ, map_sub, map_smul, smul_sub]
    abel
  rw [show phase⁻¹ • exit - V (phase⁻¹ • Y) -
      (b : ℂ) • (rareReturn_exitDerivative w (closingPulse c T z hz) L - V pair) =
      close (Δ (W₁ b S.vac - S.vac)) - (b : ℂ) • Δ a from hIdentity b phase, hSplit]
  simp only [close, map_add, map_smul, smul_add, smul_comm phase⁻¹ (b : ℂ), smul_sub]
  abel

end QG.Scalar.Fields
