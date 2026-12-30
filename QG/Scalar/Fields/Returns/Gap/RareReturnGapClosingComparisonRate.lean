import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonIdentity
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonWait

/-! The signed clock price at finite strength and after subtracting the exact first jet. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- The laboratory generator commutator is tested at the original signed
dates on the free transport of one specific cut input. -/
def RareReturnClosingClockBound (x : Realized c) (L T p M : ℝ) (u : x.H.E) : Prop :=
  let t := L*T
  let U := x.J.trans x.energyMap
  let D := (x.F.scaling L).symm
  ∃ u', Graph x.F.energy.operator u u' ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∃ a,
      Graph x.F.energy.operator (U (x.F.free (t*s) u)) a ∧
      x.F.energy.graphBound p (D (a - U (x.F.free (t*s) u'))) M

/-- When both clock inputs have the displayed small generator commutators,
the contribution to the nonlinear exit is of order `|b|/L`
after subtraction of the exact physical derivative. At small strength
the reached first input excludes its vacuum, and the local price vanishes
with `L*|b|`. At large strength a bounded local price suffices. The same
phase can be taken from the independent free-word expansion. The possible
loss of graph order concerns only the reached last-kick input. -/
theorem rareReturn_closing_compensated_wait_rate {f : Factors x}
    (hAssigned : Assigned x f) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (T : ℝ) {L : ℝ} (hL : 0 < L)
    (b p a : ℝ) {K₀ K₁ K₂ : ℝ} (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    let t := L*T
    let g := L • dilate L (amplitude c.hbar z)
    let q := freeFlight t g
    let U := x.J.trans x.energyMap
    let D := (x.F.scaling L).symm
    let V := U.trans D
    let W₁ (β : ℝ) := A.W S B ((β : ℂ) • g)
    let W₂ := A.W S B (-((b : ℂ) • q))
    let R := W₁ b S.vac - S.vac
    let Δ (v : x.H.E) := D (x.F.free t (U v) - U (x.F.free t v))
    let τ := -1 / c.hbar
    (∀ u, HasDerivAt (fun β => W₁ β S.vac) u 0 →
      RareReturnClosingClockBound x L T p (K₀ / L^2) u) →
    RareReturnClosingClockBound x L T a (K₁ * min 1 (L * |b|) / L^3) R →
    (∀ y, Graph (x.F.energy.power a) (Δ R) y →
      x.F.energy.graphBound p (V (W₂ (V.symm (Δ R)))) (K₂ * ‖y‖)) →
    ∃ pair : x.H.E, (∀ n, n ≠ 2 → S.wave n pair =ᵐ[volume] 0) ∧
      HasDerivAt (fun β : ℝ => D
        ((A.form (shift q)).quadraticPart.action S B ((-τ)*β)
          (x.F.free t ((A.form (shift g)).quadraticPart.action S B (τ*β) S.vac)))) (D pair) 0 ∧
      ∀ phase : ℂ, ‖phase‖ = 1 →
        let Y := W₂ (x.F.free t (W₁ b S.vac))
        let exit := D (x.energyMap (exitRun w (closingPulse c T z hz) L b x.o))
        x.F.energy.graphBound p (phase⁻¹ • exit - V (phase⁻¹ • Y) -
          (b : ℂ) • (rareReturn_exitDerivative w (closingPulse c T z hz) L - V pair))
          ((|T| / c.hbar) * (K₀ + K₂*K₁) * (|b| / L)) := by
  intro t g q U D V W₁ W₂ R Δ τ hFirst hReached hLast
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  obtain ⟨opening, pair, hOpening, hPair, hPure, _, hIdentity⟩ :=
    rareReturn_closing_compensated_wait_identity hAssigned w A S B hx z hz T hL
  obtain ⟨u', hu', hComm₀⟩ := hFirst opening hOpening
  obtain ⟨v', hv', hComm₁⟩ := hReached
  have hM₀ : 0 ≤ K₀ / L^2 := by positivity
  have hM₁ : 0 ≤ K₁ * min 1 (L * |b|) / L^3 :=
    div_nonneg (mul_nonneg hK₁ (le_min zero_le_one (mul_nonneg hL.le (abs_nonneg _))))
      (by positivity)
  obtain ⟨y₀, hy₀, hn₀⟩ := rareReturn_closing_wait_graph S hF hL T p hu' hM₀ hComm₀
  obtain ⟨y₁, hy₁, hn₁⟩ := rareReturn_closing_wait_graph S hF hL T a hv' hM₁ hComm₁
  obtain ⟨z₁, hz₁, hzn₁⟩ := hLast y₁ hy₁
  refine ⟨pair, hPair, hPure, fun phase hphase => ?_⟩
  dsimp only
  rw [hIdentity b phase]
  refine ⟨phase⁻¹ • z₁ - (b : ℂ) • y₀, ?_, ?_⟩
  · exact graphMem.mpr ((x.F.energy.power p).graph.sub_mem
      ((x.F.energy.power p).graph.smul_mem phase⁻¹ (graphMem.mp hz₁))
      ((x.F.energy.power p).graph.smul_mem (b : ℂ) (graphMem.mp hy₀)))
  · have hAbs : |L*T| / c.hbar = L * (|T| / c.hbar) := by
      rw [abs_mul, abs_of_pos hL, mul_div_assoc]
    rw [hAbs] at hn₀ hn₁
    have hFirstNorm : ‖y₀‖ ≤ (|T| / c.hbar) * K₀ / L :=
      hn₀.trans_eq (by field_simp [hL.ne'])
    have hReachedNorm : ‖y₁‖ ≤ (|T| / c.hbar) * K₁ * (|b| / L) := by
      refine hn₁.trans ?_
      calc
        _ ≤ (L * (|T| / c.hbar)) * (K₁ * (L * |b|) / L^3) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (min_le_right 1 (L * |b|)) hK₁) (by positivity))
            (by positivity [c.quantum])
        _ = _ := by field_simp [hL.ne']
    calc
      _ ≤ ‖z₁‖ + |b| * ‖y₀‖ := by
        simpa only [norm_smul, norm_inv, hphase, inv_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
          using norm_sub_le (phase⁻¹ • z₁) ((b : ℂ) • y₀)
      _ ≤ K₂ * ((|T| / c.hbar) * K₁ * (|b| / L)) + |b| * ((|T| / c.hbar) * K₀ / L) :=
        add_le_add (hzn₁.trans (mul_le_mul_of_nonneg_left hReachedNorm hK₂))
          (mul_le_mul_of_nonneg_left hFirstNorm (abs_nonneg _))
      _ = _ := by ring

end QG.Scalar.Fields
