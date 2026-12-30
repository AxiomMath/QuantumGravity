import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonIdentity
import QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearRemainder

/-! Restore the exact quadratic displacement before the final installed map. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- The free remainder can be carried by the restored displacement and the
installed map as one piece. The only additional displacement estimates
are on vacuum and on the exact bare pair. The phase is unchanged from the
signed clock comparison. This first subtracts the leading classical
single, so the exact nonlinear single is restored by
`rareReturn_gapNonlinear_of_free_remainder`. -/
theorem rareReturn_closing_restore_graph (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (z : Label) (hz : Annular (amplitude c.hbar z)) (L T b p : ℝ)
    (phase : ℂ) (pair single centre : x.H.E) {C K₀ K₂ : ℝ} :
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
    let R := P.symm (phase⁻¹ • Y) - (S.vac + (b : ℂ) • pair)
    x.F.energy.graphBound p (phase⁻¹ • exit - V (phase⁻¹ • Y) -
      (b : ℂ) • (rareReturn_exitDerivative w d L - V pair) - centre) C →
    x.F.energy.graphBound p (V (P S.vac) + centre - x.F.o - (s : ℂ) • single) K₀ →
    x.F.energy.graphBound p (V (P pair) - V pair) K₂ →
    x.F.energy.graphBound p (phase⁻¹ • exit - x.F.o -
      ((s : ℂ) • single + (b : ℂ) • rareReturn_exitDerivative w d L) - V (P R))
      (C + K₀ + |b| * K₂) := by
  intro t g q τ X P Y D V d exit s R hClock hVac hPair
  obtain ⟨u, hu, hnu⟩ := hClock
  obtain ⟨v, hv, hnv⟩ := hVac
  obtain ⟨a, ha, hna⟩ := hPair
  have ha' := graphMem.mpr ((x.F.energy.power p).graph.smul_mem (b : ℂ) (graphMem.mp ha))
  have addGraph {v₁ v₂ y₁ y₂ : x.H.E} (h₁ : Graph (x.F.energy.power p) v₁ y₁)
      (h₂ : Graph (x.F.energy.power p) v₂ y₂) :
      Graph (x.F.energy.power p) (v₁ + v₂) (y₁ + y₂) :=
    graphMem.mpr ((x.F.energy.power p).graph.add_mem (graphMem.mp h₁) (graphMem.mp h₂))
  refine ⟨u + v + (b : ℂ) • a, ?_, ?_⟩
  · have h := addGraph (addGraph hu hv) ha'
    convert h using 1
    dsimp only [R]
    simp only [map_add, map_sub, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_sub]
    abel
  · have hna' : ‖(b : ℂ) • a‖ ≤ |b| * K₂ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hna (abs_nonneg _)
    exact (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hnu hnv)) hna')

end QG.Scalar.Fields
