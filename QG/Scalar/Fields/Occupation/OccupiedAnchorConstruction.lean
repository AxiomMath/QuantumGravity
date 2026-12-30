import QG.Scalar.Fields.Occupation.OccupiedAnchorGates
import QG.Scalar.Fields.Occupation.OccupiedCreationGate
import QG.Scalar.Fields.Occupation.OccupiedDefectBump
import QG.Scalar.Fields.Occupation.OccupiedMixedRow
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauWindow
import QG.Scalar.Scattering.Delay.DelayBump

/-! The original bounded occupied anchor on the physical count windows. -/

noncomputable section

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson Removal Scattering Canonical.RadialDelay

variable {c : Constants} {x : Realized c}

/-- Each occupied shell uses the exact normal mixed row and the anchored
three-creation row. The construction takes the adjoint of the entire
anchored creation operator after returning to physical coordinates. -/
def occupiedAnchorShell (x : Realized c) (cut : ShearCut) (i : Fin 3) (j k : ℕ) : Op x.H :=
  let N := ⌈((22/10 : ℝ) * anchorDyad i j) ^ 3⌉₊
  (annularCanonicalCubicShellInput c cut k).row x.F N k occupiedCubicDefectBump
    (canonicalCubicMixedRow x.F c cut k N)

/-- The smooth continuation gate preserves the exact centered coefficient
where the normalized defect is nonzero. -/
theorem occupiedAnchorKernel_apply (c : Constants) (cut : ShearCut) (j : ℕ) (p : Modes 3) :
    let σ := anchorShellScale j
    let δ := anchorDefectRadius σ
    (annularCanonicalCubicShellInput c cut j).kernel σ occupiedCubicDefectBump p =
      (σ : ℂ) * cubicScaledDefectBump δ (fun k => occupiedCubicDefectBump.toFun k)
        (cubicDefect p) * cubicExtended (cubicDimensionlessCreation c cut j) p.1 p.2 := by
  intro σ δ
  let bump := cubicScaledDefectBump δ (fun k => occupiedCubicDefectBump.toFun k)
  change (σ : ℂ) * bump (cubicDefect p) * (annularCubicGate cut j p.1 : ℂ) *
    cubicExtended (cubicDimensionlessCreation c cut j) p.1 p.2 =
    (σ : ℂ) * bump (cubicDefect p) * cubicExtended (cubicDimensionlessCreation c cut j) p.1 p.2
  by_cases h : bump (cubicDefect p) = 0
  · simp only [h, mul_zero, zero_mul]
  · have hδ : 0 < δ := Real.rpow_pos_of_pos (anchorShellScale_pos j) _
    have hSupport := occupiedCubicDefectBump.scaledSupport hδ h
    rw [mul_assoc, annularCubicGate_mul_extended c cut j p.1 p.2 (mem_ball_zero_iff.mp hSupport).le]

/-- Install the three classes of the occupied anchor on the original
carrier with the compact Fourier nearby mask, the normalized defect
bump, and the exact even averaging window. The distances are those
selected for the same schedule. -/
theorem exists_occupiedAnchor (W : Windows) (start : ℝ) (D : Fin 3 → ℕ → ℝ) (cut : ShearCut) :
    ∃ A : InstalledAnchor (x := x) W start, A.window = anchorWindow c ∧ A.scale = anchorDyad ∧
      A.delta = (fun i j => c.mass * anchorDyad i j ^ (-(1/2 : ℝ))) ∧
      A.chi = (fun i j e => (anchorChi c i j e : ℂ)) ∧ A.pi = (fun i j e => (anchorPi c i j e : ℂ)) ∧
      A.near = anchorNearby16 x compactFourierBump D ∧
      A.shells = (fun i j => ∑ k ∈ anchorShellIndices (anchorDyad i j), occupiedAnchorShell x cut i j k) ∧
      A.weight = wickVertexPlateauWindow := by
  exact exists_anchorOnCubicNearby16 W start compactFourierBump D
    (fun i j e => (anchorChi c i j e : ℂ)) (fun i j e => (anchorPi c i j e : ℂ))
    (anchorChi_borel c) (anchorPi_borel c) (fun _ _ _ => Complex.conj_ofReal _) (fun _ _ _ => Complex.conj_ofReal _)
    (fun _ _ k => annularCanonicalCubicShellInput c cut k) occupiedCubicDefectBump
    (fun i j k => canonicalCubicMixedRow x.F c cut k ⌈((22/10 : ℝ) * anchorDyad i j) ^ 3⌉₊)
    (fun i j k => canonicalCubicMixedRow_selfAdjoint x.F c cut k _)
    wickVertexPlateauWindow_integrable wickVertexPlateauWindow_real

end QG.Scalar.Fields.OccupiedSandwich
