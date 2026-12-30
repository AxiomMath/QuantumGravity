import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkChart

/-! The two exact free energy differences. Each is multiplied by
the date at its own operation, including a cut between the operations. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Fields

def softMarkAngle (cross : Bool) (r s : ℝ) (q : Shell 2) (p : Space3) : ℝ :=
  if cross then
    r * (‖p‖ + ‖q 1‖ - ‖p + q 1‖) + s * (‖q 0‖ - (‖p‖ + ‖q 0 - p‖))
  else
    r * (‖q 0 + q 1‖ - (‖p‖ + ‖q 0 + q 1 - p‖)) + s * (‖q 0‖ + ‖q 1‖ - ‖q 0 + q 1‖)

def softMarkAmplitude (cross : Bool) (X Y : SoftMarkArrow) (c : Constants) (D : RareGapCut)
    (σ : Equiv.Perm (Fin 2)) (i : Spins 2) (j : ℕ) (a : ℝ)
    (u : Sector 2) (q : Shell 2) (p : Space3) : ℂ :=
  softMarkProduct cross X Y c D j a q p * cartesian c u (softMarkInput cross q p ∘ σ) i

def softMarkEntry (cross : Bool) (X Y : SoftMarkArrow) (c : Constants) (D : RareGapCut)
    (σ τ : Equiv.Perm (Fin 2)) (i l : Spins 2) (j : ℕ) (a r s : ℝ)
    (u v : Sector 2) : ℂ :=
  ∫ q : Shell 2, conj (cartesian c v (q ∘ τ) l) *
    ∫ p, cis (softMarkAngle cross r s q p) * softMarkAmplitude cross X Y c D σ i j a u q p

end QG.Scalar.Scattering
