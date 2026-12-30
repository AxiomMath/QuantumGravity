import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseBudget
import QG.Scalar.Geometry.Dirichlet.FlatRate

/-! Identification of the vacuum flux with the physical scalar and
longitudinal pairings. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

def physicalVacuumFlux (c : Constants) (a : Aux) (x : Space3) (i : Axis) : AuxiliarySlot → ℝ
  | (false, none) => -c.gamma⁻¹ * partialD a.1.1 i x + (-2 / c.gamma) * partialD a.2.1 i x
  | (false, some j) => 2 * ((2 * c.gamma) * longitudinal a.1.2 i j x + longitudinal a.2.2 i j x)
  | (true, none) => (-2 / c.gamma) * partialD a.1.1 i x
  | (true, some j) => 2 * longitudinal a.1.2 i j x

private theorem evalMode_eq_ofReal_re {Q : ℝ} {f : ModeDensity}
    (hf : ModeConjugateSymmetric f) (t : ℝ) (x : Space3) :
    evalMode Q f t x = ((evalMode Q f t x).re : ℂ) := by
  symm
  apply Complex.conj_eq_iff_re.mp
  unfold evalMode
  rw [map_mul, Complex.conj_ofReal]
  exact congrArg ((auxFourierNormalization : ℂ) * ·) (conjugate_auxFourierSum hf t x)

theorem evalMode_flatFluxModes_physical (Q t : ℝ) {s : ℕ} (hs : 1 ≤ s)
    {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph s Q)
    (c : Constants) (x : Space3) (i : Axis) (j : AuxiliarySlot) :
    let a := reconstructedAux Q (fun j => graphDensity s (z j)) t
    (evalMode Q (flatFluxModes c Q (fun j => graphDensity s (z j)) i j) t x).re =
      physicalVacuumFlux c a x i j := by
  let a := reconstructedAux Q (fun j => graphDensity s (z j)) t
  have hD (b : AuxiliarySlot) (k : Axis) :
      evalMode Q (affineAuxJetMode s z (.inr (b,k))) t x =
        (partialD (auxiliarySlot a b) k x : ℂ) :=
    (evalMode_eq_ofReal_re (affineAuxJetMode_reality hz _) t x).trans
      (congrArg Complex.ofReal (reconstructedAux_graph_slot_partialD Q t hs z b k x).symm)
  change _ = physicalVacuumFlux c a x i j
  rw [evalMode_flatFluxModes_graph]
  rcases j with ⟨(_ | _), (_ | j)⟩
  · dsimp only [physicalVacuumFlux]
    simp only [hD, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, ← Complex.ofReal_neg,
      ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re,
      auxiliarySlot]
  · dsimp only [physicalVacuumFlux]
    simp_rw [hD]
    simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
      Complex.ofReal_re, auxiliarySlot, longitudinal, divergence, Fin.sum_univ_three]
    ring
  · dsimp only [physicalVacuumFlux]
    simp only [hD, ← Complex.ofReal_ofNat, ← Complex.ofReal_neg, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, Complex.ofReal_re, auxiliarySlot]
  · dsimp only [physicalVacuumFlux]
    simp_rw [hD]
    simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
      Complex.ofReal_re, auxiliarySlot, longitudinal, divergence]

private theorem flatVectorPair_flux (Y V : Vector3) (x : Space3) :
    flatVectorPair Y V x =
      2 * ∑ j, ∑ i, longitudinal Y i j x * partialD (V j) i x := by
  norm_num [flatVectorPair, longitudinal, divergence, Fin.sum_univ_three, kr]
  ring

theorem flatRateForm_physicalVacuumFlux (c : Constants) (a v : Aux) (x : Space3) :
    flatRateForm c (ratesOfJet (auxiliaryJetAt a x)) (ratesOfJet (auxiliaryJetAt v x)) =
      ∑ j : AuxiliarySlot, ∑ i : Axis, physicalVacuumFlux c a x i j * partialD (auxiliarySlot v j) i x := by
  rw [flatRateForm_auxiliaryJets]
  simp only [flatMixedDensity, flatVectorPair_flux, flatScalarPair, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_option, physicalVacuumFlux, auxiliarySlot, Fin.sum_univ_three]
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
