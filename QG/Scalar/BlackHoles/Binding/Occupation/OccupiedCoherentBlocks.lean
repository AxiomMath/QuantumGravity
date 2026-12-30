import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
import QG.Scalar.Scattering.Shifts.HardShiftSymmetricPairing
import QG.Boson.Coherent

/-! Coherent pairing with the travelling, hard and filling blocks. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Canonical.ReserveFibre
open scoped Classical ComplexConjugate

namespace QG.Scalar.Binding.OccupiedCoherentBlocks

open MovingBlockSymmetrization (orderedCoefficient)
open private appendBlocks appendBlocks_apply appendBlocks_preserving appendMeasurableEquiv
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization

variable {n h l : ℕ}

/-- Pair the residual profile with the coherent hard and filling waves. -/
def residual (f : Amp) (d : Shell h × Shell l → Spins l → ℂ) : ℂ :=
  ∫ q : Shell h × Shell l, ∑ r : Spins l,
    conj (exponentialSector f h q.1 (fun _ => sc) * exponentialSector f l q.2 r) * d q r
    ∂((volume : Measure (Shell h)).prod volume)

private abbrev factorialRoot (n : ℕ) : ℂ := (Real.sqrt n.factorial : ℝ)

private theorem factorialRoot_ne (n : ℕ) : factorialRoot n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos n)).ne'

private theorem symmetrization_ratio (n h l : ℕ) :
    (symmetrization n h l : ℂ) = factorialRoot (n + (h + l)) /
      (factorialRoot n * factorialRoot h * factorialRoot l) := by
  have hf (i : ℕ) : (0 : ℝ) ≤ i.factorial := by positivity
  simp only [symmetrization, Real.sqrt_div (hf _), Real.sqrt_mul (mul_nonneg (hf n) (hf h)),
    Real.sqrt_mul (hf n), Complex.ofReal_div, Complex.ofReal_mul, factorialRoot]

private theorem exponential_append (f : Amp) (q : Shell n × Shell h × Shell l)
    (σ : Spins n × Spins h × Spins l) :
    (symmetrization n h l : ℂ) *
      conj (exponentialSector f (n + (h + l)) (appendBlocks n h l q) (appendBlocks n h l σ)) =
      conj (exponentialSector f n q.1 σ.1 *
        (exponentialSector f h q.2.1 σ.2.1 * exponentialSector f l q.2.2 σ.2.2)) := by
  simp only [appendBlocks_apply, exponentialSector, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    map_div₀, map_mul, Complex.conj_ofReal, symmetrization_ratio]
  field_simp [factorialRoot_ne]
  simp only [mul_assoc, mul_div_mul_left _ _ (factorialRoot_ne (n + (h + l)))]

/-- The coherent pairing factors into the travelling pairing and the residual pairing. -/
theorem sectorInner_assemble (f : Amp) (hf : Amplitude f) (w : Sector n)
    (d : Shell h × Shell l → Spins l → ℂ)
    (g : Shell n × Shell h × Shell l → Spins n → Spins l → ℂ)
    (hg : Ordered (orderedCoefficient g))
    (hprod : ∀ᵐ q : Shell n × Shell h × Shell l
      ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod volume)),
        ∀ t : Spins n, ∀ r : Spins l, g q t r = w q.1 t * d q.2 r) :
    sectorInner (exponentialSector f (n + (h + l)))
        (MovingBlockSymmetrization.assemble (orderedCoefficient g)) =
      sectorInner (exponentialSector f n) w * residual f d := by
  rw [MovingBlockSymmetrization.assemble, QG.Scalar.Scattering.sectorInner_const_smul_right,
    QG.Scalar.Scattering.sectorInner_symmetrize_right (QG.Boson.exponential_valid hf _) hg.1]
  let E := appendMeasurableEquiv n h l
  have hE : MeasurePreserving E
      ((volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod volume)) volume :=
    appendBlocks_preserving n h l
  unfold sectorInner residual
  rw [← integral_const_mul, ← hE.integral_comp', ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [hprod] with q hq
  change (symmetrization n h l : ℂ) *
      (∑ σ, conj (exponentialSector f (n + (h + l)) (appendBlocks n h l q) σ) *
        orderedCoefficient g (appendBlocks n h l q) σ) = _
  rw [Finset.mul_sum, ← Equiv.sum_comp (appendBlocks n h l)]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (fun _ : Fin h => sc)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, exponential_append]
    simp only [appendBlocks_apply, MovingBlockSymmetrization.orderedCoefficient_append, hq, map_mul]
    ring
  · intro s _ hs
    exact Finset.sum_eq_zero fun r _ => by simp [orderedCoefficient, hs]
  · simp

end QG.Scalar.Binding.OccupiedCoherentBlocks
