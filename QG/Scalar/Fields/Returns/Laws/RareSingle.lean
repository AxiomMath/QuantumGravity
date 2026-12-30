import QG.Scalar.Fields.Occupation.FockSector
import QG.Scalar.Fields.Returns.Laws.ChargeGaussian
import QG.Boson.Coherent

/-! The normalized one-particle sector of the classical rare return. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel

/-- The return amplitude in the one-particle occupation. -/
def rareSingleSector (r : Amp) : Sector 1 := fun k s => r (k 0) (s 0)

private def momentum : Shell 1 ≃ᵐ Space3 := MeasurableEquiv.funUnique (Fin 1) Space3

private theorem momentum_preserving :
    MeasurePreserving momentum (volume : Measure (Shell 1)) volume :=
  volume_preserving_funUnique (Fin 1) Space3

private theorem momentum_apply (k : Shell 1) : momentum k = k 0 := rfl

/-- The single occupation is exactly the corresponding exponential-vector
sector, whose factorial normalization is one. -/
theorem rareSingleSector_exponential (r : Amp) : rareSingleSector r = exponentialSector r 1 := by
  funext k s
  simp [rareSingleSector, exponentialSector]

theorem rareSingleSector_valid {r : Amp} (hr : Amplitude r) : SymmetricSector (rareSingleSector r) := by
  rw [rareSingleSector_exponential]
  exact Boson.exponential_valid hr 1

/-- The spin sum in the single occupation is precisely the original density. -/
theorem rareSingleSector_density (r : Amp) (k : Shell 1) :
    (∑ s, ‖rareSingleSector r k s‖ ^ 2) = sq r (k 0) :=
  Fintype.sum_equiv (MeasurableEquiv.funUnique (Fin 1) Component).toEquiv _ _ (fun _ => rfl)

private theorem freeTotal_one (c : Constants) (k : Shell 1) : freeTotal c.hbar k = quantum c (k 0) := by
  simp only [freeTotal, quantum, nullVec, Fin.sum_univ_one]

private theorem sq_amplitude_integrable {r : Amp} (hr : Amplitude r) : Integrable (sq r) volume :=
  integrable_finsetSum _ fun i _ => Recognition.sqInt (hr.1 i)

/-- All allowed weighted Borel tests of the single return are integrable.
The majorant is the sum of the unweighted density and the second energy moment. -/
theorem rareSingle_weighted_integrable (c : Constants) {r : Amp} (hr : Amplitude r)
    (he : SmoothEnergy (toEnergy c r)) {j : ℝ} (hj : j ∈ Set.Ico (0 : ℝ) 1)
    {a : Four → ℂ} (ha : BorelWeight j a) :
    Integrable (fun k : Space3 => a (quantum c k) * (sq r k : ℂ)) volume := by
  have hsq := sq_amplitude_integrable hr
  have hmoment : Integrable (fun k : Space3 => (c.hbar * ‖k‖) ^ 2 * sq r k) volume := by
    simpa [dot4, quantum, nullVec] using quad_charge_integrable c hr he ((1, 0) : Four)
  have hQ : Continuous (quantum c) := by unfold quantum nullVec; fun_prop
  have hm : AEStronglyMeasurable (fun k : Space3 => a (quantum c k) * (sq r k : ℂ)) volume :=
    (ha.1.comp hQ.measurable).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hsq.aestronglyMeasurable)
  apply ((hsq.add hmoment).const_mul 2).mono' hm
  refine Eventually.of_forall fun k => ?_
  have hcone : quantum c k ∈ cone := by
    change ‖c.hbar • k‖ ≤ c.hbar * ‖k‖
    rw [norm_smul, Real.norm_of_nonneg c.quantum.le]
  let x := c.hbar * ‖k‖
  have hx : 0 ≤ x := mul_nonneg c.quantum.le (norm_nonneg k)
  change ‖a (quantum c k) * (sq r k : ℂ)‖ ≤ 2 * (sq r k + x ^ 2 * sq r k)
  have hs : 0 ≤ sq r k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  have hb : ‖a (quantum c k)‖ ≤ 1 + x :=
    (ha.2 _ hcone).trans (by
      change (1 + x) ^ j ≤ 1 + x
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hx) hj.2.le)
  calc
    _ ≤ (1 + x) * sq r k := mul_le_mul_of_nonneg_right hb hs
    _ ≤ (2 * (1 + x ^ 2)) * sq r k := by
      apply mul_le_mul_of_nonneg_right _ hs
      nlinarith [sq_nonneg (x - 1)]
    _ = _ := by ring

/-- Its charge integral uses the one-particle charge and exactly `sq r`,
with no multiplicity from the momentum or spin coordinates. -/
theorem rareSingleSector_charge_integral (c : Constants) {r : Amp} (hr : Amplitude r)
    (he : SmoothEnergy (toEnergy c r)) {j : ℝ} (hj : j ∈ Set.Ico (0 : ℝ) 1)
    {a : Four → ℂ} (ha : BorelWeight j a) :
    let f := fun k : Shell 1 => a (freeTotal c.hbar k) * (↑(∑ s, ‖rareSingleSector r k s‖ ^ 2) : ℂ)
    Integrable f ∧ (∫ k, f k) = ∫ k : Space3, a (quantum c k) * sq r k := by
  dsimp only
  simp_rw [freeTotal_one, rareSingleSector_density, ← momentum_apply]
  exact ⟨(momentum_preserving.integrable_comp_emb momentum.measurableEmbedding).mpr
    (rareSingle_weighted_integrable c hr he hj ha),
    momentum_preserving.integral_comp' (fun k : Space3 => a (quantum c k) * (sq r k : ℂ))⟩

/-- The exact single-sector norm is the original amplitude density integral. -/
theorem rareSingleSector_inner (r : Amp) :
    sectorInner (rareSingleSector r) (rareSingleSector r) = ∫ k : Space3, (sq r k : ℂ) := by
  have he (k : Shell 1) : (∑ s, conj (rareSingleSector r k s) * rareSingleSector r k s) =
      (sq r (momentum k) : ℂ) := by
    simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
      rareSingleSector_density, momentum_apply]
  simp_rw [sectorInner, he]
  exact momentum_preserving.integral_comp' (fun k : Space3 => (sq r k : ℂ))

/-- An actual Fock vector whose sole occupation is the exact single return. -/
theorem exists_rareSingleVector {H : Hilbert} (S : Boson.Sectors H) {r : Amp} (hr : Amplitude r) :
    ∃ v : H.E, (S.wave 1 v =ᵐ[volume] rareSingleSector r) ∧
      ∀ n, n ≠ 1 → S.wave n v =ᵐ[volume] 0 :=
  single_sector S (rareSingleSector_valid hr)

end QG.Scalar.Fields
