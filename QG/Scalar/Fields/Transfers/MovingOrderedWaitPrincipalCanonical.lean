import QG.Scalar.Fields.Transfers.MovingOrderedWaitPrincipalMixed
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear

/-! Read back the cubic actually selected for scattering on the momentum plane. Repeated
momentum triples can be discarded on the background Fourier measure. -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private shellSymbol cubicKernel_eq_symbol symbolCoefficient from QG.Boson.Symbol
open private trialRawEinsteinCubic from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private relabel from QG.Boson.WhiteSymbol.Symmetry

private theorem rawCubic_eq_symbol (c : Constants) (k : Shell 3)
    (hk : ∀ j, k j ≠ 0) (hi : Function.Injective k) (a : Spins 3) :
    trialRawEinsteinCubic c k a = symbolCoefficient c k a := by
  classical
  let f : Amp := fun q b => ∑ i : Fin 3, if q = k i ∧ b = a i then 1 else 0
  have hf (i : Fin 3) (b : Component) : f (k i) b = if b = a i then 1 else 0 := by
    simp only [f, hi.eq_iff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hplain (b : Spins 3) : (∏ i, f (k i) (b i)) = if b = a then 1 else 0 := by
    by_cases h : b = a
    · simp [h, hf]
    · simp only [h, ite_false]
      obtain ⟨i, hi'⟩ : ∃ i, b i ≠ a i := by simpa [funext_iff] using h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hf, hi'])
  -- The Fourier coefficient is determined by evaluating the polynomial
  -- on one fibre coordinate at each of the three distinct momenta.
  have he := trialRawEinsteinCubic_diagonal c k hk f
  rw [cubicKernel_eq_symbol c k f hk, symbol_basis_expansion] at he
  simpa only [hplain, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, symbolCoefficient] using he.symm

/-- The actual scattering coefficient gives the symmetric average of the original
multilinear expression. This identifies the selected polynomial without choosing a
different set of coefficients. -/
theorem movingOrderedWait_principalCubic_selected (c : Constants) (k : Shell 3)
    (hk : ∀ j, k j ≠ 0) (hi : Function.Injective k) (f : Fin 3 → Fibre) :
    (∑ a : Spins 3, trialEinsteinCubicCoefficient c k a * ∏ j, f j (a j)) =
      (1/6 : ℂ) * ∑ σ : Equiv.Perm (Fin 3), shellSymbol c (k ∘ σ) (f ∘ σ) := by
  classical
  simp only [trialEinsteinCubicCoefficient, WhiteSymbol.average, WhiteSymbol.rotate, mul_assoc,
    ← Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [symbol_basis_expansion]
  calc
    _ = ∑ a : Spins 3, symbolCoefficient c (k ∘ σ) (a ∘ σ) *
        (∏ j, (f ∘ σ) j ((a ∘ σ) j)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [rawCubic_eq_symbol c (k ∘ σ) (fun j => hk (σ j)) (hi.comp σ.injective)]
      simp only [Function.comp_apply, Equiv.prod_comp σ (fun j => f j (a j))]
    _ = _ := Equiv.sum_comp (relabel σ) (fun a : Spins 3 =>
      symbolCoefficient c (k ∘ σ) a * ∏ j, (f ∘ σ) j (a j))

/-- With fixed nonzero incident momentum, distinct nonzero conserving
momenta hold almost everywhere in the full background integral. -/
theorem movingOrderedWait_principalTriad_ae (p : Space3) (hp : p ≠ 0) :
    ∀ᵐ q : Space3 ∂volume,
      let k : Shell 3 := ![q, p, -(q+p)]
      (∀ j, k j ≠ 0) ∧ Function.Injective k := by
  have avoid (v : Space3) : ∀ᵐ q : Space3 ∂volume, q ≠ v := by
    rw [ae_iff]
    simp
  filter_upwards [avoid 0, avoid (-p), avoid p, avoid ((-(1/2) : ℝ) • p),
    avoid (-(2 : ℝ) • p)] with q hq hqp hqP hHalf hDouble
  intro k
  constructor
  · intro j
    fin_cases j
    · exact hq
    · exact hp
    · exact neg_ne_zero.mpr (fun h => hqp (eq_neg_of_add_eq_zero_left h))
  · have h₀₂ : q ≠ -(q+p) := by
      intro h
      apply hHalf
      have h' : (2 : ℝ) • q = -p := by
        rw [two_smul]
        nth_rw 1 [h]
        abel
      calc
        q = (1/2 : ℝ) • ((2 : ℝ) • q) := by rw [smul_smul]; norm_num
        _ = _ := by rw [h', smul_neg, neg_smul]
    have h₁₂ : p ≠ -(q+p) := by
      intro h
      apply hDouble
      rw [neg_smul, two_smul]
      rw [eq_neg_iff_add_eq_zero] at h
      exact eq_neg_of_add_eq_zero_left (by simpa only [add_left_comm, add_assoc] using h)
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact (hqP h).elim | exact (hqP h.symm).elim |
      exact (h₀₂ h).elim | exact (h₀₂ h.symm).elim | exact (h₁₂ h).elim | exact (h₁₂ h.symm).elim

end QG.Scalar.Fields
