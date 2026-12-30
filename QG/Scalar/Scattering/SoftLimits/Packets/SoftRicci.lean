import QG.Scalar.Scattering.Trees.Vertices.FastRicci
import QG.Scalar.Scattering.Trees.Vertices.TreePairCurvatureIdentities
import QG.Scalar.Scattering.Trees.Vertices.TreeWardLinearJet

/-! The quadratic Ricci symbol at zero soft momentum, modulo a flat gauge. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel

/-- A constant soft mode contributes the raised soft tensor contracted with
two hard momenta, plus a pure gauge for the hard momentum. -/
theorem softRicci_zero (p : Index → ℂ) (H K : CTensor)
    (hH : ∀ i j, H i j = H j i) (hK : ∀ i j, K i j = K j i)
    (htH : flatTrace H = 0) (htK : flatTrace K = 0)
    (hp : ∀ i, flatDivergence p H i = 0) :
    ∃ b : Index → ℂ, quadraticRicci p 0 H K =
      ((2 : ℂ)⁻¹ * (∑ i, ∑ j, flatRaise K i j * p i * p j)) • H + flatGauge p b := by
  let A (i : Index) := ∑ j, wardSign j * flatDivergence p K j * H j i
  let C (i : Index) := ∑ j, quadraticConnection p 0 H K j j i
  let S := ∑ i, ∑ j, flatRaise K i j * p i * p j
  have hD (J : CTensor) (i : Index) : flatDivergence 0 J i = 0 := by
    simp [flatDivergence]
  have hDotL (v : Index → ℂ) : wardDot 0 v = 0 := by simp [wardDot]
  have hDotR (v : Index → ℂ) : wardDot v 0 = 0 := by simp [wardDot]
  have hContract : wardDot (flatDivergence p K) p = S := by
    simp only [wardDot, flatDivergence, Finset.mul_sum, Finset.sum_mul, S, flatRaise_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hSplit (i j : Index) :
      quadraticRicci p 0 H K i j =
        (2 : ℂ)⁻¹ * S * H i j - (2 : ℂ)⁻¹ * (p j * A i + p i * A j) - p j * C i := by
    rw [quadraticRicci_split p 0 H K hH hK htH htK hp (hD K) i j]
    simp only [fastRicciTerm, hD, hDotL, hDotR, Pi.zero_apply, mul_zero, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, sub_zero, hContract, hH j i]
    change -(2 : ℂ)⁻¹ * (p j * A i + p i * A j - S * H i j) - p j * C i = _
    ring
  refine ⟨fun i => -(2 : ℂ)⁻¹ * (A i + C i), ?_⟩
  ext i j
  change quadraticRicci p 0 H K i j =
    (2 : ℂ)⁻¹ * S * H i j +
      (p i * (-(2 : ℂ)⁻¹ * (A j + C j)) + (-(2 : ℂ)⁻¹ * (A i + C i)) * p j)
  calc
    _ = (2 : ℂ)⁻¹ * (quadraticRicci p 0 H K i j + quadraticRicci p 0 H K j i) := by
      rw [← quadraticRicci_symm p 0 H K hH hK i j]
      ring
    _ = _ := by
      rw [hSplit i j, hSplit j i, hH j i]
      ring

end QG.Scalar.Scattering
