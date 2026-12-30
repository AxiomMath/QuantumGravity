import QG.Scalar.Scattering.UpperClock.Calibration.FittedGramSymmetry
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStagePhysical

/-! Entrywise covariance of the signed Taylor kernels with both quadratic
pairs in their original slots. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
namespace FittedTaylorWickSymmetry

open QG.Scalar.Binding FittedCartesianSymmetry FittedGramSymmetry
open BindingSourceRotation (spinEntry spinWeight)
open BindingInternalRotation (spatial)
open private trialPairEnergyWeights from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearCoefficient
open private trialNonlinearSpinKernel from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearFockSeries

private def spinConsEquiv (n : ℕ) : Component × Spins n ≃ Spins (n+1) where
  toFun z := Fin.cons z.1 z.2
  invFun a := (a 0, Fin.tail a)
  left_inv z := by simp
  right_inv := Fin.cons_self_tail

private theorem spin_sum_cons {n : ℕ} (f : Spins (n+1) → ℂ) :
    (∑ a, f a) = ∑ c : Component, ∑ a : Spins n, f (Fin.cons c a) := by
  rw [← (spinConsEquiv n).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem spinWeight_cons (Q : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ}
    (a b : Spins (n+1)) :
    spinWeight Q a b = spinEntry Q (a 0) (b 0) * spinWeight Q (Fin.tail a) (Fin.tail b) := by
  simp only [spinWeight, Fin.prod_univ_succ, Fin.tail]

private theorem weight_cons {n : ℕ} (a : Spins (n+1)) :
    RowSign.weight a = scalarSign (a 0) * RowSign.weight (Fin.tail a) := by
  unfold RowSign.weight scalarSign
  rw [Fin.prod_univ_succ]
  simp only [Fin.tail]
  congr 1

private def spinTensor {m n : ℕ} (G : Component → Component → ℂ)
    (K : Spins m → Spins n → ℂ) (a : Spins (m+1)) (b : Spins (n+1)) : ℂ :=
  G (a 0) (b 0) * K (Fin.tail a) (Fin.tail b)

private theorem spinTensor_rotate (Q : Space3 ≃ₗᵢ[ℝ] Space3) {m n : ℕ}
    {G' G : Component → Component → ℂ} {K' K : Spins m → Spins n → ℂ}
    (hG : ∀ a b, (∑ d, G' a d * spinEntry Q d b) = ∑ d, spinEntry Q a d * G d b)
    (hK : ∀ a b, (∑ d, K' a d * spinWeight Q d b) = ∑ d, spinWeight Q a d * K d b)
    (a : Spins (m+1)) (b : Spins (n+1)) :
    (∑ d, spinTensor G' K' a d * spinWeight Q d b) =
      ∑ d, spinWeight Q a d * spinTensor G K d b := by
  have left_eq :
      (∑ d, spinTensor G' K' a d * spinWeight Q d b) =
        (∑ d, G' (a 0) d * spinEntry Q d (b 0)) *
          ∑ e, K' (Fin.tail a) e * spinWeight Q e (Fin.tail b) := by
    rw [spin_sum_cons, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [spinTensor, spinWeight_cons, Fin.cons_zero, Fin.tail_cons]
    ring
  have right_eq :
      (∑ d, spinWeight Q a d * spinTensor G K d b) =
        (∑ d, spinEntry Q (a 0) d * G d (b 0)) *
          ∑ e, spinWeight Q (Fin.tail a) e * K e (Fin.tail b) := by
    rw [spin_sum_cons, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [spinTensor, spinWeight_cons, Fin.cons_zero, Fin.tail_cons]
    ring
  rw [left_eq, right_eq, hG, hK]

private theorem spinTensor_sign {m n : ℕ}
    {G : Component → Component → ℂ} {K : Spins m → Spins n → ℂ}
    (hG : ∀ a b, G a b * scalarSign b = scalarSign a * G a b)
    (hK : ∀ a b, K a b * RowSign.weight b = RowSign.weight a * K a b)
    (a : Spins (m+1)) (b : Spins (n+1)) :
    spinTensor G K a b * RowSign.weight b = RowSign.weight a * spinTensor G K a b := by
  simp only [spinTensor, weight_cons]
  rw [mul_mul_mul_comm, hG, hK, mul_mul_mul_comm]

private def spinDelta (a b : Component) : ℂ := if a = b then 1 else 0

private theorem spinDelta_rotate (Q : Space3 ≃ₗᵢ[ℝ] Space3) (a b : Component) :
    (∑ d, spinDelta a d * spinEntry Q d b) = ∑ d, spinEntry Q a d * spinDelta d b := by
  classical
  simp [spinDelta, eq_comm]

private theorem spinDelta_sign (a b : Component) :
    spinDelta a b * scalarSign b = scalarSign a * spinDelta a b := by
  by_cases h : a = b <;> simp [spinDelta, h]

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
variable {n : ℕ} (ε : Fin n → Bool) (A : TrialTaylorForm n) (c : Constants)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)

/-- Reassemble the two tails in the original order of the multilinear form. -/
def signedTail {α : Type*} (a : Fin o → α) (b : Fin i → α) : Fin n → α :=
  fun j => Sum.elim a b ((trialSignedSlots ε).symm j)

private theorem trialSignedTail_eq {α : Type*} (a : Fin (o+2) → α) (b : Fin (i+2) → α) :
    trialSignedTail ε a b = signedTail ε (Fin.tail (Fin.tail a)) (Fin.tail (Fin.tail b)) := rfl

/-- The full localized Taylor coefficient in the signed tail coordinates.
Both tail tuples range freely, including empty tails. -/
def tailKernel (a : Spins o) (b : Spins i) (k : Shell o) (l : Shell i) : ℂ :=
  trialLocalizedTaylorCoeff hg hθm hθ'm hθ hθ' hS A c
    (signedTail ε a b) (signedTail ε k l)

local notation "K" => tailKernel hg hθm hθ'm hθ hθ' hS ε A c

/-- Rotation, scalar parity and conjugate reflection at every full-tail
entry of one polarized Taylor form. -/
structure TailLaws : Prop where
  rotation : ∀ (G : VacancySO3) (k : Shell o) (l : Shell i) (a : Spins o) (b : Spins i),
    (∑ d, K a d (ShellMotion (spatial G) o k) (ShellMotion (spatial G) i l) *
      spinWeight (spatial G) d b) = ∑ d, spinWeight (spatial G) a d * K d b k l
  sign : ∀ k l a b, K a b k l * RowSign.weight b = RowSign.weight a * K a b k l
  mate : ∀ k l a b, K a b (-k) (-l) = conj (K a b k l)

local notation "N" => trialNonlinearSpinKernel hg hθm hθ'm hθ hθ' hS ε A c

private def pairWeight (k : Shell (o+2)) (l : Shell (i+2)) : ℂ :=
  ((θ (k 0) * θ (l 0)) * trialPairEnergyWeights c (k 0) (l 0) (k 1) (l 1) : ℝ)

local notation "B[" k "," l "]" => pairWeight (θ := θ) ε c k l
local notation "G[" k "," l "]" => trialLocalizedGram g θ θ' (k 1) (l 1)
local notation "M[" k "," l "]" =>
  spinTensor spinDelta (spinTensor (G[k,l])
    (fun a b => K a b (Fin.tail (Fin.tail k)) (Fin.tail (Fin.tail l))))

private theorem nonlinear_tensor (k : Shell (o+2)) (l : Shell (i+2))
    (a : Spins (o+2)) (b : Spins (i+2)) : N a b (k,l) = B[k,l] * M[k,l] a b := by
  have h₁ (p : ℕ) (z : Fin (p+2) → Component) : Fin.tail z 0 = z 1 := rfl
  change trialLocalizedNonlinearCoeff hg hθm hθ'm hθ hθ' hS ε A c a b k l = _
  unfold trialLocalizedNonlinearCoeff
  simp only [trialSignedTail_eq, spinTensor, h₁, pairWeight, tailKernel]
  by_cases h : a 0 = b 0 <;> simp only [spinDelta, h, ite_true, ite_false, Complex.ofReal_mul, Complex.ofReal_zero] <;> ring

include hg hθm hθ'm hθ hθ' hS in
private theorem gram_rotation (hgQ : Radial g) (hθQ : Radial θ) (hθ'Q : Radial θ')
    (G : VacancySO3) (k l : Space3) (a b : Component) :
    (∑ d, trialLocalizedGram g θ θ' (spatial G k) (spatial G l) a d * spinEntry (spatial G) d b) =
      ∑ d, spinEntry (spatial G) a d * trialLocalizedGram g θ θ' k l d b := by
  simpa only [trialLocalizedWeightedGram_one] using
    trialLocalizedWeightedGram_rotation hg hθm hθ'm measurable_const hθ hθ' hS
      (w := fun _ => 1) (W := 1) (fun _ => abs_one.le) hgQ hθQ hθ'Q
      (fun _ _ => rfl) G k l a b

private theorem gram_sign (k l : Space3) (a b : Component) :
    trialLocalizedGram g θ θ' k l a b * scalarSign b =
      scalarSign a * trialLocalizedGram g θ θ' k l a b := by
  simpa only [trialLocalizedWeightedGram_one] using
    trialLocalizedWeightedGram_sign g θ θ' (fun _ => 1) k l a b

private theorem gram_mate (hθQ : Radial θ) (hθ'Q : Radial θ') (k l : Space3) (a b : Component) :
    trialLocalizedGram g θ θ' (-k) (-l) a b = conj (trialLocalizedGram g θ θ' k l a b) := by
  simpa only [trialLocalizedWeightedGram_one] using
    trialLocalizedWeightedGram_mate (g := g) hθQ hθ'Q (w := fun _ => 1) (fun _ _ => rfl) k l a b

private theorem shellMotion_tail (Q : Space3 ≃ₗᵢ[ℝ] Space3) {m : ℕ} (k : Shell (m+1)) :
    Fin.tail (ShellMotion Q (m+1) k) = ShellMotion Q m (Fin.tail k) := rfl

set_option maxHeartbeats 1200000 in
theorem nonlinear_rotation (hgQ : Radial g) (hθQ : Radial θ) (hθ'Q : Radial θ')
    (hK : TailLaws hg hθm hθ'm hθ hθ' hS ε A c) : RotationLaw c N := by
  intro G k l _ a b
  let Q := spatial G
  let k' := ShellMotion Q (o+2) k
  let l' := ShellMotion Q (i+2) l
  have hw : B[k',l'] = B[k,l] := by
    have he (m : ℕ) (z : Shell m) (d : Fin m) : ShellMotion Q m z d = Q (z d) := rfl
    simp only [k', l', pairWeight, he, trialPairEnergyWeights, hθQ Q, Q.norm_map]
  change (∑ d, N a d (k',l') * spinWeight Q d b) =
    ∑ d, spinWeight Q a d * N d b (k,l)
  simp_rw [nonlinear_tensor, hw]
  have ht : (∑ d, M[k',l'] a d * spinWeight Q d b) =
      ∑ d, spinWeight Q a d * M[k,l] d b := by
    apply spinTensor_rotate Q (spinDelta_rotate Q)
    apply spinTensor_rotate Q (gram_rotation hg hθm hθ'm hθ hθ' hS hgQ hθQ hθ'Q G (k 1) (l 1))
    intro d e
    simpa only [k', l', shellMotion_tail, Q] using hK.rotation G
      (Fin.tail (Fin.tail k)) (Fin.tail (Fin.tail l)) d e
  calc
    _ = B[k,l] * (∑ d, M[k',l'] a d * spinWeight Q d b) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [ht, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

theorem nonlinear_sign (hK : TailLaws hg hθm hθ'm hθ hθ' hS ε A c) : ScalarSignLaw c N := by
  intro k l _ a b
  have ht := spinTensor_sign spinDelta_sign
    (spinTensor_sign (gram_sign (g := g) (θ := θ) (θ' := θ') (k 1) (l 1))
      (hK.sign (Fin.tail (Fin.tail k)) (Fin.tail (Fin.tail l)))) a b
  rw [nonlinear_tensor, mul_assoc, mul_left_comm (RowSign.weight a), ht]

theorem nonlinear_mate (hθQ : Radial θ) (hθ'Q : Radial θ')
    (hK : TailLaws hg hθm hθ'm hθ hθ' hS ε A c) : MomentumMateLaw c N := by
  intro k l _ a b
  have ht (m : ℕ) (z : Shell (m+1)) : Fin.tail (-z) = -Fin.tail z := rfl
  have hd : conj (spinDelta (a 0) (b 0)) = spinDelta (a 0) (b 0) := by
    by_cases h : a 0 = b 0 <;> simp [spinDelta, h]
  simp only [nonlinear_tensor, pairWeight, Pi.neg_apply, trialPairEnergyWeights, norm_neg,
    radial_neg hθQ, map_mul, Complex.conj_ofReal, spinTensor, ht, hK.mate, hd,
    gram_mate hθQ hθ'Q]

end FittedTaylorWickSymmetry
end QG.Scalar.Scattering
