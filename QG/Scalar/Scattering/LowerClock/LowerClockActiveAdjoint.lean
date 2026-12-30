import QG.Scalar.Scattering.LowerClock.LowerClockLiftBound

/-! Exact adjoint relations for the conserving active principal-value lifts. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

variable {c : Constants} {x : Realized c}

private theorem lowerClock_activeEntry_swap (p : Packets x) {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (K : KernelRS r s) (L : KernelRS s r)
    (h : ∀ᵐ z ∂p.measure r s, ∀ i j, L z.2 z.1 j i = conj (K z.1 z.2 i j))
    (u : Sector r) (v : Sector s) :
    RadialForms.entry p L v u = conj (RadialForms.entry p K u v) := by
  unfold RadialForms.entry
  have hμ := conservation_swap_preserving (p.coarea s r hs hr) (p.coarea r s hr hs)
  rw [← hμ.integral_comp (Homeomorph.prodComm _ _).measurableEmbedding, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [h] with z hz
  simp only [contraction, Prod.fst_swap, Prod.snd_swap, map_sum, map_mul, hz, Complex.conj_conj]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

theorem lowerClock_activeLift_swapped (p : Packets x) {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (ϑ : Cutoff) (w : Option ℝ)
    (K : KernelRS r s) (L : KernelRS s r)
    (h : ∀ᵐ z ∂p.measure r s, ∀ i j, L z.2 z.1 j i = conj (K z.1 z.2 i j))
    (n : ℕ) (u v : x.H.E) :
    RadialForms.lifted x (RadialForms.active p ϑ w L) n v u =
      -conj (RadialForms.lifted x (RadialForms.active p ϑ w K) n u v) := by
  have hactive (a : Sector r) (b : Sector s) :
      RadialForms.active p ϑ w L b a = -conj (RadialForms.active p ϑ w K a b) := by
    unfold RadialForms.active
    rw [lowerClock_activeEntry_swap p hr hs K L h, lowerClock_activeEntry_swap p hr hs K L h]
    simp only [map_div₀, map_sub, map_ofNat]
    ring
  simp only [RadialForms.lifted, hactive, map_mul, Complex.conj_ofReal, map_sum,
    integral_neg, integral_conj, Finset.sum_neg_distrib, mul_neg]
  congr 2
  unfold RadialForms.coefficient
  rw [mul_comm ((r+n).factorial : ℝ) ((s+n).factorial : ℝ),
    mul_comm (r.factorial : ℝ) (s.factorial : ℝ)]

end QG.Scalar.Scattering
