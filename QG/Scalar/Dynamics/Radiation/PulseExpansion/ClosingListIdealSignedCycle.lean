import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealSignedCycleAlgebra

/-! The whole cubic plane integral from the cyclic positive-pair density. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private permutePlane planeTriple_permute integral_comp_permutePlane from
  QG.Boson.WhiteSymbol.Symmetry

set_option autoImplicit false

private theorem pulseCycle_plane_neg (p : Space3 × Space3) :
    planeTriple (-p) = -planeTriple p := by
  funext j
  fin_cases j <;> simp [planeTriple, sub_eq_add_neg, add_comm]

private theorem pulseCycle_permutePlane_neg (σ : Equiv.Perm (Fin 3)) (p : Space3 × Space3) :
    permutePlane σ (-p) = -permutePlane σ p := by
  simp [permutePlane, pulseCycle_plane_neg]

private theorem pulseCycle_integral_comp (U : Space3 × Space3 → ℂ) (hU : Integrable U)
    {φ : Space3 × Space3 → Space3 × Space3} (hφ : MeasurePreserving φ volume volume) :
    (∫ p, U (φ p)) = ∫ p, U p := by
  have h := integral_map hφ.measurable.aemeasurable (hφ.map_eq.symm ▸ hU.aestronglyMeasurable)
  rw [hφ.map_eq] at h
  exact h.symm

private theorem pulseCycle_integral_sum (U : Space3 × Space3 → ℂ) (hU : Integrable U) :
    Integrable (fun p => ∑ n : Fin 3, U (permutePlane (Equiv.addRight n) p)) ∧
    (∫ p, ∑ n : Fin 3, U (permutePlane (Equiv.addRight n) p)) = 3 * (∫ p, U p) := by
  have h (n : Fin 3) : Integrable (fun p => U (permutePlane (Equiv.addRight n) p)) :=
    (plane_permute (Equiv.addRight n)).integrable_comp_of_integrable hU
  refine ⟨integrable_finsetSum _ fun n _ => h n, ?_⟩
  rw [integral_finsetSum _ (fun n _ => h n)]
  simp [integral_comp_permutePlane hU, nsmul_eq_mul]

/-- A cyclic positive-pair identification and mate symmetry determine
the full signed plane integral. Only the whole sum is assumed integrable. -/
theorem pulseBracketCycle_integral
    (F : Shell 3 → (Fin 3 → Bool) → ℂ) (G : Space3 × Space3 → ℂ)
    (hF : Integrable (fun p => ∑ b, F (planeTriple p) b)) (hG : Integrable G)
    (hm : ∀ k b, F (-k) (fun i => !(b i)) = conj (F k b))
    (h0 : ∀ k, 0 < momentumRadius k → ∀ b : Bool, F k (fun _ => b) = 0)
    (hc : ∀ᵐ p : Space3 × Space3 ∂volume,
      (∑ n : Fin 3, F (planeTriple (-p) ∘ Equiv.addRight n)
        (![true, true, false] ∘ Equiv.addRight n)) = (G p + G p.swap) / 2) :
    (∫ p, ∑ b, F (planeTriple p) b) = (∫ p, G p) + conj (∫ p, G p) := by
  let S (p : Space3 × Space3) := ∑ b, F (planeTriple p) b
  let A (p : Space3 × Space3) := pulseCycleCluster F (planeTriple (-p))
  let R (U : Space3 × Space3 → ℂ) (p : Space3 × Space3) :=
    ∑ n : Fin 3, U (permutePlane (Equiv.addRight n) p)
  have hs : MeasurePreserving (Prod.swap : Space3 × Space3 → Space3 × Space3) volume volume :=
    Measure.measurePreserving_swap
  have hswap : Integrable (fun p : Space3 × Space3 => G p.swap) :=
    hs.integrable_comp_of_integrable hG
  have he : A =ᵐ[volume] fun p => (G p + G p.swap) / 2 := hc
  have hA : Integrable A := ((hG.add hswap).div_const 2).congr he.symm
  have hAi : (∫ p, A p) = ∫ p, G p := by
    rw [integral_congr_ae he, integral_div, integral_add hG hswap]
    rw [pulseCycle_integral_comp G hG hs]
    ring
  have hrad : ∀ᵐ p : Space3 × Space3 ∂volume, 0 < momentumRadius (planeTriple (-p)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Measure.ae_ne (volume : Measure Space3) 0)] with p hp
    have hk : planeTriple (-p) 0 ≠ 0 := by simpa [planeTriple] using hp
    exact (norm_pos_iff.mpr hk).trans_le (norm_le_momentumRadius _ 0)
  have hsplit : (fun p => R S (-p)) =ᵐ[volume] fun p => R A p + conj (R A (-p)) := by
    filter_upwards [hrad] with p hp
    simpa only [R, S, A, ← pulseCycle_permutePlane_neg, planeTriple_permute,
      ← pulseCycle_plane_neg, neg_neg] using pulseCycle_shell_sum F hm h0 (planeTriple (-p)) hp
  obtain ⟨hR, hRi⟩ := pulseCycle_integral_sum A hA
  have hn₁ := Measure.measurePreserving_neg (volume : Measure Space3)
  have hn : MeasurePreserving (fun p : Space3 × Space3 => -p) volume volume := hn₁.prod hn₁
  have hconj : Integrable (fun p => conj (R A (-p))) :=
    Complex.conjCLE.integrable_comp_iff.mpr (hn.integrable_comp_of_integrable hR)
  have hS : 3 * (∫ p, S p) = 3 * ((∫ p, G p) + conj (∫ p, G p)) := by
    calc
      _ = ∫ p, R S (-p) := by
        rw [pulseCycle_integral_comp (R S) (pulseCycle_integral_sum S hF).1 hn]
        exact (pulseCycle_integral_sum S hF).2.symm
      _ = ∫ p, (R A p + conj (R A (-p))) := integral_congr_ae hsplit
      _ = _ := by
        rw [integral_add hR hconj, integral_conj, pulseCycle_integral_comp (R A) hR hn, hRi, hAi, map_mul, map_ofNat]
        ring
  exact mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) hS

end QG.Scalar.Dynamics.Radiation
