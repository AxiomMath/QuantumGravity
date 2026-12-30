import QG.Scalar.Scattering.Products.FieldGroupOutput
import QG.Scalar.Scattering.Products.FieldOneGroup

/-! On a fixed finite occupation range, products of spatially dated
factors are uniformly continuous on bounded sets, uniformly in the date. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

open private oneGroup_symbol_borel from QG.Scalar.Scattering.Products.FieldOneGroup
open private fieldProductList from QG.Scalar.Scattering.Products.FieldProduct

variable {H : Hilbert} {c : Constants} {x : Realized c} {n : ℕ}

theorem fieldFlight_norm_le (x : Realized c) (t : ℝ) (v : x.H.E) :
    ‖fieldFlight x t v‖ ≤ ‖v‖ := by
  have h : ‖fieldFlight x t‖ ≤ 1 :=
    boundedNorm x.F.charge (oneGroup_symbol_borel c t) zero_le_one
      (fun P => by rw [forwardWave, waveNorm])
  exact ((fieldFlight x t).le_of_opNorm_le h v).trans_eq (one_mul _)

theorem fieldJoin_sub_le (S : Sectors H) (r s : ℕ) (u v a b : H.E) :
    ‖fieldJoin S r s (orderedPure u a) - fieldJoin S r s (orderedPure v b)‖ ≤
      ‖fieldJoin S r s‖ * (‖u-v‖ * ‖a‖ + ‖v‖ * ‖a-b‖) := by
  have he : orderedPure u a - orderedPure v b =
      orderedPure (u-v) a + orderedPure v (a-b) := by
    simp only [orderedPure, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
      UniformSpace.Completion.coe_sub]
    abel
  rw [← map_sub, he]
  refine ((fieldJoin S r s).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (norm_add_le _ _).trans_eq (by rw [orderedPure_norm, orderedPure_norm])

private theorem fieldProductList_bound (S : Sectors H) (r : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (L : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u : Fin n → H.E, (∀ i, ‖u i‖ ≤ R) → ‖fieldProductList S r u L‖ ≤ C) ∧
      ∀ u v : Fin n → H.E, (∀ i, ‖u i‖ ≤ R) → (∀ i, ‖v i‖ ≤ R) →
        ∀ δ : ℝ, 0 ≤ δ → (∀ i, ‖u i - v i‖ ≤ δ) →
          ‖fieldProductList S r u L - fieldProductList S r v L‖ ≤ C*δ := by
  induction L with
  | nil =>
    refine ⟨‖S.vac‖, norm_nonneg _, fun _ _ => le_rfl, ?_⟩
    intro u v _ _ δ hδ _
    simp only [fieldProductList, sub_self, norm_zero]
    positivity
  | cons i L ih =>
    obtain ⟨C, hC, hB, hD⟩ := ih
    let T := fieldJoin S (r * L.length) r
    refine ⟨‖T‖ * (C*R + C), by positivity, ?_, ?_⟩
    · intro u hu
      rw [fieldProductList]
      refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [orderedPure_norm]
      exact (mul_le_mul (hB _ hu) (hu i) (norm_nonneg _) hC).trans
        (le_add_of_nonneg_right hC)
    · intro u v hu hv δ hδ h
      rw [fieldProductList, fieldProductList]
      refine (fieldJoin_sub_le S _ _ _ _ _ _).trans ?_
      calc
        _ ≤ ‖T‖ * (C*δ*R + C*δ) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul (hD _ _ hu hv δ hδ h) (hu i) (norm_nonneg _) (by positivity))
              (mul_le_mul (hB _ hv) (h i) (norm_nonneg _) hC)) (norm_nonneg T)
        _ = _ := by ring

/-- Only the count cutoff, the number of factors and the size of the
reference tuple enter the modulus. -/
theorem fieldGroup_uniform (S : Sectors x.H) (r : ℕ) (v : Fin n → x.H.E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ w : Fin n → x.H.E, (∀ i, ‖w i - v i‖ ≤ δ) → ∀ t : ℝ,
      ‖fieldGroup (x := x) S r w t - fieldGroup (x := x) S r v t‖ ≤ ε := by
  let L := (Finset.univ : Finset (Fin n)).sort (· ≤ ·)
  obtain ⟨C, hC, _, hD⟩ := fieldProductList_bound S r
    (show 0 ≤ ‖v‖ + 1 by positivity) L
  let δ := min 1 (ε/(C+1))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro w hw t
  have hv (i : Fin n) : ‖v i‖ ≤ ‖v‖ := norm_le_pi_norm v i
  have hW (i : Fin n) : ‖fieldFlight x t (w i)‖ ≤ ‖v‖ + 1 := by
    refine (fieldFlight_norm_le x t _).trans ?_
    have h := (hw i).trans (min_le_left _ _)
    linarith [norm_sub_norm_le (w i) (v i), hv i]
  have hV (i : Fin n) : ‖fieldFlight x t (v i)‖ ≤ ‖v‖ + 1 :=
    (fieldFlight_norm_le x t _).trans ((hv i).trans (le_add_of_nonneg_right zero_le_one))
  have hW' (i : Fin n) : ‖fieldFlight x t (w i) - fieldFlight x t (v i)‖ ≤ δ := by
    rw [← map_sub]
    exact (fieldFlight_norm_le x t _).trans (hw i)
  refine (hD _ _ hW hV δ hδ.le hW').trans ?_
  calc
    _ ≤ (C+1)*(ε/(C+1)) := mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (min_le_right _ _) hδ.le (by positivity)
    _ = ε := by rw [mul_comm, div_mul_cancel₀ _ (by positivity)]

end QG.Scalar.Scattering
