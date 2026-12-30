import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledRatioPrice

/-! Derivative costs of the area at the exact outer six-sphere radius. -/

noncomputable section

open Function Set
open scoped ContDiff Nat Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAperture NativeRadialRatio

section Graph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem scheduled_id_iterated_norm_le (p : E) (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedFDeriv ℝ n (id : E → E) p‖ ≤ 1 := by
  rcases n with _ | _ | n
  · omega
  · rw [norm_iteratedFDeriv_one, fderiv_id]
    exact ContinuousLinearMap.norm_id_le
  · rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E from funext fun _ => fderiv_id,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) _]
    simp

/-- The exact radius graph is priced in the product norm, with cost one for
its coefficient component and the supplied powers for its radial component. -/
theorem regularHeatScheduled_graph_comp_price {U : Set E} {O : Set (E × ℝ)}
    (hU : IsOpen U) (hO : IsOpen O) {k : ℕ} {ρ : E → ℝ} {A : E × ℝ → F}
    (hρ : ContDiffOn ℝ k ρ U) (hA : ContDiffOn ℝ k A O)
    (hGraph : MapsTo (fun p => (p, ρ p)) U O) {B C : ℝ}
    (hB : 0 ≤ B)
    (hρB : ∀ i, 1 ≤ i → i ≤ k → ∀ p ∈ U, ‖iteratedFDeriv ℝ i ρ p‖ ≤ B ^ i)
    (hAC : ∀ i ≤ k, ∀ p ∈ U, ‖iteratedFDeriv ℝ i A (p, ρ p)‖ ≤ C) :
    ContDiffOn ℝ k (fun p => A (p, ρ p)) U ∧
      ∀ n ≤ k, ∀ p ∈ U, ‖iteratedFDeriv ℝ n (fun q => A (q, ρ q)) p‖ ≤
        (n ! : ℝ) * C * max 1 B ^ n := by
  let f (p : E) : E × ℝ := (p, ρ p)
  have hf : ContDiffOn ℝ k f U := contDiffOn_id.prodMk hρ
  refine ⟨hA.comp hf hGraph, fun n hn p hp => ?_⟩
  have hCA (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i A O (f p)‖ ≤ C := by
    rw [iteratedFDerivWithin_of_isOpen i hO (hGraph hp)]
    exact hAC i (hi.trans hn) p hp
  have hBf (i : ℕ) (hi₀ : 1 ≤ i) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i f U p‖ ≤ max 1 B ^ i := by
    rw [iteratedFDerivWithin_of_isOpen i hU hp]
    change ‖iteratedFDeriv ℝ i (fun q : E => (id q, ρ q)) p‖ ≤ _
    rw [iteratedFDeriv_prodMk contDiffAt_id ((hρ p hp).contDiffAt (hU.mem_nhds hp))
      (by exact_mod_cast hi.trans hn), ContinuousMultilinearMap.opNorm_prod]
    exact max_le
      ((scheduled_id_iterated_norm_le p i hi₀).trans (one_le_pow₀ (le_max_left _ _)))
      ((hρB i hi₀ (hi.trans hn) p hp).trans (pow_le_pow_left₀ hB (le_max_right _ _) _))
  have hNorm := norm_iteratedFDerivWithin_comp_le hA hf (n := n) (by exact_mod_cast hn)
    hO.uniqueDiffOn hU.uniqueDiffOn hGraph hp hCA hBf
  rw [iteratedFDerivWithin_of_isOpen n hU hp] at hNorm
  exact hNorm

end Graph

/-- The order-zero numerator pays the constant one in the literal six-sphere
formula. At every positive order only the area divided by ADM mass contributes. -/
def regularHeatScheduledSixPrice (δ B Bρ C : ℝ) (n : ℕ) : ℝ :=
  (if n = 0 then 1 else 0) +
    regularHeatScheduledQuotientPrice δ B (fun i => (i ! : ℝ) * C * max 1 Bρ ^ i) n

/-- The six-sphere numerator uses the joint area jet pulled back along the
greatest-root graph, then divided by the ADM mass on the same coefficient set. -/
theorem regularHeatScheduled_six_price {s : Schedule} {j : ℕ} (S : Stage s j)
    {U : Set (Coeff S)} {O : Set (Coeff S × ℝ)} (hU : IsOpen U) (hO : IsOpen O) (k : ℕ)
    (hρ : ContDiffOn ℝ k (radius S) U) (hA : ContDiffOn ℝ k (area S) O)
    (hM : ContDiffOn ℝ k (adm S) U)
    (hGraph : MapsTo (fun p => (p, radius S p)) U O)
    {δ B Bρ C : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) (hBρ : 0 ≤ Bρ) (hC : 0 ≤ C)
    (hFloor : ∀ p ∈ U, δ ≤ adm S p)
    (hMPrice : ∀ i, 1 ≤ i → i ≤ k → ∀ p ∈ U,
      ‖iteratedFDeriv ℝ i (adm S) p‖ ≤ B ^ i)
    (hρPrice : ∀ i, 1 ≤ i → i ≤ k → ∀ p ∈ U,
      ‖iteratedFDeriv ℝ i (radius S) p‖ ≤ Bρ ^ i)
    (hAreaPrice : ∀ i ≤ k, ∀ p ∈ U,
      ‖iteratedFDeriv ℝ i (area S) (p, radius S p)‖ ≤ C) :
    ContDiffOn ℝ k (fun p => S.six (amplitude S p)) U ∧
      (∀ n, 0 ≤ regularHeatScheduledSixPrice δ B Bρ C n) ∧
      ∀ n ≤ k, ∀ p ∈ U,
        ‖iteratedFDeriv ℝ n (fun q => S.six (amplitude S q)) p‖ ≤
          regularHeatScheduledSixPrice δ B Bρ C n := by
  obtain ⟨hAlong, hAlongPrice⟩ :=
    regularHeatScheduled_graph_comp_price hU hO hρ hA hGraph hBρ hρPrice hAreaPrice
  let D (i : ℕ) := (i ! : ℝ) * C * max 1 Bρ ^ i
  have hD₀ (i : ℕ) : 0 ≤ D i := by
    dsimp [D]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC)
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  obtain ⟨hQuot, hQ₀, hQPrice⟩ :=
    regularHeatScheduled_quotient_bound hU hAlong hM hδ hB hFloor D hD₀ hAlongPrice hMPrice
  let f (p : Coeff S) := area S (p, radius S p) / adm S p
  change ContDiffOn ℝ k (fun p => 1 - f p) U ∧ _
  refine ⟨contDiffOn_const.sub hQuot, ?_, ?_⟩
  · intro n
    exact add_nonneg (by split <;> norm_num) (hQ₀ n)
  · intro n hn p hp
    have hDiff : ContDiffAt ℝ n f p :=
      ((hQuot p hp).contDiffAt (hU.mem_nhds hp)).of_le (by exact_mod_cast hn)
    have hSub := iteratedFDeriv_sub_apply (f := fun _ : Coeff S => (1 : ℝ))
      (g := f) (x := p) contDiffAt_const hDiff
    change ‖iteratedFDeriv ℝ n ((fun _ : Coeff S => (1 : ℝ)) - f) p‖ ≤ _
    rw [hSub]
    apply (norm_sub_le _ _).trans
    refine add_le_add ?_ (hQPrice n hn p hp)
    by_cases hn₀ : n = 0
    · subst n
      simp [norm_iteratedFDeriv_zero]
    · simp [hn₀, iteratedFDeriv_const_of_ne]

end QG.Scalar.Fields
