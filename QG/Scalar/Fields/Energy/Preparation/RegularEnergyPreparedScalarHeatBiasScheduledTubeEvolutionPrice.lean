import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeJointJet

/-! Propagate fixed-radius jet prices through the radial equation. -/

noncomputable section

open Filter Function Set
open scoped ContDiff Nat Topology

namespace QG.Scalar.Fields

universe u

variable {E F V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The explicit fixed-order constant in the joint radial derivative estimate. -/
def regularHeatScheduledTubeEvolutionPrice (A C : ℝ) : ℕ → ℝ
  | 0 => A
  | n + 1 =>
    let D := regularHeatScheduledTubeEvolutionPrice A C n
    max D (A + (n + 1 : ℕ) * ((n ! : ℝ) * C * max A D ^ n))

theorem regularHeatScheduledTube_evolution_price_nonneg {A C : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    0 ≤ regularHeatScheduledTubeEvolutionPrice A C n := by
  induction n with
  | zero => exact hA
  | succ n ih =>
    exact ih.trans (le_max_left _ _)

/-- The joint fixed-order estimate with its explicit dependence on the
fixed-radius and forcing price `A` and outer velocity price `C`. -/
theorem regularHeatScheduledTube_evolution_price_le (n : ℕ) {A C : ℝ}
    (hA : 1 ≤ A) (hC : 0 ≤ C) :
    ∀ {X Y Z : Type u}
      [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      {O : Set (X × ℝ)} {U : Set (Y × Z)}, IsOpen O → IsOpen U →
      ∀ {z : X × ℝ}, z ∈ O →
      ∀ {v : X × ℝ → Z} {G : X × ℝ → Y} {f : Y × Z → Z},
      ContDiffOn ℝ n v O → ContDiffOn ℝ n G O → ContDiffOn ℝ n f U →
      MapsTo (fun p => (G p, v p)) O U →
      (∀ p ∈ O, fderiv ℝ v p (0, 1) = f (G p, v p)) →
      (∀ m ≤ n, ‖iteratedFDeriv ℝ m f (G z, v z)‖ ≤ C) →
      ∀ {B : ℝ}, 1 ≤ B →
      (∀ m ≤ n, ‖iteratedFDeriv ℝ m (fun q => v (q, z.2)) z.1‖ ≤ A * B ^ m) →
      (∀ m ≤ n, ‖iteratedFDeriv ℝ m G z‖ ≤ A * B ^ m) →
      ∀ m ≤ n, ‖iteratedFDeriv ℝ m v z‖ ≤ regularHeatScheduledTubeEvolutionPrice A C n * B ^ m := by
  induction n with
  | zero =>
    intro X Y Z _ _ _ _ _ _ O U hO hU z hz v G f hv hG hf hMap hEq hF B hB hSlice hForcing m hm
    have hm₀ : m = 0 := Nat.le_zero.mp hm
    subst m
    simpa only [norm_iteratedFDeriv_zero, regularHeatScheduledTubeEvolutionPrice] using hSlice 0 le_rfl
  | succ n ih =>
    let D := regularHeatScheduledTubeEvolutionPrice A C n
    let P := max A D
    let D' := max D (A + (n + 1 : ℕ) * ((n ! : ℝ) * C * P ^ n))
    intro X Y Z _ _ _ _ _ _ O U hO hU z hz v G f hv hG hf hMap hEq hF B hB hSlice hForcing m hm
    change ‖iteratedFDeriv ℝ m v z‖ ≤ D' * B ^ m
    have hn : (n : ℕ∞ω) ≤ ↑(n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
    have hv₀ := hv.of_le hn
    have hG₀ := hG.of_le hn
    have hf₀ := hf.of_le hn
    have hEarlier := ih hO hU hz hv₀ hG₀ hf₀ hMap hEq
      (fun i hi => hF i (hi.trans (Nat.le_succ n))) hB
      (fun i hi => hSlice i (hi.trans (Nat.le_succ n))) (fun i hi => hForcing i (hi.trans (Nat.le_succ n)))
    have hB₀ : 0 ≤ B := zero_le_one.trans hB
    by_cases hm' : m ≤ n
    · exact (hEarlier m hm').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hB₀ _))
    have hmEq : m = n + 1 := by omega
    subst m
    let W (p : X × ℝ) := (G p, v p)
    have hP : 1 ≤ P := hA.trans (le_max_left _ _)
    have hW (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n) :
        ‖iteratedFDerivWithin ℝ i W O z‖ ≤ (P * B) ^ i := by
      rw [iteratedFDerivWithin_of_isOpen i hO hz]
      have hAt : (i : ℕ∞ω) ≤ n := by exact_mod_cast hi'
      rw [iteratedFDeriv_prodMk ((hG₀.contDiffAt (hO.mem_nhds hz)).of_le hAt)
        ((hv₀.contDiffAt (hO.mem_nhds hz)).of_le hAt) le_rfl, ContinuousMultilinearMap.opNorm_prod]
      have hM : max (A * B ^ i) (D * B ^ i) = P * B ^ i :=
        (max_mul_of_nonneg _ _ (pow_nonneg hB₀ i)).symm
      exact (max_le_max (hForcing i (hi'.trans (Nat.le_succ n))) (hEarlier i hi')).trans
        (hM.le.trans (by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (le_self_pow₀ hP (by omega)) (pow_nonneg hB₀ i)))
    have hOuter (i : ℕ) (hi : i ≤ n) :
        ‖iteratedFDerivWithin ℝ i f U (W z)‖ ≤ C := by
      rw [iteratedFDerivWithin_of_isOpen i hU (hMap hz)]
      exact hF i (hi.trans (Nat.le_succ n))
    have hChain := norm_iteratedFDerivWithin_comp_le hf₀ (hG₀.prodMk hv₀) (n := n)
      (by exact_mod_cast le_rfl) hU.uniqueDiffOn hO.uniqueDiffOn hMap hz hOuter hW
    have hVel : (fun p => fderiv ℝ v p (0, 1)) =ᶠ[𝓝 z] f ∘ W := by
      filter_upwards [hO.mem_nhds hz] with p hp
      exact hEq p hp
    rw [iteratedFDerivWithin_of_isOpen n hO hz, ← (hVel.iteratedFDeriv ℝ n).eq_of_nhds] at hChain
    have hSplit := regularHeatScheduledTube_joint_jet_le n hO hz hv
    have hSlice' := hSlice (n + 1) le_rfl
    have hTwo := add_le_add hSlice'
      (mul_le_mul_of_nonneg_left hChain (Nat.cast_nonneg (n + 1)))
    refine (hSplit.trans hTwo).trans ?_
    rw [mul_pow, pow_succ B n]
    have hBase : B ^ n ≤ B ^ n * B := le_mul_of_one_le_right (pow_nonneg hB₀ _) hB
    calc
      _ ≤ A * (B ^ n * B) + ((n + 1 : ℕ) * ((n ! : ℝ) * C * P ^ n)) * (B ^ n * B) := by
        rw [show (↑(n + 1) : ℝ) * ((n ! : ℝ) * C * (P ^ n * B ^ n)) =
          (n + 1 : ℕ) * ((n ! : ℝ) * C * P ^ n) * B ^ n by ring]
        exact add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left hBase (by positivity))
      _ ≤ D' * (B ^ n * B) := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The joint jet constant of a radius evolution can be chosen before
its parameter space and forcing. The fixed-radius and forcing jets have
price `A * B^m`, and the radius field in the forcing and state variables
has derivatives bounded by `C` at the evaluated point. At each fixed
order the evolution has price `D * B^m` with `D` independent of `B`. -/
theorem regularHeatScheduledTube_evolution_price (n : ℕ) {A C : ℝ}
    (hA : 1 ≤ A) (hC : 0 ≤ C) :
    ∃ D ≥ (0 : ℝ), ∀ {X Y Z : Type u}
      [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      {O : Set (X × ℝ)} {U : Set (Y × Z)}, IsOpen O → IsOpen U →
      ∀ {z : X × ℝ}, z ∈ O →
      ∀ {v : X × ℝ → Z} {G : X × ℝ → Y} {f : Y × Z → Z},
      ContDiffOn ℝ n v O → ContDiffOn ℝ n G O → ContDiffOn ℝ n f U →
      MapsTo (fun p => (G p, v p)) O U →
      (∀ p ∈ O, fderiv ℝ v p (0, 1) = f (G p, v p)) →
      (∀ m ≤ n, ‖iteratedFDeriv ℝ m f (G z, v z)‖ ≤ C) →
      ∀ {B : ℝ}, 1 ≤ B →
      (∀ m ≤ n, ‖iteratedFDeriv ℝ m (fun q => v (q, z.2)) z.1‖ ≤ A * B ^ m) →
      (∀ m ≤ n, ‖iteratedFDeriv ℝ m G z‖ ≤ A * B ^ m) →
      ∀ m ≤ n, ‖iteratedFDeriv ℝ m v z‖ ≤ D * B ^ m :=
  ⟨regularHeatScheduledTubeEvolutionPrice A C n,
    regularHeatScheduledTube_evolution_price_nonneg (zero_le_one.trans hA) n,
    regularHeatScheduledTube_evolution_price_le n hA hC⟩

end QG.Scalar.Fields
