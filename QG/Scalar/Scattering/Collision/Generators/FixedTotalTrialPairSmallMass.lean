import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCount
import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticActiveCut

/-! The trial quartic estimate retaining the small lab-energy factor. -/

noncomputable section
set_option maxHeartbeats 1000000
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private invariantMass_le_lab_energy from QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur
open private angular_rows_to_occupation_rows from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticActiveCut
open private measurable_trialPairBlock norm_lintegral_add_le_of_uniform_bound
  measurable_fixedBoostedRestPair from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialIntegrability

private theorem normalized_trialPairCorrection_le (A : CollisionData) (c : Constants) (B : ℝ)
    (hB : 0 ≤ B) :
    ∃ J ≥ (0 : ℝ), ∀ (β : ℝ → ℝ), (∀ t > 0, |β t| ≤ B) →
      ∀ (E : ℝ) (Q : Four), Q ∈ futureCone → Q.1 ≤ E → ∀ s r i j,
        ‖pairEnergyNormalizedKernel (trialPairCorrection A c β)
          (boostedRestPair Q s) (boostedRestPair Q r) i j‖ₑ ≤ ENNReal.ofReal (J * E) := by
  obtain ⟨J, hJ, h⟩ := trialPairCorrection_pointwise A c
  refine ⟨J * (c.G / c.hbar * B), by positivity [c.gravity, c.quantum], ?_⟩
  intro β hβ E Q hQ hQE s r i j
  have hq : 0 < Q.1 := (norm_nonneg _).trans_lt hQ
  have hm := invariantMass_pos_of_future Q hQ
  let t := c.G * invariantMass Q ^ 2 / c.hbar
  have ht : 0 < t := div_pos (mul_pos c.gravity (sq_pos_of_pos hm)) c.quantum
  have hmE := invariantMass_le_lab_energy hQ
  have hmass : invariantMass Q ^ 2 ≤ E * Q.1 := by
    rw [pow_two]
    exact mul_le_mul (hmE.trans hQE) hmE hm.le (hq.le.trans hQE)
  have htq : t ≤ c.G / c.hbar * E * Q.1 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmass c.gravity.le) c.quantum.le).trans_eq (by ring)
  rw [← ofReal_norm, pairEnergyNormalizedKernel, total_boostedRestPair Q hQ,
    norm_div, Complex.norm_real, Real.norm_of_nonneg hq.le]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ hq).2
  calc
    _ ≤ J * (t * |β t|) := h β Q hQ s r i j
    _ ≤ J * ((c.G / c.hbar * E * Q.1) * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul htq (hβ t ht) (abs_nonneg _) (ht.le.trans htq)) hJ
    _ = _ := by ring

/-- The full trial quartic costs E² times a sixth logarithmic power per
incoming occupation, uniformly over profiles bounded by B. -/
theorem exists_fixedTotalTrialPairLifted_small_count_bound (A : CollisionData) (c : Constants)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ (β : ℝ → ℝ), Measurable β → (∀ t > 0, |β t| ≤ B) →
      ∀ E ∈ Ioc (0 : ℝ) ε, ∀ {P : Four} (hP : P ∈ futureCone), P.1 ≤ E →
        ∀ n (u v : FixedTotalOccupationSum P hP),
          ‖fixedTotalLifted (trialPrescribedBlock A c β) P 0 0 n
            (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)‖ ≤
            C * E^2 * (1 + |Real.log E|)^6 * ((n+1 : ℕ) : ℝ) * ‖u (0+n)‖ * ‖v (0+n)‖ := by
  obtain ⟨ε, hε, K, hK, hKrows⟩ := exists_pair_energy_normalized_small_schur A c
  obtain ⟨J, hJ, hJpoint⟩ := normalized_trialPairCorrection_le A c B hB
  let d := Fintype.card (Spins 2)
  let V := phaseTwo.real univ
  let C := (d : ℝ)^2 * (2 * (K+J*V))
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨ε, hε, C, by dsimp only [C]; positivity, ?_⟩
  intro β hβ hβB E hE P hP hPE n u v
  let L := (1+|Real.log E|)^6
  have hL : 1 ≤ L := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hL₀ := zero_le_one.trans hL
  have hE₀ := hE.1.le
  let W := (K+J*V) * (E * L)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  let base := pairEnergyNormalizedKernel (pairKernel A c false)
  let correction := pairEnergyNormalizedKernel (trialPairCorrection A c β)
  let N := pairEnergyNormalizedKernel (trialPrescribedBlock A c β 2 2)
  have hN : N = base + correction := by
    funext p q i j
    exact add_div _ _ _
  have hMeas (i j : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => N z.1 z.2 i j) :=
    measurable_pairEnergyNormalizedKernel (measurable_trialPairBlock A c β hβ) i j
  have hRows (i j : Spins 2) (Q : Four) (hQE : Q.1 ≤ E) :
      (∀ᵐ p ∂occupationFibreMeasure 0 Q,
        (∫⁻ q, ‖N p q i j‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal W) ∧
      (∀ᵐ q ∂occupationFibreMeasure 0 Q,
        (∫⁻ p, ‖N p q i j‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal W) := by
    refine angular_rows_to_occupation_rows (Q := Q) (K := fun z => ‖N z.1 z.2 i j‖ₑ)
      (hMeas i j).enorm (ENNReal.ofReal W) ?_
    intro hQ a
    let p := boostedRestPair Q
    have hp : Measurable p := measurable_fixedBoostedRestPair Q
    have hb : Measurable (fun z : Shell 2 × Shell 2 => base z.1 z.2 i j) :=
      measurable_pairEnergyNormalizedKernel (measurable_pairKernel A c false) i j
    have hbound := hKrows E hE false i j Q hQ hQE a
    have hc (s r : Angle) := hJpoint β hβB E Q hQ hQE s r i j
    have hj : K * (E * L) + J * E * phaseTwo.real univ ≤ W := by
      change _ ≤ (K + J * V) * (E * L)
      have hl : J * E * V ≤ J * E * V * L :=
        le_mul_of_one_le_right (by positivity) hL
      change K * (E * L) + J*E*V ≤ _
      calc
        _ ≤ K * (E * L) + J*E*V*L := add_le_add_right hl (K * (E * L))
        _ = _ := by ring
    let f (b : Angle) := base (p a) (p b) i j
    let f' (b : Angle) := base (p b) (p a) i j
    let g (b : Angle) := correction (p a) (p b) i j
    let g' (b : Angle) := correction (p b) (p a) i j
    have hmap : Measurable (fun b : Angle => (p a, p b)) := measurable_const.prodMk hp
    have hmap' : Measurable (fun b : Angle => (p b, p a)) := hp.prodMk measurable_const
    have hf : Measurable f := by
      change Measurable ((fun z : Shell 2 × Shell 2 => base z.1 z.2 i j) ∘ (fun b : Angle => (p a,p b)))
      exact hb.comp hmap
    have hf' : Measurable f' := by
      change Measurable ((fun z : Shell 2 × Shell 2 => base z.1 z.2 i j) ∘ (fun b : Angle => (p b,p a)))
      exact hb.comp hmap'
    have hf₀ : (∫⁻ b, ‖f b‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal (K * (E*L)) := hbound.1
    have hf₁ : (∫⁻ b, ‖f' b‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal (K * (E*L)) := hbound.2
    have hg (b : Angle) : ‖g b‖ₑ ≤ ENNReal.ofReal (J*E) := hc a b
    have hg' (b : Angle) : ‖g' b‖ₑ ≤ ENNReal.ofReal (J*E) := hc b a
    have hKL : 0 ≤ K * (E*L) := by positivity
    have hJE : 0 ≤ J * E := by positivity
    have hRow := norm_lintegral_add_le_of_uniform_bound f g hf hKL hJE hf₀ hg
    have hCol := norm_lintegral_add_le_of_uniform_bound f' g' hf' hKL hJE hf₁ hg'
    constructor
    · change (∫⁻ b, ‖N (p a) (p b) i j‖ₑ ∂phaseTwo) ≤ _
      rw [hN]
      exact hRow.trans (ENNReal.ofReal_le_ofReal hj)
    · change (∫⁻ b, ‖N (p b) (p a) i j‖ₑ ∂phaseTwo) ≤ _
      rw [hN]
      exact hCol.trans (ENNReal.ofReal_le_ofReal hj)
  have h := fixedTotalTrialPairLifted_count_bound_of_rows A c β hβ hW hE₀ hRows hP hPE n u v
  refine h.trans_eq ?_
  change (d : ℝ)^2 * (W * (2*E)) * ((n+1 : ℕ) : ℝ) * ‖u (0+n)‖ * ‖v (0+n)‖ =
    C * E^2 * L * ((n+1 : ℕ) : ℝ) * ‖u (0+n)‖ * ‖v (0+n)‖
  dsimp only [C, W]
  ring

end QG.Scalar.Scattering
