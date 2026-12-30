import QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeEnvelope
import QG.Scalar.Scattering.Collision.Generators.OrdinaryEnergyBand
import QG.Scalar.Scattering.Collision.Generators.OrdinaryBalancedDomination

/-! The actual differentiated entries and their common bounded-energy dominator. -/

noncomputable section
open Filter MeasureTheory Set
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

private theorem normalizedOrdinaryEnvelope_mono {K J : ℝ} (h : K ≤ J)
    (c : Constants) (d : ℕ) (m : ℝ) :
    normalizedOrdinaryEnvelope K c d m ≤ normalizedOrdinaryEnvelope J c d m := by
  unfold normalizedOrdinaryEnvelope
  dsimp only
  have hv := vertex_pos c
  have hL : 0 ≤ max 1 (1+Real.log (1/(c.vertex*m))) := zero_le_one.trans (le_max_left _ _)
  gcongr

/-- The same envelope coefficient handles all orders through `k` and
all dilation parameters in the unit interval. A mass budget for that
envelope gives the actual entry bounds and an integrable dominator. -/
theorem exists_ordinaryDerivative_lifted_energyBand (A : CollisionData) (a b k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A' : CollisionData), A'.χ = A.χ →
      let d := 2+a+(2+b)
      A'.R d ≤ Real.exp (-2) →
      ∀ {c : Constants} {x : Realized c} (p : Packets x) (n : ℕ) (u v : x.H.E)
        (D : ℝ), 0 ≤ D → boundedEnergy x D u → boundedEnergy x D v →
      ∀ B : ℝ, 0 ≤ B →
      (∀ m : ℝ, 0 < m → m ≤ D → c.vertex*m < Real.exp 2 * A'.R d →
        normalizedOrdinaryEnvelope K c d m * m^(a+b) ≤ B) →
      (∀ j ≤ k, ∀ t ∈ Icc (-1 : ℝ) 1,
        ‖lifted p (ordinaryScaleDerivative c A' d j t) (2+a) (2+b) n u v‖ ≤
          ((Fintype.card (Spins (2+a)) : ℝ) * Fintype.card (Spins (2+b))) *
          (Real.sqrt ((occupationRestMeasure a univ).toReal) *
            Real.sqrt ((occupationRestMeasure b univ).toReal) * B * Real.sqrt (D^d)) *
          ‖x.F.number.P {((2+a+n : ℕ) : ℝ)} u‖ * ‖x.F.number.P {((2+b+n : ℕ) : ℝ)} v‖) ∧
      (∀ β : Spins n,
        let μ := (volume : Measure (Shell n)).prod (p.measure (2+a) (2+b))
        let F := fun j t (z : Shell n × (Shell (2+a) × Shell (2+b))) =>
          contraction (activeEnergyCut D (ordinaryScaleDerivative c A' d j t) (2+a) (2+b))
            (spectator x u z.1 β) (spectator x v z.1 β) z.2
        ∃ G : Shell n × (Shell (2+a) × Shell (2+b)) → ℝ, Integrable G μ ∧
          (∀ j ≤ k, ∀ t ∈ Icc (-1 : ℝ) 1, AEStronglyMeasurable (F j t) μ) ∧
          ∀ᵐ z ∂μ, ∀ j ≤ k, ∀ t ∈ Icc (-1 : ℝ) 1, ‖F j t z‖ ≤ G z) := by
  choose C hC henv using fun j =>
    exists_norm_energyNormalizedOrdinaryDerivative_bound A (2+a) (2+b) j (by omega) (by omega)
  let K := ∑ j ∈ Finset.range (k+1), C j
  have hK : 0 ≤ K := Finset.sum_nonneg (fun j _ => hC j)
  refine ⟨K, hK, ?_⟩
  intro A' hχ d hR c x p n u v D hD hu hv B hB hbound
  let I := Set.Iic k × Set.Icc (-1 : ℝ) 1
  let M (e : I) := activeEnergyCut D (ordinaryScaleDerivative c A' d e.1 e.2)
  let W (e : I) : KernelRS (2+a) (2+b) := fun u v i j =>
    if (total u).1 ≤ D then energyNormalizedOrdinaryDerivative A' c d e.1 e.2 u v i j else 0
  have hMeas (e : I) (i : Spins (2+a)) (j : Spins (2+b)) :
      Measurable (fun z : Shell (2+a) × Shell (2+b) => W e z.1 z.2 i j) := by
    have he : MeasurableSet {z : Shell (2+a) × Shell (2+b) | (total z.1).1 ≤ D} := by
      unfold total nullVec
      exact measurableSet_le (by fun_prop) measurable_const
    exact Measurable.ite he
      (measurable_energyNormalizedOrdinaryDerivative A' c (by omega) (by omega) d e.1 e.2 i j)
      measurable_const
  have hMW : ∀ᵐ z ∂p.measure (2+a) (2+b), ∀ (e : I) i j,
      M e (2+a) (2+b) z.1 z.2 i j =
        W e z.1 z.2 i j * (Real.sqrt (activeEnergyProduct z.1) * Real.sqrt (activeEnergyProduct z.2) : ℝ) := by
    filter_upwards [(p.coarea (2+a) (2+b) (by omega) (by omega)).1] with z hz e i j
    by_cases hE : (total z.1).1 ≤ D
    · simpa only [M, W, activeEnergyCut, ite_eq_left hE] using
        ordinaryScaleDerivative_eq_normalized_mul A' c (by omega) (by omega) d e.1 z.1 z.2 i j
          hz.2.2 hR e.2.property
    · simp [M, W, activeEnergyCut, hE]
  have hpoint (e : I) (i : Spins (2+a)) (j : Spins (2+b))
      (q₁ : Shell (2+a)) (q₂ : Shell (2+b)) (hq : total q₁ = total q₂) :
      ‖W e q₁ q₂ i j‖ ≤ activeMassDominator a b B q₁ := by
    let m := invariantMass (total q₁)
    have hC' : C e.1 ≤ K := Finset.single_le_sum (fun j _ => hC j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le e.1.property))
    by_cases hE : (total q₁).1 ≤ D
    · obtain ⟨hN, hM⟩ := henv e.1 A' hχ c q₁ q₂ i j hq hR e.2 e.2.property
      by_cases hzero : energyNormalizedOrdinaryDerivative A' c d e.1 e.2 q₁ q₂ i j = 0
      · have h₀ : 0 ≤ activeMassDominator a b B q₁ := by
          unfold activeMassDominator
          dsimp only
          split <;> positivity
        simpa only [W, ite_eq_left hE, hzero, norm_zero] using h₀
      obtain ⟨hm, hR'⟩ := hM hzero
      have hmass : m ≤ D := (mass_le_lab_energy _ (ordinary_total_future_of_mass_pos q₁ hm)).trans hE
      simp only [W, ite_eq_left hE, activeMassDominator, ite_eq_left hm]
      apply (le_div_iff₀ (pow_pos hm _)).mpr
      exact (mul_le_mul_of_nonneg_right (hN.trans (normalizedOrdinaryEnvelope_mono hC' c d m))
        (pow_nonneg hm.le _)).trans (hbound m hm hmass hR')
    · have h₀ : 0 ≤ activeMassDominator a b B q₁ := by
        unfold activeMassDominator
        dsimp only
        split <;> positivity
      simpa only [W, ite_eq_right hE, norm_zero] using h₀
  constructor
  · intro j hj t ht
    let e : I := (⟨j,hj⟩,⟨t,ht⟩)
    rw [← lifted_activeEnergyCut p _ (by omega) (by omega) u v hu]
    apply lifted_le_of_balanced_pointwise p a b (M e) (W e) n u v hD hu hv (hMeas e)
      (fun i j => hMW.mono (fun _ hz => hz e i j)) hB
    intro q₁ q₂ i j hq
    let m := invariantMass (total q₁)
    have hmass : 0 ≤ m := Real.sqrt_nonneg _
    refine (mul_le_mul_of_nonneg_right (hpoint e i j q₁ q₂ hq) (pow_nonneg hmass _)).trans ?_
    change (if 0 < m then B / m^(a+b) else 0) * m^(a+b) ≤ B
    split
    next hm => rw [div_mul_cancel₀ _ (pow_ne_zero _ hm.ne')]
    next => simpa only [zero_mul] using hB
  · intro β μ F
    obtain ⟨G, hG, hMeas', hG'⟩ := exists_contraction_dominator_of_balanced_pointwise
      p a b n u v hD hu hv hB β (fun e => M e (2+a) (2+b)) W hMeas hMW hpoint
    refine ⟨G, hG, fun j hj t ht => hMeas' (⟨j,hj⟩,⟨t,ht⟩), ?_⟩
    exact hG'.mono (fun _ hz j hj t ht => hz (⟨j,hj⟩,⟨t,ht⟩))

end QG.Scalar.Scattering
