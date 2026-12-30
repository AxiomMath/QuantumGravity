import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupation
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialForm
import QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur
import QG.Scalar.Scattering.Trees.Vertices.WardQuarticTree

/-! The actual trial pair block has integrable Wick entries on the physical
occupation spaces. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel
open private invariantMass_le_lab_energy from QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem measurable_fixedBoostedRestPair (Q : Four) : Measurable (boostedRestPair Q) := by
  have hm : Measurable (Function.uncurry boostedRestPair) := measurable_boostedRestPair
  exact hm.of_uncurry_left

private theorem norm_lintegral_add_le_of_uniform_bound (f g : Angle → ℂ)
    (hf : Measurable f) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfb : (∫⁻ b, ‖f b‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal C)
    (hgb : ∀ b, ‖g b‖ₑ ≤ ENNReal.ofReal D) :
    (∫⁻ b, ‖f b + g b‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal (C + D * phaseTwo.real univ) := by
  have hDb : ENNReal.ofReal (D * phaseTwo.real univ) = ENNReal.ofReal D * phaseTwo univ := by
    rw [ENNReal.ofReal_mul hD, Measure.real, ENNReal.ofReal_toReal (measure_lt_top phaseTwo univ).ne]
  calc
    _ ≤ ∫⁻ b, ‖f b‖ₑ + ENNReal.ofReal D ∂phaseTwo := lintegral_mono fun b =>
      (enorm_add_le (f b) (g b)).trans (add_le_add_right (hgb b) _)
    _ = (∫⁻ b, ‖f b‖ₑ ∂phaseTwo) + ENNReal.ofReal D * phaseTwo univ := by
      rw [lintegral_add_left hf.enorm, lintegral_const]
    _ ≤ _ := by
      rw [ENNReal.ofReal_add hC (show 0 ≤ D * phaseTwo.real univ from
        mul_nonneg hD ENNReal.toReal_nonneg), hDb]
      exact add_le_add_left hfb _

private theorem pairFibreSchurBound_add_of_uniform_bound {M L : KernelRS 2 2} {E D : ℝ}
    (hM : PairFibreSchurBound M E) (hD : 0 ≤ D)
    (hm : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => M z.1 z.2 i j))
    (hL : ∀ Q ∈ futureCone, Q.1 ≤ E → ∀ s r i j,
      ‖L (boostedRestPair Q s) (boostedRestPair Q r) i j‖ₑ ≤ ENNReal.ofReal D) :
    PairFibreSchurBound (M + L) E := by
  intro i j
  obtain ⟨C, hC, h⟩ := hM i j
  refine ⟨C + D * phaseTwo.real univ, add_nonneg hC (mul_nonneg hD ENNReal.toReal_nonneg), ?_⟩
  intro Q hQ hE a
  have hb := measurable_fixedBoostedRestPair Q
  let f (b : Angle) := M (boostedRestPair Q a) (boostedRestPair Q b) i j
  let g (b : Angle) := L (boostedRestPair Q a) (boostedRestPair Q b) i j
  let f' (b : Angle) := M (boostedRestPair Q b) (boostedRestPair Q a) i j
  let g' (b : Angle) := L (boostedRestPair Q b) (boostedRestPair Q a) i j
  have hf : Measurable f := (hm i j).comp (measurable_const.prodMk hb)
  have hf' : Measurable f' := (hm i j).comp (hb.prodMk measurable_const)
  exact ⟨norm_lintegral_add_le_of_uniform_bound f g hf hC hD (h Q hQ hE a).1
      (fun b => hL Q hQ hE a b i j),
    norm_lintegral_add_le_of_uniform_bound f' g' hf' hC hD (h Q hQ hE a).2
      (fun b => hL Q hQ hE b a i j)⟩

private theorem trialPairCorrection_uniform_bound (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B) (E : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Q ∈ futureCone, Q.1 ≤ E → ∀ s r i j,
      ‖trialPairCorrection A c β (boostedRestPair Q s) (boostedRestPair Q r) i j‖ₑ ≤ ENNReal.ofReal D := by
  obtain ⟨J, hJ, hJ'⟩ := trialPairCorrection_pointwise A c
  let U := c.G * E ^ 2 / c.hbar
  have hU : 0 ≤ U := div_nonneg (mul_nonneg c.gravity.le (sq_nonneg _)) c.quantum.le
  have hB' : 0 ≤ B := (abs_nonneg (β 1)).trans (hB 1 one_pos)
  refine ⟨J * (U * B), mul_nonneg hJ (mul_nonneg hU hB'), ?_⟩
  intro Q hQ hE s r i j
  let t := c.G * invariantMass Q ^ 2 / c.hbar
  have ht : 0 < t := div_pos (mul_pos c.gravity (sq_pos_of_pos (invariantMass_pos_of_future Q hQ))) c.quantum
  have hmass : invariantMass Q ≤ E := (invariantMass_le_lab_energy hQ).trans hE
  have htle : t ≤ U :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (invariantMass_pos_of_future Q hQ).le hmass 2) c.gravity.le) c.quantum.le
  have hp : t * |β t| ≤ U * B := mul_le_mul htle (hB t ht) (abs_nonneg (β t)) hU
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((hJ' β Q hQ s r i j).trans (mul_le_mul_of_nonneg_left hp hJ))

theorem trialPairFibreSchurBound (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B) (E : ℝ) :
    PairFibreSchurBound (trialPrescribedBlock A c β 2 2) E := by
  obtain ⟨K, hK, hK'⟩ := pair_tree_boosted_pole c (canonical_fourLegTreeWard c)
  have hbase := pairFibreSchurBound_of_tree A c false E hK (fun P hP _ => hK' P hP)
  obtain ⟨D, hD, hL⟩ := trialPairCorrection_uniform_bound A c β hB E
  exact pairFibreSchurBound_add_of_uniform_bound hbase hD (measurable_pairKernel A c false) hL

set_option maxHeartbeats 500000 in
/-- Transfer the angular Schur estimate to the physical two-particle
occupation measure at every total. -/
theorem pairFibreSchurBound_occupation {M : KernelRS 2 2} {E : ℝ}
    (hM : PairFibreSchurBound M E) (i j : Spins 2)
    (hm : Measurable (fun z : Shell 2 × Shell 2 => M z.1 z.2 i j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : Four, Q.1 ≤ E →
      (∀ᵐ p ∂occupationFibreMeasure 0 Q,
        (∫⁻ q, ‖M p q i j‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal C) ∧
      (∀ᵐ q ∂occupationFibreMeasure 0 Q,
        (∫⁻ p, ‖M p q i j‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal C) := by
  obtain ⟨C, hC, h⟩ := hM i j
  refine ⟨C, hC, fun Q hE => ?_⟩
  by_cases hQ : Q ∈ futureCone
  · have hb := measurable_fixedBoostedRestPair Q
    let μ := Measure.map (boostedRestPair Q) phaseTwo
    let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
    have hr (p : Shell 2) : Measurable (fun q : Shell 2 => ‖M p q i j‖ₑ) :=
      hm.enorm.comp (measurable_const.prodMk measurable_id)
    have hc (q : Shell 2) : Measurable (fun p : Shell 2 => ‖M p q i j‖ₑ) :=
      hm.enorm.comp (measurable_id.prodMk measurable_const)
    rw [show occupationFibreMeasure 0 Q = μ by simp only [occupationFibreMeasure, hQ, ite_true, μ]]
    constructor
    · refine (ae_map_iff hb.aemeasurable (measurableSet_le ?_ measurable_const)).mpr ?_
      · exact hm.enorm.lintegral_prod_right' (ν := μ)
      · exact Eventually.of_forall fun a => by
          rw [lintegral_map (hr _) hb]
          exact (h Q hQ hE a).1
    · refine (ae_map_iff hb.aemeasurable (measurableSet_le ?_ measurable_const)).mpr ?_
      · exact hm.enorm.lintegral_prod_left' (μ := μ)
      · exact Eventually.of_forall fun a => by
          rw [lintegral_map (hc _) hb]
          exact (h Q hQ hE a).2
  · simp [occupationFibreMeasure, hQ]

/-- Each spin component of an occupation wave has squared integral at
most the squared Hilbert norm of the sector. -/
theorem fixedTotalOccupationWave_component_norm_le {n : ℕ} {P : Four} {hP : P ∈ futureCone}
    (f : fixedTotalOccupation n P hP) (i : Spins (2+n)) :
    (∫⁻ q, ‖fixedTotalOccupationWave f q i‖ₑ ^ (2 : ℕ) ∂occupationFibreMeasure n P) ≤
      ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [← fixedTotalOccupationWave_norm f]
  apply lintegral_mono
  intro q
  exact Finset.single_le_sum (f := fun j : Spins (2+n) => ‖fixedTotalOccupationWave f q j‖ₑ ^ (2 : ℕ))
    (fun _ _ => zero_le) (Finset.mem_univ i)

private theorem measurable_trialPairBlock (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : Measurable β) (i j : Spins 2) :
    Measurable (fun z : Shell 2 × Shell 2 => trialPrescribedBlock A c β 2 2 z.1 z.2 i j) := by
  change Measurable (fun z : Shell 2 × Shell 2 =>
    pairKernel A c false z.1 z.2 i j + trialPairCorrection A c β z.1 z.2 i j)
  apply (measurable_pairKernel A c false i j).add
  by_cases h : mixedPair i ∧ mixedPair j
  · simp only [trialPairCorrection, ite_eq_left h]
    have hξ : Measurable (fun z : Shell 2 × Shell 2 => c.G * invariantMass (total z.1) ^ 2 / c.hbar) := by
      unfold invariantMass minkowski total nullVec
      fun_prop
    have hb := (A.adjustment.1 0).1.continuous.measurable.comp (measurable_pairCos i j)
    exact ((measurable_treeEntry c i j).div_const 2).mul
      (Complex.measurable_ofReal.comp ((hβ.comp hξ).mul hb))
  · simp only [trialPairCorrection, ite_eq_right h]
    exact measurable_const

/-- Bounded measurable profiles supply the absolute quartic integrability
on the physical screened Bose occupation sum. -/
theorem fixedTotalTrialQuarticIntegrable_occupation (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : Measurable β) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B)
    {P : Four} {hP : P ∈ futureCone} (u v : FixedTotalOccupationSum P hP) :
    FixedTotalTrialQuarticIntegrable (trialPrescribedBlock A c β) P
      (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) := by
  intro n i j
  have hm := measurable_trialPairBlock A c β hβ i j
  obtain ⟨C, _, hC⟩ := pairFibreSchurBound_occupation (trialPairFibreSchurBound A c β hB P.1) i j hm
  refine fixedTotalEntry_integrable_of_schur 0 0 n le_rfl _ _ i j hm
    (L := fun _ => ENNReal.ofReal C) (R := fun _ => ENNReal.ofReal C)
    measurable_const measurable_const (fun Q hQ => (hC Q hQ).1) (fun Q hQ => (hC Q hQ).2)
    (fun k => measurable_fixedTotalOccupationWave (u (0+n)) (appendSpins 0 n i k))
    (fun k => measurable_fixedTotalOccupationWave (v (0+n)) (appendSpins 0 n j k)) ?_ ?_
  · intro k
    simp only [fixedTotalOccupationSumWave]
    rw [lintegral_const_mul _ ((measurable_fixedTotalOccupationWave (u (0+n)) (appendSpins 0 n i k)).enorm.pow_const 2)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((fixedTotalOccupationWave_component_norm_le (u (0+n)) _).trans_lt ENNReal.ofReal_lt_top)
  · intro k
    simp only [fixedTotalOccupationSumWave]
    rw [lintegral_const_mul _ ((measurable_fixedTotalOccupationWave (v (0+n)) (appendSpins 0 n j k)).enorm.pow_const 2)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((fixedTotalOccupationWave_component_norm_le (v (0+n)) _).trans_lt ENNReal.ofReal_lt_top)

end QG.Scalar.Scattering
