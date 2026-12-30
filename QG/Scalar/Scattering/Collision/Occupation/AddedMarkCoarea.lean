import QG.Scalar.Scattering.Collision.Occupation.MarkedBoostedBound
import QG.Scalar.Scattering.Collision.Occupation.MarkedSoftIntegral
import QG.Scalar.Scattering.SoftLimits.Packets.SoftCoareaEstimate
import QG.Scalar.Scattering.SoftLimits.Packets.MarkMeasurable

/-! The canonical added contribution at a distinguished tensor slot. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

/-- The contribution selected when the full block adds the action tree. -/
def addedMarkSlot (A : CollisionData) (c : Constants) (p : Shell 2) (q : Shell 3)
    (a : Fin 3) (i : Spins 2) (j : Spins 3) : ℂ :=
  match j a with
  | .inr _ => 0
  | .inl _ =>
    if allScalar i ∧ (∀ b ≠ a, j b = sc) then 0
    else (markedWindow A c p q a : ℂ) * treeEntry c p q i j / Real.sqrt 12

theorem marked_true_sub_false_eq_sum_addedMarkSlot (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) :
    marked A c true p q i j - marked A c false p q i j =
      ∑ a, addedMarkSlot A c p q a i j := by
  unfold marked
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold addedMarkSlot
  rcases j a with ⟨u,v⟩ | ⟨⟩
  · by_cases h : allScalar i ∧ (∀ b ≠ a, j b = sc)
    · simp only [ite_eq_left h, sub_self]
    · simp only [ite_eq_right h]
      change _ - (0 : ℂ) = _
      exact sub_zero _
  · simp

theorem measurable_addedMarkSlot (A : CollisionData) (c : Constants) (a : Fin 3)
    (i : Spins 2) (j : Spins 3) :
    Measurable (fun z : Shell 2 × Shell 3 => addedMarkSlot A c z.1 z.2 a i j) := by
  unfold addedMarkSlot
  rcases j a with ⟨u,v⟩ | ⟨⟩
  · by_cases h : allScalar i ∧ (∀ b ≠ a, j b = sc)
    · simp only [ite_eq_left h]
      exact measurable_const
    · simp only [ite_eq_right h]
      exact ((Complex.continuous_ofReal.measurable.comp (measurable_markedWindow A c a)).mul
        (measurable_treeEntry c i j)).div_const _
  · exact measurable_const

theorem norm_addedMarkSlot_le (A : CollisionData) (c : Constants) (p : Shell 2) (q : Shell 3)
    (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    ‖addedMarkSlot A c p q a i j‖ ≤
      ‖(markedWindow A c p q a : ℂ) * treeEntry c p q i j‖ := by
  unfold addedMarkSlot
  rcases j a with ⟨u,v⟩ | ⟨⟩
  · by_cases h : allScalar i ∧ (∀ b ≠ a, j b = sc)
    · simpa only [ite_eq_left h, norm_zero] using norm_nonneg
        ((markedWindow A c p q a : ℂ) * treeEntry c p q i j)
    · simp only [ite_eq_right h, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hs : 1 ≤ Real.sqrt 12 := by
        have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 12 by norm_num)
        simpa only [Real.sqrt_one] using h
      exact div_le_self (norm_nonneg _) hs
  · change ‖(0 : ℂ)‖ ≤ _
    rw [norm_zero]
    exact norm_nonneg _

theorem addedMarkSlot_eq_zero_of_window_zero (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3)
    (h : markedWindow A c p q a = 0) : addedMarkSlot A c p q a i j = 0 := by
  have hl := norm_addedMarkSlot_le A c p q a i j
  rw [h, Complex.ofReal_zero, zero_mul, norm_zero] at hl
  exact norm_eq_zero.mp (le_antisymm hl (norm_nonneg _))

private theorem total_markedTripleAtTotal (P : Four) (k : Space3)
    (hk : k ∈ threeBodySoftDomain P) (n : Angle) :
    total (markedTripleAtTotal P k n) = P := by
  have h := total_boostedRestPair_add_nullVec P k hk n
  simp only [total, Fin.sum_univ_two] at h
  rw [total, Fin.sum_univ_three]
  change nullVec (boostedRestPair (P - nullVec k) n 0) +
    nullVec (boostedRestPair (P - nullVec k) n 1) + nullVec k = P
  exact h

/-- The squared coarea fibre of the distinguished last slot in the
canonical added kernel, with both angles and the invariant soft-leg weight. -/
def addedMarkComponentSquare (A : CollisionData) (c : Constants) (P : Four)
    (i : Spins 2) (j : Spins 3) : ℝ≥0∞ :=
  ∫⁻ u : Angle, ∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
    ENNReal.ofReal (legMeasure k *
      ‖addedMarkSlot A c (boostedRestPair P u) (markedTripleAtTotal P k n) 2 i j‖^2) ∂phaseTwo
    ∂volume ∂phaseTwo

/-- With B the coefficient of the inverse soft energy, this majorant
uses precisely the two angular masses, the invariant solid angle and
the logarithmic ratio of the upper and lower soft cuts. -/
def addedMarkSquareBound (B z : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (B^2) * (phaseTwo univ)^2) *
    (solid univ * ENNReal.ofReal ((2 * |Real.log z|) / ((2 * Real.pi)^3 * 2)))

/-- Uniform in total spatial boost and both spin multi-indices, the
squared fibre is controlled by mass to the sixth power and a logarithm. -/
theorem exists_addedMarkComponentSquare_bound (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, ∀ (A : CollisionData) (P : Four) (i : Spins 2) (j : Spins 3),
      A.Rs ≤ 1/2 → ‖P.2‖ < P.1 → c.vertex * invariantMass P < 1 →
      let m := invariantMass P
      let z := c.vertex * m
      addedMarkComponentSquare A c P i j ≤
        addedMarkSquareBound (C * m^3 * (1 + Real.log (1/z))^b) z := by
  obtain ⟨C, hC, b, hpoint⟩ := exists_markedWindow_tree_boosted_bound c
  refine ⟨C, hC, b, ?_⟩
  intro A P i j hA hP hz₁ m z
  let ℓ := 1 + Real.log (1/z)
  let B := C * m^3 * ℓ^b
  let lo := m * z^6
  let hi := m * z^4
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hz : 0 < z := mul_pos (vertex_pos c) hm
  have hlo : 0 < lo := mul_pos hm (pow_pos hz _)
  have hhi : lo ≤ hi := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hz.le hz₁.le (by decide : 4 ≤ 6)) hm.le
  have hℓ : 0 ≤ ℓ := by
    have hlog := Real.log_nonneg ((le_div_iff₀ hz).mpr (by simpa only [one_mul] using hz₁.le))
    dsimp only [ℓ]
    linarith
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC (pow_nonneg hm.le _)) (pow_nonneg hℓ _)
  have hlog : Real.log (hi / lo) = 2 * |Real.log z| := by
    have he : hi / lo = (z ^ 2)⁻¹ := by unfold hi lo; field_simp [hm.ne', hz.ne']
    rw [he, Real.log_inv, Real.log_pow, abs_of_neg (Real.log_neg hz hz₁)]
    ring
  have hf (u : Angle) :
      (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
        ENNReal.ofReal (legMeasure k *
          ‖addedMarkSlot A c (boostedRestPair P u) (markedTripleAtTotal P k n) 2 i j‖^2) ∂phaseTwo)
      ≤ (ENNReal.ofReal (B^2) * phaseTwo univ) *
          (solid univ * ENNReal.ofReal (Real.log (hi / lo) / ((2 * Real.pi)^3 * 2))) := by
    let p := boostedRestPair P u
    let q := markedTripleAtTotal P
    have hp : total p = P := total_boostedRestPair P hP u
    apply lintegral_restSoftBand_bound hP hlo hhi hB
    · intro k hkd n hk _
      have hq : total (q k n) = P := total_markedTripleAtTotal P k hkd n
      have he := hpoint A p (q k n) 2 i j hA (by rwa [hp]) (hp.trans hq.symm)
        (by rwa [hp]) (by simpa only [hp, show q k n 2 = k from rfl] using hlo.trans_le hk)
      simpa only [hp, B, ℓ, show q k n 2 = k from rfl] using
        (norm_addedMarkSlot_le A c p (q k n) 2 i j).trans he
    · intro k _ n hk
      apply addedMarkSlot_eq_zero_of_window_zero
      by_contra h
      have hc := markedWindow_cuts A c p (q k n) 2 (by simpa only [hp] using hm) h
      have hZ : markedZ c p = z := by rw [markedZ, hp]
      have hR : markedRho p (q k n) 2 = restSoftEnergy P k / m := by
        rw [markedRho_eq_restSoftEnergy, hp]
        rfl
      have hlow := hc.softLower
      have hhigh := hc.softUpper
      rw [hZ, hR] at hlow hhigh
      have hl := (lt_div_iff₀ hm).mp hlow
      have hu := (div_lt_iff₀ hm).mp hhigh
      apply hk
      exact ⟨by simpa only [lo, mul_comm m] using hl.le,
        by simpa only [hi, mul_comm m] using hu.le⟩
  calc
    _ ≤ ∫⁻ _ : Angle, (ENNReal.ofReal (B^2) * phaseTwo univ) *
          (solid univ * ENNReal.ofReal (Real.log (hi / lo) / ((2 * Real.pi)^3 * 2))) ∂phaseTwo :=
      lintegral_mono hf
    _ = _ := by
      change _ = addedMarkSquareBound B z
      rw [lintegral_const, hlog]
      unfold addedMarkSquareBound
      rw [show (phaseTwo univ)^2 = phaseTwo univ * phaseTwo univ from pow_two _]
      ac_rfl

/-- Restricting the common total commutes with the exact weighted
pair–triple coarea integral of the last marked slot. -/
theorem lintegral_addedMark_on_total_set (A : CollisionData) (c : Constants)
    {S : Set Four} (hS : MeasurableSet S) (hSF : S ⊆ futureCone) (i : Spins 2) (j : Spins 3) :
    (∫⁻ z in pairTripleBranch ∩ (fun z : Shell 2 × Shell 3 => total z.1) ⁻¹' S,
      ENNReal.ofReal (‖addedMarkSlot A c z.1 z.2 2 i j‖^2) ∂conservingMeasure 2 3) =
      ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) *
        ∫⁻ P in S, addedMarkComponentSquare A c P i j := by
  let U := (fun z : Shell 2 × Shell 3 => total z.1) ⁻¹' S
  let f := fun z : Shell 2 × Shell 3 => ENNReal.ofReal (‖addedMarkSlot A c z.1 z.2 2 i j‖^2)
  have hU : MeasurableSet U := by
    have hT : Measurable (fun z : Shell 2 × Shell 3 => total z.1) := by
      unfold total nullVec
      fun_prop
    exact hT hS
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    ((measurable_addedMarkSlot A c 2 i j).norm.pow_const 2)
  change (∫⁻ z in pairTripleBranch ∩ U, f z ∂conservingMeasure 2 3) = _
  rw [inter_comm pairTripleBranch U, ← Measure.restrict_restrict hU, ← lintegral_indicator hU,
    lintegral_conservingMeasure_pairTriple_branch (hf.indicator hU)]
  congr 1
  rw [← show (volume.restrict futureCone).restrict S = volume.restrict S by
    rw [Measure.restrict_restrict hS, inter_eq_left.mpr hSF], ← lintegral_indicator hS]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem isOpen_futureCone.measurableSet] with P hP
  have ht (u : Angle) (k : Space3) (n : Angle) :
      pairTripleFibreMap (P, u, k, n) ∈ U ↔ P ∈ S := by
    change total (pairTripleFibreMap (P, u, k, n)).1 ∈ S ↔ _
    rw [pairTripleFibreMap_apply, total_boostedRestPair P hP]
  by_cases hp : P ∈ S
  · rw [indicator_of_mem hp]
    unfold addedMarkComponentSquare
    refine lintegral_congr (μ := phaseTwo) fun u => ?_
    refine lintegral_congr (μ := (volume : Measure Space3).restrict (threeBodySoftDomain P)) fun k => ?_
    refine lintegral_congr (μ := phaseTwo) fun n => ?_
    rw [indicator_of_mem ((ht u k n).mpr hp), pairTripleFibreMap_apply]
    unfold f markedTripleAtTotal
    rw [ENNReal.ofReal_mul (by unfold legMeasure; positivity)]
  · rw [indicator_of_notMem hp]
    have hz (u : Angle) (k : Space3) (n : Angle) :
        U.indicator f (pairTripleFibreMap (P, u, k, n)) = 0 :=
      indicator_of_notMem (fun hx => hp ((ht u k n).mp hx)) f
    simp [hz]

/-- The exact conserving-measure bound in any measurable common-total
localization in the small-mass region. -/
theorem exists_lintegral_addedMark_on_total_set_bound (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, ∀ (A : CollisionData) (S : Set Four),
      A.Rs ≤ 1/2 → MeasurableSet S → S ⊆ futureCone →
      (∀ P ∈ S, c.vertex * invariantMass P < 1) →
      ∀ (i : Spins 2) (j : Spins 3),
      (∫⁻ z in pairTripleBranch ∩ (fun z : Shell 2 × Shell 3 => total z.1) ⁻¹' S,
        ENNReal.ofReal (‖addedMarkSlot A c z.1 z.2 2 i j‖^2) ∂conservingMeasure 2 3) ≤
        ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) *
          ∫⁻ P in S, let m := invariantMass P
                     let z := c.vertex * m
                     addedMarkSquareBound (C * m^3 * (1 + Real.log (1/z))^b) z := by
  obtain ⟨C, hC, b, h⟩ := exists_addedMarkComponentSquare_bound c
  refine ⟨C, hC, b, ?_⟩
  intro A S hA hS hSF hz i j
  rw [lintegral_addedMark_on_total_set A c hS hSF i j]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hS] with P hP
  exact h A P i j hA (hSF hP) (hz P hP)

end QG.Scalar.Scattering
