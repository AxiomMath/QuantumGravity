import QG.Scalar.Scattering.Clustering.FastConversionWeight
import QG.Scalar.Scattering.LowerClock.LowerClockBandSections
import QG.Scalar.Scattering.Clustering.FastConversionPrice
import QG.Scalar.Scattering.LowerClock.LowerClockBandMeasurable
import QG.Scalar.Scattering.PhaseSpace.MeasureScale

/-! The divided conversion block in scaled momenta. Only the invariant
mass is capped. In particular the intermediate pair may approach the
light cone. The zero-scale entry is the angular part of the half tree. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.ActiveBands

def fastConversionKernel (d : Data) (A : CollisionData) (c : Constants)
    (D : ℝ) (k : ℕ) (a : ℝ) : KernelRS 2 2 :=
  fun p q i j =>
    if massShell p ∧ massShell q ∧ invariantMass (total p) ≤ D ∧
        allScalar i ∧ (∀ l, j l ≠ sc) then
      if 0 < a then block d A c (2*k+1) 2 2 (a • p) (a • q) i j / ((a : ℂ)^2)
      else (d.angular k (pairDistance p q i j) : ℂ) * (treeEntry c p q i j / 2)
    else 0

theorem fastConversion_measurable (d : Data) (A : CollisionData) (c : Constants)
    (D : ℝ) (k : ℕ) (a : ℝ) (i j : Spins 2) :
    Measurable (fun z : Shell 2 × Shell 2 => fastConversionKernel d A c D k a z.1 z.2 i j) := by
  have hm : Continuous (fun p : Shell 2 => invariantMass (total p)) := by
    unfold invariantMass minkowski total nullVec
    fun_prop
  have hs : MeasurableSet {z : Shell 2 × Shell 2 | massShell z.1 ∧ massShell z.2 ∧
      invariantMass (total z.1) ≤ D ∧ allScalar i ∧ (∀ l, j l ≠ sc)} :=
    (isOpen_massShell.measurableSet.preimage measurable_fst).inter
      ((isOpen_massShell.measurableSet.preimage measurable_snd).inter
        ((measurableSet_le (hm.measurable.comp measurable_fst) measurable_const).inter
          (MeasurableSet.const _)))
  unfold fastConversionKernel
  refine Measurable.ite hs ?_ measurable_const
  by_cases ha : 0 < a
  · simp only [ha, ↓reduceIte]
    have h := measurable_lowerClock_block d A c (2*k+1) 2 2 le_rfl le_rfl i j
    exact (h.comp (((measurable_const_smul a).comp measurable_fst).prodMk
      ((measurable_const_smul a).comp measurable_snd))).div_const _
  · simp only [ha, ↓reduceIte]
    have hd : Measurable (fun z : Shell 2 × Shell 2 => pairDistance z.1 z.2 i j) :=
      measurable_const.sub ((measurable_pairCos i j).pow_const 2)
    exact (Complex.continuous_ofReal.measurable.comp
      ((d.smooth k 0).continuous.measurable.comp hd)).mul ((measurable_treeEntry c i j).div_const _)

private theorem positive_bound (d : Data) (A : CollisionData) (c : Constants) (D : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ a > (0 : ℝ), ∀ k p q i j, total p = total q →
      ‖fastConversionKernel d A c D k a p q i j‖ ≤ C * dyad k := by
  obtain ⟨C,hC,hprice⟩ := fastConversion_price A c
  obtain ⟨l,L,hl,_,hsup⟩ := d.support
  refine ⟨C * D^2 * max 1 L, by positivity, ?_⟩
  intro a ha k p q i j he
  have hdy : 0 < dyad k := pow_pos (by norm_num) _
  rw [fastConversionKernel]
  split
  · rename_i h
    obtain ⟨hp,hq,hD,hi,hj⟩ := h
    have hp' := (massShell_dilate a ha p).mpr hp
    have hq' := (massShell_dilate a ha q).mpr hq
    have ht : total (a • p) = total (a • q) := by rw [total_smul a ha.le, total_smul a ha.le, he]
    have hd : pairDistance (a • p) (a • q) i j = pairDistance p q i j := by
      have hc : pairCos (a • p) (a • q) i j = pairCos p q i j :=
        pairCos_momentumMap_smul identityBoost ha p q (ordinary_total_future_of_mass_pos p hp.2) he i j
      rw [pairDistance, pairDistance, hc]
    rw [block_original]
    simp only [originalLaw, hd, norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ha.le, Real.norm_of_nonneg (d.nonneg _ _)]
    by_cases hw : d.angular k (pairDistance p q i j) = 0
    · rw [hw, zero_mul, zero_div]
      positivity
    have hpos := (mul_pos hl hdy).trans_le (hsup k _ hw).1
    have htop : pairDistance p q i j ≤ max 1 L * dyad k := by
      rcases (hsup k _ hw).2 with h₀ | hL
      · rw [h₀, dyad, pow_zero, mul_one]
        exact (sub_le_self _ (sq_nonneg _)).trans (le_max_left _ _)
      · exact hL.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hdy.le)
    have hK := hprice _ _ ht hp'.2 hp'.1 hq'.1 i j hi hj (hd.symm ▸ hpos)
    rw [hd, total_smul a ha.le, invariantMass_smul a ha.le] at hK
    apply (div_le_iff₀ (pow_pos ha 2)).mpr
    refine (mul_le_of_le_one_left (norm_nonneg _) (lowerClock_angular_le_one d _ _)).trans
      (hK.trans ?_)
    have hm := hp.2
    calc
      _ ≤ C * (a * D)^2 * (max 1 L * dyad k) := by gcongr
      _ = _ := by ring
  · rw [norm_zero]
    positivity

/-- On a fixed band the multiplier error is small uniformly down to
zero mass. Its small parameter is bounded by a² G D² / ℏ. -/
private theorem relative_bound (d : Data) (A : CollisionData) (c : Constants)
    (D : ℝ) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p q i j, total p = total q →
      ‖fastConversionKernel d A c D k a p q i j - fastConversionKernel d A c D k 0 p q i j‖ ≤
        ‖fastConversionKernel d A c D k 0 p q i j‖ * ε := by
  obtain ⟨l,L,hl,_,hsup⟩ := d.support
  have hdy : 0 < dyad k := pow_pos (by norm_num) _
  obtain ⟨η,hη,hnear⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (fastConversion_uniform A (mul_pos hl hdy) ε hε)
  have hsmall : Tendsto (fun a : ℝ => a^2 * (c.G * D^2 / c.hbar)) (𝓝[>] 0) (𝓝 0) := by
    have hh : ContinuousAt (fun a : ℝ => a^2 * (c.G * D^2 / c.hbar)) 0 := by fun_prop
    simpa using hh.continuousWithinAt (s := Set.Ioi (0 : ℝ)) |>.tendsto
  filter_upwards [self_mem_nhdsWithin, hsmall.eventually (gt_mem_nhds hη)] with a ha hsmall' p q i j he
  have ha' : 0 < a := ha
  by_cases h : massShell p ∧ massShell q ∧ invariantMass (total p) ≤ D ∧
      allScalar i ∧ (∀ l, j l ≠ sc)
  · rw [fastConversionKernel, ite_eq_left h, ite_eq_left ha', fastConversionKernel, ite_eq_left h,
      ite_eq_right (lt_irrefl _)]
    obtain ⟨hp,_,hD,hi,hj⟩ := h
    rw [fastConversion_factor c A d k p q he hp i j hi hj ha', ← mul_sub_one, norm_mul]
    by_cases hw : d.angular k (pairDistance p q i j) = 0
    · simp [hw]
    have hmem : a^2 * (c.G * invariantMass (total p)^2 / c.hbar) ∈ Set.Ioc 0 η := by
      have hm := hp.2
      have hG := c.gravity
      have hbar := c.quantum
      exact ⟨by positivity, le_trans (by gcongr) (le_of_lt hsmall')⟩
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hnear hmem (pairCos p q i j) (hsup k _ hw).1
  · rw [fastConversionKernel, ite_eq_right h, fastConversionKernel, ite_eq_right h, sub_zero,
      norm_zero, zero_mul]

/-- The same geometric majorant works for every scale and its limiting
half tree. The uniform difference on each fixed band can be used in
the operator norm before taking either signed radial limit. -/
theorem fastConversion_kernel_estimates (d : Data) (A : CollisionData) (c : Constants) (D : ℝ) :
    ∃ C ≥ (0 : ℝ),
      (∀ a k p q i j, total p = total q →
        ‖fastConversionKernel d A c D k a p q i j‖ ≤ C * dyad k) ∧
      ∀ k (ε : ℝ), 0 < ε → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p q i j, total p = total q →
        ‖fastConversionKernel d A c D k a p q i j - fastConversionKernel d A c D k 0 p q i j‖ ≤ ε := by
  obtain ⟨C,hC,hbound⟩ := positive_bound d A c D
  have hzero (k : ℕ) (p q : Shell 2) (i j : Spins 2) (he : total p = total q) :
      ‖fastConversionKernel d A c D k 0 p q i j‖ ≤ 2*C * dyad k := by
    have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
    obtain ⟨a,ha,h⟩ := (hpos.and (relative_bound d A c D k (1/2) (by norm_num))).exists
    have hdiff := h p q i j he
    rw [norm_sub_rev] at hdiff
    have ht := norm_le_norm_sub_add (fastConversionKernel d A c D k 0 p q i j)
      (fastConversionKernel d A c D k a p q i j)
    linarith only [hdiff, ht, hbound a ha k p q i j he]
  refine ⟨2*C, by positivity, ?_, ?_⟩
  · intro a k p q i j he
    by_cases ha : 0 < a
    · exact (hbound a ha k p q i j he).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by unfold dyad; positivity))
    · simpa only [fastConversionKernel, ite_eq_right ha, ite_eq_right (lt_irrefl (0:ℝ))] using hzero k p q i j he
  · intro k ε hε
    have hdy : 0 < dyad k := pow_pos (by norm_num) _
    let B := 2*C * dyad k + 1
    have hB : 0 < B := by unfold B; positivity
    filter_upwards [relative_bound d A c D k (ε/B) (div_pos hε hB)] with a h p q i j he
    exact (h p q i j he).trans ((mul_le_mul_of_nonneg_right
      ((hzero k p q i j he).trans (le_add_of_nonneg_right zero_le_one))
      (div_pos hε hB).le).trans_eq (mul_div_cancel₀ ε hB.ne'))

end QG.Scalar.Scattering
