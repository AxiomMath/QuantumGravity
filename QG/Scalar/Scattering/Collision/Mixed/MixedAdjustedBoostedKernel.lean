import QG.Scalar.Scattering.Collision.Mixed.MixedBoostedKernel

/-! Regularity of the added mixed diagonal term in the boosted angular chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private pairAdjustment pairAdjustment_le from QG.Scalar.Scattering.Collision.Angular.PairSpinSchur
open private ae_mixedPairFraction_pos from QG.Scalar.Scattering.Collision.Mixed.MixedBoostedKernel

/-- The adjustment term multiplies the same canonically normalized tree
and tests the same scalar-first angle as the unadjusted kernel. -/
theorem boostedOrderedSG_true_eq (c : Constants) (A : CollisionData)
    {P : Four} (hP : P ∈ futureCone) (a b : Angle) (i j : Hel) :
    boostedOrderedSG c A true P b a j i = boostedOrderedSG c A false P b a j i +
      treeEntry c (boostedRestPair P a) (boostedRestPair P b) ![sc, .inl i] ![sc, .inl j] *
        ((A.adjust (c.G * invariantMass P ^ 2 / c.hbar) * A.bump ⟪a.val, b.val⟫_ℝ : ℝ) : ℂ) := by
  have hn : ¬ (allScalar ![sc, Sum.inl i] ∧ allScalar ![sc, Sum.inl j]) := by
    intro h
    have h₁ := h.1 1
    simp [sc] at h₁
  have hi (k : Hel) : lead ![sc, Sum.inl k] = 0 := by simp [lead, sc]
  have hm (k : Hel) : mixedPair ![sc, Sum.inl k] := by simp [mixedPair, sc]
  have hb : pairCos (boostedRestPair P a) (boostedRestPair P b)
      ![sc, Sum.inl i] ![sc, Sum.inl j] = ⟪a.val, b.val⟫_ℝ := by
    rw [pairCos_boostedRestPair P hP, hi, hi, ite_eq_left rfl, ite_eq_left rfl]
  simp only [boostedOrderedSG, pairKernel, hn, ite_false, total_boostedRestPair P hP,
    hb, Bool.false_eq_true, false_and, true_and, hm, ite_true, add_zero,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- Away from zero mass, the full mixed diagonal is uniformly bounded
over angles, spin and all laboratory boosts. -/
theorem boostedOrderedSG_true_bound_away_zero (c : Constants) (A : CollisionData) {e : ℝ}
    (he : 0 < e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ P ∈ futureCone, e ≤ c.G * invariantMass P ^ 2 / c.hbar →
      ∀ b a j i, ‖boostedOrderedSG c A true P b a j i‖ ≤ K := by
  obtain ⟨C, hC, h0⟩ := boostedOrderedSG_bound_away_zero c A e he
  obtain ⟨B, hB, h1⟩ := pairAdjustment_le A
  obtain ⟨K, hK, htree⟩ := pair_tree_boosted_pole c (canonical_fourLegTreeWard c)
  obtain ⟨T, hT, hvanish⟩ := A.adjustment.2.2.2.2.1
  refine ⟨C + B * K, by positivity, fun P hP hε b a j i => ?_⟩
  let t := c.G * invariantMass P ^ 2 / c.hbar
  let d := pairFraction a b
  let tree := treeEntry c (boostedRestPair P a) (boostedRestPair P b) ![sc, .inl i] ![sc, .inl j]
  rw [boostedOrderedSG_true_eq c A hP]
  refine (norm_add_le _ _).trans (add_le_add (h0 P hP hε _ _ _ _) ?_)
  change ‖tree * ((A.adjust t * A.bump ⟪a.val, b.val⟫_ℝ : ℝ) : ℂ)‖ ≤ B * K
  by_cases ht : T ≤ t
  · rw [hvanish t ht, zero_mul, Complex.ofReal_zero, mul_zero, norm_zero]
    exact mul_nonneg hB hK
  have ha (k : Hel) : mixedPair ![sc, Sum.inl k] := by simp [mixedPair, sc]
  have hd : 0 ≤ d := (angle_fraction a b).2.1
  have hδ : |A.adjust t * A.bump ⟪a.val, b.val⟫_ℝ| ≤ B * d := by
    simpa only [pairAdjustment, Bool.true_eq, true_and, ha, ite_true, d, pairFraction] using
      h1 true ![sc, .inl i] ![sc, .inl j] t ⟪a.val, b.val⟫_ℝ (he.trans_le hε) hd
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  calc
    _ ≤ (B * d) * ‖tree‖ := mul_le_mul_of_nonneg_right hδ (norm_nonneg _)
    _ ≤ B * (K * t) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (htree P hP a b _ _) hB
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg hB hK) ((lt_of_not_ge ht).trans hT.2).le

set_option maxHeartbeats 1600000 in
/-- The adjustment contributes continuous matrix entries at each timelike
total on the same regular angular set used for the reference kernel. -/
theorem continuousAt_boostedOrderedSG_true (c : Constants) (A : CollisionData)
    {P₀ : Four} (hP : P₀ ∈ futureCone) {a b : Angle}
    (hab : 0 < pairFraction a b) (i j : Hel) :
    ContinuousAt (fun P : Four => boostedOrderedSG c A true P b a j i) P₀ := by
  have hm := invariantMass_pos_of_future P₀ hP
  have hreg := opposite_regular (invariantMass P₀) hm a b hab
  let p (P : Four) := (boostedRestPair P a, boostedRestPair P b)
  have hreg' : p P₀ ∈ treeRegular 2 2 := by
    refine ⟨massShell_boostedRestPair P₀ hP a, massShell_boostedRestPair P₀ hP b, ?_⟩
    intro B hB
    change squareMass (signedLegs (boostedRestPair P₀ a) (boostedRestPair P₀ b)) B ≠ 0
    rw [signedLegs_boostedRestPair P₀ hP a b, squareMass_lorentz]
    exact hreg.2.2 B hB
  have hp (n : Angle) : ContinuousAt (fun P : Four => boostedRestPair P n) P₀ := by
    let g (z : Four × Angle) := boostedRestPair z.1 z.2
    have hg : ContinuousAt g (P₀, n) := continuousAt_boostedRestPair hP
    have hn : ContinuousAt (fun P : Four => (P, n)) P₀ := continuousAt_id.prodMk continuousAt_const
    exact hg.comp (f := fun P : Four => (P, n)) hn
  have cp : ContinuousAt p P₀ := (hp a).prodMk (hp b)
  let K (z : Shell 2 × Shell 2) := treeEntry c z.1 z.2 ![sc, .inl i] ![sc, .inl j]
  have cK : ContinuousAt K (p P₀) := (smooth_treeEntry c ![sc, .inl i] ![sc, .inl j] _
    hreg'.1.1 hreg'.2.1.1 hreg'.2.2).continuousAt
  let t (P : Four) := c.G * invariantMass P ^ 2 / c.hbar
  have ct : Continuous t := by unfold t invariantMass minkowski; fun_prop
  have ht : 0 < t P₀ := div_pos (mul_pos c.gravity (pow_pos hm _)) c.quantum
  let adj (P : Four) : ℝ := A.adjust (t P) * A.bump ⟪a.val, b.val⟫_ℝ
  have cAdjust : ContinuousAt A.adjust (t P₀) :=
    (A.adjustment.1 0).2.continuousOn.continuousAt (Ioi_mem_nhds ht)
  have cAdj : ContinuousAt adj P₀ :=
    (cAdjust.comp ct.continuousAt).mul continuousAt_const
  have cδ : ContinuousAt (fun P : Four => (adj P : ℂ)) P₀ :=
    Complex.continuous_ofReal.continuousAt.comp cAdj
  have cTree : ContinuousAt (K ∘ p) P₀ := cK.comp cp
  have hfull : ContinuousAt (fun P : Four =>
      boostedOrderedSG c A false P b a j i + (K ∘ p) P * (adj P : ℂ)) P₀ :=
    (continuousAt_boostedOrderedSG c A hP hab i j).add (cTree.mul cδ)
  apply hfull.congr
  filter_upwards [isOpen_futureCone.mem_nhds hP] with P hP'
  exact (boostedOrderedSG_true_eq c A hP' a b i j).symm


/-- The local bound for the fully adjusted kernel holds in a neighborhood
of every timelike total. -/
theorem boostedOrderedSG_true_locally_bounded (c : Constants) (A : CollisionData)
    {P₀ : Four} (hP₀ : P₀ ∈ futureCone) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ P in 𝓝 P₀, ∀ b a j i,
      ‖boostedOrderedSG c A true P b a j i‖ ≤ C := by
  let t (P : Four) := c.G * invariantMass P ^ 2 / c.hbar
  have ht : 0 < t P₀ :=
    div_pos (mul_pos c.gravity (pow_pos (invariantMass_pos_of_future P₀ hP₀) _)) c.quantum
  have ct : Continuous t := by unfold t invariantMass minkowski; fun_prop
  obtain ⟨C, hC, h⟩ := boostedOrderedSG_true_bound_away_zero c A (half_pos ht)
  refine ⟨C, hC, ?_⟩
  filter_upwards [isOpen_futureCone.mem_nhds hP₀,
    ct.continuousAt.eventually (Ioi_mem_nhds (half_lt_self ht))] with P hP hPt
  exact h P hP hPt.le

/-- The exceptional angular set for the adjusted kernel is independent of
positive mass and of the spin labels. -/
theorem ae_continuousAt_boostedOrderedSG_true (c : Constants) (A : CollisionData) :
    ∀ᵐ z : Angle × Angle ∂phaseTwo.prod phaseTwo, ∀ P ∈ futureCone, ∀ j i,
      ContinuousAt (fun Q : Four => boostedOrderedSG c A true Q z.1 z.2 j i) P := by
  have hv : Measurable (fun z : Angle × Angle => pairFraction z.2 z.1) := by
    unfold pairFraction
    fun_prop
  have hp : ∀ᵐ z : Angle × Angle ∂phaseTwo.prod phaseTwo, 0 < pairFraction z.2 z.1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const hv)).mpr
      (Eventually.of_forall fun b => (ae_mixedPairFraction_pos b).mono fun a ha =>
        pairFraction_comm b a ▸ ha)
  exact hp.mono fun z hz P hP j i => continuousAt_boostedOrderedSG_true c A hP hz i j

end QG.Scalar.Scattering
