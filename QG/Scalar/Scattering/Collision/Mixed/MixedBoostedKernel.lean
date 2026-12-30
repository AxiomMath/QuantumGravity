import QG.Scalar.Scattering.Collision.Angular.MixedChartPairing
import QG.Scalar.Scattering.Trees.Vertices.FourScalarHardShell
import QG.Scalar.Scattering.Trees.Vertices.WardQuarticTree

/-! The boosted unadjusted mixed kernel near a positive rest total. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

private theorem continuous_mixedMass (c : Constants) :
    Continuous (fun P : Four => c.G * invariantMass P ^ 2 / c.hbar) := by
  unfold invariantMass minkowski
  fun_prop

theorem boostedOrderedSG_charge (c : Constants) (A : CollisionData)
    {P : Four} (hP : P ∈ futureCone) (a b : Angle) (i j : Hel) :
    boostedOrderedSG c A false P b a j i =
      treeEntry c (boostedRestPair P a) (boostedRestPair P b) ![sc, Sum.inl i] ![sc, Sum.inl j] *
        (pairChargeMultiplier A (c.G * invariantMass P ^ 2 / c.hbar) ⟪a.val, b.val⟫_ℝ : ℝ) := by
  have hn : ¬ (allScalar ![sc, Sum.inl i] ∧ allScalar ![sc, Sum.inl j]) := by
    intro h
    have h₁ := h.1 1
    simp [sc] at h₁
  have hb : pairCos (boostedRestPair P a) (boostedRestPair P b)
      ![sc, Sum.inl i] ![sc, Sum.inl j] = ⟪a.val, b.val⟫_ℝ := by
    have hi (k : Hel) : lead ![sc, Sum.inl k] = 0 := by simp [lead, sc]
    rw [pairCos_boostedRestPair P hP, hi, hi, ite_eq_left rfl, ite_eq_left rfl]
  simp only [boostedOrderedSG, pairKernel, hn, ite_false, total_boostedRestPair P hP,
    hb, Bool.false_eq_true, false_and, add_zero, pairChargeMultiplier]
  ring

/-- Entries are jointly Borel in total momentum and both angular variables. -/
theorem measurable_boostedOrderedSG (c : Constants) (A : CollisionData) (adjusted : Bool)
    (j i : Hel) : Measurable (fun z : Four × (Angle × Angle) =>
      boostedOrderedSG c A adjusted z.1 z.2.1 z.2.2 j i) := by
  let a : Four × (Angle × Angle) → Four × Angle := fun z => (z.1, z.2.2)
  let b : Four × (Angle × Angle) → Four × Angle := fun z => (z.1, z.2.1)
  let B : Four × Angle → Shell 2 := fun z => boostedRestPair z.1 z.2
  let K : Shell 2 × Shell 2 → ℂ := fun z => pairKernel A c adjusted z.1 z.2 ![sc, Sum.inl i] ![sc, Sum.inl j]
  have ha : Measurable a := measurable_fst.prodMk measurable_snd.snd
  have hb : Measurable b := measurable_fst.prodMk measurable_snd.fst
  have hB : Measurable B := measurable_boostedRestPair
  have hK : Measurable K := measurable_pairKernel A c adjusted ![sc, Sum.inl i] ![sc, Sum.inl j]
  have hab : Measurable (fun z => ((B ∘ a) z, (B ∘ b) z)) :=
    (hB.comp ha).prodMk (hB.comp hb)
  change Measurable (fun z => (2 : ℂ) * (K ∘ (fun z => ((B ∘ a) z, (B ∘ b) z))) z)
  exact (hK.comp hab).const_mul 2

/-- A single pointwise bound holds for all angles and spin entries once the
dimensionless mass is bounded below. The bound is uniform in the boost. -/
theorem boostedOrderedSG_bound_away_zero (c : Constants) (A : CollisionData) (e : ℝ)
    (he : 0 < e) : ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ futureCone,
      e ≤ c.G * invariantMass P ^ 2 / c.hbar → ∀ b a j i,
        ‖boostedOrderedSG c A false P b a j i‖ ≤ C := by
  obtain ⟨C, hC, htree⟩ := pair_tree_boosted_pole c (canonical_fourLegTreeWard c)
  obtain ⟨D, hD, hweight⟩ := ordered_weight_away_zero A e he
  refine ⟨D * C, mul_nonneg hD hC, ?_⟩
  intro P hP hε b a j i
  let t := c.G * invariantMass P ^ 2 / c.hbar
  have ht : 0 < t := he.trans_le hε
  have hw : |pairChargeMultiplier A t ⟪a.val, b.val⟫_ℝ| ≤ D / t * pairFraction a b :=
    hweight t hε _ (angle_fraction a b).1
  rw [boostedOrderedSG_charge c A hP, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  calc
    _ ≤ (D / t * pairFraction a b) * ‖treeEntry c (boostedRestPair P a)
        (boostedRestPair P b) ![sc, Sum.inl i] ![sc, Sum.inl j]‖ :=
      mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    _ ≤ (D / t) * (C * t) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (htree P hP a b _ _) (div_nonneg hD ht.le)
    _ = D * C := by field_simp

/-- The angular bound holds eventually at every future timelike total. -/
theorem boostedOrderedSG_locally_bounded (c : Constants) (A : CollisionData)
    {P₀ : Four} (hP₀ : P₀ ∈ futureCone) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ P in 𝓝 P₀, ∀ b a j i,
      ‖boostedOrderedSG c A false P b a j i‖ ≤ C := by
  let t₀ := c.G * invariantMass P₀ ^ 2 / c.hbar
  have ht₀ : 0 < t₀ :=
    div_pos (mul_pos c.gravity (pow_pos (invariantMass_pos_of_future P₀ hP₀) _)) c.quantum
  obtain ⟨C, hC, h⟩ := boostedOrderedSG_bound_away_zero c A (t₀ / 2) (half_pos ht₀)
  refine ⟨C, hC, ?_⟩
  filter_upwards [isOpen_futureCone.mem_nhds hP₀,
    (continuous_mixedMass c).continuousAt.eventually (Ioi_mem_nhds (half_lt_self ht₀))] with P hP ht
  exact h P hP ht.le

private theorem pairChargeMultiplier_continuousAt (A : CollisionData) {t b : ℝ}
    (ht : 0 < t) {d : ℝ} (hd : (1 - b) / 2 * (1 - (1 - b) / 2) = d)
    (hd₀ : 0 < d) (hd₁ : d < 1) :
    ContinuousAt (fun u => pairChargeMultiplier A u b) t := by
  let w (u : ℝ) := u * Real.sqrt (1 - d)
  let v := d / (1 - d) ^ (3 / 2 : ℝ)
  let y (u : ℝ) := hStar * w u
  let z (u : ℝ) := 4 * w u / v
  let α (u : ℝ) := A.zeta (w u / A.edge)
  have hv : 0 < v := div_pos hd₀ (Real.rpow_pos_of_pos (sub_pos.mpr hd₁) _)
  have hw : 0 < w t := mul_pos ht (Real.sqrt_pos.mpr (sub_pos.mpr hd₁))
  have hy : 0 < y t := mul_pos (by unfold hStar; positivity) hw
  have hz : 0 < z t := div_pos (mul_pos (by norm_num) hw) hv
  have cw : Continuous w := by dsimp [w]; fun_prop
  have cy : Continuous y := continuous_const.mul cw
  have cz : Continuous z := (continuous_const.mul cw).div_const v
  have cα : Continuous α := by
    unfold α CollisionData.zeta
    exact continuous_const.sub ((A.smooth 0).continuous.comp
      (continuous_const.mul (cw.div_const A.edge)))
  have cQ : ContinuousAt (fun u => edgeQ A.χ (w u) v) t := by
    have hQ := (contDiffOn_edgeQ A 0).continuousOn.continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (w t, v) ∈ Ioi (0 : ℝ) ×ˢ univ from
        ⟨hw, mem_univ _⟩))
    have hwv : ContinuousAt (fun u => (w u, v)) t := cw.continuousAt.prodMk continuousAt_const
    exact hQ.comp_of_eq hwv rfl
  have cu (q : ℝ → ℝ) (cq : Continuous q) (hq : 0 < q t) :
      ContinuousAt (fun u => A.u (q u) / q u) t :=
    (((A.positive.2.2.2.1).continuousAt (Ioi_mem_nhds hq)).comp cq.continuousAt).div
      cq.continuousAt hq.ne'
  have hc : ContinuousAt (fun u => α u * edgeQ A.χ (w u) v * (A.u (y u) / y u) +
      (1 - α u) * (A.u (z u) / z u)) t :=
    ((cα.continuousAt.mul cQ).mul (cu y cy hy)).add
      (((continuousAt_const (y := (1 : ℝ))).sub cα.continuousAt).mul (cu z cz hz))
  apply hc.congr
  refine Eventually.of_forall fun u => ?_
  unfold pairChargeMultiplier
  dsimp only
  rw [hd]
  by_cases h : w u ≤ A.edge
  · rw [show u * Real.sqrt (1 - d) = w u from rfl, ite_eq_left h]
  · have ha : α u = 0 := by
      have hdiv : 1 ≤ w u / A.edge := (one_le_div A.small.2.1).mpr (le_of_not_ge h)
      unfold α CollisionData.zeta
      rw [A.step.2.2 _ (by linarith), sub_self]
    rw [show u * Real.sqrt (1 - d) = w u from rfl, ite_eq_right h]
    change α u * edgeQ A.χ (w u) v * (A.u (y u) / y u) + (1 - α u) * (A.u (z u) / z u) =
      α u * 0 * (A.u (y u) / y u) + (1 - α u) * (A.u (z u) / z u)
    simp only [ha, zero_mul, zero_add]

/-- For each nonpolar angle pair, the boosted entry is continuous at every
future timelike total, including the branch change in the angular cutoff. -/
theorem continuousAt_boostedOrderedSG (c : Constants) (A : CollisionData)
    {P₀ : Four} (hP : P₀ ∈ futureCone) {a b : Angle} (hab : 0 < pairFraction a b) (i j : Hel) :
    ContinuousAt (fun P : Four => boostedOrderedSG c A false P b a j i) P₀ := by
  have hm := invariantMass_pos_of_future P₀ hP
  have hreg := opposite_regular (invariantMass P₀) hm a b hab
  have hreg' : (boostedRestPair P₀ a, boostedRestPair P₀ b) ∈ treeRegular 2 2 := by
    refine ⟨massShell_boostedRestPair P₀ hP a, massShell_boostedRestPair P₀ hP b, ?_⟩
    intro B hB
    change squareMass (signedLegs (boostedRestPair P₀ a) (boostedRestPair P₀ b)) B ≠ 0
    rw [signedLegs_boostedRestPair P₀ hP a b, squareMass_lorentz]
    exact hreg.2.2 B hB
  let B : Four × Angle → Shell 2 := fun z => boostedRestPair z.1 z.2
  let p (P : Four) := (B (P, a), B (P, b))
  let K : Shell 2 × Shell 2 → ℂ := fun z => treeEntry c z.1 z.2 ![sc, Sum.inl i] ![sc, Sum.inl j]
  have cB (n : Angle) : ContinuousAt B (P₀, n) := continuousAt_boostedRestPair hP
  have cp : ContinuousAt p P₀ := by
    have h (n : Angle) : ContinuousAt (fun P : Four => (P, n)) P₀ :=
      continuousAt_id.prodMk continuousAt_const
    exact ((cB a).comp_of_eq (h a) rfl).prodMk ((cB b).comp_of_eq (h b) rfl)
  have cK : ContinuousAt K (p P₀) := (smooth_treeEntry c ![sc, Sum.inl i] ![sc, Sum.inl j] _
    hreg'.1.1 hreg'.2.1.1 hreg'.2.2).continuousAt
  have ht : 0 < c.G * invariantMass P₀ ^ 2 / c.hbar :=
    div_pos (mul_pos c.gravity (pow_pos hm _)) c.quantum
  have hd : pairFraction a b < 1 := by
    unfold pairFraction
    dsimp only
    nlinarith [sq_nonneg (⟪a.val, b.val⟫_ℝ)]
  let t (P : Four) := c.G * invariantMass P ^ 2 / c.hbar
  let w (s : ℝ) := pairChargeMultiplier A s ⟪a.val, b.val⟫_ℝ
  have cw : ContinuousAt w (t P₀) := pairChargeMultiplier_continuousAt A ht rfl hab hd
  have ct : ContinuousAt t P₀ := (continuous_mixedMass c).continuousAt
  have cw' : ContinuousAt (fun P => (w (t P) : ℂ)) P₀ :=
    (Complex.continuous_ofReal.continuousAt (x := w (t P₀))).comp_of_eq
      (cw.comp_of_eq ct rfl) rfl
  have hc : ContinuousAt (fun P => (K ∘ p) P * (w (t P) : ℂ)) P₀ :=
    (cK.comp_of_eq cp rfl).mul cw'
  refine hc.congr ?_
  filter_upwards [isOpen_futureCone.mem_nhds hP] with P hP'
  exact (boostedOrderedSG_charge c A hP' a b i j).symm

local instance mixedPhaseTwoFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem ae_mixedPairFraction_pos (a : Angle) : ∀ᵐ b ∂phaseTwo, 0 < pairFraction a b := by
  let S : Set Angle := {b | ¬ 0 < pairFraction a b}
  have hcap (ε : ℝ) (hε : 0 < ε) : phaseTwo.real S ≤ 288 * ε * phaseTwo.real univ :=
    (measureReal_mono (show S ⊆ {b | pairFraction a b ≤ ε} from
      fun _ hb => (le_of_not_gt hb).trans hε.le)).trans (phaseTwo_pair_caps_le a hε)
  have ht : Tendsto (fun ε : ℝ => 288 * ε * phaseTwo.real univ) (𝓝[>] 0) (𝓝 0) := by
    have hin : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero, zero_mul] using (hin.const_mul (288 : ℝ)).mul_const (phaseTwo.real univ)
  have hle : phaseTwo.real S ≤ 0 := ge_of_tendsto ht
    (eventually_mem_nhdsWithin.mono (fun ε hε => hcap ε hε))
  apply ae_iff.mpr
  exact (measureReal_eq_zero_iff (μ := phaseTwo) (s := S)).mp (le_antisymm hle ENNReal.toReal_nonneg)

/-- The same angular null set works for every timelike total and spin entry. -/
theorem ae_continuousAt_boostedOrderedSG (c : Constants) (A : CollisionData) :
    ∀ᵐ z : Angle × Angle ∂phaseTwo.prod phaseTwo, ∀ P ∈ futureCone, ∀ j i,
      ContinuousAt (fun Q : Four => boostedOrderedSG c A false Q z.1 z.2 j i) P := by
  have hv : Measurable (fun z : Angle × Angle => pairFraction z.2 z.1) := by
    unfold pairFraction
    fun_prop
  have hp : ∀ᵐ z : Angle × Angle ∂phaseTwo.prod phaseTwo, 0 < pairFraction z.2 z.1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const hv)).mpr
      (Eventually.of_forall fun b => (ae_mixedPairFraction_pos b).mono fun a ha =>
        pairFraction_comm b a ▸ ha)
  exact hp.mono fun z hz P hP j i => continuousAt_boostedOrderedSG c A hP hz i j

end QG.Scalar.Scattering
