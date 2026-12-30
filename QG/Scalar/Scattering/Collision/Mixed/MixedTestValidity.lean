import QG.Scalar.Scattering.Collision.Angular.PairScreen
import QG.Scalar.Scattering.Radial.OccupationRestWaveLp
import QG.Scalar.Scattering.PhaseSpace.PairSpectralMeasure

/-! The canonical narrow total-momentum tests are genuine ordered packets. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

private theorem measurable_mixed_angleOf : Measurable angleOf := by
  classical
  have hdir : Measurable unitDirection := measurable_id.norm.inv.smul measurable_id
  let S := unitDirection ⁻¹' Metric.sphere (0 : Space3) 1
  have hS : MeasurableSet S := hdir Metric.isClosed_sphere.measurableSet
  have hf : Measurable (fun k : S => (⟨unitDirection k.val, k.property⟩ : Angle)) :=
    (hdir.comp measurable_subtype_coe).subtype_mk
  exact hf.dite (measurable_const : Measurable
    (fun _ : ↥(Sᶜ) => (⟨axis 0, by simp [axis]⟩ : Angle))) hS

def mixedSpinEntry (q : Space3) (u : Angular) (n : Angle) (a : Hel) : ℂ :=
  ∑ i : Axis, ∑ j : Axis, (ttBasisCoeff q i j a.1 a.2 : ℂ) * u n (i,j)

def mixedScalarAngle (k : Shell 2) : Angle :=
  angleOf (rest (total k) (nullVec (k 0))).2

theorem measurable_mixedScalarAngle : Measurable mixedScalarAngle := by
  apply measurable_mixed_angleOf.comp
  unfold rest boostTo invariantMass minkowski total nullVec
  fun_prop

theorem continuousOn_mixedSpinEntry (u : Angular) (hu : Continuous u) (a : Hel) :
    ContinuousOn (fun z : Space3 × Angle => mixedSpinEntry z.1 u z.2 a)
      {z | z.1 ≠ 0} := by
  have hp (i j : Axis) :
      ContinuousOn (fun z : Space3 × Angle => Project z.1 i j) {z | z.1 ≠ 0} := by
    unfold Project
    simp only [Matrix.of_apply]
    refine continuousOn_const.sub (?_: ContinuousOn _ _)
    exact ((by fun_prop : Continuous (fun z : Space3 × Angle => z.1 i * z.1 j)).continuousOn).div
      (continuous_fst.norm.pow 2).continuousOn
      (fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have hT (i j : Axis) :
      ContinuousOn (fun z : Space3 × Angle => ttBasisCoeff z.1 i j a.1 a.2) {z | z.1 ≠ 0} :=
    (((hp i a.1).mul (hp j a.2)).add ((hp i a.2).mul (hp j a.1)) |>.sub
      ((hp i j).mul (hp a.1 a.2))).div_const 2
  unfold mixedSpinEntry
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    (Complex.continuous_ofReal.comp_continuousOn (hT i j)).mul
      (((continuous_apply (i,j)).comp (hu.comp continuous_snd)).continuousOn)

private theorem measurable_mixedSpinEntry (u : Angular) (hu : Continuous u) (a : Hel) :
    Measurable (fun z : Space3 × Angle => mixedSpinEntry z.1 u z.2 a) := by
  have hp (i j : Axis) : Measurable (fun z : Space3 × Angle => Project z.1 i j) := by
    unfold Project
    simp only [Matrix.of_apply]
    fun_prop
  have hT (i j : Axis) :
      Measurable (fun z : Space3 × Angle => ttBasisCoeff z.1 i j a.1 a.2) :=
    (((hp i a.1).mul (hp j a.2)).add ((hp i a.2).mul (hp j a.1)) |>.sub
      ((hp i j).mul (hp a.1 a.2))).div_const 2
  unfold mixedSpinEntry
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (Complex.continuous_ofReal.measurable.comp (hT i j)).mul
      (((continuous_apply (i,j)).comp (hu.comp continuous_snd)).measurable)

private theorem mixedTest_ordered_slot (m δ : ℝ) (u : Angular) (p : Shell 2)
    (a : Hel) :
    mixedTest m δ u p ![sc, .inl a] =
      (Real.sqrt 2 * restWeight m δ (total p) : ℝ) *
        mixedSpinEntry (p 1) u (mixedScalarAngle p) a := by
  simp only [mixedTest, sc, Matrix.cons_val_zero, Matrix.cons_val_one,
    mixedSpinEntry, mixedScalarAngle]
  simp_rw [show Matrix.of (fun b d => (kr a.1 b * kr a.2 d + kr a.1 d * kr a.2 b) / 2) =
    symmetricBasis a.1 a.2 from rfl, ttBasis_apply]

private theorem mixedScalarAngle_support {m δ : ℝ} (hδ : δ < m/4) {q : Shell 2}
    (hq : ‖total q - (m, (0 : Space3))‖ < δ) :
    ∀ i, m/4 ≤ ‖q i‖ ∧ ‖q i‖ ≤ m + δ := by
  have hE : |‖q 0‖ + ‖q 1‖ - m| < δ := by
    simpa only [Real.norm_eq_abs, total, Fin.sum_univ_two, nullVec, Prod.fst_sub, Prod.fst_add]
      using (norm_fst_le (total q - (m, (0 : Space3)))).trans_lt hq
  have hqsum : ‖q 0 + q 1‖ < δ := by
    simpa only [total, Fin.sum_univ_two, nullVec, Prod.snd_sub, Prod.snd_add, sub_zero]
      using (norm_snd_le (total q - (m, (0 : Space3)))).trans_lt hq
  have hq₀ : ‖q 0‖ - ‖q 1‖ ≤ ‖q 0 + q 1‖ := by
    simpa only [norm_neg, sub_neg_eq_add] using norm_sub_norm_le (q 0) (-q 1)
  have hq₁ : ‖q 1‖ - ‖q 0‖ ≤ ‖q 0 + q 1‖ := by
    simpa only [norm_neg, sub_neg_eq_add, add_comm] using norm_sub_norm_le (q 1) (-q 0)
  rw [abs_lt] at hE
  intro i
  fin_cases i
  · change m/4 ≤ ‖q 0‖ ∧ ‖q 0‖ ≤ m + δ
    constructor <;> linarith [norm_nonneg (q 1)]
  · change m/4 ≤ ‖q 1‖ ∧ ‖q 1‖ ≤ m + δ
    constructor <;> linarith [norm_nonneg (q 0)]

private theorem mixedTest_slot_of_labels (m δ : ℝ) (u : Angular) (p : Shell 2)
    (i : Spins 2) {a : Hel} (h₀ : i 0 = sc) (h₁ : i 1 = .inl a) :
    mixedTest m δ u p i =
      (Real.sqrt 2 * restWeight m δ (total p) : ℝ) *
        mixedSpinEntry (p 1) u (mixedScalarAngle p) a := by
  have hi : i = ![sc, .inl a] := by
    funext j
    fin_cases j
    · exact h₀
    · exact h₁
  rw [hi, mixedTest_ordered_slot]

private theorem mixedTest_scaled_slot_memLp (c : Constants) {m δ : ℝ} (hm : 0 < m)
    (hδ : 0 < δ) (hδm : δ < m/4) (u : Angular) (hu : Continuous u) (a : Hel) :
    MemLp (fun k : Shell 2 => cartesian c (mixedTest m δ u) k ![sc, .inl a]) 2 volume := by
  let q (k : Shell 2) : Shell 2 := c.hbar • k
  let C := (Real.sqrt 2 * ((2*Real.pi)^2 /
    Real.sqrt (volume.real (Metric.ball (0 : Four) δ))) : ℝ)
  let U := {k : Shell 2 | ‖total (q k) - (m, (0 : Space3))‖ < δ}
  let F (z : Shell 2 × Angle) : ℂ :=
    C * mixedSpinEntry (q z.1 1) u z.2 a / jac c (q z.1)
  let K := Metric.closedBall (0 : Shell 2) ((m + δ) / c.hbar) ∩
      {k : Shell 2 | ∀ i, m/4 ≤ ‖q k i‖}
  have hq : Continuous q := by unfold q; fun_prop
  have hj : Continuous (fun k : Shell 2 => jac c (q k)) := by
    unfold q jac
    fun_prop
  have hqleg (i : Fin 2) : Continuous (fun k : Shell 2 => q k i) :=
    (continuous_apply i).comp hq
  have hK : IsCompact K := by
    refine (isCompact_closedBall _ _).inter_right ?_
    have he : {k : Shell 2 | ∀ i, m/4 ≤ ‖q k i‖} = ⋂ i, {k : Shell 2 | m/4 ≤ ‖q k i‖} := by
      ext k
      simp only [mem_ofPred_eq, mem_iInter]
    rw [he]
    exact isClosed_iInter fun i => isClosed_le continuous_const (hqleg i).norm
  have hUK : U ⊆ K := by
    intro k hk
    have h := mixedScalarAngle_support hδm hk
    refine ⟨Metric.mem_closedBall.mpr ?_, fun i => (h i).1⟩
    rw [dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by positivity [c.quantum] : 0 ≤ (m+δ)/c.hbar)).mpr
    intro i
    have hi := (h i).2
    change ‖c.hbar • k i‖ ≤ m + δ at hi
    rwa [norm_smul, Real.norm_of_nonneg c.quantum.le, mul_comm,
      ← le_div_iff₀ c.quantum] at hi
  have hU : MeasurableSet U := by
    apply measurableSet_lt _ measurable_const
    unfold q total nullVec
    fun_prop
  have hF : Measurable F := by
    have hs := (measurable_mixedSpinEntry u hu a).comp
      (((hqleg 1).measurable.comp measurable_fst).prodMk measurable_snd)
    exact (measurable_const.mul hs).div
      (Complex.continuous_ofReal.measurable.comp (hj.measurable.comp measurable_fst))
  have hFcont : ContinuousOn F (K ×ˢ (univ : Set Angle)) := by
    have hmap : MapsTo (fun z : Shell 2 × Angle => (q z.1 1, z.2))
        (K ×ˢ univ) {z : Space3 × Angle | z.1 ≠ 0} := fun z hz =>
      norm_pos_iff.mp ((by linarith : 0 < m/4).trans_le (hz.1.2 1))
    have hs := (continuousOn_mixedSpinEntry u hu a).comp
      ((((hqleg 1).comp continuous_fst).prodMk continuous_snd).continuousOn) hmap
    refine (continuousOn_const.mul hs).div
      ((Complex.continuous_ofReal.comp (hj.comp continuous_fst)).continuousOn) ?_
    intro z hz
    apply Complex.ofReal_ne_zero.mpr
    unfold jac
    exact (Finset.prod_pos fun i _ => Real.sqrt_pos.mpr
      (div_pos (mul_pos (by positivity) ((by linarith : 0 < m/4).trans_le (hz.1.2 i)))
        (pow_pos c.quantum _))).ne'
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨B, hB⟩ := ((hK.prod isCompact_univ).bddAbove_image hFcont.norm)
  let f (k : Shell 2) := F (k, mixedScalarAngle (q k))
  have hf : Measurable f := hF.comp
    (measurable_id.prodMk (measurable_mixedScalarAngle.comp hq.measurable))
  have he : (fun k : Shell 2 => cartesian c (mixedTest m δ u) k ![sc, .inl a]) = U.indicator f := by
    funext k
    rw [cartesian, mixedTest_ordered_slot]
    by_cases hk : k ∈ U
    · rw [indicator_of_mem hk]
      have hk' : ‖total (q k) - (m, (0 : Space3))‖ < δ := hk
      simp only [f, F, C, q, restWeight, ite_eq_left hk']
    · rw [indicator_of_notMem hk]
      have hk' : ¬ ‖total (q k) - (m, (0 : Space3))‖ < δ := hk
      simp only [q, restWeight, ite_eq_right hk', mul_zero, Complex.ofReal_zero, zero_mul, zero_div]
  rw [he]
  refine (memLp_indicator_const (μ := volume) 2 hK.isClosed.measurableSet.nullMeasurableSet
    ((|B| : ℝ) : ℂ) (Or.inr hK.measure_lt_top.ne)).mono
    (hf.indicator hU).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
  by_cases hk : k ∈ U
  · rw [indicator_of_mem hk, indicator_of_mem (hUK hk), Complex.norm_real, Real.norm_eq_abs,
      abs_abs]
    exact (hB ⟨(k, mixedScalarAngle (q k)), ⟨hUK hk, mem_univ _⟩, rfl⟩).trans (le_abs_self _)
  · rw [indicator_of_notMem hk, norm_zero]
    exact norm_nonneg _

private theorem screen_mixedSpinEntry (k : Space3) (hk : k ≠ 0) (u : Angular) (n : Angle) :
    Screen k (Sum.elim (mixedSpinEntry k u n) 0) := by
  let T : CTensor := Matrix.of (Fin.cases 0 (fun a => Fin.cases 0 (fun b => u n (a,b))))
  have hs := screen_traceWith k hk T
  simp only [Screen, traceWith_tensor, T, Matrix.of_apply, Fin.cases_succ] at hs
  simpa only [Screen, tt, Sum.elim_inl, mixedSpinEntry] using hs

private theorem mixedTest_cartesian_screen (c : Constants) (m δ : ℝ) (u : Angular) :
    ∀ᵐ k ∂volume, ∀ i j, Screen (k j) (fun a => cartesian c (mixedTest m δ u) k
      (Function.update i j a)) := by
  filter_upwards [ae_shell_leg_ne_zero 2] with k hk i j
  let q : Shell 2 := c.hbar • k
  fin_cases j
  · change Screen (k 0) (fun a => cartesian c (mixedTest m δ u) k (Function.update i 0 a))
    have h (a b : Axis) :
        cartesian c (mixedTest m δ u) k (Function.update i 0 (tt a b)) = 0 := by
      simp [cartesian, mixedTest, tt]
    simp [Screen, h]
  · change Screen (k 1) (fun a => cartesian c (mixedTest m δ u) k (Function.update i 1 a))
    cases hi : i 0 with
    | inl a =>
      have h (b d : Axis) :
          cartesian c (mixedTest m δ u) k (Function.update i 1 (tt b d)) = 0 := by
        simp [cartesian, mixedTest, tt, hi]
      simp [Screen, h]
    | inr a =>
      cases a
      let R : ℂ := (Real.sqrt 2 * restWeight m δ (total q) : ℝ) / jac c q
      have h (b d : Axis) :
          cartesian c (mixedTest m δ u) k (Function.update i 1 (tt b d)) =
            R * mixedSpinEntry (q 1) u (mixedScalarAngle q) (b,d) := by
        rw [cartesian, mixedTest_slot_of_labels m δ u q _ (a := (b,d))
          (by simpa [sc] using hi) (by simp [tt])]
        exact mul_div_right_comm _ _ _
      have hq : q 1 ≠ 0 := smul_ne_zero c.quantum.ne' (hk 1)
      have hs := Boson.screen_smul R (screen_mixedSpinEntry (q 1) hq u (mixedScalarAngle q))
      have hs' := screen_of_smul c.quantum.ne' hs
      simp only [Screen, h]
      simpa only [Screen, Pi.smul_apply, smul_eq_mul, tt, Sum.elim_inl] using hs'

/-- Every canonical mixed test of sufficiently narrow positive radius is
an admissible ordered Cartesian packet. -/
theorem mixedTest_ordered (c : Constants) {m δ : ℝ} (hm : 0 < m)
    (hδ : 0 < δ) (hδm : δ < m/4) {u : Angular} (hu : AngularTest u) :
    Ordered (cartesian c (mixedTest m δ u)) := by
  refine ⟨fun i => ?_, mixedTest_cartesian_screen c m δ u⟩
  cases h₀ : i 0 with
  | inl a =>
    simp [cartesian, mixedTest, h₀]
  | inr a =>
    cases a
    cases h₁ : i 1 with
    | inr b =>
      simp [cartesian, mixedTest, h₀, h₁]
    | inl b =>
      have hi : i = ![sc, .inl b] := by
        funext j
        fin_cases j
        · exact h₀
        · exact h₁
      rw [hi]
      exact mixedTest_scaled_slot_memLp c hm hδ hδm u hu.1 b

end QG.Scalar.Scattering
