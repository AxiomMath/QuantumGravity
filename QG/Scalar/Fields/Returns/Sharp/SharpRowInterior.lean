import QG.Scalar.Fields.Returns.Sharp.SharpRowCentre
import QG.Scalar.Fields.Occupation.FockSector

/-! An interior of the actual no-hard marker row in ordinary momentum coordinates. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson.Pulse

private theorem freq_cont {n : ℕ} (c : Constants) (j : Fin n) :
    Continuous fun k : Shell n => frequency c (k j) :=
  continuous_const.mul (continuous_apply j).norm

private def openPrice {n : ℕ} (c : Constants) {b : Radius} (p : Body.Calibration b)
    (a : ℝ) (k : Shell n) :=
  Body.charge p false (a * ∑ i, frequency c (k i))

private theorem openPrice_cont {n : ℕ} (c : Constants) {b : Radius}
    (p : Body.Calibration b) (a : ℝ) : Continuous (openPrice (n := n) c p a) := by
  unfold openPrice Body.charge
  exact continuous_const.mul
    ((continuous_const.mul (continuous_finsetSum _ fun j _ => freq_cont c j)).rpow_const
      (fun _ => Or.inr (by norm_num)))

private theorem filling_above_low {a : ℝ} (ha : 1 < a) :
    a^(-3/4 : ℝ) < a^(-2/5 : ℝ) :=
  Real.rpow_lt_rpow_of_exponent_lt ha (by norm_num)

private theorem filling_below_hard {a : ℝ} (ha : 25 < a) :
    a^(-1/4 : ℝ) < a/25 :=
  (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)).trans_lt (by linarith)

private theorem filling_above_second {a : ℝ} (ha : 32 < a) :
    2*a^(-3/5 : ℝ) < a^(-2/5 : ℝ) := by
  have ha0 : 0 < a := by linarith
  have hh := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 32) ha (by norm_num : (0 : ℝ) < 1/5)
  rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)] at hh
  norm_num at hh
  calc
    2 * a^(-3/5 : ℝ) < a^(1/5 : ℝ) * a^(-3/5 : ℝ) :=
      mul_lt_mul_of_pos_right hh (Real.rpow_pos_of_pos ha0 _)
    _ = _ := by rw [← Real.rpow_add ha0]; norm_num

private theorem filling_price {n : ℕ} (c : Constants) {b : Radius}
    (p : Body.Calibration b) {a : ℝ} (ha : 32 < a) {k : Shell n}
    (hfill : ∀ i, frequency c (k i) ∈ Ioo (a^(-2/5 : ℝ)) (a^(-1/4 : ℝ))) :
    Body.bandSum c k (Body.low a) = 0 ∧ Body.price p c a false k = openPrice c p a k := by
  have hlow (i : Fin n) : frequency c (k i) ∉ Body.low a :=
    fun h => ((filling_above_low (by linarith : 1 < a)).trans (hfill i).1).not_ge h.2
  have hf (i : Fin n) : frequency c (k i) ∈ Body.filling a := ⟨(hfill i).1.le,(hfill i).2.le⟩
  have h₀ : Body.bandSum c k (Body.low a) = 0 := by simp [Body.bandSum, hlow]
  exact ⟨h₀, by simp [Body.price, Body.bandSum, hlow, hf, openPrice]⟩

private def nearFilling {n : ℕ} (c : Constants) {b : Radius} (p : Body.Calibration b)
    (a : ℝ) : Set (Shell n) :=
  {k | (∀ i, frequency c (k i) ∈ Ioo (a^(-2/5 : ℝ)) (a^(-1/4 : ℝ))) ∧
    |openPrice c p a k-a| < a^(-2 : ℝ) ∧
    ‖c.length • ∑ i, k i‖ < a^(1/16 : ℝ)/2}

private theorem nearFilling_open {n : ℕ} (c : Constants) {b : Radius}
    (p : Body.Calibration b) (a : ℝ) : IsOpen (nearFilling (n := n) c p a) := by
  have h₁ : IsOpen {k : Shell n | ∀ i, frequency c (k i) ∈
      Ioo (a^(-2/5 : ℝ)) (a^(-1/4 : ℝ))} := by
    rw [show {k : Shell n | ∀ i, frequency c (k i) ∈ Ioo (a^(-2/5 : ℝ)) (a^(-1/4 : ℝ))} =
        ⋂ i : Fin n, (fun k : Shell n => frequency c (k i)) ⁻¹'
          Ioo (a^(-2/5 : ℝ)) (a^(-1/4 : ℝ)) by ext k; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (freq_cont c i)
  have hsum : Continuous fun k : Shell n => c.length • ∑ i, k i :=
    (continuous_const : Continuous fun _ : Shell n => c.length).smul
      (continuous_finsetSum Finset.univ fun j _ => continuous_apply j)
  exact h₁.inter ((isOpen_lt ((openPrice_cont c p a).sub continuous_const).abs
    continuous_const).inter (isOpen_lt hsum.norm continuous_const))

private def markerTotalRadius (a : ℝ) := min (a^(-7/8 : ℝ)) (a^(1/16 : ℝ)/2)

private theorem markerTotalRadius_pos {a : ℝ} (ha : 0 < a) :
    0 < markerTotalRadius a := by
  unfold markerTotalRadius
  exact lt_min (Real.rpow_pos_of_pos ha _) (half_pos (Real.rpow_pos_of_pos ha _))

private theorem nearFilling_row {n : ℕ} (c : Constants) {b : Radius}
    (p : Body.Calibration b) {a : ℝ} (ha : 32 < a) (hcount : (n:ℝ)+3 ≤ a^5)
    {k : Shell n} (hk : k ∈ nearFilling c p a)
    {q : Space3} (hq : ‖q‖ < markerTotalRadius a) :
    Body.row p c a false false q k (fun _ => sc) ∧
    Body.price p c a false k ∈ Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ)) := by
  obtain ⟨hf, hp, hm⟩ := hk
  have hqa := hq.le.trans (min_le_left _ _)
  have hqb := hq.le.trans (min_le_right _ _)
  have hb : 0 < a := by linarith
  obtain ⟨hl, he⟩ := filling_price c p ha hf
  have hcap : a^(-2 : ℝ) ≤ 8*a^(3/4 : ℝ) := by
    have h₁ := Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ a) (by norm_num : (-2:ℝ) ≤ 0)
    have h₂ := Real.one_le_rpow (by linarith : 1 ≤ a) (by norm_num : (0:ℝ) ≤ 3/4)
    linarith
  have hhard (i : Fin n) : frequency c (k i) ∉ Body.hardBand a := fun h =>
    (((hf i).2).trans (filling_below_hard (by linarith : 25 < a))).not_ge h.1.le
  have hmarker (i : Fin n) : ¬ Body.secondMarker a (frequency c (k i)) := by
    intro h
    have hα := Real.rpow_pos_of_pos hb (-3/5 : ℝ)
    have hβ := (filling_above_second ha).trans (hf i).1
    unfold Body.secondMarker at h
    linarith [(abs_le.mp h).2]
  have ht : ‖q + c.length • ∑ i, k i‖ ≤ a^(1/16 : ℝ) :=
    (norm_add_le _ _).trans (by linarith [hm.le])
  refine ⟨?_, ?_⟩
  · unfold Body.row
    simp only [Bool.false_eq_true, ite_false, sub_zero, true_and]
    refine ⟨hqa, hcount, ht, ?_, fun i => Or.inr (Or.inl ⟨(hf i).1.le,(hf i).2.le⟩),
      Or.inl ?_, by decide, ?_, ?_⟩
    · rw [he]
      exact hp.le.trans hcap
    · simp [Body.num, hmarker]
    · simp [Body.num, hhard]
    · rw [hl]
      positivity
  · rw [he]
    have h' := abs_le.mp hp.le
    constructor <;> linarith [h'.1, h'.2]

private def markerVertex (t : ℝ) : Shell 3 :=
  ![WithLp.toLp 2 ![t, 0, 0],
    WithLp.toLp 2 ![-t/2, t*Real.sqrt 3/2, 0],
    WithLp.toLp 2 ![-t/2, -(t*Real.sqrt 3/2), 0]]

private theorem markerVertex_sum (t : ℝ) : ∑ i, markerVertex t i = 0 := by
  ext j
  (fin_cases j <;> norm_num [Fin.sum_univ_three, markerVertex]); ring

private theorem markerVertex_norm {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) :
    ‖markerVertex t i‖ = t := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ‖markerVertex t i‖^2 = t^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases i <;> norm_num [markerVertex, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] <;>
      nlinarith only [congrArg (fun s : ℝ => t^2*s) hs]
  nlinarith [norm_nonneg (markerVertex t i)]

private theorem markerVertex_freq (c : Constants) {a : ℝ} (ha : 0 < a) (i : Fin 3) :
    frequency c (markerVertex (a^(-1/2 : ℝ)/c.length) i) = a^(-1/2 : ℝ) := by
  have hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  rw [frequency, markerVertex_norm (by positivity), mul_comm, div_mul_cancel₀ _ hL.ne']

private theorem eventual_nearFilling (c : Constants) {b : Radius} (p : Body.Calibration b) :
    ∀ᶠ i : ℕ in atTop, let a : ℝ := (i : ℝ)^4
      let n : ℕ := i^8+i^8
      32 < a ∧ (n:ℝ)+3 ≤ a^5 ∧ (nearFilling (n := n) c p a).Nonempty := by
  have hT : Tendsto (fun i : ℕ => (i:ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [sharpNoHard_row_centre c p, hT.eventually (eventually_gt_atTop (32 : ℝ))]
    with i h₀ ha
  dsimp only
  obtain ⟨k, hsum, hp, hf, hr⟩ := h₀
  change Shell (i^8+i^8) at k
  change ∑ j, k j = 0 at hsum
  let a : ℝ := (i:ℝ)^4
  change Body.price p c a false k = a at hp
  change ∀ j, frequency c (k j) ∈ Ioo (a^(-2/5 : ℝ)) (a^(-1/4 : ℝ)) at hf
  have hb : 0 < a := by change 0 < (i:ℝ)^4; linarith
  have hcnt : ((i^8+i^8 : ℕ) : ℝ)+3 ≤ a^5 := hr.2.1
  refine ⟨ha,hcnt,k,hf,?_,?_⟩
  · rw [← (filling_price c p ha hf).2, hp, sub_self, abs_zero]
    exact Real.rpow_pos_of_pos hb _
  · rw [hsum, smul_zero, norm_zero]
    exact half_pos (Real.rpow_pos_of_pos hb _)

open Boson

private def scalarCoefficient {n : ℕ} (c : Constants) {b : Radius}
    (p : Body.Calibration b) (a : ℝ) (q : Space3) (k : Shell n) (σ : Spins n) : ℂ :=
  if ‖q‖ < markerTotalRadius a ∧ k ∈ nearFilling c p a ∧ (∀ i, σ i = sc) then 1 else 0

private def markerArg (a h : ℝ) := 20*a^(3/4:ℝ) * (h-a^(-1/2:ℝ))

private theorem marker_formula (a h : ℝ) :
    Body.marker a false h = if |markerArg a h| < 1 then Real.exp (-(1-(markerArg a h)^2)⁻¹) else 0 := by
  simp [Body.marker, baseBump, markerArg]

private theorem marker_measurable (a : ℝ) : Measurable (Body.marker a false) := by
  have he : Body.marker a false = fun h => if |markerArg a h| < 1 then
      Real.exp (-(1-(markerArg a h)^2)⁻¹) else 0 := funext (marker_formula a)
  rw [he]
  have h : Continuous (markerArg a) := continuous_const.mul (continuous_id.sub continuous_const)
  exact (Real.continuous_exp.measurable.comp ((measurable_const.sub (h.measurable.pow_const 2)).inv.neg)).ite
    ((isOpen_lt h.abs continuous_const).measurableSet) measurable_const

private theorem marker_nonneg (a h : ℝ) : 0 ≤ Body.marker a false h := by
  rw [marker_formula]
  split <;> positivity

private theorem marker_le_one (a h : ℝ) : Body.marker a false h ≤ 1 := by
  rw [marker_formula]
  split
  · rename_i hh
    apply Real.exp_le_one_iff.mpr
    have hs := (sq_lt_sq (a := markerArg a h) (b := 1)).mpr (by simpa using hh)
    exact neg_nonpos.mpr (inv_nonneg.mpr (by nlinarith))
  · norm_num

private def packetTerm {n : ℕ} (c : Constants) {b : Radius} (p : Body.Calibration b)
    (a : ℝ) (k : Shell (n+3)) (σ : Spins (n+3)) : ℂ :=
  if (∀ i, σ i = sc) ∧
    ‖c.length • ∑ i : Fin 3, k (Fin.natAdd n i)‖ < markerTotalRadius a ∧
    (fun i : Fin n => k (Fin.castAdd 3 i)) ∈ nearFilling c p a then
    ((∏ i : Fin 3, Body.marker a false (frequency c (k (Fin.natAdd n i)))) : ℝ)
  else 0

private theorem section_scalar_eq {n : ℕ} (c : Constants) {x : Realized c} {b : Radius}
    (p : Body.Calibration b) {a : ℝ} (ha : 32 < a) (hcount : (n:ℝ)+3 ≤ a^5)
    (k : Shell (n+3)) (σ : Spins (n+3)) :
    Body.sectionWave p x a false false (Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ)))
        (scalarCoefficient (n := n) c p a) k σ =
      ∑ τ : Equiv.Perm (Fin (n+3)), packetTerm c p a (k ∘ τ) (σ ∘ τ) := by
  unfold Body.sectionWave
  apply Finset.sum_congr rfl
  intro τ _
  dsimp only
  let y := fun i : Fin 3 => τ (Fin.natAdd n i)
  let z := fun i : Fin n => τ (Fin.castAdd 3 i)
  let q := c.length • ∑ i, k (y i)
  unfold scalarCoefficient packetTerm
  by_cases hg : ‖q‖ < markerTotalRadius a ∧ k ∘ z ∈ nearFilling c p a ∧ (∀ i, (σ ∘ z) i = sc)
  · rw [ite_eq_left hg]
    by_cases hy : ∀ i, σ (y i) = sc
    · have hall (i : Fin (n+3)) : (σ ∘ τ) i = sc := by
        refine Fin.addCases ?_ ?_ i
        · intro j
          exact hg.2.2 j
        · intro j
          exact hy j
      have hh := nearFilling_row c p ha hcount hg.2.1 hg.1
      have hspin : σ ∘ z = fun _ => sc := funext hg.2.2
      rw [ite_eq_left ⟨hy, by rw [hspin]; exact hh.1, hh.2⟩, mul_one]
      rw [ite_eq_left ⟨hall,hg.1,hg.2.1⟩]
      rfl
    · rw [ite_eq_right (fun h => hy h.1), ite_eq_right]
      exact fun h => hy fun i => h.1 (Fin.natAdd n i)
  · rw [ite_eq_right hg, mul_zero]
    split <;> rw [ite_eq_right]
      <;> exact fun h => hg ⟨h.2.1,h.2.2,fun i => h.1 (Fin.castAdd 3 i)⟩

private theorem packetTerm_re_nonneg {n : ℕ} (c : Constants) {b : Radius}
    (p : Body.Calibration b) (a : ℝ) (k : Shell (n+3)) (σ : Spins (n+3)) :
    0 ≤ (packetTerm c p a k σ).re := by
  unfold packetTerm
  split
  · rw [Complex.ofReal_re]
    exact Finset.prod_nonneg fun _ _ => marker_nonneg _ _
  · exact le_rfl

private theorem section_scalar_symm {n : ℕ} (c : Constants) {b : Radius}
    (p : Body.Calibration b) (a : ℝ) (ρ : Equiv.Perm (Fin (n+3)))
    (k : Shell (n+3)) (σ : Spins (n+3)) :
    (∑ τ : Equiv.Perm (Fin (n+3)), packetTerm c p a ((k ∘ ρ) ∘ τ) ((σ ∘ ρ) ∘ τ)) =
      ∑ τ : Equiv.Perm (Fin (n+3)), packetTerm c p a (k ∘ τ) (σ ∘ τ) :=
  Equiv.sum_comp (Equiv.mulLeft ρ) (fun τ : Equiv.Perm (Fin (n+3)) =>
    packetTerm c p a (k ∘ τ) (σ ∘ τ))

private theorem ordered_open {n : ℕ} (c : Constants) {b : Radius} (p : Body.Calibration b)
    (a : ℝ) : IsOpen {k : Shell (n+3) |
    ‖c.length • ∑ i : Fin 3, k (Fin.natAdd n i)‖ < markerTotalRadius a ∧
    (fun i : Fin n => k (Fin.castAdd 3 i)) ∈ nearFilling c p a} := by
  have hsum : Continuous fun k : Shell (n+3) => c.length • ∑ i : Fin 3, k (Fin.natAdd n i) :=
    (continuous_const : Continuous fun _ : Shell (n+3) => c.length).smul
      (continuous_finsetSum Finset.univ fun j _ => continuous_apply (Fin.natAdd n j))
  refine (isOpen_lt hsum.norm continuous_const).inter ?_
  change IsOpen ((fun k : Shell (n+3) => fun i : Fin n => k (Fin.castAdd 3 i)) ⁻¹'
    nearFilling c p a)
  exact (nearFilling_open (n := n) c p a).preimage
    (continuous_pi fun i : Fin n => continuous_apply (Fin.castAdd 3 i))

private theorem packetTerm_measurable {n : ℕ} (c : Constants) {b : Radius}
    (p : Body.Calibration b) (a : ℝ) (σ : Spins (n+3)) :
    Measurable (fun k => packetTerm c p a k σ) := by
  by_cases hs : ∀ i, σ i = sc
  · simp only [packetTerm, hs, forall_const, true_and]
    apply Measurable.ite (ordered_open (n := n) c p a).measurableSet _ measurable_const
    apply Complex.continuous_ofReal.measurable.comp
    exact Finset.measurable_prod _ fun i _ => (marker_measurable a).comp
      (freq_cont c (Fin.natAdd n i)).measurable
  · simpa only [packetTerm, hs, false_and, ite_false] using
      (measurable_const : Measurable (fun _ : Shell (n+3) => (0:ℂ)))

private theorem packetTerm_memLp {n : ℕ} (c : Constants) {b : Radius}
    (p : Body.Calibration b) {a : ℝ} (ha : 32 < a) (ρ : Equiv.Perm (Fin (n+3)))
    (σ : Spins (n+3)) :
    MemLp (fun k => packetTerm c p a (k ∘ ρ) σ) 2 volume := by
  have ha₀ : 0 < a := by linarith
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let η : ℝ := 20*a^(3/4 : ℝ)
  have hη : 0 < η := by dsimp [η]; positivity
  let R : ℝ := (a^(-1/4 : ℝ) + a^(-1/2 : ℝ) + η⁻¹)/c.length
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let K : Set (Shell (n+3)) := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hχ : MemLp (K.indicator fun _ : Shell (n+3) => (1 : ℝ)) 2 volume :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2
      (letI : IsFiniteMeasure (volume.restrict K) := ⟨by
        simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
       memLp_const 1)
  refine hχ.mono' ((packetTerm_measurable c p a σ).comp
    (continuous_pi fun i => continuous_apply (ρ i)).measurable).aestronglyMeasurable ?_
  apply ae_of_all
  intro k
  by_cases hz : packetTerm c p a (k ∘ ρ) σ = 0
  · rw [hz, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  unfold packetTerm at hz ⊢
  simp only [Function.comp_apply] at hz ⊢
  by_cases ht : (∀ i, σ i = sc) ∧
      ‖c.length • ∑ i : Fin 3, k (ρ (Fin.natAdd n i))‖ < markerTotalRadius a ∧
      (fun i : Fin n => k (ρ (Fin.castAdd 3 i))) ∈ nearFilling c p a
  · rw [ite_eq_left ht] at hz ⊢
    have hk : k ∈ K := by
      apply Metric.mem_closedBall.mpr
      rw [dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg hR).2 fun j => ?_
      let ub : ℝ := a^(-1/4 : ℝ) + a^(-1/2 : ℝ) + η⁻¹
      suffices hf : ∀ i, frequency c (k (ρ i)) ≤ ub by
        have hf' := hf (ρ.symm j)
        rw [Equiv.apply_symm_apply, frequency, mul_comm] at hf'
        exact (le_div_iff₀ hc).mpr hf'
      intro i
      refine Fin.addCases ?_ ?_ i
      · intro i
        have hfi := (ht.2.2.1 i).2
        exact hfi.le.trans (by
          dsimp [ub]
          linarith [Real.rpow_nonneg ha₀.le (-1/2 : ℝ), inv_nonneg.mpr hη.le])
      · intro j
        have hB : Body.marker a false (frequency c (k (ρ (Fin.natAdd n j)))) ≠ 0 := by
          intro hj
          apply hz
          rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, Complex.ofReal_zero]
        have hArg : |markerArg a (frequency c (k (ρ (Fin.natAdd n j))))| < 1 := by
          by_contra! hh
          exact hB (by rw [marker_formula, ite_eq_right (not_lt_of_ge hh)])
        have hupper := (abs_lt.mp hArg).2
        change η * (frequency c (k (ρ (Fin.natAdd n j)))-a^(-1/2 : ℝ)) < 1 at hupper
        have hdiv : frequency c (k (ρ (Fin.natAdd n j)))-a^(-1/2 : ℝ) < η⁻¹ :=
          by
            rw [← one_div, lt_div_iff₀ hη, mul_comm]
            exact hupper
        dsimp [ub]
        linarith [Real.rpow_pos_of_pos ha₀ (-1/4 : ℝ)]
    rw [Set.indicator_of_mem hk, Complex.norm_real, Real.norm_of_nonneg
      (Finset.prod_nonneg fun _ _ => marker_nonneg _ _)]
    exact Finset.prod_le_one₀ (fun _ _ => marker_nonneg _ _) (fun _ _ => marker_le_one _ _)
  · rw [ite_eq_right ht] at hz
    exact (hz rfl).elim

private theorem packetTerm_screen_zero {n : ℕ} (c : Constants) {b : Radius}
    (p : Body.Calibration b) (a : ℝ) (k : Shell (n+3)) (ρ : Equiv.Perm (Fin (n+3)))
    (σ : Spins (n+3)) (j : Fin (n+3)) (i l : Axis) :
    packetTerm c p a (k ∘ ρ) (Function.update σ j (tt i l) ∘ ρ) = 0 := by
  unfold packetTerm
  refine ite_eq_right fun h => ?_
  have hh := h.1 (ρ.symm j)
  simp [Function.comp_apply, Function.update_self, tt, sc] at hh

private theorem section_scalar_symmetric {n : ℕ} (c : Constants) {x : Realized c} {b : Radius}
    (p : Body.Calibration b) {a : ℝ} (ha : 32 < a) (hcount : (n:ℝ)+3 ≤ a^5) :
    SymmetricSector (Body.sectionWave p x a false false
      (Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ))) (scalarCoefficient (n := n) c p a)) := by
  refine ⟨fun σ => ?_, fun ρ => ae_of_all _ fun k σ => ?_, ae_of_all _ fun k σ j => ?_⟩
  · simp_rw [section_scalar_eq c p ha hcount]
    exact memLp_finsetSum _ fun ρ _ => packetTerm_memLp c p ha ρ (σ ∘ ρ)
  · simp_rw [section_scalar_eq c p ha hcount]
    exact section_scalar_symm c p a ρ k σ
  · unfold Screen
    simp only [section_scalar_eq c p ha hcount, packetTerm_screen_zero, Finset.sum_const_zero,
      mul_zero, and_true, implies_true]

private def markerInterior {n : ℕ} (c : Constants) {b : Radius}
    (p : Body.Calibration b) (a : ℝ) : Set (Shell (n+3)) :=
  {k | (‖c.length • ∑ i : Fin 3, k (Fin.natAdd n i)‖ < markerTotalRadius a ∧
    (fun i : Fin n => k (Fin.castAdd 3 i)) ∈ nearFilling c p a) ∧
    ∀ i : Fin 3, |markerArg a (frequency c (k (Fin.natAdd n i)))| < 1}

private theorem markerInterior_open {n : ℕ} (c : Constants) {b : Radius}
    (p : Body.Calibration b) (a : ℝ) : IsOpen (markerInterior (n := n) c p a) := by
  have h : Continuous (markerArg a) := continuous_const.mul (continuous_id.sub continuous_const)
  refine (ordered_open (n := n) c p a).inter ?_
  change IsOpen {k : Shell (n+3) | ∀ i : Fin 3,
    |markerArg a (frequency c (k (Fin.natAdd n i)))| < 1}
  rw [show {k : Shell (n+3) | ∀ i : Fin 3,
    |markerArg a (frequency c (k (Fin.natAdd n i)))| < 1} =
      ⋂ i : Fin 3, {k | |markerArg a (frequency c (k (Fin.natAdd n i)))| < 1} by ext k; simp]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (h.comp (freq_cont c (Fin.natAdd n i))).abs
    continuous_const

private theorem markerInterior_nonempty {n : ℕ} (c : Constants) {b : Radius}
    (p : Body.Calibration b) {a : ℝ} (ha : 0 < a) (h : (nearFilling (n := n) c p a).Nonempty) :
    (markerInterior (n := n) c p a).Nonempty := by
  obtain ⟨k,hk⟩ := h
  let t := a^(-1/2 : ℝ)/c.length
  refine ⟨Fin.addCases k (markerVertex t), ⟨?_, ?_⟩, ?_⟩
  · simp only [Fin.addCases_right, markerVertex_sum, smul_zero, norm_zero]
    exact markerTotalRadius_pos ha
  · simpa only [Fin.addCases_left] using hk
  · intro i
    change |markerArg a (frequency c (Fin.addCases k (markerVertex t) (Fin.natAdd n i)))| < 1
    rw [Fin.addCases_right, markerVertex_freq c ha i]
    simp [markerArg]

private theorem markerInterior_positive {n : ℕ} (c : Constants) {x : Realized c} {b : Radius}
    (p : Body.Calibration b) {a : ℝ} (ha : 32 < a) (hcount : (n:ℝ)+3 ≤ a^5)
    {k : Shell (n+3)} (hk : k ∈ markerInterior c p a) :
    0 < (Body.sectionWave p x a false false (Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ)))
      (scalarCoefficient (n := n) c p a) k (fun _ => sc)).re := by
  rw [section_scalar_eq c p ha hcount, Complex.re_sum]
  apply lt_of_lt_of_le (b := (packetTerm c p a (k ∘ (1 : Equiv.Perm (Fin (n+3))))
    ((fun _ => sc) ∘ (1 : Equiv.Perm (Fin (n+3))))).re)
  · change 0 < (packetTerm c p a k (fun _ => sc)).re
    unfold packetTerm
    rw [ite_eq_left ⟨fun _ => rfl, hk.1.1, hk.1.2⟩, Complex.ofReal_re]
    exact Finset.prod_pos fun i _ => by
      rw [marker_formula, ite_eq_left (hk.2 i)]
      positivity
  · exact Finset.single_le_sum
      (f := fun ρ : Equiv.Perm (Fin (n+3)) =>
        (packetTerm c p a (k ∘ ρ) ((fun _ => sc) ∘ ρ)).re)
      (fun ρ _ => packetTerm_re_nonneg c p a (k ∘ ρ) ((fun _ => sc) ∘ ρ))
      (Finset.mem_univ (1 : Equiv.Perm (Fin (n+3))))

private theorem section_not_ae_zero {n : ℕ} (c : Constants) {x : Realized c} {b : Radius}
    (p : Body.Calibration b) {a : ℝ} (ha : 32 < a) (hcount : (n:ℝ)+3 ≤ a^5)
    (h : (nearFilling (n := n) c p a).Nonempty) :
    ¬ Body.sectionWave p x a false false (Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ)))
      (scalarCoefficient (n := n) c p a) =ᵐ[volume] 0 := by
  have hp := (markerInterior_open (n := n) c p a).measure_pos volume
    (markerInterior_nonempty c p (by linarith : 0 < a) h)
  intro hz
  have hbad := ae_iff.mp hz
  apply hp.ne'
  refine measure_mono_null (fun k hk => ?_) hbad
  intro hs
  have hh := markerInterior_positive (x := x) c p ha hcount hk
  rw [hs] at hh
  exact lt_irrefl 0 hh

/-- Lebesgue-Fock packets in the no-hard table bin. The actual three marker
factors in the canonical section are positive on a nonempty open shell set.
The vector occupies only the indicated sector and has unit norm. -/
theorem sharpNoHard_normalized_table_packet_section {c : Constants} {x : Realized c} {F : Factors x}
    {b : Radius} {p : Body.Calibration b} (M : Body.Assignment F p) :
    ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      let n : ℕ := i^8+i^8
      ∃ (v : x.H.E) (g : Space3 → Sector n) (s : ℂ), ‖v‖ = 1 ∧
        v ∈ range (M.table.P (Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ))) * M.P false) ∧
        (∀ j, j ≠ n+3 → x.F.wave j v =ᵐ[volume] 0) ∧
        x.F.wave (n+3) v =ᵐ[volume]
          s • Body.sectionWave p x a false false (Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ))) g := by
  filter_upwards [eventual_nearFilling c p, eventually_ge_atTop M.first] with i h_i hi
  dsimp only at h_i ⊢
  let n : ℕ := i^8+i^8
  let a : ℝ := (i:ℝ)^4
  let U := Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ))
  let g := scalarCoefficient (n := n) c p a
  obtain ⟨ha,hcount,h⟩ := h_i
  let f := Body.sectionWave p x a false false U g
  have he : SymmetricSector f := section_scalar_symmetric c p ha hcount
  let S : Sectors x.H := ⟨x.F.wave,x.F.valid,x.F.inner,x.F.full⟩
  obtain ⟨u,hu,hzero⟩ := single_sector S he
  change x.F.wave (n+3) u =ᵐ[volume] f at hu
  change ∀ j, j ≠ n+3 → x.F.wave j u =ᵐ[volume] 0 at hzero
  have hu₀ : u ≠ 0 := by
    intro hz
    have hbad := section_not_ae_zero (x := x) c p ha hcount h
    apply hbad
    subst u
    exact hu.symm.trans (wave_zero S (n+3))
  let A := M.table.P U * M.P false
  have hrange : u ∈ range A := by
    rw [show range A = Body.spanAt p x M.first false U from (M.spectral U measurableSet_Icc false).2]
    apply subset_closure
    apply Submodule.subset_span
    exact ⟨i,hi,n,g,false,hzero,hu⟩
  obtain ⟨z,hz⟩ := hrange
  let s : ℂ := (‖u‖⁻¹ : ℝ)
  refine ⟨s • u,g,s,?_,⟨s • z,?_⟩,?_,?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)
  · rw [map_smul, hz]
  · intro j hj
    exact (S.wave_smul j s u).trans (by
      have he₀ := (hzero j hj).const_smul s
      simpa only [smul_zero] using he₀)

  · exact (S.wave_smul (n+3) s u).trans (hu.const_smul s)

theorem sharpNoHard_normalized_table_packet {c : Constants} {x : Realized c} {F : Factors x}
    {b : Radius} {p : Body.Calibration b} (M : Body.Assignment F p) :
    ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      let n : ℕ := i^8+i^8
      ∃ v : x.H.E, ‖v‖ = 1 ∧
        v ∈ range (M.table.P (Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ))) * M.P false) ∧
        ∀ j, j ≠ n+3 → x.F.wave j v =ᵐ[volume] 0 := by
  filter_upwards [sharpNoHard_normalized_table_packet_section M] with i hi
  obtain ⟨v,_,_,hNorm,hBin,hZero,_⟩ := hi
  exact ⟨v,hNorm,hBin,hZero⟩

end QG.Scalar.Fields
