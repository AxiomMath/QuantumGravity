import QG.Boson.Dyadic
import QG.Boson.PlaneSquare.Geometry
import QG.Scalar.Scattering.Collision.Angular.Edge
import QG.Scalar.Scattering.SoftLimits.Packets.Hard
import QG.ScalarModel.Realization

/-! The scalar filters in the rare tensor--scalar pair and the distinct scattering angular
cutoff. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Fields
open ScalarModel Boson

private def rareTripleRadius (k : Shell 3) : ℝ :=
  Real.sqrt (∑ i, ‖k i‖ ^ 2)

private theorem rareTripleRadius_nonneg (k : Shell 3) : 0 ≤ rareTripleRadius k :=
  Real.sqrt_nonneg _

private theorem rareTripleRadius_pos (k : Shell 3) (h : k 0 ≠ 0) : 0 < rareTripleRadius k := by
  apply Real.sqrt_pos.mpr
  exact (sq_pos_of_pos (norm_pos_iff.mpr h)).trans_le
    (Finset.single_le_sum (fun i _ => sq_nonneg ‖k i‖) (Finset.mem_univ 0))

private theorem rareTripleRadius_continuous : Continuous rareTripleRadius := by
  unfold rareTripleRadius
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2)

private theorem rareTripleRadius_smul {a : ℝ} (ha : 0 ≤ a) (k : Shell 3) :
    rareTripleRadius (fun i => a • k i) = a * rareTripleRadius k := by
  unfold rareTripleRadius
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

private theorem rarePlane_continuous : Continuous planeTriple := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd
  · exact continuous_fst.neg.sub continuous_snd

private theorem rarePlane_smul (a : ℝ) (p : Space3 × Space3) :
    planeTriple (a • p) = fun i => a • planeTriple p i := by
  funext i
  fin_cases i <;> simp [planeTriple, smul_sub]

/-- The gap in norm units of the splitting from the total momentum to the two legs. -/
def rareSplitGap (z : Space3 × Space3) : ℝ :=
  ‖z.1‖ + ‖z.2‖ - ‖z.1 + z.2‖

private theorem rareSplitGap_continuous : Continuous rareSplitGap := by
  unfold rareSplitGap
  fun_prop

private theorem rareSplitGap_smul {a : ℝ} (ha : 0 ≤ a) (z : Space3 × Space3) :
    rareSplitGap (a • z) = a * rareSplitGap z := by
  rw [rareSplitGap, rareSplitGap]
  simp only [Prod.smul_fst, Prod.smul_snd, ← smul_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  ring

/-- The splitting gap is strictly positive almost everywhere for Lebesgue measure. -/
theorem rareSplitGap_pos_ae : ∀ᵐ z : Space3 × Space3 ∂volume, 0 < rareSplitGap z := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const rareSplitGap_continuous.measurable)).mpr
  filter_upwards [Measure.ae_ne (volume : Measure Space3) 0] with k hk
  let M := ℝ ∙ k
  have hM : M ≠ ⊤ := by
    intro he
    have h : Module.finrank ℝ M = 1 := finrank_span_singleton hk
    rw [he, finrank_top, finrank_euclideanSpace_fin] at h
    omega
  have hnull : ∀ᵐ p ∂volume, p ∉ M := by
    rw [ae_iff]
    simp only [not_not]
    change (volume : Measure Space3) (M : Set Space3) = 0
    exact Measure.addHaar_submodule _ M hM
  filter_upwards [hnull] with p hp
  change 0 < ‖k‖ + ‖p‖ - ‖k + p‖
  apply sub_pos.mpr
  refine lt_of_le_of_ne (norm_add_le k p) fun he => hp ?_
  have hv := norm_add_eq_iff_real.mp he
  have hm : ‖p‖ • k ∈ M := M.smul_mem _ (Submodule.mem_span_singleton_self k)
  rw [hv] at hm
  have hz : (‖k‖ : ℝ) ≠ 0 := (norm_pos_iff.mpr hk).ne'
  simpa only [smul_smul, inv_mul_cancel₀ hz, one_smul] using M.smul_mem (‖k‖⁻¹) hm

private theorem planeTriple_ne_zero_ae : ∀ᵐ z : Space3 × Space3 ∂volume, ∀ i, planeTriple z i ≠ 0 :=
  (eventually_all.mpr fun i : Fin 3 =>
    (plane_leg_quasiMeasurePreserving i).ae (Measure.ae_ne (volume : Measure Space3) 0))

private theorem cutStep_bounds (cut : ShearCut) (u : ℝ) : cut.mu u ∈ Icc 0 1 := by
  have h₀ := cut.step.2.1 (min u 1) (min_le_right _ _)
  have h₁ := cut.step.2.2 (max u 2) (le_max_right _ _)
  exact ⟨h₀ ▸ cut.step.1 (min_le_left u 1), h₁ ▸ cut.step.1 (le_max_left u 2)⟩

private def cutDyad (first j : ℕ) : ℝ := (2 : ℝ) ^ (j + first)

private theorem cutDyad_pos (first j : ℕ) : 0 < cutDyad first j := by
  unfold cutDyad
  positivity

private theorem dyadicTail_one {ρ : ℝ → ℝ} {a t : ℝ} (first : ℕ)
    (hpart : HasSum (fun j : ℤ => ρ ((2 : ℝ) ^ j * t)) 1)
    (hlo : ∀ u, ρ u ≠ 0 → a < u) (ht : 0 < t) (hfirst : (2 : ℝ) ^ first * t ≤ 2 * a) :
    (∑' j : ℕ, ρ (cutDyad first j * t)) = 1 := by
  let e (j : ℕ) : ℤ := ((j + first : ℕ) : ℤ)
  have he : Function.Injective e := fun i j h => Nat.add_right_cancel (Int.ofNat.inj h)
  rw [← hpart.tsum_eq]
  have h := he.tsum_eq (f := fun j : ℤ => ρ ((2 : ℝ) ^ j * t)) (show
      Function.support _ ⊆ range e from by
    intro j hj
    have hlow := hlo _ (Function.mem_support.mp hj)
    have hj₀ : (first : ℤ) ≤ j := by
      by_contra! hn
      have hp : (2 : ℝ) ^ j ≤ 2 ^ ((first : ℤ) - 1) :=
        zpow_le_zpow_right₀ (by norm_num) (Int.le_sub_one_of_lt hn)
      have hmul := mul_le_mul_of_nonneg_right hp ht.le
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_one, div_mul_eq_mul_div] at hmul
      linarith
    refine ⟨(j - first).toNat, ?_⟩
    simp only [e, Nat.cast_add, Int.toNat_of_nonneg (sub_nonneg.mpr hj₀)]
    omega)
  simpa only [e, cutDyad, zpow_natCast] using h

private theorem dyadicWeighted_bounds {ρ : ℝ → ℝ} (first : ℕ)
    (hρ : ∀ t, 0 ≤ ρ t) (hρ₀ : ρ 0 = 0)
    (hpart : ∀ t > 0, HasSum (fun j : ℤ => ρ ((2 : ℝ) ^ j * t)) 1)
    {t : ℝ} (ht : 0 ≤ t) (g : ℕ → ℝ) (hg : ∀ j, g j ∈ Icc 0 1) :
    (∑' j, ρ (cutDyad first j * t) * g j) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun j => mul_nonneg (hρ _) (hg j).1, ?_⟩
  rcases ht.eq_or_lt with ht | ht
  · simp [← ht, hρ₀]
  · let e (j : ℕ) : ℤ := ((j + first : ℕ) : ℤ)
    have he : Function.Injective e := fun i j h => Nat.add_right_cancel (Int.ofNat.inj h)
    have hwhole := hpart t ht
    have hsum : Summable (fun j => ρ (cutDyad first j * t)) := by
      simpa only [e, cutDyad, Function.comp_def, zpow_natCast] using hwhole.summable.comp_injective he
    have hle (j : ℕ) : ρ (cutDyad first j * t) * g j ≤ ρ (cutDyad first j * t) :=
      mul_le_of_le_one_right (hρ _) (hg j).2
    have hweighted := hsum.of_nonneg_of_le (fun j => mul_nonneg (hρ _) (hg j).1) hle
    refine (hweighted.tsum_le_tsum hle hsum).trans ?_
    rw [← hwhole.tsum_eq]
    exact Summable.tsum_le_tsum_of_inj e he (fun _ _ => hρ _) (fun j => by
      simp only [e, cutDyad, zpow_natCast, le_refl]) hsum hwhole.summable

private theorem invScale_eventually_nonneg (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) :
    ∀ᶠ n in atTop, 0 < L n :=
  hL.eventually_gt_atTop 0

private theorem activeDyads_eventually (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    {a radius : ℝ} (ha : 0 < a) (hr : 0 < radius) (first : ℕ)
    {P : ℝ → Prop} (hP : ∀ᶠ t in atTop, P t) :
    ∀ᶠ n in atTop, ∀ j, a < cutDyad first j * ((L n)⁻¹ * radius) → P (cutDyad first j) := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp hP
  filter_upwards [hL.eventually_ge_atTop (R * radius / a), invScale_eventually_nonneg L hL]
    with n hlarge hn j hj
  apply hR
  have h₁ : R * radius ≤ L n * a := (div_le_iff₀ ha).mp hlarge
  have h₂ : a * L n ≤ cutDyad first j * radius := by
    rw [inv_mul_eq_div, ← mul_div_assoc] at hj
    exact ((lt_div_iff₀ hn).mp hj).le
  exact le_of_mul_le_mul_right (h₁.trans (by simpa only [mul_comm (L n)] using h₂)) hr

private theorem scaledTail_eventually (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    {radius a : ℝ} (ha : 0 < a) (first : ℕ) :
    ∀ᶠ n in atTop, (2 : ℝ) ^ first * ((L n)⁻¹ * radius) ≤ 2 * a := by
  have h : Tendsto (fun n => (2 : ℝ) ^ first * ((L n)⁻¹ * radius)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul, mul_zero] using ((tendsto_inv_atTop_zero.comp hL).mul_const radius).const_mul
      ((2 : ℝ) ^ first)
  exact (h.eventually (gt_mem_nhds (show (0 : ℝ) < 2 * a by positivity))).mono fun _ hn => hn.le

/-- The actual cubic shear multiplier, evaluated on the comoving tensor and scalar momenta. -/
def rareShearFilter (cut : ShearCut) (L : ℝ) (z : Space3 × Space3) : ℝ :=
  cut.weight (planeTriple (L⁻¹ • z))

theorem rareShearFilter_measurable (cut : ShearCut) (L : ℝ) :
    Measurable (rareShearFilter cut L) :=
  (measurable_weight cut).comp (rarePlane_continuous.measurable.comp (measurable_const_smul _))

theorem rareShearFilter_contract (cut : ShearCut) (L : ℝ) (z : Space3 × Space3) :
    ‖rareShearFilter cut L z‖ ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := weight_bounds cut (planeTriple (L⁻¹ • z))
  simpa only [rareShearFilter, Real.norm_of_nonneg h₀] using h₁

/-- The shear cutoff is eventually exactly one at every triple of nonzero momenta. -/
theorem rareShearFilter_eventually_one (cut : ShearCut) (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) (z : Space3 × Space3) (hz : ∀ i, planeTriple z i ≠ 0) :
    ∀ᶠ n in atTop, rareShearFilter cut (L n) z = 1 := by
  let k := planeTriple z
  let radius := rareTripleRadius k
  have hr : 0 < radius := rareTripleRadius_pos k (hz 0)
  have hlo (u : ℝ) (hu : cut.rho u ≠ 0) : (1 / 2 : ℝ) < u :=
    (cut.support (subset_tsupport _ (Function.mem_support.mpr hu))).1
  have hplus : Tendsto (fun t : ℝ => 2 + t) atTop atTop :=
    tendsto_atTop_mono (fun t : ℝ => le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)) tendsto_id
  have hlog : Tendsto (fun t : ℝ => Real.sqrt (Real.log (2 + t))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hplus)
  have hlegs : ∀ᶠ t : ℝ in atTop, ∀ i : Fin 3,
      4 * radius / ‖k i‖ ≤ Real.sqrt (Real.log (2 + t)) :=
    eventually_all.mpr fun i => hlog.eventually_ge_atTop _
  filter_upwards [invScale_eventually_nonneg L hL, scaledTail_eventually L hL (radius := radius)
      (by norm_num : (0 : ℝ) < 1/2) cut.first,
    activeDyads_eventually L hL (by norm_num : (0 : ℝ) < 1/2) hr cut.first hlegs] with n hn htail hlegs
  let t := (L n)⁻¹ * radius
  have ht : 0 < t := mul_pos (inv_pos.mpr hn) hr
  have hsum := dyadicTail_one cut.first (cut.partition t ht) hlo ht htail
  refine Eq.trans (tsum_congr fun j => ?_) hsum
  have hrad : rareTripleRadius (planeTriple ((L n)⁻¹ • z)) = t := by
    rw [rarePlane_smul, rareTripleRadius_smul (inv_nonneg.mpr hn.le)]
  change cut.rho (cutDyad cut.first j * rareTripleRadius (planeTriple ((L n)⁻¹ • z))) *
      (∏ i, cut.mu (cutDyad cut.first j * Real.sqrt (Real.log (2 + cutDyad cut.first j)) *
        ‖planeTriple ((L n)⁻¹ • z) i‖)) = cut.rho (cutDyad cut.first j * t)
  rw [hrad]
  by_cases hj : cut.rho (cutDyad cut.first j * t) = 0
  · simp [hj]
  · have hactive := hlo _ hj
    have hi (i : Fin 3) : cut.mu (cutDyad cut.first j * Real.sqrt (Real.log (2 + cutDyad cut.first j)) *
        ‖planeTriple ((L n)⁻¹ • z) i‖) = 1 := by
      apply cut.step.2.2
      have hk : 0 < ‖k i‖ := norm_pos_iff.mpr (hz i)
      have hh := (div_le_iff₀ hk).mp (hlegs j hactive i)
      rw [rarePlane_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
      calc
        2 = 4 * (1 / 2 : ℝ) := by norm_num
        _ ≤ 4 * (cutDyad cut.first j * t) := mul_le_mul_of_nonneg_left hactive.le (by norm_num)
        _ = (cutDyad cut.first j * (L n)⁻¹) * (4 * radius) := by dsimp only [t]; ring
        _ ≤ (cutDyad cut.first j * (L n)⁻¹) *
            (Real.sqrt (Real.log (2 + cutDyad cut.first j)) * ‖k i‖) :=
          mul_le_mul_of_nonneg_left hh (mul_nonneg (cutDyad_pos _ _).le (inv_nonneg.mpr hn.le))
        _ = _ := by change _ = _ * _ * ((L n)⁻¹ * ‖k i‖); ring
    simp only [hi, Finset.prod_const_one, mul_one]

theorem rareShearFilter_tendsto_ae (cut : ShearCut) (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) :
    ∀ᵐ z ∂volume, Tendsto (fun n => rareShearFilter cut (L n) z) atTop (𝓝 1) := by
  filter_upwards [planeTriple_ne_zero_ae] with z hz
  exact tendsto_const_nhds.congr' ((rareShearFilter_eventually_one cut L hL z hz).mono fun _ h => h.symm)

/-- The partition and late-shell schedule of the prescribed splitting cutoff.
The dyadic lower bound is independent of the shear cutoff. -/
structure RareGapCut where
  rho : ℝ → ℝ
  smooth : ∀ n : ℕ, ContDiff ℝ n rho
  support : tsupport rho ⊆ Ioo (1 / 4 : ℝ) 1
  nonneg : ∀ t, 0 ≤ rho t
  partition : ∀ t > 0, HasSum (fun j : ℤ => rho ((2 : ℝ) ^ j * t)) 1
  first : ℕ
  firstStage : ℕ
  stage : ℝ → ℕ
  stage_tendsto : Tendsto stage atTop atTop

/-- A splitting partition supported on `(1/4, 1)` can use the shear partition
at twice the argument. The shell schedule is supplied independently. -/
def RareGapCut.ofShear (cut : ShearCut) (first firstStage : ℕ)
    (stage : ℝ → ℕ) (hstage : Tendsto stage atTop atTop) : RareGapCut where
  rho t := cut.rho (2 * t)
  smooth n := (cut.smooth n).1.comp (by fun_prop)
  support := by
    have hs : tsupport (fun t : ℝ => cut.rho (2 * t)) ⊆
        (fun t : ℝ => 2 * t) ⁻¹' tsupport cut.rho := by
      apply closure_minimal _ (isClosed_closure.preimage (by fun_prop))
      intro t ht
      exact subset_tsupport _ (Function.mem_support.mpr (Function.mem_support.mp ht))
    intro t ht
    have h := cut.support (hs ht)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  nonneg t := cut.positive (2 * t)
  partition t ht := by
    convert cut.partition (2 * t) (by positivity) using 1
    ext j
    congr 1
    ring
  first := first
  firstStage := firstStage
  stage := stage
  stage_tendsto := hstage

private def gapStageWidth (D : RareGapCut) (t : ℝ) : ℝ :=
  2 + Real.log (1 + Real.log (D.stage t : ℝ))

private theorem gapStageWidth_tendsto (D : RareGapCut) : Tendsto (gapStageWidth D) atTop atTop := by
  have hs : Tendsto (fun t => (D.stage t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp D.stage_tendsto
  have hl := Real.tendsto_log_atTop.comp hs
  have hl₁ : Tendsto (fun t => 1 + Real.log (D.stage t : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) hl
  exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by norm_num))
    (Real.tendsto_log_atTop.comp hl₁)

private def rareGapFactor (cut : ShearCut) (D : RareGapCut) (t : ℝ)
    (z : Space3 × Space3) : ℝ :=
  if D.firstStage ≤ D.stage t then
    let radius := rareTripleRadius (planeTriple z)
    let a := gapStageWidth D t
    cut.mu (a * rareSplitGap z / radius) *
      ∏ i, cut.mu (a * ‖planeTriple z i‖ / radius)
  else 0

private theorem rareGapFactor_bounded (cut : ShearCut) (D : RareGapCut) (t : ℝ)
    (z : Space3 × Space3) : rareGapFactor cut D t z ∈ Icc 0 1 := by
  unfold rareGapFactor
  split
  · dsimp only
    refine ⟨mul_nonneg (cutStep_bounds cut _).1 (Finset.prod_nonneg fun _ _ => (cutStep_bounds cut _).1),
      (mul_le_of_le_one_right (cutStep_bounds cut _).1
        (Finset.prod_le_one₀ (fun _ _ => (cutStep_bounds cut _).1)
          (fun _ _ => (cutStep_bounds cut _).2))).trans (cutStep_bounds cut _).2⟩
  · exact ⟨le_rfl, zero_le_one⟩

private theorem rareGapFactor_measurable (cut : ShearCut) (D : RareGapCut) (t : ℝ) :
    Measurable (rareGapFactor cut D t) := by
  unfold rareGapFactor
  split
  · dsimp only
    have hr : Measurable (fun z => rareTripleRadius (planeTriple z)) :=
      rareTripleRadius_continuous.measurable.comp rarePlane_continuous.measurable
    have hμ := (cut.smooth 0).2.continuous.measurable
    refine (hμ.comp ((measurable_const.mul rareSplitGap_continuous.measurable).div hr)).mul ?_
    exact Finset.univ.measurable_prod fun i _ => hμ.comp
      ((measurable_const.mul (((continuous_apply i).comp rarePlane_continuous).norm.measurable)).div hr)
  · exact measurable_const

/-- The gap cutoff with its prescribed two-frequency gap and three leg factors. The ratio
cancels the common factor of Planck's constant in the gap. -/
def rareGapFilter (cut : ShearCut) (D : RareGapCut) (L : ℝ) (z : Space3 × Space3) : ℝ :=
  let p := L⁻¹ • z
  ∑' j : ℕ, D.rho (cutDyad D.first j * rareTripleRadius (planeTriple p)) *
    rareGapFactor cut D (cutDyad D.first j) p

theorem rareGapFilter_measurable (cut : ShearCut) (D : RareGapCut) (L : ℝ) :
    Measurable (rareGapFilter cut D L) := by
  unfold rareGapFilter
  have hscale : Measurable (fun z : Space3 × Space3 => L⁻¹ • z) := measurable_const_smul _
  have hr : Measurable (fun z : Space3 × Space3 => rareTripleRadius (planeTriple (L⁻¹ • z))) :=
    rareTripleRadius_continuous.measurable.comp (rarePlane_continuous.measurable.comp hscale)
  refine Measurable.tsum fun j => ?_
  exact (((D.smooth 0).continuous.measurable).comp (measurable_const.mul hr)).mul
    ((rareGapFactor_measurable cut D _).comp hscale)

private theorem gapRhoLower (D : RareGapCut) (t : ℝ) (ht : D.rho t ≠ 0) : 1 / 4 < t :=
  (D.support (subset_tsupport _ (Function.mem_support.mpr ht))).1

theorem rareGapFilter_contract (cut : ShearCut) (D : RareGapCut) (L : ℝ) (z : Space3 × Space3) :
    ‖rareGapFilter cut D L z‖ ≤ 1 := by
  have hρ₀ : D.rho 0 = 0 := by
    by_contra h
    have := gapRhoLower D 0 h
    norm_num at this
  let p := L⁻¹ • z
  obtain ⟨h₀, h₁⟩ := dyadicWeighted_bounds D.first D.nonneg hρ₀ D.partition
    (rareTripleRadius_nonneg (planeTriple p)) (fun j => rareGapFactor cut D (cutDyad D.first j) p)
    (fun j => rareGapFactor_bounded cut D (cutDyad D.first j) p)
  change 0 ≤ rareGapFilter cut D L z at h₀
  rw [Real.norm_of_nonneg h₀]
  exact h₁

private theorem rareGapFactor_eventually_one (cut : ShearCut) (D : RareGapCut)
    (z : Space3 × Space3) (hz : ∀ i, planeTriple z i ≠ 0) (hgap : 0 < rareSplitGap z) :
    ∀ᶠ t in atTop, ∀ d > (0 : ℝ), rareGapFactor cut D t (d • z) = 1 := by
  let radius := rareTripleRadius (planeTriple z)
  have hr : 0 < radius := rareTripleRadius_pos _ (hz 0)
  have hwidth := gapStageWidth_tendsto D
  have hlim : ∀ᶠ t in atTop, ∀ i : Fin 3, 2 * radius / ‖planeTriple z i‖ ≤ gapStageWidth D t :=
    eventually_all.mpr fun _ => hwidth.eventually_ge_atTop _
  filter_upwards [D.stage_tendsto.eventually_ge_atTop D.firstStage,
    hwidth.eventually_ge_atTop (2 * radius / rareSplitGap z), hlim] with t ht hg hl d hd
  have hrad : rareTripleRadius (planeTriple (d • z)) = d * radius := by
    rw [rarePlane_smul, rareTripleRadius_smul hd.le]
  have hg' : rareSplitGap (d • z) = d * rareSplitGap z := rareSplitGap_smul hd.le z
  have hleg (i : Fin 3) : ‖planeTriple (d • z) i‖ = d * ‖planeTriple z i‖ := by
    rw [rarePlane_smul, norm_smul, Real.norm_of_nonneg hd.le]
  have hμgap : cut.mu (gapStageWidth D t * rareSplitGap (d • z) /
      rareTripleRadius (planeTriple (d • z))) = 1 := by
    apply cut.step.2.2
    rw [hrad, hg', ← mul_assoc, mul_comm (gapStageWidth D t) d, mul_assoc, mul_div_mul_left _ _ hd.ne']
    exact (le_div_iff₀ hr).mpr ((div_le_iff₀ hgap).mp hg)
  have hμleg (i : Fin 3) : cut.mu (gapStageWidth D t * ‖planeTriple (d • z) i‖ /
      rareTripleRadius (planeTriple (d • z))) = 1 := by
    apply cut.step.2.2
    rw [hrad, hleg, ← mul_assoc, mul_comm (gapStageWidth D t) d, mul_assoc, mul_div_mul_left _ _ hd.ne']
    exact (le_div_iff₀ hr).mpr ((div_le_iff₀ (norm_pos_iff.mpr (hz i))).mp (hl i))
  simp only [rareGapFactor, ite_eq_left ht, hμgap, hμleg, Finset.prod_const_one, mul_one]

/-- At fixed nonzero legs with strictly positive gap, the filtered gap term is
eventually on the exact dyadic plateau. -/
theorem rareGapFilter_eventually_one (cut : ShearCut) (D : RareGapCut) (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) (z : Space3 × Space3) (hz : ∀ i, planeTriple z i ≠ 0)
    (hgap : 0 < rareSplitGap z) :
    ∀ᶠ n in atTop, rareGapFilter cut D (L n) z = 1 := by
  let radius := rareTripleRadius (planeTriple z)
  have hr : 0 < radius := rareTripleRadius_pos _ (hz 0)
  filter_upwards [invScale_eventually_nonneg L hL, scaledTail_eventually L hL (radius := radius)
      (by norm_num : (0 : ℝ) < 1/4) D.first,
    activeDyads_eventually L hL (by norm_num : (0 : ℝ) < 1/4) hr D.first
      (rareGapFactor_eventually_one cut D z hz hgap)] with n hn htail hfactor
  let t := (L n)⁻¹ * radius
  have ht : 0 < t := mul_pos (inv_pos.mpr hn) hr
  have hsum := dyadicTail_one D.first (D.partition t ht) (gapRhoLower D) ht htail
  unfold rareGapFilter
  refine Eq.trans (tsum_congr fun j => ?_) hsum
  have hrad : rareTripleRadius (planeTriple ((L n)⁻¹ • z)) = t := by
    rw [rarePlane_smul, rareTripleRadius_smul (inv_nonneg.mpr hn.le)]
  rw [hrad]
  by_cases hj : D.rho (cutDyad D.first j * t) = 0
  · simp [hj]
  · rw [hfactor j (gapRhoLower D _ hj) _ (inv_pos.mpr hn), mul_one]

theorem rareGapFilter_tendsto_ae (cut : ShearCut) (D : RareGapCut) (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) :
    ∀ᵐ z ∂volume, Tendsto (fun n => rareGapFilter cut D (L n) z) atTop (𝓝 1) := by
  filter_upwards [planeTriple_ne_zero_ae, rareSplitGap_pos_ae] with z hz hgap
  exact tendsto_const_nhds.congr' ((rareGapFilter_eventually_one cut D L hL z hz hgap).mono fun _ h => h.symm)

/-- Both of the precise cubic filters meet the scalar inputs of the rare graph
limit, using the activation cutoff carried by the realization. -/
theorem rareScalarFilters_spec {c : Constants} (x : Realized c) (D : RareGapCut) (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) :
    let cut := x.θ.boundary.cut.cut
    let cA := fun n => rareShearFilter cut (L n)
    let cG := fun n => rareGapFilter cut D (L n)
    (∀ n, Measurable (cA n)) ∧ (∀ n, Measurable (cG n)) ∧
      (∀ n, ∀ᵐ z ∂volume, ‖cA n z‖ ≤ 1) ∧ (∀ n, ∀ᵐ z ∂volume, ‖cG n z‖ ≤ 1) ∧
      (∀ᵐ z ∂volume, Tendsto (fun n => cA n z) atTop (𝓝 1)) ∧
      (∀ᵐ z ∂volume, Tendsto (fun n => cG n z) atTop (𝓝 1)) :=
  ⟨fun _ => rareShearFilter_measurable _ _, fun _ => rareGapFilter_measurable _ _ _,
    fun _ => ae_of_all _ (rareShearFilter_contract _ _), fun _ => ae_of_all _ (rareGapFilter_contract _ _ _),
    rareShearFilter_tendsto_ae _ L hL, rareGapFilter_tendsto_ae _ D L hL⟩

private theorem invScale_tendsto_nhdsGT (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    {d : ℝ} (hd : 0 < d) : Tendsto (fun n => d * (L n)⁻¹) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, (invScale_eventually_nonneg L hL).mono fun _ hn => mul_pos hd (inv_pos.mpr hn)⟩
  simpa only [Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp hL).const_mul d

/-- The signed angular edge becomes exactly one at fixed positive angle as its scale goes
to zero by inverse dilation. -/
theorem scatteringEdge_rescaled_one (A : CollisionData) (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    {w v : ℝ} (hw : 0 < w) (hv : 0 < v) :
    ∀ᶠ n in atTop, edgeQ A.χ (w / L n) v = 1 := by
  have hs := (invScale_tendsto_nhdsGT L hL hw).eventually (Scattering.edgeQ_uniform A v hv)
  exact hs.mono fun n hn => by simpa only [div_eq_mul_inv] using hn v le_rfl

/-- The ordinary window on compact hard conserving shell pairs has its exact uncut value
under sufficiently large inverse dilation. -/
theorem scatteringOrdinaryWindow_rescaled_one {r s : ℕ} (A : CollisionData) (c : Constants)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) {P : Set (Shell r)} {Q : Set (Shell s)}
    (h : Hard P Q) :
    ∀ᶠ n in atTop, ∀ p ∈ P, ∀ q ∈ Q, (∑ i, signedLegs p q i) = 0 →
      ordinaryWindow A c ((L n)⁻¹ • p) ((L n)⁻¹ • q) = 1 := by
  simpa only [one_mul] using
    (invScale_tendsto_nhdsGT L hL (d := 1) zero_lt_one).eventually (Scattering.ordinary_hard A c h)

end QG.Scalar.Fields
