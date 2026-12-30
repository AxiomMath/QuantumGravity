import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularOpeningCutJets
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A Cartesian ball gives a polynomial lower bound for the original stored normalization. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.BindingRanges
open QG.ScalarModel.BH hiding count
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Microscopic.StoredAngularNormalization

open StoredPartnerColumns (count)
open StoredPartnerRegularity StoredPolygonCoordinates StoredPartnerGeometry
open StoredAngularExplicitSeeds StoredAngularFrameDerivatives StoredAngularFixedSelectors
open StoredAngularOpeningCutJets (labelCut cutCoefficient_eq)
open private count_pos count_bounds leg leg_diff leg_seed angularGate angularGate_smooth
  seedDet_pos cutCoefficient cutData from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularUniformCut
open private regular_nhds from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerRegularity
open private gate pairCut_nonzero from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularCut
open private mass pull_smooth pull_compact from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerHalfDensity

variable {n : ℕ} {c : Constants} {odd : Bool}

private theorem radius_smul {a : ℝ} (ha : 0 < a) (u : Shell n) :
    radius c (a • u) = a * radius c u := by
  simp only [radius, centred_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos ha, ← Finset.mul_sum]
  ring

private theorem slope_smul {a : ℝ} (ha : 0 < a) (u : Shell n) :
    StoredPartnerRegularity.slope (a • u) = StoredPartnerRegularity.slope u := by
  unfold StoredPartnerRegularity.slope
  rw [shape_smul ha]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos ha, mul_div_mul_left _ _ ha.ne']

private theorem regular_smul {a : ℝ} (ha : 0 < a) {u : Shell n} (hu : Regular c u) :
    Regular c (a • u) := by
  refine ⟨fun j => smul_ne_zero ha.ne' (hu.1 j), ?_, ?_, ?_⟩
  · rw [centred_smul]
    exact fun j => smul_ne_zero ha.ne' (hu.2.1 j)
  · rw [radius_smul ha]
    exact mul_pos ha hu.2.2.1
  · rw [slope_smul ha]
    exact hu.2.2.2

private theorem halfDensity_sq_smul (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    {u : Shell n} (hu : Regular c u) :
    EmissionProfile.halfDensity c (a • u)^2 =
      a^(3*n-4) * EmissionProfile.halfDensity c u^2 := by
  rw [halfDensity_eq hn (regular_smul ha hu), halfDensity_eq hn hu,
    Real.sq_sqrt (div_nonneg (pow_nonneg (regular_smul ha hu).2.2.1.le _) (regular_smul ha hu).2.2.2.le),
    Real.sq_sqrt (div_nonneg (pow_nonneg hu.2.2.1.le _) hu.2.2.2.le),
    radius_smul ha, slope_smul ha, mul_pow, mul_div_assoc]

private def seed (odd : Bool) : Shell (count odd) := normalized odd (1/10000)

private theorem seed_physical (c : Constants) :
    physicalSeed c c.length odd (1/10000) = seed odd := by
  simp only [physicalSeed, seed, div_self (length_pos c).ne', one_smul]

private theorem seed_regular (c : Constants) (odd : Bool) : Regular c (seed odd) := by
  have h := (physicalSeed_read c (length_pos c) (by norm_num : (0:ℝ) ≤ 1/10000) le_rfl odd).1
  rw [seed_physical] at h
  apply regular_of_momentum c (count_pos odd)
  intro j
  have hL := abs_le.mp (normalized_length (odd := odd) (by norm_num : (0:ℝ) ≤ 1/10000) le_rfl j)
  have hj : 0 < ‖seed odd j‖ := by
    by_contra! hz
    have hzero := le_antisymm hz (norm_nonneg _)
    change ‖normalized odd (1/10000) j‖ = 0 at hzero
    rw [hzero, mul_zero] at hL
    linarith only [hL.1]
  rw [h, norm_zero, zero_div, frequency]
  exact mul_pos (length_pos c) hj

private def amplitude (odd : Bool) (y : Shell (count odd)) : ℂ :=
  (↑(∏ j, leg odd (y j)) : ℂ) * angularGate odd y

private theorem amplitude_continuous (odd : Bool) : Continuous (amplitude odd) := by
  have hleg : Continuous (fun y : Shell (count odd) => ∏ j, leg odd (y j)) :=
    continuous_finsetProd _ fun j _ => (leg_diff odd).continuous.comp (continuous_apply j)
  exact (Complex.ofRealCLM.continuous.comp hleg).mul (angularGate_smooth odd).continuous

private theorem amplitude_seed_ne (odd : Bool) : amplitude odd (seed odd) ≠ 0 := by
  have hgate : angularGate odd (seed odd) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact pairCut_nonzero (seedDet_pos odd) (abs_of_pos (seedDet_pos odd))
  simpa only [amplitude, seed, leg_seed, Finset.prod_const_one, Complex.ofReal_one, one_mul]
    using hgate

private theorem seed_neighborhood (c : Constants) (odd : Bool) :
    ∃ b L H : ℝ, 0 < b ∧ b ≤ 1/14 ∧ 0 < L ∧ 0 < H ∧
      ∀ u ∈ ball (seed odd) b, Regular c u ∧ L ≤ ‖amplitude odd (shape u)‖^2 ∧
        EmissionProfile.halfDensity c u^2 ≤ H := by
  let u₀ := seed odd
  have hr : Regular c u₀ := seed_regular c odd
  have hy : shape u₀ = u₀ := by
    have h := (physicalSeed_read c (length_pos c) (by norm_num : (0:ℝ) ≤ 1/10000) le_rfl odd).2.2
    rwa [seed_physical] at h
  let L := ‖amplitude odd (shape u₀)‖^2 / 2
  let H := EmissionProfile.halfDensity c u₀^2 + 1
  have hA : 0 < ‖amplitude odd (shape u₀)‖^2 := by
    rw [hy]
    exact pow_pos (norm_pos_iff.mpr (amplitude_seed_ne odd)) _
  have hL : 0 < L := div_pos hA (by norm_num)
  have hH : 0 < H := by dsimp [H]; positivity
  have h₁ : ∀ᶠ u in 𝓝 u₀, L < ‖amplitude odd (shape u)‖^2 :=
    (((amplitude_continuous odd).continuousAt.comp
      (shape_contDiffAt (c := c) hr.2.1 hr.2.2.1.ne').continuousAt).norm.pow 2).eventually
      (eventually_gt_nhds (show L < ‖amplitude odd (shape u₀)‖^2 by dsimp [L]; linarith))
  have h₂ : ∀ᶠ u in 𝓝 u₀, EmissionProfile.halfDensity c u^2 < H :=
    ((halfDensity_contDiffAt (count_pos odd) hr).continuousAt.pow 2).eventually
      (eventually_lt_nhds (show EmissionProfile.halfDensity c u₀^2 < H by dsimp [H]; linarith))
  have he : ∀ᶠ u in 𝓝 u₀, Regular c u ∧ L ≤ ‖amplitude odd (shape u)‖^2 ∧
      EmissionProfile.halfDensity c u^2 ≤ H := by
    filter_upwards [regular_nhds hr, h₁, h₂] with u hu ha hh
    exact ⟨hu, ha.le, hh.le⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨min ρ (1/14), L, H, lt_min hρ (by norm_num), min_le_right _ _, hL, hH, ?_⟩
  exact fun u hu => hball u (ball_subset_ball (min_le_left _ _) hu)

private theorem label_variation (c : Constants) (k l : Shell n) :
    ‖Body.momentum c k - Body.momentum c l‖ ≤ (n:ℝ)*c.length*dist k l ∧
      |Body.energy c k - Body.energy c l| ≤ (n:ℝ)*c.length*dist k l := by
  have hlegs (j : Fin n) : ‖k j-l j‖ ≤ dist k l :=
    (norm_le_pi_norm (k-l) j).trans_eq (dist_eq_norm k l).symm
  constructor
  · simp only [Body.momentum, ← smul_sub, ← Finset.sum_sub_distrib,
      norm_smul, Real.norm_eq_abs, abs_of_pos (length_pos c)]
    calc
      _ ≤ c.length * ∑ j, ‖k j-l j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (length_pos c).le
      _ ≤ c.length * ∑ _j : Fin n, dist k l :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hlegs j) (length_pos c).le
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · simp only [Body.energy, frequency, ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_pos (length_pos c)]
    calc
      _ ≤ c.length * ∑ j, |‖k j‖-‖l j‖| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (length_pos c).le
      _ ≤ c.length * ∑ _j : Fin n, dist k l :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => (abs_norm_sub_norm_le _ _).trans (hlegs j)) (length_pos c).le
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private theorem labelCut_one {e δ : ℝ} {hδ : 0 < δ} {p : Space3} {E : ℝ}
    (hp : ‖p‖ ≤ δ/2) (hE : |E-e| ≤ δ/2) : labelCut e hδ (p, E) = 1 := by
  have h₁ : momentumCut hδ p = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    have hsq := pow_le_pow_left₀ (norm_nonneg p) hp 2
    change ‖p‖^2 ≤ δ^2/2
    nlinarith only [hsq, sq_nonneg δ]
  have h₂ : energyCut e hδ E = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact hE
  simp only [labelCut, h₁, h₂, mul_one]

private theorem width_le_price {e δ : ℝ} (he : 0 < e) (hsmall : δ ≤ e/(64*count odd)) :
    δ ≤ e := by
  apply hsmall.trans
  apply div_le_self he.le
  linarith only [count_bounds odd |>.1]

private theorem ball_lower (c : Constants) (odd : Bool) :
    ∃ b L H : ℝ, 0 < b ∧ 0 < L ∧ 0 < H ∧
      ∀ {e δ : ℝ}, 0 < e → ∀ (hδ : 0 < δ), δ ≤ e/(64*count odd) →
        ∀ k ∈ ball (physicalSeed c e odd (1/10000)) ((b/c.length)*δ),
          L / (H*(e/c.length)^(3*count odd-4)) ≤ ‖pull c (cutCoefficient e odd hδ) k‖^2 := by
  obtain ⟨b, L, H, hb, hb', hL, hH, hlocal⟩ := seed_neighborhood c odd
  refine ⟨b, L, H, hb, hL, hH, ?_⟩
  intro e δ he hδ hsmall k hk
  let a := e/c.length
  let k₀ := physicalSeed c e odd (1/10000)
  let u : Shell (count odd) := a⁻¹ • k
  have ha : 0 < a := div_pos he (length_pos c)
  have hku : a • u = k := by
    simp only [u, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hk₀ : a • seed odd = k₀ := rfl
  have hd : dist k k₀ = a * dist u (seed odd) := by
    rw [← hku, ← hk₀, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
      ← dist_eq_norm]
  have hkdist : dist k k₀ < (b/c.length)*δ := hk
  have hu : u ∈ ball (seed odd) b := by
    apply mem_ball.mpr
    by_contra! h
    have hge : a * b ≤ dist k k₀ := hd ▸ mul_le_mul_of_nonneg_left h ha.le
    have hbscale : (b/c.length)*δ ≤ a*b := by
      dsimp [a]
      calc
        _ ≤ (b/c.length)*e := mul_le_mul_of_nonneg_left (width_le_price he hsmall)
          (div_nonneg hb.le (length_pos c).le)
        _ = _ := by ring
    exact (not_lt_of_ge (hbscale.trans hge)) hkdist
  obtain ⟨hreg, hump, hhd⟩ := hlocal u hu
  have hN : (count odd : ℝ) ≤ 7 := (count_bounds odd).2
  have hN₀ : 0 ≤ (count odd : ℝ) := Nat.cast_nonneg _
  have hvar : (count odd : ℝ)*c.length*dist k k₀ ≤ δ/2 := by
    calc
      _ ≤ (count odd : ℝ)*c.length*((b/c.length)*δ) :=
        mul_le_mul_of_nonneg_left hkdist.le (mul_nonneg hN₀ (length_pos c).le)
      _ = ((count odd : ℝ)*b)*δ := by field_simp [(length_pos c).ne']
      _ ≤ _ := by
        have hh := mul_le_mul hN hb' hb.le (by norm_num : (0:ℝ) ≤ 7)
        norm_num at hh
        linarith only [mul_le_mul_of_nonneg_right hh hδ.le]
  obtain ⟨hP₀, hE₀, _⟩ :=
    physicalSeed_read c he (by norm_num : (0:ℝ) ≤ 1/10000) le_rfl odd
  obtain ⟨hp, henergy⟩ := label_variation c k k₀
  change Body.momentum c k₀ = 0 at hP₀
  change Body.energy c k₀ = e at hE₀
  rw [hP₀, sub_zero] at hp
  rw [hE₀] at henergy
  have hcut := labelCut_one (hδ := hδ) (hp.trans hvar) (henergy.trans hvar)
  have hy : shape k = shape u := by rw [← hku, shape_smul ha]
  have hcoef : cutCoefficient e odd hδ (Body.momentum c k) (Body.energy c k) (shape k) =
      amplitude odd (shape u) := by
    rw [cutCoefficient_eq e odd hδ (Body.momentum c k, Body.energy c k), hcut, one_mul, hy]
    rfl
  have hregk : Regular c k := hku ▸ regular_smul ha hreg
  have hhd₀ := halfDensity_pos (count_pos odd) hregk
  have hhd_le : EmissionProfile.halfDensity c k^2 ≤ H*a^(3*count odd-4) := by
    rw [← hku, halfDensity_sq_smul (count_pos odd) ha hreg, mul_comm H]
    exact mul_le_mul_of_nonneg_left hhd (pow_nonneg ha.le _)
  rw [pull, hcoef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hhd₀, div_pow ‖amplitude odd (shape u)‖]
  apply (le_div_iff₀ (sq_pos_of_pos hhd₀)).mpr
  exact (calc
      _ ≤ (L / (H*a^(3*count odd-4))) * (H*a^(3*count odd-4)) :=
        mul_le_mul_of_nonneg_left hhd_le (by positivity)
      _ = L := div_mul_cancel₀ L (mul_pos hH (pow_pos ha _)).ne'
      _ ≤ _ := hump)

private theorem shell_finrank (n : ℕ) : Module.finrank ℝ (Shell n) = 3*n := by
  rw [Module.finrank_pi_fintype]
  simp [finrank_euclideanSpace, mul_comm]

/-- The literal Cartesian Lebesgue integral of the original raw profile has a
fixed positive lower constant, uniform in the price, opening and label width. -/
theorem mass_lower (c : Constants) (odd : Bool) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {s : IdleLaw.Setting} {e m τ C δ : ℝ} (he : 0 < e) (hδ : 0 < δ)
        (hsmall : δ ≤ e/(64*count odd))
        (hband : Icc (e/count odd/2) (2*(e/count odd)) ⊆ BodyPlacement.partnerBand s C)
        (hprice : 2*δ ≤ C*m^(-1+τ)),
        K * δ^(3*count odd) / (e/c.length)^(3*count odd-4) ≤
          mass (cutData (c := c) he hδ hsmall hband hprice) := by
  obtain ⟨b, L, H, hb, hL, hH, hcut⟩ := ball_lower c odd
  let unitBall := ball (0 : Shell (count odd)) 1
  let V := (volume : Measure (Shell (count odd))).real unitBall
  have hV : 0 < V := by
    exact ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne'
      measure_ball_lt_top.ne
  let K := V * (b/c.length)^(3*count odd) * (L/H)
  refine ⟨K, mul_pos (mul_pos hV (pow_pos (div_pos hb (length_pos c)) _)) (div_pos hL hH), ?_⟩
  intro s e m τ C δ he hδ hsmall hband hprice
  let D := cutData (c := c) he hδ hsmall hband hprice
  let R := (b/c.length)*δ
  let a := e/c.length
  let z := physicalSeed c e odd (1/10000)
  let A := ball z R
  let v := L / (H*a^(3*count odd-4))
  let q (k : Shell (count odd)) := ‖pull c D.coefficient k‖^2
  have hR : 0 < R := mul_pos (div_pos hb (length_pos c)) hδ
  have ha : 0 < a := div_pos he (length_pos c)
  have hq : Continuous q := (pull_smooth D).continuous.norm.pow 2
  have hcompact : HasCompactSupport q :=
    (pull_compact D).comp_left (g := fun y : ℂ => ‖y‖^2) (by simp)
  have hi : Integrable (A.indicator (fun _ => v)) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have hm : A.indicator (fun _ => v) ≤ q := by
    intro k
    by_cases hk : k ∈ A
    · rw [indicator_of_mem hk]
      exact hcut he hδ hsmall k hk
    · rw [indicator_of_notMem hk]
      exact sq_nonneg _
  have hint := integral_mono hi (hq.integrable_of_hasCompactSupport hcompact) hm
  rw [integral_indicator_const v measurableSet_ball, smul_eq_mul] at hint
  have hvol : (volume : Measure (Shell (count odd))).real A = R^(3*count odd) * V := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume z hR, shell_finrank, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
    rfl
  change _ ≤ mass D at hint
  rw [hvol] at hint
  convert hint using 1
  dsimp [R, K, v, a]
  rw [mul_pow]
  ring

end QG.Scalar.Microscopic.StoredAngularNormalization
