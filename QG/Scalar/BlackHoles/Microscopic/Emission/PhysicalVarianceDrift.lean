import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalScoreCovariance
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Regularity of the two literal finite-design drift coordinates in Volume V. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical NNReal

namespace QG.Scalar.Microscopic.PhysicalVarianceQuadrature

open QG.Scalar.Barriers
open MainMassReference PhysicalThird

variable {s : IdleLaw.Setting}

/-- The drift in the finite-design mass and entropy coordinates. -/
def physicalDrift (d : Mesh s) (F : Barrier) (z : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then -mainMassRate d F z else mainEntropyRate d F z

/-- The derivative with respect to normalized mass. -/
def physicalDriftDerivative (d : Mesh s) (F : Barrier) (z : ℝ) (i : Fin 2) : ℝ :=
  deriv (fun y => physicalDrift d F y i) z

private def modalDrift (F : Barrier) (mode : ModeIndex) (i : Fin 2)
    (t : ℝ × ℝ × ℝ) : ℝ :=
  let z := t.1 * t.2.1
  let μ := Γ F mode.type mode.degree z / (Real.exp (2 * t.2.2 * z) - 1)
  if i = 0 then -(t.2.1 * μ)
  else (1 + μ) * Real.log (1 + μ) - μ * Real.log μ

private def positiveParameters : Set (ℝ × ℝ × ℝ) :=
  Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0)

private theorem isOpen_positiveParameters : IsOpen positiveParameters :=
  isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_Ioi)

private theorem modalDrift_contDiffOn (F : Barrier) (mode : ModeIndex) (i : Fin 2) :
    ContDiffOn ℝ 2 (modalDrift F mode i) positiveParameters := by
  let z (t : ℝ × ℝ × ℝ) := t.1 * t.2.1
  let den (t : ℝ × ℝ × ℝ) := Real.exp (2 * t.2.2 * z t) - 1
  let μ (t : ℝ × ℝ × ℝ) := Γ F mode.type mode.degree (z t) / den t
  have hz : ContDiff ℝ 2 z := by unfold z; fun_prop
  have hden : ContDiff ℝ 2 den := by unfold den z; fun_prop
  have hz₀ (t : ℝ × ℝ × ℝ) (ht : t ∈ positiveParameters) : 0 < z t :=
    mul_pos ht.1 ht.2.1
  have hden₀ (t : ℝ × ℝ × ℝ) (ht : t ∈ positiveParameters) : 0 < den t :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (mul_pos (by norm_num) ht.2.2) (hz₀ t ht)))
  have hμ : ContDiffOn ℝ 2 μ positiveParameters :=
    ((gamma_smooth F mode.high 2).comp hz.contDiffOn hz₀).div hden.contDiffOn
      (fun t ht => (hden₀ t ht).ne')
  have hμ₀ (t : ℝ × ℝ × ℝ) (ht : t ∈ positiveParameters) : 0 < μ t :=
    div_pos (transmission_bounds F mode.high (hz₀ t ht)).1 (hden₀ t ht)
  by_cases hi : i = 0
  · have he : modalDrift F mode i = fun t => -(t.2.1 * μ t) := by
      funext t
      simp [modalDrift, hi, μ, z, den]
    rw [he]
    exact (contDiffOn_snd.fst.mul hμ).neg
  · have hplus : ContDiffOn ℝ 2 (fun t => 1 + μ t) positiveParameters := contDiffOn_const.add hμ
    have he : modalDrift F mode i = fun t =>
        (1 + μ t) * Real.log (1 + μ t) - μ t * Real.log (μ t) := by
      funext t
      simp [modalDrift, hi, μ, z, den]
    rw [he]
    exact (hplus.mul (hplus.log fun t ht => (add_pos zero_lt_one (hμ₀ t ht)).ne')).sub
      (hμ.mul (hμ.log fun t ht => (hμ₀ t ht).ne'))

private def modalDerivative (F : Barrier) (mode : ModeIndex) (i : Fin 2)
    (t : ℝ × ℝ × ℝ) : ℝ :=
  (fderiv ℝ (modalDrift F mode i) t) (1, 0, 0)

private theorem modalDerivative_contDiffOn (F : Barrier) (mode : ModeIndex) (i : Fin 2) :
    ContDiffOn ℝ 1 (modalDerivative F mode i) positiveParameters :=
  ((modalDrift_contDiffOn F mode i).fderiv_of_isOpen isOpen_positiveParameters
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffOn_const

private theorem modalDrift_hasDerivAt (F : Barrier) (mode : ModeIndex) (i : Fin 2)
    {z k r : ℝ} (ht : (z, k, r) ∈ positiveParameters) :
    HasDerivAt (fun y => modalDrift F mode i (y, k, r)) (modalDerivative F mode i (z, k, r)) z := by
  have hline : HasDerivAt (fun y : ℝ => (y, k, r)) (1, 0, 0) z :=
    (hasDerivAt_id z).prodMk (hasDerivAt_const z (k, r))
  have hf := (modalDrift_contDiffOn F mode i).differentiableOn (by norm_num) _ ht
  exact (hf.differentiableAt (isOpen_positiveParameters.mem_nhds ht)).hasFDerivAt.comp_hasDerivAt z hline

private theorem compact_abs_bound {J : Set (ℝ × ℝ × ℝ)} (hJ : IsCompact J)
    {f : ℝ × ℝ × ℝ → ℝ} (hf : ContinuousOn f J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ J, |f t| ≤ C := by
  obtain ⟨B, hB⟩ := hJ.bddAbove_image hf.abs
  exact ⟨max 0 B, le_max_left _ _, fun t ht => (hB ⟨t, ht, rfl⟩).trans (le_max_right _ _)⟩

private theorem modalDrift_uniform (F : Barrier) (mode : ModeIndex) (i : Fin 2)
    {ρ rmax a H x : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hx : 0 < x) :
    let J : Set (ℝ × ℝ × ℝ) := Icc x 2 ×ˢ (Icc a H ×ˢ Icc ρ rmax)
    ∃ C : ℝ≥0,
      (∀ t ∈ J, |modalDrift F mode i t| ≤ C ∧ |modalDerivative F mode i t| ≤ C) ∧
      LipschitzOnWith C (modalDerivative F mode i) J := by
  let J : Set (ℝ × ℝ × ℝ) := Icc x 2 ×ˢ (Icc a H ×ˢ Icc ρ rmax)
  have hsub : J ⊆ positiveParameters := fun t ht =>
    ⟨hx.trans_le ht.1.1, ha.trans_le ht.2.1.1, hρ.trans_le ht.2.2.1⟩
  have hJ : IsCompact J := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hf := (modalDrift_contDiffOn F mode i).mono hsub
  have hd := (modalDerivative_contDiffOn F mode i).mono hsub
  obtain ⟨Cf, hCf, hf₀⟩ := compact_abs_bound hJ hf.continuousOn
  obtain ⟨Cd, hCd, hd₀⟩ := compact_abs_bound hJ hd.continuousOn
  obtain ⟨Ld, hLd⟩ := hd.exists_lipschitzOnWith (by norm_num)
    (convex_Icc _ _ |>.prod (convex_Icc _ _ |>.prod (convex_Icc _ _))) hJ
  let C : ℝ≥0 := ⟨Cf + Cd + Ld, by positivity⟩
  exact ⟨C, fun t ht => ⟨(hf₀ t ht).trans (by change Cf ≤ Cf + Cd + (Ld : ℝ); linarith [Ld.property]),
    (hd₀ t ht).trans (by change Cd ≤ Cf + Cd + (Ld : ℝ); linarith [Ld.property])⟩,
    hLd.weaken (by change (Ld : ℝ) ≤ Cf + Cd + Ld; linarith)⟩

private theorem physicalDrift_eq_sum (d : Mesh s) (F : Barrier) (z : ℝ) (i : Fin 2) :
    physicalDrift d F z i =
      (∑ b ∈ mainBins d, modalDrift F b.1 i (z, scaledFrequency s b.2, d.rate)) / length₂ s := by
  by_cases hi : i = 0
  · simp only [physicalDrift, mainMassRate, modalDrift, mainBinRate, hi, ite_true,
      Finset.sum_neg_distrib, neg_div]
  · simp only [physicalDrift, mainEntropyRate, modalDrift, hi, ite_false]

private theorem abs_bin_average_le (d : Mesh s) (hM : 0 < s.2.1) (hL : 1 ≤ length₂ s)
    {H K C : ℝ} (hhi : d.high ≤ H) (hcard : (d.list.card : ℝ) ≤ K) (hC : 0 ≤ C)
    (f : Bin → ℝ) (hf : ∀ b ∈ mainBins d, |f b| ≤ C) :
    |(∑ b ∈ mainBins d, f b) / length₂ s| ≤ K * (H / (2 * Real.pi) + 1) * C := by
  have hL₀ : 0 < length₂ s := zero_lt_one.trans_le hL
  rw [abs_div, abs_of_pos hL₀, div_le_iff₀ hL₀]
  calc
    _ ≤ ∑ b ∈ mainBins d, |f b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ mainBins d, C := Finset.sum_le_sum hf
    _ = ((mainBins d).card : ℝ) * C := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mainBins_card_le d hM hL hhi hcard) hC).trans_eq (by ring)

/-- Uniform bounds on the finite drift, its mass derivative, and the
Lipschitz constant of that derivative over the compact stage. -/
theorem physicalDrift_uniform (F : Barrier) (modes : Finset ModeIndex) (ρ rmax a H x K : ℝ)
    (hρ : 0 < ρ) (ha : 0 < a) (hx : 0 < x) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : IdleLaw.Setting} (d : Mesh s), 0 < s.2.1 → 1 ≤ length₂ s →
      ρ ≤ d.rate → d.rate ≤ rmax → a ≤ d.low → d.high ≤ H → (d.list.card : ℝ) ≤ K →
      d.list ⊆ modes →
      (∀ z ∈ Icc x 2, ∀ i, |physicalDrift d F z i| ≤ C ∧
        |physicalDriftDerivative d F z i| ≤ C ∧
        HasDerivAt (fun y => physicalDrift d F y i) (physicalDriftDerivative d F z i) z) ∧
      (∀ z ∈ Icc x 2, ∀ y ∈ Icc x 2, ∀ i,
        |physicalDriftDerivative d F z i - physicalDriftDerivative d F y i| ≤ C * |z - y|) := by
  have hex (m : modes) (i : Fin 2) :=
    modalDrift_uniform F m.val i (rmax := rmax) (H := H) hρ ha hx
  choose cap hcap using hex
  let B := ∑ m : modes, ∑ i : Fin 2, (cap m i : ℝ)
  let J := K * (H / (2 * Real.pi) + 1)
  have hB : 0 ≤ B := by unfold B; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨J * B, mul_nonneg hJ hB, ?_⟩
  intro s d hM hL hrate hrate' hlo hhi hcard hmodes
  have hL₀ : 0 < length₂ s := zero_lt_one.trans_le hL
  have hpoint {z : ℝ} (hz : z ∈ Icc x 2) {b : Bin} (hb : b ∈ mainBins d) :
      (z, scaledFrequency s b.2, d.rate) ∈ Icc x 2 ×ˢ (Icc a H ×ˢ Icc ρ rmax) := by
    have hk := ((mem_mainBins_iff d hM hL₀ b).mp hb).2
    exact ⟨hz, ⟨hlo.trans hk.1, hk.2.trans hhi⟩, hrate, hrate'⟩
  have hderiv (z : ℝ) (hz : z ∈ Icc x 2) (i : Fin 2) :
      HasDerivAt (fun y => physicalDrift d F y i)
        ((∑ b ∈ mainBins d, modalDerivative F b.1 i (z, scaledFrequency s b.2, d.rate)) / length₂ s) z := by
    simp_rw [physicalDrift_eq_sum]
    apply HasDerivAt.div_const
    apply HasDerivAt.fun_sum
    intro b hb
    have ht := hpoint hz hb
    exact modalDrift_hasDerivAt F b.1 i
      ⟨hx.trans_le ht.1.1, ha.trans_le ht.2.1.1, hρ.trans_le ht.2.2.1⟩
  have hmode {b : Bin} (hb : b ∈ mainBins d) : b.1 ∈ modes :=
    hmodes ((mem_mainBins_iff d hM hL₀ b).mp hb).1
  have hcoef (m : modes) (i : Fin 2) : (cap m i : ℝ) ≤ B := calc
    _ ≤ ∑ i : Fin 2, (cap m i : ℝ) :=
      Finset.single_le_sum (fun _ _ => NNReal.coe_nonneg _) (Finset.mem_univ i)
    _ ≤ _ := Finset.single_le_sum (f := fun m : modes => ∑ i : Fin 2, (cap m i : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ m)
  constructor
  · intro z hz i
    refine ⟨?_, ?_, ?_⟩
    · rw [physicalDrift_eq_sum]
      apply abs_bin_average_le d hM hL hhi hcard hB
      intro b hb
      exact (((hcap ⟨b.1, hmode hb⟩ i).1 _ (hpoint hz hb)).1).trans (hcoef ⟨b.1, hmode hb⟩ i)
    · rw [physicalDriftDerivative, (hderiv z hz i).deriv]
      apply abs_bin_average_le d hM hL hhi hcard hB
      intro b hb
      exact (((hcap ⟨b.1, hmode hb⟩ i).1 _ (hpoint hz hb)).2).trans (hcoef ⟨b.1, hmode hb⟩ i)
    · rw [physicalDriftDerivative, (hderiv z hz i).deriv]
      exact hderiv z hz i
  · intro z hz y hy i
    rw [physicalDriftDerivative, physicalDriftDerivative, (hderiv z hz i).deriv, (hderiv y hy i).deriv,
      ← sub_div, ← Finset.sum_sub_distrib]
    calc
      _ ≤ J * (B * |z - y|) := by
        apply abs_bin_average_le d hM hL hhi hcard (mul_nonneg hB (abs_nonneg _))
        intro b hb
        let m : modes := ⟨b.1, hmode hb⟩
        have hd := (hcap m i).2.dist_le_mul _ (hpoint hz hb) _ (hpoint hy hb)
        have he : dist (z, scaledFrequency s b.2, d.rate) (y, scaledFrequency s b.2, d.rate) = |z - y| := by
          simp [Prod.dist_eq, Real.dist_eq, abs_nonneg]
        rw [he, Real.dist_eq] at hd
        exact hd.trans (mul_le_mul_of_nonneg_right (hcoef m i) (abs_nonneg _))
      _ = _ := by ring

end QG.Scalar.Microscopic.PhysicalVarianceQuadrature
