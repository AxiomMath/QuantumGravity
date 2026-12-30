import QG.Scalar.Scattering.DatedPackets.DatedGapSingle
import QG.Scalar.Scattering.LateTime.Waves.LateShearEntry
import QG.Scalar.Scattering.LateTime.Waves.LateTreeJet

/-! Uniform hard-shell bounds on finite sums of the actual scheduled gap cutoffs. -/

noncomputable section

open Filter Set
open scoped BigOperators Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private rareTripleRadius rareTripleRadius_nonneg cutDyad cutDyad_pos gapStageWidth
  rareGapFactor rareGapFactor_bounded cutStep_bounds from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapShell_contract gapShell_radius_bounds triple_norm_le_radius
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private colour_length from QG.Scalar.Scattering.Products.PoleColourPrice
open private lateShearEntry_plane_lip from QG.Scalar.Scattering.LateTime.Waves.LateShearEntry
open private lateTree_compact_jet from QG.Scalar.Scattering.LateTime.Waves.LateTreeJet

private theorem lateGapShell_scalar_lip {f : ℝ → ℝ} {a b u v : ℝ} (hf : ContDiff ℝ 1 f)
    (ha : ∀ x ≤ a, f x = u) (hb : ∀ x ≥ b, f x = v) :
    ∃ C ≥ (0 : ℝ), ∀ x y, |f x - f y| ≤ C * |x - y| := by
  obtain ⟨C, hC, h⟩ := lateTree_compact_jet (isCompact_Icc (a := a) (b := b))
    isOpen_univ (subset_univ _) hf.contDiffOn
  have hD (x : ℝ) : ‖fderiv ℝ f x‖ ≤ C := by
    by_cases hx : x ∈ Icc a b
    · exact (h x hx).2
    by_cases hx₁ : x < a
    · have he : f =ᶠ[𝓝 x] fun _ => u := by
        filter_upwards [Iio_mem_nhds hx₁] with y hy
        exact ha y hy.le
      rwa [he.fderiv_eq (𝕜 := ℝ), fderiv_const_apply, norm_zero]
    · have hx₂ : b < x := lt_of_not_ge (fun hy => hx ⟨le_of_not_gt hx₁, hy⟩)
      have he : f =ᶠ[𝓝 x] fun _ => v := by
        filter_upwards [Ioi_mem_nhds hx₂] with y hy
        exact hb y hy.le
      rwa [he.fderiv_eq (𝕜 := ℝ), fderiv_const_apply, norm_zero]
  refine ⟨C, hC, fun x y => ?_⟩
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable one_ne_zero z) (fun z _ => hD z) (mem_univ y) (mem_univ x)

private theorem lateGapShell_radius_lip (p q : Space3 × Space3) :
    |rareTripleRadius (planeTriple p) - rareTripleRadius (planeTriple q)| ≤ 4 * ‖p - q‖ := by
  let z (p : Space3 × Space3) : PiLp 2 (fun _ : Fin 3 => Space3) := WithLp.toLp 2 (planeTriple p)
  have hz (p : Space3 × Space3) : ‖z p‖ = rareTripleRadius (planeTriple p) := by
    rw [PiLp.norm_eq_of_L2]
    rfl
  rw [← hz p, ← hz q]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, (2 * ‖p - q‖) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact (norm_le_pi_norm (planeTriple p - planeTriple q) i).trans (lateShearEntry_plane_lip p q)
    _ = 3 * (2 * ‖p - q‖) ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ _ := by nlinarith only [sq_nonneg ‖p - q‖]

private theorem lateGapShell_radius_lower (p : Space3 × Space3) :
    ‖planeTriple p‖ ≤ rareTripleRadius (planeTriple p) :=
  (pi_norm_le_iff_of_nonempty _).mpr (triple_norm_le_radius _)

private theorem lateGapShell_gap_le (p : Space3 × Space3) :
    |rareSplitGap p| ≤ 2 * rareTripleRadius (planeTriple p) := by
  have h₁ := triple_norm_le_radius (planeTriple p) 0
  have h₂ := triple_norm_le_radius (planeTriple p) 1
  change ‖p.1‖ ≤ _ at h₁
  change ‖p.2‖ ≤ _ at h₂
  rw [rareSplitGap, abs_of_nonneg (sub_nonneg.mpr (norm_add_le _ _))]
  linarith only [h₁, h₂, norm_nonneg (p.1 + p.2)]

private theorem lateGapShell_gap_lip (p q : Space3 × Space3) :
    |rareSplitGap p - rareSplitGap q| ≤ 4 * ‖p - q‖ := by
  have h (i : Fin 3) : |‖planeTriple p i‖ - ‖planeTriple q i‖| ≤ 2 * ‖p - q‖ :=
    (abs_norm_sub_norm_le _ _).trans ((norm_le_pi_norm (planeTriple p - planeTriple q) i).trans
      (lateShearEntry_plane_lip p q))
  have h₁ : |‖p.1‖ - ‖q.1‖| ≤ ‖p - q‖ :=
    (abs_norm_sub_norm_le _ _).trans (norm_fst_le (p - q))
  have h₂ : |‖p.2‖ - ‖q.2‖| ≤ ‖p - q‖ :=
    (abs_norm_sub_norm_le _ _).trans (norm_snd_le (p - q))
  have h₃ := h 2
  change |‖-p.1 - p.2‖ - ‖-q.1 - q.2‖| ≤ _ at h₃
  rw [← neg_add', norm_neg, ← neg_add', norm_neg] at h₃
  rw [rareSplitGap, rareSplitGap, show ‖p.1‖ + ‖p.2‖ - ‖p.1 + p.2‖ -
    (‖q.1‖ + ‖q.2‖ - ‖q.1 + q.2‖) =
      (‖p.1‖ - ‖q.1‖) + (‖p.2‖ - ‖q.2‖) - (‖p.1 + p.2‖ - ‖q.1 + q.2‖) by ring]
  exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
    (by linarith only [h₁, h₂, h₃]))

private theorem lateGapShell_ratio {a b r s δ e : ℝ} (hδ : 0 < δ) (hr : δ ≤ r) (hs : δ ≤ s)
    (hb : |b| ≤ 2 * s) (hab : |a - b| ≤ 4 * e) (hrs : |r - s| ≤ 4 * e) :
    |a / r - b / s| ≤ (12 / δ) * e := by
  have hr₀ := hδ.trans_le hr
  have hs₀ := hδ.trans_le hs
  have he₀ : 0 ≤ e := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hab) (by norm_num : (0 : ℝ) < 4)
  have he : a / r - b / s = (a - b) / r + (b / s) * ((s - r) / r) := by
    field_simp [hr₀.ne', hs₀.ne']
    ring
  have hb₂ : |b / s| ≤ 2 := by
    rw [abs_div, abs_of_pos hs₀, div_le_iff₀ hs₀]
    exact hb
  have hDiff : |s - r| / r ≤ (4 * e) / r :=
    div_le_div_of_nonneg_right (by rwa [abs_sub_comm]) hr₀.le
  rw [he]
  calc
    _ ≤ |(a - b) / r| + |(b / s) * ((s - r) / r)| := abs_add_le _ _
    _ ≤ (4 * e) / r + 2 * ((4 * e) / r) := by
      rw [abs_mul, abs_div (s - r), abs_div (a - b), abs_of_pos hr₀]
      exact add_le_add (div_le_div_of_nonneg_right hab hr₀.le)
        (mul_le_mul hb₂ hDiff (div_nonneg (abs_nonneg _) hr₀.le) (by norm_num))
    _ = (12 * e) / r := by ring
    _ ≤ (12 * e) / δ := div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) he₀) hδ hr
    _ = _ := by ring

private theorem lateGapShell_mul_sub {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hd : d ∈ Icc (0 : ℝ) 1) : |a * b - c * d| ≤ |a - c| + |b - d| := by
  rw [show a * b - c * d = (a - c) * d + a * (b - d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg hd.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hd.2)
    (mul_le_of_le_one_left (abs_nonneg _) ha.2)

private theorem lateGapShell_prod_sub {ι : Type*} (I : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1) (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1) :
    |(∏ i ∈ I, a i) - ∏ i ∈ I, b i| ≤ ∑ i ∈ I, |a i - b i| := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
      exact (lateGapShell_mul_sub (ha i) ⟨Finset.prod_nonneg (fun j _ => (hb j).1),
        Finset.prod_le_one₀ (fun j _ => (hb j).1) (fun j _ => (hb j).2)⟩).trans (add_le_add_right ih _)

private theorem lateGapShell_rho_bounds (D : RareGapCut) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    D.rho (cutDyad D.first n * r) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨D.nonneg _, ?_⟩
  let h := D.partition r hr
  rw [← h.tsum_eq]
  simpa only [cutDyad, ← zpow_natCast] using
    (h.summable.le_tsum (((n + D.first : ℕ) : ℤ)) (fun j _ => D.nonneg _))

private theorem lateGapShell_one (cut : ShearCut) (D : RareGapCut) {R M δ : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hRho : ∀ x y, |D.rho x - D.rho y| ≤ R * |x - y|)
    (hMu : ∀ x y, |cut.mu x - cut.mu y| ≤ M * |x - y|)
    (n : ℕ) (ht : cutDyad D.first n ≤ 1 / δ)
    (hw : gapStageWidth D (cutDyad D.first n) ∈ Icc (0 : ℝ) (4 * cutDyad D.first n))
    (p q : Space3 × Space3) (hp : δ ≤ ‖planeTriple p‖) (hq : δ ≤ ‖planeTriple q‖) :
    ‖rareReturn_gapShell cut D n p - rareReturn_gapShell cut D n q‖ ≤
      ((4 * R + 192 * M) / δ ^ 2) * ‖p - q‖ := by
  let t := cutDyad D.first n
  let w := gapStageWidth D t
  let r (p : Space3 × Space3) := rareTripleRadius (planeTriple p)
  have hp' : δ ≤ r p := hp.trans (lateGapShell_radius_lower p)
  have hq' : δ ≤ r q := hq.trans (lateGapShell_radius_lower q)
  have ht₀ : 0 ≤ t := (cutDyad_pos _ _).le
  have hδ₀ : 0 ≤ δ := hδ.1.le
  have hm : δ ^ 2 ≤ δ := pow_le_of_le_one hδ₀ hδ.2 (by decide : 2 ≠ 0)
  have hμbound {a b : ℝ} (hb : |b| ≤ 2 * r q) (hd : |a - b| ≤ 4 * ‖p - q‖) :
      |cut.mu (w * a / r p) - cut.mu (w * b / r q)| ≤ (48 * M / δ ^ 2) * ‖p - q‖ := by
    have hRatio := lateGapShell_ratio hδ.1 hp' hq' hb hd (lateGapShell_radius_lip p q)
    calc
      _ ≤ M * |w * a / r p - w * b / r q| := hMu _ _
      _ = M * (w * |a / r p - b / r q|) := by
        rw [mul_div_assoc, mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg hw.1]
      _ ≤ M * ((4 * (1 / δ)) * ((12 / δ) * ‖p - q‖)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (hw.2.trans (mul_le_mul_of_nonneg_left ht (by norm_num))) hRatio (abs_nonneg _)
          (mul_nonneg (by norm_num) (one_div_nonneg.mpr hδ₀))) hM
      _ = _ := by ring
  let a (z : Space3 × Space3) (i : Fin 3) := cut.mu (w * ‖planeTriple z i‖ / r z)
  let b (z : Space3 × Space3) := cut.mu (w * rareSplitGap z / r z)
  have ha (i : Fin 3) : |a p i - a q i| ≤ (48 * M / δ ^ 2) * ‖p - q‖ := by
    apply hμbound
    · rw [abs_of_nonneg (norm_nonneg _)]
      exact (triple_norm_le_radius (planeTriple q) i).trans (by linarith [rareTripleRadius_nonneg (planeTriple q)])
    · have h := (abs_norm_sub_norm_le (planeTriple p i) (planeTriple q i)).trans
        ((norm_le_pi_norm (planeTriple p - planeTriple q) i).trans (lateShearEntry_plane_lip p q))
      linarith only [h, norm_nonneg (p - q)]
  have hLegProd : |(∏ i, a p i) - ∏ i, a q i| ≤ 3 * ((48 * M / δ ^ 2) * ‖p - q‖) := by
    refine (lateGapShell_prod_sub Finset.univ (a p) (a q) (fun _ => cutStep_bounds cut _)
      (fun _ => cutStep_bounds cut _)).trans ?_
    exact (Finset.sum_le_sum (fun i _ => ha i)).trans_eq (by simp [nsmul_eq_mul])
  have hb : |b p - b q| ≤ (48 * M / δ ^ 2) * ‖p - q‖ :=
    hμbound (lateGapShell_gap_le q) (lateGapShell_gap_lip p q)
  have hGap : |rareGapFactor cut D t p - rareGapFactor cut D t q| ≤ (192 * M / δ ^ 2) * ‖p - q‖ := by
    by_cases hs : D.firstStage ≤ D.stage t
    · simp only [rareGapFactor, ite_eq_left hs]
      change |b p * (∏ i, a p i) - b q * (∏ i, a q i)| ≤ _
      refine (lateGapShell_mul_sub (cutStep_bounds cut _) ⟨Finset.prod_nonneg
        (fun i _ => (cutStep_bounds cut _).1), Finset.prod_le_one₀
          (fun i _ => (cutStep_bounds cut _).1) (fun i _ => (cutStep_bounds cut _).2)⟩).trans ?_
      exact (add_le_add hb hLegProd).trans_eq (by ring)
    · simp only [rareGapFactor, ite_eq_right hs, sub_zero, abs_zero]
      positivity
  have hRad : |D.rho (t * r p) - D.rho (t * r q)| ≤ (4 * R / δ ^ 2) * ‖p - q‖ := by
    calc
      _ ≤ R * |t * r p - t * r q| := hRho _ _
      _ = R * (t * |r p - r q|) := by rw [← mul_sub, abs_mul, abs_of_nonneg ht₀]
      _ ≤ R * ((1 / δ ^ 2) * (4 * ‖p - q‖)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul (ht.trans
          (div_le_div_of_nonneg_left zero_le_one (pow_pos hδ.1 _) hm)) (lateGapShell_radius_lip p q)
          (abs_nonneg _) (one_div_nonneg.mpr (pow_nonneg hδ₀ _))) hR
      _ = _ := by ring
  simp only [Real.norm_eq_abs, rareReturn_gapShell]
  exact ((lateGapShell_mul_sub (lateGapShell_rho_bounds D n (hδ.1.trans_le hp'))
    (rareGapFactor_bounded cut D t q)).trans (add_le_add hRad hGap)).trans_eq (by ring)

/-- Uniform size, secant, leg and gap estimates for an arbitrary finite set
of the prescribed scheduled color shells. -/
theorem late_gap_shell {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} (hs : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w) :
    ∃ C ≥ (0 : ℝ), ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ I : Finset ℕ,
      let F := fun p => ∑ l ∈ I, rareReturn_gapShell (lateShear c).cut (datedGapCut c W j₀ w.d) l p
      (∀ p, δ ≤ ‖planeTriple p‖ → ‖F p‖ ≤ C / δ ^ 4) ∧
      (∀ p q, δ ≤ ‖planeTriple p‖ → δ ≤ ‖planeTriple q‖ →
        ‖F p - F q‖ ≤ C / δ ^ 4 * ‖p - q‖) ∧
      (∀ p, δ ≤ ‖planeTriple p‖ → F p ≠ 0 →
        (∀ i, ‖planeTriple p i‖ ∈ Set.Icc (δ ^ 2 / 16) 1) ∧ δ ^ 2 / 16 ≤ rareSplitGap p) := by
  let cut := (lateShear c).cut
  let D := datedGapCut c W j₀ w.d
  let t := cutDyad D.first
  let shell := rareReturn_gapShell cut D
  have hRhoZero (x : ℝ) (hx : x ≤ 1 / 4 ∨ 1 ≤ x) : D.rho x = 0 := by
    by_contra hn
    have hm := D.support (subset_tsupport _ (Function.mem_support.mpr hn))
    exact hx.elim (not_le_of_gt hm.1) (not_le_of_gt hm.2)
  obtain ⟨R, hR, hRho⟩ := lateGapShell_scalar_lip (D.smooth 1)
    (fun x hx => hRhoZero x (Or.inl hx)) (fun x hx => hRhoZero x (Or.inr hx))
  obtain ⟨M, hM, hMu⟩ := lateGapShell_scalar_lip (cut.smooth 1).2 cut.step.2.1 cut.step.2.2
  let A := 1 + 4 * R + 192 * M
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hR, hM]
  refine ⟨2 * A, by positivity [zero_le_one.trans hA], ?_⟩
  intro δ hδ I
  dsimp only
  let J := I.filter fun n => t n ≤ 1 / δ
  have ht (n : ℕ) : 1 ≤ t n := by unfold t cutDyad; exact one_le_pow₀ (by norm_num)
  have hWidth (n : ℕ) : gapStageWidth D (t n) ∈ Icc (1 : ℝ) (4 * t n) := by
    obtain ⟨hr, hWidth, _⟩ := datedGap_schedule hs n
    have hr' : t n = (2 : ℝ) ^ (w.d + n) := hr
    have hStage := colour_length (w.stage n).1 (w.stage n).2
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + t n by linarith only [ht n])
    rw [hr', hWidth]
    refine ⟨hStage.1, ?_⟩
    rw [← hr'] at hStage ⊢
    exact hStage.2.trans (by linarith only [hlog, ht n])
  have hScale (n : ℕ) (p : Space3 × Space3) (hp : δ ≤ ‖planeTriple p‖)
      (hn : shell n p ≠ 0) : t n < 1 / δ := by
    change D.rho (t n * rareTripleRadius (planeTriple p)) * rareGapFactor cut D (t n) p ≠ 0 at hn
    have hRad := (gapShell_radius_bounds D n p (mul_ne_zero_iff.mp hn).1).2
    apply (lt_div_iff₀ hδ.1).mpr
    exact (mul_le_mul_of_nonneg_left (hp.trans (lateGapShell_radius_lower p))
      (zero_le_one.trans (ht n))).trans_lt hRad
  have hCard : (J.card : ℝ) ≤ 2 / δ ^ 2 := by
    let K := ⌈1 / δ⌉₊
    have hSub : J ⊆ Finset.range K := by
      intro n hn
      have hnScale := (Finset.mem_filter.mp hn).2
      have hnPow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self : n < 2 ^ n)
      have hnt : (2 : ℝ) ^ n ≤ t n := by
        unfold t cutDyad
        exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n D.first)
      exact Finset.mem_range.mpr (Nat.lt_ceil.mpr ((hnPow.trans_le hnt).trans_le hnScale))
    have hJ : J.card ≤ K := (Finset.card_le_card hSub).trans_eq (Finset.card_range K)
    have hCast : (J.card : ℝ) ≤ K := by exact_mod_cast hJ
    have hOne : 1 ≤ 1 / δ := (le_div_iff₀ hδ.1).mpr (by simpa only [one_mul] using hδ.2)
    have hK := Nat.ceil_lt_add_one (show 0 ≤ 1 / δ by positivity [hδ.1])
    have hTwo : 1 / δ + 1 / δ = 2 / δ := by ring
    calc
      _ ≤ 2 / δ := hCast.trans (by dsimp only [K]; linarith only [hK, hOne, hTwo])
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (pow_pos hδ.1 _)
        (pow_le_of_le_one hδ.1.le hδ.2 (by decide : 2 ≠ 0))
  have hSum (p : Space3 × Space3) (hp : δ ≤ ‖planeTriple p‖) :
      ∑ n ∈ J, shell n p = ∑ n ∈ I, shell n p := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
    exact not_ne_iff.mp fun h => hnot (Finset.mem_filter.mpr ⟨hn, (hScale n p hp h).le⟩)
  have hMargin (n : ℕ) (p : Space3 × Space3) (hp : δ ≤ ‖planeTriple p‖) (hn : shell n p ≠ 0) :
      (∀ i, ‖planeTriple p i‖ ∈ Icc (δ ^ 2 / 16) 1) ∧ δ ^ 2 / 16 ≤ rareSplitGap p := by
    obtain ⟨_, hw, hleg, hgap⟩ := rareReturn_gapShell_support cut D n p hn
    have ht₀ := zero_lt_one.trans_le (ht n)
    have htUpper := (hScale n p hp hn).le
    have hProd : 4 * t n * gapStageWidth D (t n) ≤ 16 / δ ^ 2 := by
      calc
        _ ≤ (4 * t n) * (4 * t n) := mul_le_mul_of_nonneg_left (hWidth n).2 (by positivity)
        _ ≤ (4 * (1 / δ)) ^ 2 := by
          rw [← pow_two]
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left htUpper (by norm_num)) _
        _ = _ := by ring
    have hL : δ ^ 2 / 16 ≤ (4 * t n * gapStageWidth D (t n))⁻¹ := by
      calc
        _ = (16 / δ ^ 2)⁻¹ := by field_simp [hδ.1.ne']
        _ ≤ _ := inv_anti₀ (mul_pos (mul_pos (by norm_num) ht₀)
          hw) hProd
    exact ⟨fun i => ⟨hL.trans (hleg i).1.le, (hleg i).2.le.trans (inv_le_one_of_one_le₀ (ht n))⟩,
      hL.trans hgap.le⟩
  have hValuePrice : (1 : ℝ) ≤ A / δ ^ 2 :=
    (le_div_iff₀ (pow_pos hδ.1 _)).mpr (by
      simpa only [one_mul] using (pow_le_one₀ hδ.1.le hδ.2 : δ ^ 2 ≤ 1).trans hA)
  have hSize (p : Space3 × Space3) (hp : δ ≤ ‖planeTriple p‖) :
      ‖∑ n ∈ I, shell n p‖ ≤ 2 * A / δ ^ 4 := by
    rw [← hSum p hp]
    calc
      _ ≤ ∑ _n ∈ J, A / δ ^ 2 := norm_sum_le_of_le _ (fun n _ => by
        have h := gapShell_contract cut D n p
        rw [Real.norm_of_nonneg h.1]
        exact h.2.trans hValuePrice)
      _ = (J.card : ℝ) * (A / δ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 / δ ^ 2) * (A / δ ^ 2) :=
        mul_le_mul_of_nonneg_right hCard (div_nonneg (zero_le_one.trans hA) (pow_nonneg hδ.1.le _))
      _ = _ := by ring
  change (∀ p, δ ≤ ‖planeTriple p‖ → ‖∑ n ∈ I, shell n p‖ ≤ 2 * A / δ ^ 4) ∧
      (∀ p q, δ ≤ ‖planeTriple p‖ → δ ≤ ‖planeTriple q‖ →
        ‖(∑ n ∈ I, shell n p) - ∑ n ∈ I, shell n q‖ ≤ 2 * A / δ ^ 4 * ‖p - q‖) ∧
      (∀ p, δ ≤ ‖planeTriple p‖ → (∑ n ∈ I, shell n p) ≠ 0 →
        (∀ i, ‖planeTriple p i‖ ∈ Icc (δ ^ 2 / 16) 1) ∧ δ ^ 2 / 16 ≤ rareSplitGap p)
  refine ⟨hSize, ?_, ?_⟩
  · intro p q hp hq
    rw [← hSum p hp, ← hSum q hq, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _n ∈ J, (A / δ ^ 2) * ‖p - q‖ := norm_sum_le_of_le _ (fun n hn =>
        (lateGapShell_one cut D hR hM hδ hRho hMu n (Finset.mem_filter.mp hn).2
          ⟨zero_le_one.trans (hWidth n).1, (hWidth n).2⟩ p q hp hq).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by dsimp only [A]; linarith)
            (pow_nonneg hδ.1.le _)) (norm_nonneg _)))
      _ = (J.card : ℝ) * ((A / δ ^ 2) * ‖p - q‖) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 / δ ^ 2) * ((A / δ ^ 2) * ‖p - q‖) :=
        mul_le_mul_of_nonneg_right hCard (mul_nonneg (div_nonneg (zero_le_one.trans hA)
          (pow_nonneg hδ.1.le _)) (norm_nonneg _))
      _ = _ := by ring
  · intro p hp hn
    have he : ∃ n ∈ I, shell n p ≠ 0 := by
      by_contra! h
      exact hn (Finset.sum_eq_zero h)
    obtain ⟨n, _, hn⟩ := he
    exact hMargin n p hp hn

end QG.Scalar.Scattering
