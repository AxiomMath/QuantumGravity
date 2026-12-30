import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardRelativeMass
import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardShapeCutoff
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardHanded
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The seven-length bump and its uniform estimates on a fixed hard chamber. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped BigOperators Classical ContDiff Topology

namespace QG.Scalar.Binding.HardCellBump

open MovingHardQuotient PressureHardRelativeMass
open private normalizedShape_compact from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardShapeCutoff
open private distinct_order from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardHanded
open private vacancyLengthSort vacancyLengthSort_unique from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
open private orbitLength radialShape_continuousAt radialShape_normalized
  vacancyRestShape_radial from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit

private def intervalBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- A fixed chamber cutoff times seven smooth bumps in labelled squared lengths. -/
def bump {n : ℕ} (χ : Shell (n + 1) → ℝ) (e : Fin 7 ↪ Fin n)
    (y : Shell (n + 1)) (w : ℝ) (z : Shell (n + 1)) : ℝ :=
  χ z * ∏ j : Fin 7,
    intervalBump ((‖z ((e j).castSucc)‖ ^ 2 - ‖y ((e j).castSucc)‖ ^ 2) / w)

theorem bump_smooth {n : ℕ} {χ : Shell (n + 1) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (e : Fin 7 ↪ Fin n) (y : Shell (n + 1)) (w : ℝ) :
    ContDiff ℝ ∞ (bump χ e y w) := by
  apply hχ.mul
  apply contDiff_prod
  intro j _
  apply intervalBump.contDiff.comp
  have h : ContDiff ℝ ∞ (fun z : Shell (n + 1) => ‖z ((e j).castSucc)‖ ^ 2) :=
    (contDiff_norm_sq (𝕜 := ℝ)).comp (contDiff_apply ℝ Space3 ((e j).castSucc))
  exact (h.sub contDiff_const).div_const w

theorem bump_rotation {n : ℕ} {χ : Shell (n + 1) → ℝ}
    (hχ : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) z, χ (R ∘ z) = χ z)
    (e : Fin 7 ↪ Fin n) (y : Shell (n + 1)) (w : ℝ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (z : Shell (n + 1)) :
    bump χ e y w (R ∘ z) = bump χ e y w z := by
  simp only [bump, hχ, Function.comp_apply, LinearIsometryEquiv.norm_map]

theorem bump_range {n : ℕ} {χ : Shell (n + 1) → ℝ}
    (hχ : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1) (e : Fin 7 ↪ Fin n) (y : Shell (n + 1)) (w : ℝ)
    (z : Shell (n + 1)) : 0 ≤ bump χ e y w z ∧ bump χ e y w z ≤ 1 := by
  constructor
  · apply mul_nonneg (hχ z).1
    exact Finset.prod_nonneg fun _ _ => intervalBump.nonneg
  · calc
      _ ≤ χ z * 1 := by
        exact mul_le_mul_of_nonneg_left
          (Finset.prod_le_one₀ (fun _ _ => intervalBump.nonneg) (fun _ _ => intervalBump.le_one)) (hχ z).1
      _ ≤ 1 := by simpa only [mul_one] using (hχ z).2

private theorem normalized_leg_le_one {n : ℕ} {y : Shell n}
    (hy : y ∈ normalizedShapeSpace n) (i : Fin n) : ‖y i‖ ≤ 1 :=
  (Finset.single_le_sum (fun j _ => norm_nonneg (y j)) (Finset.mem_univ i)).trans_eq hy.2

theorem bump_dist_lt {n : ℕ} {χ : Shell (n + 1) → ℝ} (e : Fin 7 ↪ Fin n)
    {y z : Shell (n + 1)} {w : ℝ} (hw : 0 < w) (hb : bump χ e y w z ≠ 0)
    (j : Fin 7) :
    |‖z ((e j).castSucc)‖ ^ 2 - ‖y ((e j).castSucc)‖ ^ 2| < w := by
  by_contra! h
  apply hb
  rw [bump]
  have hZero : intervalBump ((‖z ((e j).castSucc)‖ ^ 2 - ‖y ((e j).castSucc)‖ ^ 2) / w) = 0 := by
    apply intervalBump.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hw]
    exact (le_div_iff₀ hw).mpr (by simpa [intervalBump] using h)
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hZero, mul_zero]

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem compact_derivative_bound {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ r ≤ m, ∀ z ∈ K, ‖iteratedFDeriv ℝ r f z‖ ≤ C := by
  have hb (r : ℕ) : ∃ A : ℝ, ∀ z ∈ K, ‖iteratedFDeriv ℝ r f z‖ ≤ A := by
    obtain ⟨A, hA⟩ := hK.bddAbove_image
      (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top : (r : ℕ∞ω) ≤ ∞)).norm.continuousOn
    exact ⟨A, fun z hz => hA (mem_image_of_mem _ hz)⟩
  choose A hA using hb
  let C := ∑ r ∈ Finset.range (m + 1), max 0 (A r)
  have hnonneg (r : ℕ) : 0 ≤ max 0 (A r) := le_max_left _ _
  refine ⟨C, Finset.sum_nonneg (fun r _ => hnonneg r), ?_⟩
  intro r hr z hz
  exact (hA r z hz).trans ((le_max_right 0 (A r)).trans
    (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))))

private theorem bump_argument_derivative {q : E → ℝ} (hq : ContDiff ℝ ∞ q)
    (a : ℝ) {w : ℝ} (hw : 0 < w) {r : ℕ} (hr : 1 ≤ r) (z : E) :
    ‖iteratedFDeriv ℝ r (fun x => (q x - a) / w) z‖ =
      w⁻¹ * ‖iteratedFDeriv ℝ r q z‖ := by
  let f : E → ℝ := fun x => q x - a
  have hq' : ContDiff ℝ r q := hq.of_le (by exact_mod_cast le_top)
  have hf : ContDiff ℝ r f := hq'.sub contDiff_const
  have hEq : (fun x => (q x - a) / w) = w⁻¹ • f := by
    funext x
    change (q x - a) / w = w⁻¹ * (q x - a)
    rw [div_eq_mul_inv, mul_comm]
  have hsub : iteratedFDeriv ℝ r f z = iteratedFDeriv ℝ r q z := by
    change iteratedFDeriv ℝ r (q - fun _ => a) z = _
    rw [iteratedFDeriv_sub_apply hq'.contDiffAt contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : r ≠ 0), Pi.zero_apply, sub_zero]
  rw [hEq, iteratedFDeriv_const_smul_apply hf.contDiffAt, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hw.le), hsub]

private theorem factor_derivative_bound {K : Set E} (hK : IsCompact K)
    {q : E → ℝ} (hq : ContDiff ℝ ∞ q) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (a : ℝ) {w : ℝ}, 0 < w → w ≤ 1 → ∀ r ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ r (fun x => intervalBump ((q x - a) / w)) z‖ ≤ C * (w⁻¹)^r := by
  obtain ⟨B, hB, hQ⟩ := compact_derivative_bound hK hq m
  obtain ⟨L, hL, hL'⟩ := intervalBump.hasCompactSupport.exists_bound_iteratedFDeriv intervalBump.contDiff m
  let D := max 1 B
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨(m.factorial : ℝ) * L * D^m, by positivity, ?_⟩
  intro a w hw hw₁ r hr z hz
  let g : E → ℝ := fun x => (q x - a) / w
  have hg : ContDiff ℝ ∞ g := (hq.sub contDiff_const).div_const w
  have hw' : 1 ≤ w⁻¹ := one_le_inv₀ hw |>.mpr hw₁
  have hScale : 1 ≤ D * w⁻¹ := one_le_mul_of_one_le_of_one_le hD hw'
  have hInner (i : ℕ) (hi : 1 ≤ i) (hir : i ≤ r) :
      ‖iteratedFDeriv ℝ i g z‖ ≤ (D * w⁻¹)^i := by
    change ‖iteratedFDeriv ℝ i (fun x => (q x - a) / w) z‖ ≤ _
    rw [bump_argument_derivative hq a hw hi]
    calc
      _ ≤ w⁻¹ * B := mul_le_mul_of_nonneg_left (hQ i (hir.trans hr) z hz) (inv_nonneg.mpr hw.le)
      _ ≤ D * w⁻¹ := by
        rw [mul_comm D]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr hw.le)
      _ ≤ _ := by simpa only [pow_one] using pow_le_pow_right₀ hScale hi
  change ‖iteratedFDeriv ℝ r (intervalBump ∘ g) z‖ ≤ _
  calc
    _ ≤ (r.factorial : ℝ) * L * (D * w⁻¹)^r :=
      norm_iteratedFDeriv_comp_le intervalBump.contDiff hg (by exact_mod_cast le_top) z
        (fun i hir => hL' i (hir.trans hr) (g z)) hInner
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc]
      gcongr

private theorem scaled_mul_derivative {f g : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (z : E) {A B ρ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    {r m : ℕ} (hr : r ≤ m)
    (hF : ∀ j ≤ r, ‖iteratedFDeriv ℝ j f z‖ ≤ A * ρ^j)
    (hG : ∀ j ≤ r, ‖iteratedFDeriv ℝ j g z‖ ≤ B * ρ^j) :
    ‖iteratedFDeriv ℝ r (fun x => f x * g x) z‖ ≤ ((2 : ℝ)^m * A * B) * ρ^r := by
  refine (norm_iteratedFDeriv_mul_le hf hg z (by exact_mod_cast le_top)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * (A * ρ^i) * (B * ρ^(r-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hir : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      gcongr
      · exact hF i hir
      · exact hG (r-i) (Nat.sub_le _ _)
    _ = (2 : ℝ)^r * (A * B * ρ^r) := by
      calc
        _ = ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * (A * B * ρ^r) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hir : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          rw [show ρ^r = ρ^i * ρ^(r-i) by rw [← pow_add, Nat.add_sub_of_le hir]]
          ring
        _ = _ := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := by
      calc
        _ ≤ (2 : ℝ)^m * (A * B * ρ^r) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (by positivity)
        _ = _ := by ring

private theorem scaled_prod_derivative {ι : Type*} (s : Finset ι) (f : ι → E → ℝ)
    (z : E) {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (m : ℕ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i))
    (hF : ∀ i ∈ s, ∀ j ≤ m, ‖iteratedFDeriv ℝ j (f i) z‖ ≤ C * ρ^j) :
    ∀ r ≤ m, ‖iteratedFDeriv ℝ r (fun x => ∏ i ∈ s, f i x) z‖ ≤ ((2 : ℝ)^m * C)^s.card * ρ^r := by
  induction s using Finset.induction_on with
  | empty =>
      intro r _
      simp only [Finset.prod_empty, Finset.card_empty, pow_zero, one_mul]
      cases r with
      | zero => simp [norm_iteratedFDeriv_zero]
      | succ r => simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; positivity
  | @insert i s his ih =>
      intro r hr
      have his' : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
      have hg : ContDiff ℝ ∞ (fun x => ∏ j ∈ s, f j x) :=
        contDiff_prod (fun j hj => hf j (his' j hj))
      have hBound := scaled_mul_derivative (hf i (Finset.mem_insert_self _ _)) hg z hC
        (show 0 ≤ ((2 : ℝ)^m * C)^s.card by positivity) hρ hr
        (fun j hj => hF i (Finset.mem_insert_self _ _) j (hj.trans hr))
        (fun j hj => ih (fun k hk => hf k (his' k hk)) (fun k hk => hF k (his' k hk)) j (hj.trans hr))
      simpa only [Finset.prod_insert his, Finset.card_insert_of_notMem his, pow_succ, mul_comm] using hBound

end Derivatives

/-- On a fixed compact Cartesian domain, one constant for all derivatives of
orders `r ≤ m` gives the width loss `w⁻¹ ^ r`. The centre enters only through
a constant shift, so the estimate is uniform over every centre. -/
theorem bump_derivative_bound {n : ℕ} {χ : Shell (n + 1) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (e : Fin 7 ↪ Fin n) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (y : Shell (n + 1)) {w : ℝ}, 0 < w → w ≤ 1 →
      ∀ r ≤ m, ∀ z ∈ normalizedShapeSpace (n + 1), ‖iteratedFDeriv ℝ r (bump χ e y w) z‖ ≤ C * (w⁻¹)^r := by
  have hK := normalizedShape_compact (n + 1)
  obtain ⟨A, hA, hχB⟩ := compact_derivative_bound hK hχ m
  let q (i : Fin 7) (x : Shell (n + 1)) := ‖x ((e i).castSucc)‖^2
  have hq (i : Fin 7) : ContDiff ℝ ∞ (q i) :=
    (contDiff_norm_sq (𝕜 := ℝ)).comp (contDiff_apply ℝ Space3 ((e i).castSucc))
  choose B hB hFactor using fun i => factor_derivative_bound hK (hq i) m
  let L := ∑ i, B i
  have hL : 0 ≤ L := Finset.sum_nonneg (fun i _ => hB i)
  have hiL (i : Fin 7) : B i ≤ L := Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)
  let C := (2 : ℝ)^m * A * ((2 : ℝ)^m * L)^7
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro y w hw hw₁ r hr z hz
  have hw' : 1 ≤ w⁻¹ := one_le_inv₀ hw |>.mpr hw₁
  let f (i : Fin 7) (x : Shell (n + 1)) := intervalBump ((q i x - q i y) / w)
  have hf (i : Fin 7) : ContDiff ℝ ∞ (f i) :=
    intervalBump.contDiff.comp (((hq i).sub contDiff_const).div_const w)
  have hBounds (i : Fin 7) (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (f i) z‖ ≤ L * (w⁻¹)^j :=
    (hFactor i (q i y) hw hw₁ j hj z hz).trans
      (mul_le_mul_of_nonneg_right (hiL i) (pow_nonneg (inv_nonneg.mpr hw.le) _))
  have hProd : ContDiff ℝ ∞ (fun x => ∏ i, f i x) := contDiff_prod (fun i _ => hf i)
  have hProdBound (j : ℕ) (hj : j ≤ r) :
      ‖iteratedFDeriv ℝ j (fun x => ∏ i, f i x) z‖ ≤ ((2 : ℝ)^m * L)^7 * (w⁻¹)^j := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (scaled_prod_derivative Finset.univ f z hL (inv_nonneg.mpr hw.le) m
        (fun i _ => hf i) (fun i _ => hBounds i) j (hj.trans hr))
  have hGuard (j : ℕ) (hj : j ≤ r) : ‖iteratedFDeriv ℝ j χ z‖ ≤ A * (w⁻¹)^j :=
    (hχB j (hj.trans hr) z hz).trans
      (le_mul_of_one_le_right hA (one_le_pow₀ hw'))
  change ‖iteratedFDeriv ℝ r (fun x => χ x * ∏ i, f i x) z‖ ≤ _
  exact scaled_mul_derivative hχ hProd z hA (by positivity) (inv_nonneg.mpr hw.le) hr hGuard hProdBound

/-- The fixed cutoff has compact normalized support in the band and
preserves the complete ordering of the labelled lengths. -/
theorem exists_chamber_cutoff {n : ℕ} (hn : 4 ≤ n) (F : Bands n)
    {y₀ : Shell n} (hy₀ : y₀ ∈ F.sets 0) :
    ∃ (χ : Shell n → ℝ) (G : Set (Shell n)),
      ContDiff ℝ ∞ χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ (T : Space3 ≃ₗᵢ[ℝ] Space3) z, χ (T ∘ z) = χ z) ∧
      (∀ᶠ z in 𝓝 y₀, χ z = 1) ∧
      IsCompact G ∧ G ⊆ F.sets 0 ∧
      (∀ z ∈ G, vacancyLengthSort z = vacancyLengthSort y₀) ∧
      (∀ z ∈ normalizedShapeSpace n, z ∉ G → χ =ᶠ[𝓝 z] 0) := by
  obtain ⟨f, hf, hfRange, hfRot, hfBand, hfOne⟩ :=
    PressureHardShapeCutoff.exists_band_cutoff hn F 0 hy₀
  let π := vacancyLengthSort y₀
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2
  let gap (p : Fin n × Fin n) (z : Shell n) := ‖z (π p.2)‖ ^ 2 - ‖z (π p.1)‖ ^ 2
  let arg (p : Fin n × Fin n) (z : Shell n) := 3 * gap p z / gap p y₀ - 1
  let guard (p : Fin n × Fin n) (z : Shell n) := Real.smoothTransition (arg p z)
  have hOrder := distinct_order (F.subset 0 hy₀).2.2.1
  have hGap (p : Fin n × Fin n) (hp : p ∈ pairs) : 0 < gap p y₀ := by
    have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact sub_pos.mpr (pow_lt_pow_left₀ (hOrder hp') (norm_nonneg _) (by decide))
  have hArg (p : Fin n × Fin n) : ContDiff ℝ ∞ (arg p) := by
    have hs (i : Fin n) : ContDiff ℝ ∞ (fun z : Shell n => ‖z (π i)‖ ^ 2) :=
      (contDiff_norm_sq (𝕜 := ℝ)).comp (contDiff_apply ℝ Space3 (π i))
    exact ((contDiff_const.mul ((hs p.2).sub (hs p.1))).div_const _).sub contDiff_const
  have hPlateau (p : Fin n × Fin n) (hp : p ∈ pairs) :
      ∀ᶠ z in 𝓝 y₀, guard p z = 1 := by
    have hAt : 1 < arg p y₀ := by
      dsimp only [arg]
      rw [mul_div_cancel_right₀ _ (hGap p hp).ne']
      norm_num
    filter_upwards [continuousAt_const.eventually_lt (hArg p).continuous.continuousAt hAt] with z hz
    exact Real.smoothTransition.one_of_one_le hz.le
  let g (z : Shell n) := f z * ∏ p ∈ pairs, guard p z
  have hg : ContDiff ℝ ∞ g := hf.mul (contDiff_prod fun p _ =>
    Real.smoothTransition.contDiff.comp (hArg p))
  have hgRange (z : Shell n) : 0 ≤ g z ∧ g z ≤ 1 := by
    constructor
    · exact mul_nonneg (hfRange z).1 (Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _)
    · calc
        g z ≤ f z * 1 := mul_le_mul_of_nonneg_left
          (Finset.prod_le_one₀ (fun _ _ => Real.smoothTransition.nonneg _)
            (fun _ _ => Real.smoothTransition.le_one _)) (hfRange z).1
        _ ≤ 1 := by simpa only [mul_one] using (hfRange z).2
  have hgRot (T : Space3 ≃ₗᵢ[ℝ] Space3) (z : Shell n) : g (T ∘ z) = g z := by
    simp only [g, hfRot, guard, arg, gap, Function.comp_apply, LinearIsometryEquiv.norm_map]
  have hgOne : ∀ᶠ z in 𝓝 y₀, g z = 1 := by
    filter_upwards [hfOne, (Filter.eventually_all_finset pairs).mpr hPlateau] with z hz hguard
    dsimp only [g]
    rw [hz, Finset.prod_eq_one hguard, mul_one]
  let χ (z : Shell n) := Real.smoothTransition (2 * g z - 1)
  let G := normalizedShapeSpace n ∩ g ⁻¹' Icc (1 / 2 : ℝ) 1
  refine ⟨χ, G, Real.smoothTransition.contDiff.comp ((contDiff_const.mul hg).sub contDiff_const),
    fun z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun T z => by simp only [χ, hgRot], ?_,
    (normalizedShape_compact n).inter_right (isClosed_Icc.preimage hg.continuous), ?_, ?_, ?_⟩
  · filter_upwards [hgOne] with z hz
    exact Real.smoothTransition.one_of_one_le (by rw [hz]; norm_num)
  · intro z hz
    by_contra hNot
    have hle : (1 / 2 : ℝ) ≤ g z := hz.2.1
    simp only [g, hfBand z hz.1 hNot, zero_mul] at hle
    norm_num at hle
  · intro z hz
    symm
    apply vacancyLengthSort_unique
    intro i j hij
    change ‖z (π i)‖ < ‖z (π j)‖
    by_contra! hNot
    let p : Fin n × Fin n := (i, j)
    have hp : p ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hGapNonpos : gap p z ≤ 0 :=
      sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hNot 2)
    have hArgNonpos : arg p z ≤ 0 := by
      have h := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 3) hGapNonpos) (hGap p hp).le
      dsimp only [arg]
      linarith
    have hzero : guard p z = 0 := Real.smoothTransition.zero_of_nonpos hArgNonpos
    have hle : (1 / 2 : ℝ) ≤ g z := hz.2.1
    dsimp only [g] at hle
    rw [Finset.prod_eq_zero hp hzero, mul_zero] at hle
    norm_num at hle
  · intro z hz hzG
    have hlt : g z < (1 / 2 : ℝ) := by
      by_contra! hge
      exact hzG ⟨hz, hge, (hgRange z).2⟩
    have hNear := hg.continuous.continuousAt.eventually_lt continuousAt_const hlt
    filter_upwards [hNear] with x hx
    exact Real.smoothTransition.zero_of_nonpos (by linarith)

private def firstLengths {n : ℕ} (z : Shell (n + 1)) : Fin n → ℝ :=
  fun i => ‖z i.castSucc‖

private theorem bump_one_on_cap {n : ℕ} {χ : Shell (n + 1) → ℝ}
    (e : Fin 7 ↪ Fin n) {y z : Shell (n + 1)}
    (hy : y ∈ normalizedShapeSpace (n + 1)) (hz : z ∈ normalizedShapeSpace (n + 1))
    (hχ : χ z = 1) {w : ℝ} (hw : 0 < w)
    (hcap : z ∈ cap (Finset.univ.map e) (firstLengths y) (w / 4)) :
    bump χ e y w z = 1 := by
  rw [bump, hχ, one_mul]
  apply Finset.prod_eq_one
  intro j _
  apply intervalBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hw]
  apply (div_le_iff₀ hw).mpr
  have hj : e j ∈ Finset.univ.map e := Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  let i := (e j).castSucc
  have hI : ‖z i‖ ∈ Icc (‖y i‖ - w / 4) (‖y i‖ + w / 4) :=
    mem_iInter.mp hcap ⟨e j, hj⟩
  have hdiff : |‖z i‖ - ‖y i‖| ≤ w / 4 :=
    abs_le.mpr ⟨by linarith [hI.1], by linarith [hI.2]⟩
  change |‖z i‖ ^ 2 - ‖y i‖ ^ 2| ≤ 1 / 2 * w
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hsum : ‖z i‖ + ‖y i‖ ≤ 2 := by
    linarith [normalized_leg_le_one hz i, normalized_leg_le_one hy i]
  calc
    _ ≤ 2 * (w / 4) := mul_le_mul hsum hdiff (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- The same chamber cutoff works for every sufficiently nearby length
centre and every width up to the fixed neighbourhood radius. -/
theorem exists_band_bump_squareMass (c : Constants) {m : ℕ}
    (hn : m + 2 = 8 ∨ m + 2 = 9) (F : Bands (m + 2))
    (e : Fin 7 ↪ Fin (m + 1)) {y₀ : Shell (m + 2)} (hy₀ : y₀ ∈ F.sets 0) :
    ∃ (χ : Shell (m + 2) → ℝ) (G : Set (Shell (m + 2))) (ε A : ℝ),
      ContDiff ℝ ∞ χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ (T : Space3 ≃ₗᵢ[ℝ] Space3) z, χ (T ∘ z) = χ z) ∧
      (∀ᶠ z in 𝓝 y₀, χ z = 1) ∧
      IsCompact G ∧ G ⊆ F.sets 0 ∧
      (∀ z ∈ G, vacancyLengthSort z = vacancyLengthSort y₀) ∧
      (∀ z ∈ normalizedShapeSpace (m + 2), z ∉ G → χ =ᶠ[𝓝 z] 0) ∧
      0 < ε ∧ 0 < A ∧
      ∀ y ∈ F.sets 0, dist (fun i => ‖y i‖) (fun i => ‖y₀ i‖) ≤ ε →
        ∀ {w : ℝ}, 0 < w → w ≤ ε →
          A * w ^ 7 ≤ ∫ z, bump χ e y w z ^ 2 ∂reference c hn := by
  have hFour : 4 ≤ m + 2 := by rcases hn with h | h <;> omega
  obtain ⟨χ, G, hχ, hχRange, hχRot, hχOne, hG, hGBand, hGSort, hGχ⟩ :=
    exists_chamber_cutoff hFour F hy₀
  let S := normalizedShapeSpace (m + 2) ∩ χ ⁻¹' {1}
  have hS : MeasurableSet S := (normalizedShapeSpace_closed _).measurableSet.inter
    ((isClosed_singleton.preimage hχ.continuous).measurableSet)
  have hSBand : S ⊆ G := by
    intro z hz
    by_contra h
    exact zero_ne_one ((hGχ z hz.1 h).eq_of_nhds.symm.trans hz.2)
  let x := Fin.init y₀
  have hy₀N := (F.subset 0 hy₀).1
  have hxy : vacancyRestClose x = y₀ := vacancyRestClose_init hy₀N.1
  have hLength : orbitLength (vacancyRestClose x) = 1 := by
    rw [hxy]
    exact hy₀N.2
  have hTotal : (PressureHardLengthSlab.totalSplit (m + 1)
      (PressureHardCartesianChart.rawLengths (m + 1) x)).1 = 1 := by
    rw [PressureHardLengthSlab.totalSplit_apply]
    exact hLength
  have hAt : shape (vacancyRestClose x) = y₀ := by
    rw [vacancyRestShape_radial]
    change (fun i => (orbitLength (vacancyRestClose x))⁻¹ • vacancyRestClose x i) = y₀
    rw [hLength, hxy]
    simp only [inv_one, one_smul]
  have hAtCont : ContinuousAt (fun t : Shell (m + 1) => shape (vacancyRestClose t)) x := by
    simp_rw [vacancyRestShape_radial]
    exact (radialShape_continuousAt (by rw [hLength]; exact one_ne_zero)).comp
      (vacancyRestClose_continuous _).continuousAt
  have hNear : ∀ᶠ t in 𝓝 x, shape (vacancyRestClose t) ∈ S := by
    have hC : Continuous (fun t : Shell (m + 1) => orbitLength (vacancyRestClose t)) :=
      (continuous_finsetSum _ fun i _ => (continuous_apply i).norm).comp
        (vacancyRestClose_continuous _)
    have hPos := continuousAt_const.eventually_lt hC.continuousAt
      (show 0 < orbitLength (vacancyRestClose x) from hLength ▸ zero_lt_one)
    have hOne' : ∀ᶠ z in 𝓝 (shape (vacancyRestClose x)), χ z = 1 := hAt.symm ▸ hχOne
    filter_upwards [hPos, hAtCont.eventually hOne'] with t ht htOne
    exact ⟨by rw [vacancyRestShape_radial]; exact radialShape_normalized (vacancyRestClose_sum t) ht,
      htOne⟩
  have hNZ (i : Fin (m + 2)) : vacancyRestClose x i ≠ 0 := by
    rw [hxy]
    exact norm_pos_iff.mp ((by positivity : 0 < (99 / 100 : ℝ) / ((m + 2 : ℕ) : ℝ)).trans
      ((F.subset 0 hy₀).2.1 i).1)
  let v : Fin (m + 2) := ⟨1, by omega⟩
  have huv : (0 : Fin (m + 2)) ≠ v := by
    intro h
    have he := congrArg Fin.val h
    norm_num [v] at he
  have hpair : LinearIndependent ℝ ![vacancyRestClose x 0, vacancyRestClose x v] := by
    rw [hxy]
    exact F.nonparallel 0 y₀ hy₀ huv
  obtain ⟨ε, hε, hLower⟩ := reference_cap_lower c hn x hNZ huv hpair hTotal hS
    (hSBand.trans (hGBand.trans (F.subset 0))) hNear
  let s := Finset.univ.map e
  have hCard : s.card = 7 := by simp [s]
  obtain ⟨B, hB, hBfin, hBest⟩ := hLower s
  refine ⟨χ, G, ε, B.toReal / 4 ^ 7, hχ, hχRange, hχRot, hχOne, hG, hGBand, hGSort, hGχ, hε,
    div_pos (ENNReal.toReal_pos hB.ne' hBfin.ne) (by positivity), ?_⟩
  intro y hy hyDist w hw hwε
  let μ := reference c hn
  let _ := reference_probability c hn
  let E := S ∩ cap s (firstLengths y) (w / 4)
  have hE : MeasurableSet E := hS.inter (cap_measurable _ _ _)
  have hBase : (PressureHardLengthSlab.totalSplit (m + 1)
      (PressureHardCartesianChart.rawLengths (m + 1) x)).2 = firstLengths y₀ := by
    rw [PressureHardLengthSlab.totalSplit_apply, ← hxy]
    rfl
  have hDist : dist (firstLengths y) (firstLengths y₀) ≤ ε := by
    rw [dist_eq_norm] at hyDist ⊢
    refine (pi_norm_le_iff_of_nonneg hε.le).mpr fun i => ?_
    exact (norm_le_pi_norm ((fun k => ‖y k‖) - (fun k => ‖y₀ k‖)) i.castSucc).trans hyDist
  have hWidth : w / 4 ≤ ε := (by linarith : w / 4 ≤ w).trans hwε
  have hLo := hBest (firstLengths y) (hBase ▸ hDist) (by positivity : 0 ≤ w / 4) hWidth
  change _ ≤ μ E at hLo
  have hReal := ENNReal.toReal_mono (measure_lt_top μ E).ne hLo
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ w / 4),
    hCard] at hReal
  have hInt : Integrable (fun z => bump χ e y w z ^ 2) μ :=
    Integrable.of_bound (((bump_smooth hχ e y w).pow 2).continuous.measurable.aestronglyMeasurable)
      1 (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (pow_le_pow_left₀ (bump_range hχRange e y w z).1 (bump_range hχRange e y w z).2 2).trans_eq
          (one_pow _))
  have hLow : E.indicator (1 : Shell (m + 2) → ℝ) ≤ᵐ[μ] fun z => bump χ e y w z ^ 2 :=
    ae_of_all _ fun z => by
      by_cases hz : z ∈ E
      · have hOne := bump_one_on_cap e (F.subset 0 hy).1 hz.1.1 hz.1.2 hw hz.2
        simp [hz, hOne]
      · simp [hz, sq_nonneg]
  have hOneInt : Integrable (1 : Shell (m + 2) → ℝ) μ := integrable_const 1
  have hIntegral := integral_mono_ae (hOneInt.indicator hE) hInt hLow
  rw [integral_indicator_one hE] at hIntegral
  convert hReal.trans hIntegral using 1
  rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]

end QG.Scalar.Binding.HardCellBump
