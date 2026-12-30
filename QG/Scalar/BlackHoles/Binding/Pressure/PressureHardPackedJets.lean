import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardShapePacking
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Cartesian derivative bounds for the literal hard-shape packing bumps. -/

noncomputable section

open Set QG.ScalarModel QG.Canonical.BindingRanges
open scoped BigOperators Classical ContDiff

namespace QG.Scalar.Binding.PressureHardPackedJets

open PressureHardShapePacking
open private intervalBump from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardShapePacking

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

private theorem bump_derivative_bound {K : Set E} (hK : IsCompact K)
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

/-- On a fixed compact Cartesian domain, one constant for all derivatives of
orders `r ≤ m` gives the width loss `w⁻¹ ^ r`. The centre enters only through
a constant shift, so the estimate is uniform over every centre. -/
theorem packedBump_derivative_bound {n : ℕ} {χ : Shell n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (e : Fin 7 ↪ Fin n) {K : Set (Shell n)} (hK : IsCompact K) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (y : Shell n) {w : ℝ}, 0 < w → w ≤ 1 →
      ∀ r ≤ m, ∀ z ∈ K, ‖iteratedFDeriv ℝ r (packedBump χ e y w) z‖ ≤ C * (w⁻¹)^r := by
  obtain ⟨A, hA, hχB⟩ := compact_derivative_bound hK hχ m
  let q (i : Fin 6) (x : Shell n) := ‖x (e i.castSucc)‖^2
  have hq (i : Fin 6) : ContDiff ℝ ∞ (q i) :=
    (contDiff_norm_sq (𝕜 := ℝ)).comp (contDiff_apply ℝ Space3 (e i.castSucc))
  choose B hB hFactor using fun i => bump_derivative_bound hK (hq i) m
  let L := ∑ i, B i
  have hL : 0 ≤ L := Finset.sum_nonneg (fun i _ => hB i)
  have hiL (i : Fin 6) : B i ≤ L := Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)
  let C := (2 : ℝ)^m * A * ((2 : ℝ)^m * L)^6
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro y w hw hw₁ r hr z hz
  have hw' : 1 ≤ w⁻¹ := one_le_inv₀ hw |>.mpr hw₁
  let f (i : Fin 6) (x : Shell n) := intervalBump ((q i x - q i y) / w)
  have hf (i : Fin 6) : ContDiff ℝ ∞ (f i) :=
    intervalBump.contDiff.comp (((hq i).sub contDiff_const).div_const w)
  have hBounds (i : Fin 6) (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (f i) z‖ ≤ L * (w⁻¹)^j :=
    (hFactor i (q i y) hw hw₁ j hj z hz).trans
      (mul_le_mul_of_nonneg_right (hiL i) (pow_nonneg (inv_nonneg.mpr hw.le) _))
  have hProd : ContDiff ℝ ∞ (fun x => ∏ i, f i x) := contDiff_prod (fun i _ => hf i)
  have hProdBound (j : ℕ) (hj : j ≤ r) :
      ‖iteratedFDeriv ℝ j (fun x => ∏ i, f i x) z‖ ≤ ((2 : ℝ)^m * L)^6 * (w⁻¹)^j := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (scaled_prod_derivative Finset.univ f z hL (inv_nonneg.mpr hw.le) m
        (fun i _ => hf i) (fun i _ => hBounds i) j (hj.trans hr))
  have hGuard (j : ℕ) (hj : j ≤ r) : ‖iteratedFDeriv ℝ j χ z‖ ≤ A * (w⁻¹)^j :=
    (hχB j (hj.trans hr) z hz).trans
      (le_mul_of_one_le_right hA (one_le_pow₀ hw'))
  change ‖iteratedFDeriv ℝ r (fun x => χ x * ∏ i, f i x) z‖ ≤ _
  exact scaled_mul_derivative hχ hProd z hA (by positivity) (inv_nonneg.mpr hw.le) hr hGuard hProdBound

end QG.Scalar.Binding.PressureHardPackedJets
