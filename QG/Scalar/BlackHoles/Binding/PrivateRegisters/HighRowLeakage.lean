import QG.Scalar.BlackHoles.Binding.PrivateRegisters.SpectralSeparation
import QG.Canonical.BlackHoles.BindingRanges
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Orthogonal summation of the high-scale spectral leaks in Volume V, using the
fourth-power scale and the lower edge from `Compression.blockSpectrum`. -/

noncomputable section

open Filter Set ContinuousLinearMap
open scoped Topology ENNReal

namespace QG.Scalar.Binding
open ScalarModel

variable {H : Hilbert}

private theorem lp_two_norm_sq {ι : Type*} {K : ι → Hilbert}
    (z : lp (fun i => (K i).E) 2) :
    ‖z‖ ^ 2 = ∑' i, ‖z i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) z

/-- Assemble the actual row analyses on the low-energy cut in their Hilbert
sum. Each row retains its own gap in the squared operator norm estimate. -/
theorem high_row_leakage {ι : Type*} {K : ι → Hilbert} (B : Spectrum H)
    (A : ∀ i, Spectrum (K i)) (J D : ∀ i, Between H (K i))
    (bottom : ι → ℝ) (u : ℝ)
    (defect : ∀ i v w, Graph B.operator v w → Graph (A i).operator (J i v) (J i w + D i v))
    (support : ∀ i v, (A i).P (Ici (bottom i)) (J i v) = J i v)
    (gap : ∀ i, u < bottom i)
    (defects_summable : Summable (fun i => ‖D i‖ ^ 2 / (bottom i - u) ^ 2)) :
    ∃ L : H.E →L[ℂ] lp (fun i => (K i).E) 2,
      (∀ v i, L v i = J i (B.P (Iic u) v)) ∧
      ‖L‖ ^ 2 ≤ ∑' i, ‖D i‖ ^ 2 / (bottom i - u) ^ 2 := by
  let T i := (J i).comp (B.P (Iic u))
  let c i := ‖D i‖ ^ 2 / (bottom i - u) ^ 2
  let C := ∑' i, c i
  have hT i : ‖T i‖ ≤ ‖D i‖ / (bottom i - u) := by
    have he : ((A i).P (Ici (bottom i))).comp (T i) = T i := by
      ext v
      exact support i (B.P (Iic u) v)
    rw [← he]
    exact spectral_separation (A i) B (J i) (D i) (defect i) (gap i)
  have hrow (v : H.E) (i : ι) : ‖T i v‖ ^ 2 ≤ c i * ‖v‖ ^ 2 := by
    have h := (le_opNorm (T i) v).trans (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg v))
    simpa only [c, mul_pow, div_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
  have hmem (v : H.E) : Summable (fun i => ‖T i v‖ ^ 2) :=
    (defects_summable.mul_right (‖v‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) (hrow v)
  let F : H.E →ₗ[ℂ] lp (fun i => (K i).E) 2 :=
    { toFun := fun v => ⟨fun i => T i v, memℓp_gen (by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hmem v)⟩
      map_add' := fun v w => by
        ext i
        exact (T i).map_add v w
      map_smul' := fun r v => by
        ext i
        exact (T i).map_smul r v }
  have hC : 0 ≤ C := tsum_nonneg fun _ => by positivity
  have hF (v : H.E) : ‖F v‖ ≤ Real.sqrt C * ‖v‖ := by
    have hb : ‖F v‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
      rw [lp_two_norm_sq, ← tsum_mul_right]
      exact (hmem v).tsum_le_tsum (hrow v) (defects_summable.mul_right _)
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rwa [mul_pow, Real.sq_sqrt hC]
  let L := F.mkContinuous (Real.sqrt C) hF
  have hL : ‖L‖ ≤ Real.sqrt C :=
    opNorm_le_bound L (Real.sqrt_nonneg _) hF
  refine ⟨L, fun _ _ => rfl, ?_⟩
  change ‖L‖ ^ 2 ≤ C
  rw [← Real.sq_sqrt hC]
  exact pow_le_pow_left₀ (norm_nonneg L) hL 2

open QG.Canonical.BindingRanges

/-- The calibrated compression support on a closed interval gives the
one-sided hypothesis for the fixed row. -/
theorem compression_fixed_lower_cut
    {c : Constants} {x : Realized c} {f : Factors x}
    {b : BH.Radius} {p : BH.Body.Calibration b} {M : BH.Body.Assignment f p}
    (C : Compression M) (m : ℕ) :
    M.compressed.P (Ici (scale m - 8 * (scale m) ^ (3/4 : ℝ))) * C.fixed m = C.fixed m := by
  let lo := scale m - 8 * (scale m) ^ (3/4 : ℝ)
  let hi := 4 * scale m
  have h := M.compressed.inter (Ici lo) (Icc lo hi) measurableSet_Ici measurableSet_Icc
  rw [inter_eq_right.mpr (show Icc lo hi ⊆ Ici lo from fun _ hx => hx.1)] at h
  change M.compressed.P (Ici lo) * C.fixed m = C.fixed m
  calc
    _ = M.compressed.P (Ici lo) * (M.compressed.P (Icc lo hi) * C.fixed m) :=
      congrArg (fun R : Op x.H => M.compressed.P (Ici lo) * R) (C.blockSpectrum m).symm
    _ = M.compressed.P (Icc lo hi) * C.fixed m := by rw [← mul_assoc, ← h]
    _ = _ := C.blockSpectrum m

private theorem scale_lower_edge_gap {ε u : ℝ} (hε : 0 < ε)
    (hu : (16 * (1 + ε) / ε) ^ 4 ≤ u) {m : ℕ} (hm : (1 + ε) * u < scale m) :
    (ε / 2) * u ≤ scale m - 8 * (scale m) ^ (3/4 : ℝ) - u := by
  let r := 16 * (1 + ε) / ε
  let q := ε / 2 / (1 + ε)
  have hr : 0 < r := by dsimp [r]; positivity
  have hu₀ : 0 < u := (pow_pos hr 4).trans_le hu
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : 0 ≤ 1 - q := by
    dsimp [q]
    have he : 0 < 1 + ε := by positivity
    exact sub_nonneg.mpr ((div_le_iff₀ he).mpr (by linarith))
  have hrm : r ≤ (m : ℝ) := by
    have hpow : r ^ 4 < (m : ℝ) ^ 4 := hu.trans_lt
      ((le_mul_of_one_le_left hu₀.le (by linarith : 1 ≤ 1 + ε)).trans_lt hm)
    by_contra! h
    exact (not_lt_of_ge (pow_le_pow_left₀ (Nat.cast_nonneg m) h.le 4)) hpow
  have hqr : q * r = 8 := by
    dsimp [q, r]
    field_simp; ring
  have h8 : 8 ≤ q * (m : ℝ) := hqr ▸ mul_le_mul_of_nonneg_left hrm hq₀
  have hp : (scale m) ^ (3/4 : ℝ) = (m : ℝ) ^ 3 := by
    rw [scale, ← Real.rpow_natCast_mul (Nat.cast_nonneg m) 4]
    norm_num [Real.rpow_natCast]
  have hloss : 8 * (scale m) ^ (3/4 : ℝ) ≤ q * scale m := by
    rw [hp, scale]
    calc
      8 * (m : ℝ) ^ 3 ≤ (q * (m : ℝ)) * (m : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = q * (m : ℝ) ^ 4 := by ring
  have hmargin : (1 + ε / 2) * u ≤ (1 - q) * scale m := by
    calc
      (1 + ε / 2) * u = (1 - q) * ((1 + ε) * u) := by
        dsimp [q]
        field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm.le hq₁
  linarith only [hloss, hmargin]

/-- Above the sharp-price cutoff, the squared norm of the combined row
analysis is bounded by a single rate tending to zero. The estimate is
uniform over the input Hilbert space. -/
theorem high_row_leakage_sharp {K : ℕ → Hilbert} (B : Spectrum H)
    (A : ∀ m, Spectrum (K m)) (J D : ∀ m, Between H (K m))
    (defect : ∀ m v w, Graph B.operator v w → Graph (A m).operator (J m v) (J m w + D m v))
    (support : ∀ m v, (A m).P (Ici (scale m - 8 * (scale m) ^ (3/4 : ℝ))) (J m v) = J m v)
    (defects_summable : Summable (fun m => ‖D m‖ ^ 2)) {ε : ℝ} (hε : 0 < ε) :
    let rate := fun u : ℝ => (∑' m, ‖D m‖ ^ 2) / ((ε / 2) * u) ^ 2
    Tendsto rate atTop (𝓝 0) ∧
    ∀ᶠ u : ℝ in atTop,
      let s := {m : ℕ | (1 + ε) * u < scale m}
      ∃ L : H.E →L[ℂ] lp (fun m : s => (K m).E) 2,
        (∀ v (m : s), L v m = J m (B.P (Iic u) v)) ∧ ‖L‖ ^ 2 ≤ rate u := by
  dsimp only
  constructor
  · apply tendsto_const_nhds.div_atTop
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < ε / 2))
  · filter_upwards [eventually_ge_atTop ((16 * (1 + ε) / ε) ^ 4)] with u hu
    let s := {m : ℕ | (1 + ε) * u < scale m}
    let bottom (m : s) : ℝ := scale m - 8 * (scale m) ^ (3/4 : ℝ)
    let g := (ε / 2) * u
    have hu₀ : 0 < u := (by positivity : 0 < (16 * (1 + ε) / ε) ^ 4).trans_le hu
    have hg : 0 < g := by dsimp [g]; positivity
    have hgap (m : s) : g ≤ bottom m - u := scale_lower_edge_gap hε hu m.property
    have hle (m : s) : ‖D m‖ ^ 2 / (bottom m - u) ^ 2 ≤ ‖D m‖ ^ 2 / g ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hg 2) (pow_le_pow_left₀ hg.le (hgap m) 2)
    have hs : Summable (fun m : s => ‖D m‖ ^ 2 / g ^ 2) :=
      (defects_summable.subtype s).div_const _
    have hbottom := hs.of_nonneg_of_le (fun m : s => by positivity) hle
    obtain ⟨L, hL, hb⟩ := high_row_leakage (K := fun m : s => K m) B (fun m => A m)
      (fun m => J m) (fun m => D m) bottom u (fun m => defect m) (fun m => support m)
      (fun m => by linarith [hgap m]) hbottom
    refine ⟨L, hL, hb.trans ((hbottom.tsum_le_tsum hle hs).trans ?_)⟩
    rw [tsum_div_const]
    exact div_le_div_of_nonneg_right
      (Summable.tsum_subtype_le (fun m => ‖D m‖ ^ 2) s (fun _ => sq_nonneg _) defects_summable) (sq_nonneg _)

end QG.Scalar.Binding
