import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PackedRadialCap
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialSpectrum

/-! The retained half-threshold spectrum of the physical finite clock window. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Recognition
open scoped Classical ComplexConjugate ENNReal InnerProductSpace ComplexOrder

namespace QG.Scalar.Microscopic

open QG.Scalar.Evaporation.TerminalRadialWindow

private abbrev clockWindow (s : IdleLaw.Setting) : Set ℝ :=
  Icc (-r s.1 ^ 4) (r s.1 ^ 4)

private theorem stock_support (s : IdleLaw.Setting) (hs : 0 < reserve s) :
    tsupport (scaledPackingTaper s) ⊆ Icc (reserve s / 2) (2 * reserve s) := by
  apply closure_minimal _ isClosed_Icc
  intro k hk
  have h := packingTaper_window.2.2.2 (subset_tsupport _ (show
    packingTaper (k / reserve s) ≠ 0 from hk))
  exact ⟨by linarith [(le_div_iff₀ hs).mp h.1], (div_le_iff₀ hs).mp h.2⟩

private def physicalStock (s : IdleLaw.Setting) (hs : 0 < reserve s) : QG.Scalar.Evaporation.TerminalRadialWindow.Taper where
  χ := scaledPackingTaper s
  continuous := (packingTaper_window.1 0).continuous.comp (continuous_id.div_const _)
  support := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (stock_support s hs)
  bounded k := by
    have h := (scaledPackingTaper_band s hs).2 k
    rw [abs_of_nonneg h.1]
    exact h.2

private theorem packedRadialRead_eq (s : IdleLaw.Setting) (hs : 0 < reserve s) :
    packedRadialRead s hs = read (physicalStock s hs) (clockWindow s) measurableSet_Icc := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  have h := read_ae (physicalStock s hs) (clockWindow s) measurableSet_Icc u
  change ⇑(read (physicalStock s hs) (clockWindow s) measurableSet_Icc u) =ᵐ[volume]
    (clockWindow s).indicator (Driven.Bplus (fun k => (scaledPackingTaper s k : ℂ) * u k)) at h
  exact (packedRadialRead_ae s hs u).trans h.symm

private theorem packedRadialCap_eq (s : IdleLaw.Setting) (hs : 0 < reserve s) :
    packedRadialCap s hs = concentration (physicalStock s hs) (clockWindow s) measurableSet_Icc := by
  unfold packedRadialCap concentration
  rw [packedRadialRead_eq]

private theorem radialCap_congr (s : IdleLaw.Setting) {u v : Wave}
    (h : u =ᵐ[volume] v) : radialCap s packingTaper u = radialCap s packingTaper v := by
  have hRead : Driven.Bplus (fun k => (packingTaper (k / reserve s) : ℂ) * u k) =
      Driven.Bplus (fun k => (packingTaper (k / reserve s) : ℂ) * v k) := by
    funext t
    unfold Driven.Bplus
    congr 1
    apply integral_congr_ae
    filter_upwards [h] with k hk
    rw [hk]
  unfold radialCap
  rw [hRead]

private theorem of_radialCap_eigen (s : IdleLaw.Setting) (hs : 0 < reserve s) (u : LineL2)
    (p : ℝ) (he : radialCap s packingTaper u =ᵐ[volume] p • (u : Wave)) :
    packedRadialCap s hs u = (p : ℂ) • u := by
  apply Lp.ext
  have h := Lp.coeFn_smul (p : ℂ) u
  filter_upwards [packedRadialCap_ae s hs u, he, h] with k hcap heig hscl
  rw [hcap, heig, hscl]
  rfl

private theorem eigen_support (s : IdleLaw.Setting) (hs : 0 < reserve s) (u : LineL2)
    {p : ℝ} (hp : 1 / 2 ≤ p) (he : packedRadialCap s hs u = (p : ℂ) • u) :
    ∀ᵐ k ∂volume, k ∉ Icc (reserve s / 2) (2 * reserve s) → u k = 0 := by
  have hp' : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  filter_upwards [packedRadialCap_ae s hs u, Lp.coeFn_smul (p : ℂ) u] with k hcap hscl hk
  have hz : scaledPackingTaper s k = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hk (stock_support s hs h))
  have heq : (p : ℂ) * u k = 0 := by
    rw [← smul_eq_mul, ← Pi.smul_apply, ← hscl, ← he, hcap]
    change packingTaper (k / reserve s) = 0 at hz
    simp [radialCap, hz]
  exact (mul_eq_zero.mp heq).resolve_left hp'

private theorem waveGram_of_stock (s : IdleLaw.Setting) (hs : 0 < reserve s) (u v : LineL2)
    (hu : ∀ᵐ k ∂volume, k ∉ Icc (reserve s / 2) (2 * reserve s) → u k = 0) :
    waveGram u v = ⟪u, v⟫_ℂ := by
  rw [waveGram, L2.inner_def, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [hu] with k hk
  by_cases hp : k ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hp, RCLike.inner_apply']
  · have hOut : k ∉ Icc (reserve s / 2) (2 * reserve s) := fun h =>
      hp ((show 0 < reserve s / 2 by positivity).trans_le h.1)
    simp [hp, hk hOut]

private theorem stock_integral_sq_le (s : IdleLaw.Setting) (hs : 0 < reserve s) :
    (∫ k, (scaledPackingTaper s k) ^ 2) ≤ 3 * reserve s / 2 := by
  let S : Set ℝ := Icc (reserve s / 2) (2 * reserve s)
  let hC := physicalStock s hs
  have hi : Integrable (fun k => (scaledPackingTaper s k) ^ 2) :=
    by
      have he : (fun k => scaledPackingTaper s k ^ (2 : ℕ)) = hC.χ ^ (2 : ℕ) := by
        funext k
        rw [Pi.pow_apply]
        rfl
      rw [he]
      apply Continuous.integrable_of_hasCompactSupport (hC.continuous.pow 2)
      rw [pow_two]
      exact hC.support.mul_right
  have hOne : Integrable (S.indicator fun _ => (1 : ℝ)) :=
    integrable_indicator_iff measurableSet_Icc |>.mpr
      (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
  calc
    _ ≤ ∫ k, S.indicator (fun _ => (1 : ℝ)) k := by
      apply integral_mono hi hOne
      intro k
      by_cases hk : k ∈ S
      · rw [indicator_of_mem hk]
        simpa using pow_le_one₀ ((scaledPackingTaper_band s hs).2 k).1
          ((scaledPackingTaper_band s hs).2 k).2 (n := 2)
      · have hz := image_eq_zero_of_notMem_tsupport (fun h => hk (stock_support s hs h))
        simp [hz, indicator_of_notMem hk]
    _ = _ := by
      rw [integral_indicator_const _ measurableSet_Icc]
      change (volume (Icc (reserve s / 2) (2 * reserve s))).toReal • (1 : ℝ) = _
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]
      ring

/-- The complete finite list of retained radial keys, including the
threshold eigenvalue, on the original positive-frequency measure. -/
structure PackedRadialKeys (s : IdleLaw.Setting) where
  n : ℕ
  vector : Fin n → LineL2
  eigenvalue : Fin n → ℝ
  interval : ∀ j, eigenvalue j ∈ Icc (1/2) 1
  cutoff : ∀ j, radialCap s packingTaper (vector j) =ᵐ[volume] eigenvalue j • (vector j : Wave)
  support : ∀ j, ∀ᵐ k ∂volume, k ∉ Icc (reserve s / 2) (2 * reserve s) → vector j k = 0
  unit : ∀ i j, waveGram (vector i) (vector j) = if i = j then 1 else 0
  full : ∀ (f : Wave), MemLp f 2 volume → ∀ p ≥ (1 : ℝ) / 2,
    radialCap s packingTaper f =ᵐ[volume] p • f →
      ∃ z : Fin n → ℂ, f =ᵐ[volume] ∑ j, z j • (vector j : Wave)
  rank : (n : ℝ) ≤ 3 * r s.1 ^ 4 * reserve s / Real.pi

private theorem eigen_expansion (s : IdleLaw.Setting) (hs : 0 < reserve s)
    {ι : Type} (b : HilbertBasis ι ℂ LineL2) (keep : Finset ι) (w : ι → ℝ)
    (hEigen : ∀ i, packedRadialCap s hs (b i) = (w i : ℂ) • b i)
    (hkeep : ∀ i, i ∈ keep ↔ 1 / 2 ≤ w i)
    (u : LineL2) (p : ℝ) (hp : 1 / 2 ≤ p)
    (he : packedRadialCap s hs u = (p : ℂ) • u) :
    u = ∑ i ∈ keep, ⟪b i, u⟫_ℂ • b i := by
  have hsa : (packedRadialCap s hs).adjoint = packedRadialCap s hs := by
    unfold packedRadialCap
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hoff (i : ι) (hi : i ∉ keep) : ⟪b i, u⟫_ℂ = 0 := by
    have hx := (packedRadialCap s hs).adjoint_inner_right (b i) u
    rw [hsa, he, hEigen, inner_smul_right, inner_smul_left, Complex.conj_ofReal] at hx
    have hne : ((p - w i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (sub_ne_zero.mpr (ne_of_gt ((lt_of_not_ge (mt (hkeep i).mpr hi)).trans_le hp)))
    refine (mul_eq_zero.mp ?_).resolve_left hne
    push_cast
    rw [sub_mul, hx, sub_self]
  have hsum : HasSum (fun i => ⟪b i, u⟫_ℂ • b i) u := by
    simpa only [b.repr_apply_apply] using b.hasSum_repr u
  exact hsum.unique (hasSum_sum_of_ne_finset_zero fun i hi => by rw [hoff i hi, zero_smul])

theorem exists_packedRadialKeys (s : IdleLaw.Setting) (hs : 0 < reserve s) :
    Nonempty (PackedRadialKeys s) := by
  obtain ⟨ι, b, keep, w, hEig, hkeep, hRank, -⟩ := exists_halfThreshold
    (physicalStock s hs) measurableSet_Icc
    (show volume (clockWindow s) < ∞ from isCompact_Icc.measure_lt_top)
  let e : Fin keep.card ≃ keep := keep.equivFin.symm
  have hEigen (i : ι) : packedRadialCap s hs (b i) = (w i : ℂ) • b i := by
    rw [packedRadialCap_eq]
    exact hEig i
  have hOn (j : Fin keep.card) : 1 / 2 ≤ w (e j).val := (hkeep _).mp (e j).property
  have hSupp (j : Fin keep.card) := eigen_support s hs (b (e j).val) (hOn j) (hEigen _)
  refine ⟨⟨keep.card, fun j => b (e j).val, fun j => w (e j).val, ?_, ?_, hSupp, ?_, ?_, ?_⟩⟩
  · intro j
    refine ⟨hOn j, ?_⟩
    have hBound := (read (physicalStock s hs) (clockWindow s) measurableSet_Icc).le_opNorm (b (e j).val)
    rw [b.orthonormal.norm_eq_one, mul_one] at hBound
    have hNorm := hBound.trans (read_norm_le (physicalStock s hs) (clockWindow s) measurableSet_Icc)
    have hRay := ContinuousLinearMap.adjoint_inner_right
      (packedRadialRead s hs) (b (e j).val) (packedRadialRead s hs (b (e j).val))
    change ⟪b (e j).val, packedRadialCap s hs (b (e j).val)⟫_ℂ = _ at hRay
    rw [hEigen, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one] at hRay
    rw [packedRadialRead_eq] at hRay
    have hRe := congrArg Complex.re hRay
    simp only [one_pow, RCLike.ofReal_one, mul_one, Complex.ofReal_re] at hRe
    calc
      _ = _ := hRe
      _ = ‖read (physicalStock s hs) (clockWindow s) measurableSet_Icc (b (e j).val)‖ ^ 2 :=
        (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
      _ ≤ _ := pow_le_one₀ (norm_nonneg _) hNorm
  · intro j
    have h := packedRadialCap_ae s hs (b (e j).val)
    rw [hEigen] at h
    exact h.symm.trans (Lp.coeFn_smul _ _)
  · intro i j
    rw [waveGram_of_stock s hs _ _ (hSupp i), orthonormal_iff_ite.mp b.orthonormal]
    have he : ((e i).val = (e j).val) ↔ i = j :=
      ⟨fun h => e.injective (Subtype.ext h), congrArg (fun j => (e j).val)⟩
    simp only [he]
  · intro f hf p hp he
    let u := hf.toLp f
    have hu : (u : Wave) =ᵐ[volume] f := hf.coeFn_toLp
    have hEu : packedRadialCap s hs u = (p : ℂ) • u := by
      apply of_radialCap_eigen s hs u p
      rw [radialCap_congr s hu]
      filter_upwards [he, hu] with k hk hu'
      simpa only [Pi.smul_apply] using hk.trans (congrArg (p • ·) hu'.symm)
    let z (i : Fin keep.card) := ⟪b (e i).val, u⟫_ℂ
    have hsum : u = ∑ i, z i • b (e i).val := by
      rw [eigen_expansion s hs b keep w hEigen hkeep u p hp hEu, ← Finset.sum_coe_sort]
      exact (Fintype.sum_equiv e _ _ (fun i => rfl)).symm
    refine ⟨z, ?_⟩
    have hcoe := Lp.coeFn_finsetSum Finset.univ (fun i => z i • b (e i).val)
    rw [← hsum] at hcoe
    have hsmul : ∀ᵐ k ∂volume, ∀ i,
        ((z i • b (e i).val : LineL2) : Wave) k = (z i • (b (e i).val : Wave)) k :=
      ae_all_iff.mpr (fun i => Lp.coeFn_smul _ _)
    filter_upwards [hu, hcoe, hsmul] with k hku hks hkm
    rw [← hku, hks]
    simp only [Finset.sum_apply, hkm]
  · have hWindow : (volume (clockWindow s)).toReal = 2 * r s.1 ^ 4 := by
      have hR : 0 ≤ r s.1 ^ 4 := pow_nonneg (by unfold r; positivity) _
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (neg_le_self hR))]
      ring
    change (keep.card : ℝ) ≤ _
    change (keep.card : ℝ) ≤ (volume (clockWindow s)).toReal *
      ((∫ k, (scaledPackingTaper s k) ^ 2) / Real.pi) at hRank
    rw [hWindow] at hRank
    calc
      _ ≤ 2 * r s.1 ^ 4 * ((∫ k, (scaledPackingTaper s k) ^ 2) / Real.pi) := hRank
      _ ≤ 2 * r s.1 ^ 4 * ((3 * reserve s / 2) / Real.pi) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (stock_integral_sq_le s hs)
          Real.pi_pos.le) (by positivity)
      _ = _ := by ring

/-- The same retained clock keys are used for every column at a setting. -/
def packedRadialKeys (s : IdleLaw.Setting) (hs : 0 < reserve s) : PackedRadialKeys s :=
  Classical.choice (exists_packedRadialKeys s hs)

end QG.Scalar.Microscopic
