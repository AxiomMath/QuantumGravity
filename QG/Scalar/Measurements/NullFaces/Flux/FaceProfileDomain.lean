import QG.Scalar.Measurements.NullFaces.Flux.PatchProfile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-! The canonical radial energy domain for smooth profiles with summable
uniform radial bounds and compact interior support. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Laboratory

private def halfKernel (K : Set ℝ) (p : ℝ × ℝ) : ℝ :=
  K.indicator (fun _ => 1) p.1 * (1 + p.2 ^ 2)⁻¹ +
    (1 + p.1 ^ 2)⁻¹ * K.indicator (fun _ => 1) p.2

private theorem halfKernel_integrable {K : Set ℝ} (hK : IsCompact K) :
    Integrable (halfKernel K) (volume.prod volume) := by
  have hi : Integrable (K.indicator fun _ : ℝ => (1 : ℝ)) volume :=
    (integrableOn_const (hK.measure_lt_top (μ := volume)).ne).integrable_indicator
      hK.measurableSet
  exact (hi.mul_prod integrable_inv_one_add_sq).add (integrable_inv_one_add_sq.mul_prod hi)

private theorem halfKernel_nonneg (K : Set ℝ) (p : ℝ × ℝ) : 0 ≤ halfKernel K p := by
  unfold halfKernel
  exact add_nonneg
    (mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity))
    (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _))

private theorem halfQuotient_squared_le {K : Set ℝ} {R M : ℝ} {f : ℝ → ℝ}
    (hR : ∀ x ∈ K, x ^ 2 ≤ R ^ 2)
    (hf : Differentiable ℝ f) (hfK : ∀ x ∉ K, f x = 0)
    (hfM : ∀ x, ‖f x‖ ≤ M) (hdM : ∀ x, ‖deriv f x‖ ≤ M) (p : ℝ × ℝ) :
    ((f p.1 - f p.2)/(p.1-p.2))^2 ≤
      (8 * (3 + 2 * R ^ 2) * M ^ 2) * halfKernel K p := by
  let u := p.1
  let v := p.2
  have hdiff : ‖f u - f v‖ ≤ M * ‖u-v‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hf x) (fun x _ => hdM x)
      (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ v) (mem_univ u)
  have habs : ‖f u - f v‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith [hfM u, hfM v])
  have hsq (x y : ℝ) (h : ‖x‖ ≤ y) : x ^ 2 ≤ y ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg x) h 2
  have hbase : ((f u-f v)/(u-v))^2 ≤ 8 * M ^ 2 / (1 + (u-v)^2) := by
    have hpos : 0 < 1 + (u-v)^2 := by positivity
    by_cases hnear : (u-v)^2 ≤ 1
    · have hQ : ((f u-f v)/(u-v))^2 ≤ M^2 := by
        by_cases hzero : u - v = 0
        · simpa [hzero] using sq_nonneg M
        · rw [div_pow, div_le_iff₀ (sq_pos_of_ne_zero hzero)]
          simpa only [mul_pow, Real.norm_eq_abs, sq_abs] using hsq _ _ hdiff
      refine hQ.trans ((le_div_iff₀ hpos).mpr ?_)
      nlinarith [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hnear)]
    · have hdiffpos : 0 < (u-v)^2 := lt_trans zero_lt_one (lt_of_not_ge hnear)
      rw [div_pow, div_le_div_iff₀ hdiffpos hpos]
      have h := hsq _ _ habs
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (le_of_lt hpos),
        mul_nonneg (sq_nonneg M) (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hnear)))]
  have htrans (x y : ℝ) (hx : x ^ 2 ≤ R ^ 2) :
      (1 + (x-y)^2)⁻¹ ≤ (3 + 2 * R ^ 2) * (1 + y^2)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (2*x-y), sq_nonneg (R*(x-y))]
  have hcoeff : 0 ≤ 8 * M ^ 2 := by positivity
  by_cases hu : u ∈ K
  · have hKp : (1 + v ^ 2)⁻¹ ≤ halfKernel K p := by
      unfold halfKernel
      change _ ≤ K.indicator (fun _ => 1) u * (1 + v ^ 2)⁻¹ +
        (1 + u ^ 2)⁻¹ * K.indicator (fun _ => 1) v
      rw [indicator_of_mem hu, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity)
        (indicator_nonneg (fun _ _ => zero_le_one) _))
    refine hbase.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hKp (by positivity)))
    rw [div_eq_mul_inv]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left (htrans u v (hR u hu)) hcoeff
  · by_cases hv : v ∈ K
    · have hKp : (1 + u ^ 2)⁻¹ ≤ halfKernel K p := by
        unfold halfKernel
        change _ ≤ K.indicator (fun _ => 1) u * (1 + v ^ 2)⁻¹ +
          (1 + u ^ 2)⁻¹ * K.indicator (fun _ => 1) v
        rw [indicator_of_notMem hu, indicator_of_mem hv, zero_mul, mul_one, zero_add]
      have h := htrans v u (hR v hv)
      rw [show (v-u)^2 = (u-v)^2 by ring] at h
      refine hbase.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hKp (by positivity)))
      rw [div_eq_mul_inv]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left h hcoeff
    · change ((f u - f v)/(u-v))^2 ≤ _
      rw [hfK u hu, hfK v hv, sub_self, zero_div, zero_pow (show (2 : ℕ) ≠ 0 by decide)]
      exact mul_nonneg (by positivity) (halfKernel_nonneg K p)

/-- Uniform bounds on the radial slices and their first derivatives give
finiteness of the exact double-integral half seminorm. -/
theorem faceHalfSq_lt_top_of_uniform {F : Profile} {K : Set ℝ} {M : ModeIndex → ℝ}
    (hK : IsCompact K) (hF : ∀ j, Differentiable ℝ (F j))
    (hFK : ∀ j t, t ∉ K → F j t = 0)
    (hs : Summable fun j => (M j) ^ 2)
    (hval : ∀ j t, ‖F j t‖ ≤ M j) (hderiv : ∀ j t, ‖deriv (F j) t‖ ≤ M j) :
    halfSq F < ⊤ := by
  obtain ⟨R,hR⟩ := hK.bddAbove_image (continuous_norm.continuousOn : ContinuousOn
    (fun x : ℝ => ‖x‖) K)
  have hsR (t : ℝ) (ht : t ∈ K) : t^2 ≤ R^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg t) (hR (mem_image_of_mem (fun x : ℝ => ‖x‖) ht)) 2
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  let A (j : ModeIndex) := 8 * (3 + 2 * R ^ 2) * (M j)^2
  let L : ℝ≥0∞ := ∫⁻ p, ENNReal.ofReal (halfKernel K p) ∂μ
  have hL : L ≠ ⊤ := by
    change (∫⁻ p, ENNReal.ofReal (halfKernel K p) ∂μ) ≠ ⊤
    rw [← ofReal_integral_eq_lintegral_ofReal (halfKernel_integrable hK)
      (Eventually.of_forall fun p => halfKernel_nonneg K p)]
    exact ENNReal.ofReal_ne_top
  have hbound (j : ModeIndex) :
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (((F j p.1 - F j p.2)/(p.1-p.2))^2) ∂μ) ≤
        ENNReal.ofReal (A j) * L := by
    calc
      _ ≤ ∫⁻ p, ENNReal.ofReal (A j * halfKernel K p) ∂μ :=
        lintegral_mono fun p => ENNReal.ofReal_le_ofReal
          (halfQuotient_squared_le hsR (hF j) (hFK j) (hval j) (hderiv j) p)
      _ = _ := by
        have hA : 0 ≤ A j := by dsimp [A]; positivity
        simp_rw [ENNReal.ofReal_mul hA]
        rw [lintegral_const_mul'' _ (halfKernel_integrable hK).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  have hfin := ENNReal.ofReal_tsum_of_nonneg (f := A) (fun j => by dsimp [A]; positivity)
    (hs.mul_left (8 * (3 + 2 * R^2)))
  have hsum : (∑' j, ENNReal.ofReal (A j) * L) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_right, ← hfin]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL
  unfold halfSq
  change ENNReal.ofReal _ * (∑' j, ∫⁻ p : ℝ × ℝ,
    ENNReal.ofReal (((F j p.1 - F j p.2)/(p.1-p.2))^2) ∂μ) < ⊤
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((ENNReal.tsum_le_tsum hbound).trans_lt (lt_top_iff_ne_top.mpr hsum))

/-- A summable uniform envelope on a compact radial set bounds the full
sum of radial integrals. -/
theorem faceRadialSum_lt_top {G : ModeIndex → ℝ → ℝ} {K : Set ℝ} {A : ModeIndex → ℝ}
    (hK : IsCompact K) (hA : ∀ j, 0 ≤ A j) (hs : Summable A)
    (hG : ∀ j t, G j t ≤ A j) (hzero : ∀ j t, t ∉ K → G j t = 0) :
    (∑' j, ∫⁻ t, ENNReal.ofReal (G j t)) < ⊤ := by
  have hbound (j : ModeIndex) :
      (∫⁻ t, ENNReal.ofReal (G j t)) ≤ ENNReal.ofReal (A j) * volume K := by
    rw [← setLIntegral_const, ← lintegral_indicator hK.measurableSet]
    apply lintegral_mono
    intro t
    by_cases ht : t ∈ K
    · simpa only [indicator_of_mem ht] using ENNReal.ofReal_le_ofReal (hG j t)
    · simp [indicator_of_notMem ht, hzero j t ht]
  refine (ENNReal.tsum_le_tsum hbound).trans_lt ?_
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hA hs]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hK.measure_lt_top (μ := volume))

/-- Smooth profiles with common compact interior support and square-summable
uniform radial bounds belong to the canonical energy domain. -/
theorem faceEnergyDomain_of_uniform {F : Profile} {B : ℝ} {positive : Bool}
    {K : Set ℝ} {M : ModeIndex → ℝ}
    (hF : smoothList F (Ioo 0 B)) (hK : IsCompact K) (hKB : K ⊆ Ioo 0 B)
    (hFK : ∀ j, tsupport (F j) ⊆ K)
    (hs : Summable fun j => (M j)^2)
    (hs2 : Summable fun j => ((j.degree : ℝ)+1)^2 * (M j)^2)
    (hval : ∀ j t, ‖F j t‖ ≤ M j) (hderiv : ∀ j t, ‖deriv (F j) t‖ ≤ M j) :
    energyDomain positive B F := by
  have hzero (j : ModeIndex) (t : ℝ) (ht : t ∉ K) : F j t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => ht (hFK j h))
  have hd (j : ModeIndex) : Differentiable ℝ (F j) := (hF.2.1 j 1).differentiable (by decide)
  refine ⟨⟨fun j => ⟨(hd j).continuous.measurable, fun t ht =>
      hzero j t (fun hk => ht (hKB hk))⟩,
    faceHalfSq_lt_top_of_uniform hK hd hzero hs hval hderiv, ?_⟩,
    fun j => (hF.2.1 j 1).contDiffOn.absolutelyContinuousOnInterval, ?_⟩
  · intro ε hε
    refine ⟨F, hF, ?_⟩
    simpa [halfSq] using ENNReal.ofReal_pos.mpr hε
  obtain ⟨δ,hδK,hδmin⟩ := (hK.insert 1).exists_isMinOn (insert_nonempty 1 K) continuous_id.continuousOn
  have hδ : 0 < δ := by
    rcases mem_insert_iff.mp hδK with h | h
    · rw [h]; exact zero_lt_one
    · exact (hKB h).1
  have hδle (t : ℝ) (ht : t ∈ K) : δ ≤ t := hδmin (mem_insert_of_mem 1 ht)
  let w (j : ModeIndex) := ((j.degree : ℝ)+1)^2
  let G (j : ModeIndex) (t : ℝ) :=
    (deriv (F j) t)^2 + (order positive j : ℝ)*((order positive j : ℝ)+1)*(F j t/t)^2
  let A (j : ModeIndex) := (M j)^2 + (12 / δ^2) * (w j * (M j)^2)
  have hA (j : ModeIndex) : 0 ≤ A j := by dsimp [A,w]; positivity
  have hsum : Summable A := hs.add (hs2.mul_left (12 / δ^2))
  have hGzero (j : ModeIndex) (t : ℝ) (ht : t ∉ K) : G j t = 0 := by
    have he : F j =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds ht] with u hu
      exact hzero j u hu
    simp [G, hzero j t ht, he.deriv_eq]
  have hG (j : ModeIndex) (t : ℝ) : G j t ≤ A j := by
    by_cases ht : t ∈ K
    · have hn : (order positive j : ℝ) ≤ (j.degree : ℝ) + 2 := by
        unfold order
        split_ifs with h h
        · norm_num [h.2]
        · norm_num [h.2]
        · linarith
      have hn0 : 0 ≤ (order positive j : ℝ) := by positivity
      have hw : (order positive j : ℝ) * ((order positive j : ℝ) + 1) ≤ 12 * w j := by
        have hj : 0 ≤ (j.degree : ℝ) := by positivity
        calc
          _ ≤ ((j.degree : ℝ)+2) * ((j.degree : ℝ)+3) :=
            mul_le_mul hn (by linarith) (by positivity) (by positivity)
          _ ≤ _ := by dsimp [w]; nlinarith
      have hd' : (deriv (F j) t)^2 ≤ (M j)^2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg _) (hderiv j t) 2
      have hq : (F j t / t)^2 ≤ (M j)^2 / δ^2 := by
        rw [div_pow]
        apply div_le_div₀
        · positivity
        · simpa only [Real.norm_eq_abs, sq_abs] using
            pow_le_pow_left₀ (norm_nonneg _) (hval j t) 2
        · positivity
        · exact pow_le_pow_left₀ hδ.le (hδle t ht) 2
      exact add_le_add hd' (by
        calc
          _ ≤ (12 * w j) * ((M j)^2 / δ^2) :=
            mul_le_mul hw hq (sq_nonneg _) (by dsimp [w]; positivity)
          _ = _ := by ring)
    · rw [hGzero j t ht]
      exact hA j
  exact (ENNReal.tsum_le_tsum fun j => lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt
    (faceRadialSum_lt_top hK hA hsum hG hGzero)

end QG.Scalar.Laboratory
