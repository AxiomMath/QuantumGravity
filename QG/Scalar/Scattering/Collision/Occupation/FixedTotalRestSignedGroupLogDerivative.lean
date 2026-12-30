import QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedWeightedCutLimit

/-! Strong logarithmic differentiation of the actual cut-limit signed
group on the common rest occupation sum. -/

noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped Interval Topology

namespace QG.Scalar.Scattering
open ScalarModel

local notation "H₀" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
local notation "Fibre" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "Op₀" => Op H₀

local instance FixedTotalRestSignedGroupLogDerivativeRealNormedSpace : NormedSpace ℝ Op₀ := NormedSpace.restrictScalars ℝ ℂ _
local instance FixedTotalRestSignedGroupLogDerivativeContinuousSMul : ContinuousSMul ℝ Op₀ :=
  ⟨show Continuous (fun p : ℝ × Op₀ => (p.1 : ℂ) • p.2) from
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩

open private signedDuHamel_reverse_mem from QG.Scalar.Scattering.Collision.Mixed.WeightedSignedDuhamel
open private tendsto_weighted_apply_of_eventual_bound
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrbitContinuity

/-- A link on the same finite Wick cuts, with its actual strong count limit.
The weight coordinates include both signs of elapsed time. -/
structure FixedTotalRestLogGroupLink (T : ℕ → ℝ → Op₀) (D : Set ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) where
  cut : ℕ → ℝ → ℝ → Op₀
  group : ℝ → ℝ → Op₀
  decode : ∀ y ∈ D, ∀ s, |s| ≤ 1 → ∀ N u,
    fixedTotalWeightDecode b hb (cut N y s u) =
      exp (s • (Complex.I • T N y)) (fixedTotalWeightDecode a ha u)
  bound : ∀ y ∈ D, ∀ s, |s| ≤ 1 → ∀ N, ‖cut N y s‖ ≤ 2
  group_bound : ∀ y ∈ D, ∀ s, |s| ≤ 1 → ‖group y s‖ ≤ 2
  cut_continuous : ∀ y ∈ D, ∀ N u, ContinuousOn (fun s => cut N y s u) (Icc (-1 : ℝ) 1)
  group_continuous : ∀ y ∈ D, ∀ u, ContinuousOn (fun s => group y s u) (Icc (-1 : ℝ) 1)
  limit : ∀ y ∈ D, ∀ s, |s| ≤ 1 → ∀ u,
    Tendsto (fun N => cut N y s u) atTop (𝓝 (group y s u))

private theorem abs_le_one_of_mem_signedInterval {s t : ℝ} (ht : |t| ≤ 1)
    (hs : s ∈ uIcc 0 t) : |s| ≤ 1 :=
  abs_le.mpr ⟨(le_min (by norm_num) (abs_le.mp ht).1).trans hs.1,
    hs.2.trans (max_le (by norm_num) (abs_le.mp ht).2)⟩

private theorem signedInterval_subset_unit {t : ℝ} (ht : |t| ≤ 1) :
    uIcc 0 t ⊆ Icc (-1 : ℝ) 1 :=
  fun _ hs => abs_le.mp (abs_le_one_of_mem_signedInterval ht hs)

/-- Remove the count cutoff in the actual signed group secant, using
one common price for the encoded generator secants. -/
theorem fixedTotalRestLogGroup_slope
    {a γ β b : ℝ} (ha : 0 ≤ a) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (T : ℕ → ℝ → Op₀)
    (hT : ∀ N y (u : Fibre), fixedTotalOccupationCut N (T N y u) = T N y u)
    {D : Set ℝ} (L : FixedTotalRestLogGroupLink T D hβ hb)
    (R : FixedTotalRestLogGroupLink T D ha hγ) (F : FixedTotalRestLogGroupLink T D ha hb)
    {x y t : ℝ} (hx : x ∈ D) (hy : y ∈ D) (ht : |t| ≤ 1) (u : Fibre)
    {B : Op₀} {K : ℝ}
    (hK : ∀ N, ‖slope (fun z => fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T N z)) x y‖ ≤ K)
    (hB : Tendsto (fun N => slope
      (fun z => fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T N z)) x y)
      atTop (𝓝 B)) :
    slope (fun z => F.group z t u) x y =
      ∫ s in 0..t, L.group x (t-s) (B (R.group y s u)) := by
  -- The finite endpoint maps are used only at the two specified masses.
  let G (N : ℕ) (z : ℝ) : Fibre :=
    if z = x then F.cut N x t u else F.cut N y t u
  have hG (N : ℕ) (z : ℝ) :
      fixedTotalWeightDecode b hb (G N z) =
        exp (t • (Complex.I • T N (if z = x then x else y))) (fixedTotalWeightDecode a ha u) := by
    by_cases hz : z = x
    · simpa only [G, ite_eq_left hz] using F.decode x hx t ht N u
    · simpa only [G, ite_eq_right hz] using F.decode y hy t ht N u
  let T' (N : ℕ) (z : ℝ) := T N (if z = x then x else y)
  by_cases he : y = x
  · subst y
    simp only [slope_same] at hB ⊢
    have hB₀ : B = 0 := tendsto_nhds_unique hB tendsto_const_nhds
    simp [hB₀]
  have hTx (N : ℕ) : T' N x = T N x := by simp [T']
  have hTy (N : ℕ) : T' N y = T N y := by simp [T', he]
  have hEq (N : ℕ) :
      slope (fun z => fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T' N z)) x y =
      slope (fun z => fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T N z)) x y := by
    simp only [slope_def_module, hTx, hTy]
  refine fixedTotalSignedWeightedGroup_cutSlope_limit a γ β b ha hγ hβ hb
    T' (fun N z => hT N _) (fun N => L.cut N x) (fun N => R.cut N y)
    (L.group x) (R.group y) B G (fun z => F.group z t u) x y t u (Cᵣ := 2) (Cᵦ := K) zero_le_two ((norm_nonneg _).trans (hK 0)) ?_ ?_ hG
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro N s hs v
    rw [hTx]
    exact L.decode x hx s (abs_le_one_of_mem_signedInterval ht hs) N v
  · intro N s hs v
    rw [hTy]
    exact R.decode y hy s (abs_le_one_of_mem_signedInterval ht hs) N v
  · exact fun N s hs => L.bound x hx s (abs_le_one_of_mem_signedInterval ht hs) N
  · exact fun N s hs => R.bound y hy s (abs_le_one_of_mem_signedInterval ht hs) N
  · exact fun N v => (L.cut_continuous x hx N v).mono (signedInterval_subset_unit ht)
  · exact fun N => (R.cut_continuous y hy N u).mono (signedInterval_subset_unit ht)
  · exact fun s hs v => L.limit x hx s (abs_le_one_of_mem_signedInterval ht hs) v
  · exact fun s hs v => R.limit y hy s (abs_le_one_of_mem_signedInterval ht hs) v
  · simpa only [G, ite_eq_left rfl] using F.limit x hx t ht u
  · simpa only [G, ite_eq_right he] using F.limit y hy t ht u
  · simpa only [hEq] using hK
  · simpa only [hEq] using hB

/-- The bound for the integrated weighted insertion holds on both
orientations of time. -/
theorem norm_fixedTotalRestLogGroup_integral
    {a γ β b : ℝ} {ha : 0 ≤ a} {hγ : 0 ≤ γ} {hβ : 0 ≤ β} {hb : 0 ≤ b}
    {T : ℕ → ℝ → Op₀} {D : Set ℝ} {x y t : ℝ}
    (L : FixedTotalRestLogGroupLink T D hβ hb) (R : FixedTotalRestLogGroupLink T D ha hγ)
    (hx : x ∈ D) (hy : y ∈ D) (ht : |t| ≤ 1) (u : Fibre) (B : Op₀) :
    ‖∫ s in 0..t, L.group x (t-s) (B (R.group y s u))‖ ≤
      4 * ‖B‖ * ‖u‖ * |t| := by
  calc
    _ ≤ (2 * (‖B‖ * (2 * ‖u‖))) * |t-0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      have h := uIoc_subset_uIcc hs
      have hR := (R.group y s).le_of_opNorm_le
        (R.group_bound y hy s (abs_le_one_of_mem_signedInterval ht h)) u
      have hL := (L.group x (t-s)).le_of_opNorm_le
        (L.group_bound x hx (t-s) (abs_le_one_of_mem_signedInterval ht (signedDuHamel_reverse_mem h)))
        (B (R.group y s u))
      exact hL.trans (mul_le_mul_of_nonneg_left
        ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _))) zero_le_two)
    _ = _ := by rw [sub_zero]; ring

/-- Extra strict weights turn the count-uniform actual generator secant
bound into strong continuity of each weighted orbit in the log mass.
There is one local Lipschitz bound for all times of modulus at most one. -/
theorem continuousAt_fixedTotalRestLogGroup_of_localSecant
    {a γ β b : ℝ} (ha : 0 ≤ a) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (T : ℕ → ℝ → Op₀)
    (hT : ∀ N y (u : Fibre), fixedTotalOccupationCut N (T N y u) = T N y u)
    {D : Set ℝ} {x t : ℝ} (hD : D ∈ 𝓝 x) (ht : |t| ≤ 1)
    (L : FixedTotalRestLogGroupLink T D hβ hb) (R : FixedTotalRestLogGroupLink T D ha hγ)
    (F : FixedTotalRestLogGroupLink T D ha hb) (u : Fibre) (K : ℝ)
    (hCut : ∀ y ∈ D, ∃ B : Op₀, ‖B‖ ≤ K ∧
      (∀ N, ‖slope (fun z => fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T N z)) x y‖ ≤ K) ∧
      Tendsto (fun N => slope (fun z => fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T N z)) x y)
        atTop (𝓝 B)) :
    ContinuousAt (fun y => F.group y t u) x := by
  have hx := mem_of_mem_nhds hD
  have hLip : ∀ y ∈ D, ‖F.group y t u - F.group x t u‖ ≤ ‖y-x‖ * (4 * K * ‖u‖ * |t|) := by
    intro y hy
    obtain ⟨B, hB, hK, hlim⟩ := hCut y hy
    let f (z : ℝ) := F.group z t u
    change ‖f y - f x‖ ≤ _
    have hS : (y-x) • slope f x y = f y - f x := sub_smul_slope f x y
    rw [← hS, norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have he := fixedTotalRestLogGroup_slope ha hγ hβ hb T hT L R F hx hy ht u hK hlim
    change ‖slope (fun z => F.group z t u) x y‖ ≤ _
    rw [he]
    exact (norm_fixedTotalRestLogGroup_integral L R hx hy ht u B).trans (by
      gcongr)
  change Tendsto (fun y => F.group y t u) (𝓝 x) (𝓝 (F.group x t u))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ((show ∀ᶠ y in 𝓝 x, y ∈ D from hD).mono hLip) ?_
  have h : ContinuousAt (fun y : ℝ => ‖y-x‖ * (4 * K * ‖u‖ * |t|)) x := by fun_prop
  simpa only [sub_self, norm_zero, zero_mul] using h.tendsto

/-- Local strong differentiation of the actual weighted signed group. The
middle operator is the norm derivative of the counted generator limit.
The right link only has to be strongly continuous in log mass. -/
theorem hasDerivAt_fixedTotalRestLogGroup
    {a γ β b : ℝ} (ha : 0 ≤ a) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (T : ℕ → ℝ → Op₀)
    (hT : ∀ N y (u : Fibre), fixedTotalOccupationCut N (T N y u) = T N y u)
    {D : Set ℝ} {x t : ℝ} (hD : D ∈ 𝓝 x) (ht : |t| ≤ 1)
    (L : FixedTotalRestLogGroupLink T D hβ hb) (R : FixedTotalRestLogGroupLink T D ha hγ)
    (F : FixedTotalRestLogGroupLink T D ha hb) (u : Fibre) (W : ℝ → Op₀) (W' : Op₀)
    (hWt : ∀ y ∈ D, Tendsto (fun N => fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T N y))
      atTop (𝓝 (W y)))
    (hW : HasDerivAt W W' x)
    {K : ℝ} (hK : ∀ y ∈ D, ∀ N,
      ‖slope (fun z => fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T N z)) x y‖ ≤ K)
    (hR : ∀ s ∈ uIcc 0 t, Tendsto (fun y => R.group y s u) (𝓝[≠] x) (𝓝 (R.group x s u))) :
    HasDerivAt (fun y => F.group y t u)
      (∫ s in 0..t, L.group x (t-s) (W' (R.group x s u))) x := by
  have hx := mem_of_mem_nhds hD
  have hd : ∀ᶠ y in 𝓝[≠] x, y ∈ D := nhdsWithin_le_nhds hD
  let B (y : ℝ) := slope W x y
  have hlim (y : ℝ) (hy : y ∈ D) :
      Tendsto (fun N => slope (fun z =>
        fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T N z)) x y)
        atTop (𝓝 (B y)) := by
    simpa only [B, slope_def_module] using ((hWt y hy).sub (hWt x hx)).const_smul (y-x)⁻¹
  have hB (y : ℝ) (hy : y ∈ D) : ‖B y‖ ≤ K :=
    le_of_tendsto (hlim y hy).norm (Eventually.of_forall (hK y hy))
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hB x hx)
  have hEq : ∀ᶠ y in 𝓝[≠] x, slope (fun y => F.group y t u) x y =
      ∫ s in 0..t, L.group x (t-s) (B y (R.group y s u)) :=
    hd.mono fun y hy => fixedTotalRestLogGroup_slope ha hγ hβ hb T hT L R F
      hx hy ht u (hK y hy) (hlim y hy)
  have hB' : Tendsto B (𝓝[≠] x) (𝓝 W') := hasDerivAt_iff_tendsto_slope.mp hW
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine Tendsto.congr' (hEq.mono fun _ hy => hy.symm) ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (fun _ => 2 * (K * (2 * ‖u‖))) ?_ ?_ (continuous_const.intervalIntegrable 0 t) ?_
  · exact hd.mono fun y hy => aeStronglyMeasurable_fixedTotalWeightedDuhamel_integrand
      t u (L.group x) (R.group y) (B y) 2
      (fun v => (L.group_continuous x hx v).mono (signedInterval_subset_unit ht))
      ((R.group_continuous y hy u).mono (signedInterval_subset_unit ht))
      (fun s hs => L.group_bound x hx s (abs_le_one_of_mem_signedInterval ht hs))
  · exact hd.mono fun y hy => ae_of_all _ fun s hs =>
      ((L.group x (t-s)).le_of_opNorm_le
        (L.group_bound x hx (t-s) (abs_le_one_of_mem_signedInterval ht
          (signedDuHamel_reverse_mem (uIoc_subset_uIcc hs)))) _).trans
        (mul_le_mul_of_nonneg_left (((B y).le_of_opNorm_le (hB y hy) _).trans
          (mul_le_mul_of_nonneg_left ((R.group y s).le_of_opNorm_le
            (R.group_bound y hy s (abs_le_one_of_mem_signedInterval ht (uIoc_subset_uIcc hs))) u) hK₀))
          zero_le_two)
  · refine ae_of_all _ fun s hs => ?_
    have hEval := ((ContinuousLinearMap.apply ℂ Fibre (R.group x s u)).continuous.tendsto W').comp hB'
    exact ((L.group x (t-s)).continuous.tendsto _).comp
      (tendsto_weighted_apply_of_eventual_bound (hd.mono hB) (hR s (uIoc_subset_uIcc hs)) hEval)

/-- One extra pair of intermediate weights supplies the right-link
continuity by the same actual count secants. The only differentiation
input is the measured norm derivative of the middle generator link. -/
theorem hasDerivAt_fixedTotalRestLogGroup_of_spare_weights
    {a γ' β' γ β b : ℝ} (ha : 0 ≤ a) (hγ' : 0 ≤ γ') (hβ' : 0 ≤ β')
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (T : ℕ → ℝ → Op₀)
    (hT : ∀ N y (u : Fibre), fixedTotalOccupationCut N (T N y u) = T N y u)
    {D : Set ℝ} {x t : ℝ} (hD : D ∈ 𝓝 x) (ht : |t| ≤ 1)
    (L : FixedTotalRestLogGroupLink T D hβ hb) (R : FixedTotalRestLogGroupLink T D ha hγ)
    (F : FixedTotalRestLogGroupLink T D ha hb)
    (L' : FixedTotalRestLogGroupLink T D hβ' hγ) (R' : FixedTotalRestLogGroupLink T D ha hγ')
    (u : Fibre) (W : ℝ → Op₀) (W' : Op₀)
    (hWt : ∀ y ∈ D, Tendsto (fun N => fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T N y))
      atTop (𝓝 (W y)))
    (hW : HasDerivAt W W' x)
    {K K' : ℝ} (hK : ∀ y ∈ D, ∀ N,
      ‖slope (fun z => fixedTotalSignedWeightedGeneratorCut γ β hγ hβ N (T N z)) x y‖ ≤ K)
    (hCut : ∀ y ∈ D, ∃ B : Op₀, ‖B‖ ≤ K' ∧
      (∀ N, ‖slope (fun z => fixedTotalSignedWeightedGeneratorCut γ' β' hγ' hβ' N (T N z)) x y‖ ≤ K') ∧
      Tendsto (fun N => slope
        (fun z => fixedTotalSignedWeightedGeneratorCut γ' β' hγ' hβ' N (T N z)) x y)
        atTop (𝓝 B)) :
    HasDerivAt (fun y => F.group y t u)
      (∫ s in 0..t, L.group x (t-s) (W' (R.group x s u))) x := by
  apply hasDerivAt_fixedTotalRestLogGroup ha hγ hβ hb T hT hD ht L R F u W W' hWt hW hK
  intro s hs
  exact (continuousAt_fixedTotalRestLogGroup_of_localSecant ha hγ' hβ' hγ T hT hD
    (abs_le_one_of_mem_signedInterval ht hs) L' R' R u K' hCut).tendsto.mono_left nhdsWithin_le_nhds

end QG.Scalar.Scattering
