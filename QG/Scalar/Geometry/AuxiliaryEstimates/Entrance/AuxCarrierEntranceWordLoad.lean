import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceWordProduct
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLoadBound
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFreeWords

/-! The highest rate derivative in the commuted original Newton load. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private spatialWord_contDiffOn partialD_eq_of_germ from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceWordProduct

open private valueCoefficientAt fluxCoefficientAt exists_value_and_flux_bounds from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLoadBound

private theorem entranceSpatial_finset_sum {ι : Type*} (s : Finset ι)
    {O : Set Space3} (hO : IsOpen O) (w : List Axis) (f : ι → Function3)
    (hf : ∀ i ∈ s, ContDiffOn ℝ (w.length : ℕ∞ω) (f i) O) {x : Space3} (hx : x ∈ O) :
    spatialDifferentialWord (fun y => ∑ i ∈ s, f i y) w x =
      ∑ i ∈ s, spatialDifferentialWord (f i) w x := by
  induction w generalizing x with
  | nil => rfl
  | cons k w ih =>
    have hgerm : spatialDifferentialWord (fun y => ∑ i ∈ s, f i y) w =ᶠ[𝓝 x]
        fun y => ∑ i ∈ s, spatialDifferentialWord (f i) w y :=
      (show ∀ᶠ y in 𝓝 x, y ∈ O from hO.mem_nhds hx).mono fun y hy => ih
        (fun i hi => (hf i hi).of_le (by exact_mod_cast Nat.le_succ w.length)) hy
    change partialD (spatialDifferentialWord (fun y => ∑ i ∈ s, f i y) w) k x = _
    rw [partialD_eq_of_germ hgerm k]
    exact partialD_sum s (fun i hi => ((spatialWord_contDiffOn hO w 1
      (hf i hi |>.of_le (by simp [Nat.add_comm]))).contDiffAt
        (hO.mem_nhds hx)).differentiableAt one_ne_zero) k

private theorem entranceSpatial_sub {O : Set Space3} (hO : IsOpen O) (w : List Axis)
    {f g : Function3} (hf : ContDiffOn ℝ (w.length : ℕ∞ω) f O)
    (hg : ContDiffOn ℝ (w.length : ℕ∞ω) g O) {x : Space3} (hx : x ∈ O) :
    spatialDifferentialWord (fun y => f y - g y) w x =
      spatialDifferentialWord f w x - spatialDifferentialWord g w x := by
  induction w generalizing x with
  | nil => rfl
  | cons k w ih =>
    have hle : (w.length : ℕ∞ω) ≤ ((k :: w).length : ℕ∞ω) := by
      exact_mod_cast Nat.le_succ w.length
    have hgerm : spatialDifferentialWord (fun y => f y - g y) w =ᶠ[𝓝 x]
        fun y => spatialDifferentialWord f w y - spatialDifferentialWord g w y :=
      (show ∀ᶠ y in 𝓝 x, y ∈ O from hO.mem_nhds hx).mono fun y hy => ih (hf.of_le hle) (hg.of_le hle) hy
    have hdiff (F : Function3) (hF : ContDiffOn ℝ ((k :: w).length : ℕ∞ω) F O) :
        DifferentiableAt ℝ (spatialDifferentialWord F w) x :=
      ((spatialWord_contDiffOn hO w 1
        (hF.of_le (by simp [Nat.add_comm]))).contDiffAt
          (hO.mem_nhds hx)).differentiableAt one_ne_zero
    change partialD (spatialDifferentialWord (fun y => f y - g y) w) k x = _
    rw [partialD_eq_of_germ hgerm k]
    change partialD (fun y => spatialDifferentialWord f w y - spatialDifferentialWord g w y) k x =
      partialD (spatialDifferentialWord f w) k x - partialD (spatialDifferentialWord g w) k x
    simp only [partialD, fderiv_fun_sub (hdiff f hf) (hdiff g hg), sub_apply]

/-- The coefficient of a single rate in the nonlinear flux. -/
def entranceNewtonFluxCoeff (c : Constants) (j : AuxiliarySlot) (k : Axis)
    (i : RateIndex) (z : ValueCoordinates) : ℝ :=
  ∑ l, (fluxCoefficientAt c (l,i) z + fluxCoefficientAt c (i,l) z) *
    rateGradientEntry (j,k) l

theorem fluxSource_eq_rate_sum (c : Constants) (j : AuxiliarySlot) (k : Axis)
    (z : ValueCoordinates) (D : DensityRates) :
    fluxSource c (perturbValues z) D (j,k) =
      ∑ i, entranceNewtonFluxCoeff c j k i z * D.entry i := by
  unfold entranceNewtonFluxCoeff
  change (∑ i, ∑ l, fluxCoefficientAt c (i,l) z *
    (rateGradientEntry (j,k) i * D.entry l + D.entry i * rateGradientEntry (j,k) l)) = _
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i l =>
    fluxCoefficientAt c (i,l) z * (rateGradientEntry (j,k) i * D.entry l))]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro l _ <;> ring

/-- Near the original flat values the entire coefficient of the highest
rate derivative tends to zero linearly with the value perturbation. -/
theorem exists_entranceNewtonFluxCoeff_bound (c : Constants) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ z : ValueCoordinates, ‖z‖ < δ →
      ∀ j k i, ‖entranceNewtonFluxCoeff c j k i z‖ ≤ K * ‖z‖ := by
  obtain ⟨δ,C,hδ,hC,h⟩ := exists_value_and_flux_bounds c
  let M := ∑ p : (AuxiliarySlot × Axis) × RateIndex, ‖rateGradientEntry p.1 p.2‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨δ, (Fintype.card RateIndex : ℝ) * (2 * C * M), hδ, by positivity, ?_⟩
  intro z hz j k i
  unfold entranceNewtonFluxCoeff
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (2*C*M)*‖z‖)
    fun l _ => ?_).trans_eq ?_)
  · rw [norm_mul]
    have hcoeff := (norm_add_le (fluxCoefficientAt c (l,i) z)
      (fluxCoefficientAt c (i,l) z)).trans (add_le_add ((h z hz).2 (l,i)).2.1
        ((h z hz).2 (i,l)).2.1)
    have hgrad : ‖rateGradientEntry (j,k) l‖ ≤ M :=
      Finset.single_le_sum (fun p _ => norm_nonneg (rateGradientEntry p.1 p.2))
        (Finset.mem_univ ((j,k),l))
    calc
      _ ≤ (C * ‖z‖ + C * ‖z‖) * M :=
        mul_le_mul hcoeff hgrad (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · simp [nsmul_eq_mul, mul_assoc]

theorem entranceNewtonFluxCoeff_analyticOnNhd (c : Constants) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j k i,
      AnalyticOnNhd ℝ (entranceNewtonFluxCoeff c j k i) (Metric.ball 0 δ) := by
  have hzero (j : AuxiliarySlot) (k : Axis) (i : RateIndex) :
      AnalyticAt ℝ (entranceNewtonFluxCoeff c j k i) 0 := by
    unfold entranceNewtonFluxCoeff
    classical
    let f (l : RateIndex) (z : ValueCoordinates) :=
      (fluxCoefficientAt c (l,i) z + fluxCoefficientAt c (i,l) z) * rateGradientEntry (j,k) l
    change AnalyticAt ℝ (fun z => ∑ l ∈ Finset.univ, f l z) 0
    have hterm (l : RateIndex) : AnalyticAt ℝ (f l) 0 :=
      ((analyticAt_fluxCoefficient c l i).add
        (analyticAt_fluxCoefficient c i l)).mul analyticAt_const
    have hsum (s : Finset RateIndex) : AnalyticAt ℝ (fun z => ∑ l ∈ s, f l z) 0 := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using
          (analyticAt_const : AnalyticAt ℝ (fun _ : ValueCoordinates => (0 : ℝ)) 0)
      | insert l s hl ih =>
          simp only [Finset.sum_insert hl]
          change AnalyticAt ℝ (f l + fun z => ∑ m ∈ s, f m z) 0
          exact (hterm l).add ih
    exact hsum Finset.univ
  have hnear : ∀ᶠ z in 𝓝 (0 : ValueCoordinates), ∀ j : AuxiliarySlot, ∀ k : Axis,
      ∀ i : RateIndex, AnalyticAt ℝ (entranceNewtonFluxCoeff c j k i) z := by
    simp only [eventually_all]
    exact fun j k i => (hzero j k i).eventually_analyticAt
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnear
  exact ⟨δ,hδ,fun j k i z hz => hball hz j k i⟩

private theorem exists_valueCoefficient_analyticOnNhd (c : Constants) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, AnalyticOnNhd ℝ (valueCoefficientAt c i) (Metric.ball 0 δ) := by
  have hnear : ∀ᶠ z in 𝓝 (0 : ValueCoordinates), ∀ i, AnalyticAt ℝ (valueCoefficientAt c i) z :=
    eventually_all.mpr fun i =>
      (analyticAt_valueCoefficient c i.1 i.2.1 i.2.2).eventually_analyticAt
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnear
  exact ⟨δ,hδ,fun i z hz => hball hz i⟩

private theorem entranceSpatial_partialD_eq_append (f : Function3) (w : List Axis) (k : Axis) :
    spatialDifferentialWord (partialD f k) w = spatialDifferentialWord f (w ++ [k]) := by
  simp only [spatialDifferentialWord, List.foldr_append, List.foldr_cons, List.foldr_nil]
  rfl

/-- The exact ordered flux derivative, using the same coefficient for
each rate differentiated by the full word. -/
theorem entranceNewtonFlux_word {c : Constants} {O : Set Space3} (hO : IsOpen O)
    (w : List Axis) (j : AuxiliarySlot) (k : Axis) (Z : Space3 → ValueCoordinates)
    (D : Space3 → DensityRates)
    (hB : ∀ i, ContDiffOn ℝ (↑(w.length+1) : ℕ∞ω) (entranceNewtonFluxCoeff c j k i ∘ Z) O)
    (hD : ∀ i, ContDiffOn ℝ (↑(w.length+1) : ℕ∞ω) (fun y => (D y).entry i) O)
    {x : Space3} (hx : x ∈ O) :
    spatialDifferentialWord (partialD (fun y => fluxSource c (perturbValues (Z y)) (D y) (j,k)) k) w x =
      ∑ i, ((productLists (w ++ [k])).map (fun p =>
        spatialDifferentialWord (entranceNewtonFluxCoeff c j k i ∘ Z) p.1 x *
          spatialDifferentialWord (fun y => (D y).entry i) p.2 x)).sum := by
  rw [entranceSpatial_partialD_eq_append, show
    (fun y => fluxSource c (perturbValues (Z y)) (D y) (j,k)) =
      fun y => ∑ i, entranceNewtonFluxCoeff c j k i (Z y) * (D y).entry i from
      funext fun y => fluxSource_eq_rate_sum c j k (Z y) (D y)]
  have hs : (w ++ [k]).length = w.length + 1 := by simp
  rw [entranceSpatial_finset_sum Finset.univ hO _ _ (fun i _ => by
    rw [hs]
    exact (hB i).mul (hD i)) hx]
  apply Finset.sum_congr rfl
  intro i _
  exact entranceSpatial_product hO _ (by rw [hs]; exact hB i) (by rw [hs]; exact hD i) x hx

/-- Bound the commuted nonlinear flux using the original coefficient
on the highest rate derivative and only proper rate subwords elsewhere. -/
theorem entranceNewtonFlux_word_bound {c : Constants} {O : Set Space3} (hO : IsOpen O)
    (w : List Axis) (j : AuxiliarySlot) (k : Axis) (Z : Space3 → ValueCoordinates)
    (D : Space3 → DensityRates)
    (hB : ∀ i, ContDiffOn ℝ (↑(w.length+1) : ℕ∞ω) (entranceNewtonFluxCoeff c j k i ∘ Z) O)
    (hD : ∀ i, ContDiffOn ℝ (↑(w.length+1) : ℕ∞ω) (fun y => (D y).entry i) O)
    {x : Space3} (hx : x ∈ O) {P : ℝ} (hP : 0 ≤ P)
    (hR : ∀ i p, p ∈ productLists (w ++ [k]) → p.1 ≠ [] →
      ‖spatialDifferentialWord (entranceNewtonFluxCoeff c j k i ∘ Z) p.1 x *
          spatialDifferentialWord (fun y => (D y).entry i) p.2 x‖ ≤ P) :
    ‖spatialDifferentialWord (partialD (fun y => fluxSource c (perturbValues (Z y)) (D y) (j,k)) k)
      w x‖ ≤ ∑ i, (‖entranceNewtonFluxCoeff c j k i (Z x)‖ *
      ‖spatialDifferentialWord (fun y => (D y).entry i) (w ++ [k]) x‖ +
        (2 : ℝ) ^ (w.length + 1) * P) := by
  rw [entranceNewtonFlux_word hO w j k Z D hB hD hx]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hs : (w ++ [k]).length = w.length + 1 := by simp
  have hB' : ContDiffOn ℝ ((w ++ [k]).length : ℕ∞ω) (entranceNewtonFluxCoeff c j k i ∘ Z) O := by
    rw [hs]
    exact hB i
  have hD' : ContDiffOn ℝ ((w ++ [k]).length : ℕ∞ω) (fun y => (D y).entry i) O := by
    rw [hs]
    exact hD i
  have h := entranceSpatial_product_principal_bound hO (w ++ [k]) hB' hD' x hx hP (hR i)
  rw [entranceSpatial_product hO _ hB' hD' x hx, hs] at h
  exact h

/-- In each nonprincipal flux product, at most one factor uses the
highest available derivative. This is the pointwise estimate used
before taking the restricted Lebesgue L⁴ norm. -/
theorem entranceNewtonFlux_proper_product_bound
    {c : Constants} (w : List Axis) (hw : w ≠ []) (j : AuxiliarySlot) (k : Axis)
    (Z : Space3 → ValueCoordinates) (D : Space3 → DensityRates) (x : Space3)
    {G H : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hB₀ : ∀ i l, l.length < w.length+1 →
      ‖spatialDifferentialWord (entranceNewtonFluxCoeff c j k i ∘ Z) l x‖ ≤ G)
    (hB₁ : ∀ i l, l.length = w.length+1 →
      ‖spatialDifferentialWord (entranceNewtonFluxCoeff c j k i ∘ Z) l x‖ ≤ H)
    (hD₀ : ∀ i l, l.length < w.length →
      ‖spatialDifferentialWord (fun y => (D y).entry i) l x‖ ≤ G)
    (hD₁ : ∀ i l, l.length ≤ w.length →
      ‖spatialDifferentialWord (fun y => (D y).entry i) l x‖ ≤ H) :
    ∀ i p, p ∈ productLists (w ++ [k]) → p.1 ≠ [] →
      ‖spatialDifferentialWord (entranceNewtonFluxCoeff c j k i ∘ Z) p.1 x *
        spatialDifferentialWord (fun y => (D y).entry i) p.2 x‖ ≤ G * H := by
  intro i p hp hne
  have hlength := (productLists_spec hp).2.2
  simp only [List.length_append, List.length_singleton] at hlength
  have hn : 0 < w.length := List.length_pos_iff.mpr hw
  have hp₁ : 0 < p.1.length := List.length_pos_iff.mpr hne
  rw [norm_mul]
  by_cases hfull : p.1.length = w.length + 1
  · rw [mul_comm G H]
    exact mul_le_mul (hB₁ i p.1 hfull) (hD₀ i p.2 (by omega)) (norm_nonneg _) hH
  · exact mul_le_mul (hB₀ i p.1 (by omega)) (hD₁ i p.2 (by omega)) (norm_nonneg _) hG

/-- Pointwise bound for the exact commuted operator on the original
entrance. The remainder is priced by the value source and proper rate
subwords. The highest rate derivative has only the small coefficient. -/
theorem CarrierEntranceSlice.exists_dilatedNewtonWord_load_bound (c : Constants) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
      (E : CarrierEntranceSlice c Q u a) (_hu : CarrierInput S Q B u)
      (t r : ℝ) (_ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
      (w : List Axis) (j : AuxiliarySlot) (x : Space3),
      let b := dilatedAux (a t) r
      let Z := fun y => densityValuePerturbation (baseDensityValues c (E.amplitude t) (a t) (r • y))
      let D := fun y => scaleRates r (baseDensityRates c (E.amplitude t) (a t) (r • y))
      let V := fun y => valueSource c (perturbValues (Z y)) (D y) (D y) j
      ContDiff ℝ ∞ Z →
      (∀ i, ContDiff ℝ ∞ (fun y => (D y).entry i)) →
      ‖Z x‖ < δ → ∀ {P J : ℝ}, 0 ≤ P →
      (∀ k i, ‖spatialDifferentialWord (fun y => (D y).entry i) (w ++ [k]) x‖ ≤ J) →
      (∀ k i p, p ∈ productLists (w ++ [k]) → p.1 ≠ [] →
        ‖spatialDifferentialWord (entranceNewtonFluxCoeff c j k i ∘ Z) p.1 x *
          spatialDifferentialWord (fun y => (D y).entry i) p.2 x‖ ≤ P) →
      ‖divergence (fun k y => physicalVacuumFlux c (entranceSpatialAuxWord w b) y k j) x‖ ≤
        ‖spatialDifferentialWord V w x‖ + (Fintype.card Axis : ℝ) * (Fintype.card RateIndex : ℝ) *
          (K * ‖Z x‖ * J + (2 : ℝ) ^ (w.length + 1) * P) := by
  obtain ⟨δ₀,K,hδ₀,hK,hCoeff⟩ := exists_entranceNewtonFluxCoeff_bound c
  obtain ⟨δ₁,hδ₁,hAnalytic⟩ := entranceNewtonFluxCoeff_analyticOnNhd c
  obtain ⟨δ₂,hδ₂,hAnalyticV⟩ := exists_valueCoefficient_analyticOnNhd c
  refine ⟨min δ₀ (min δ₁ δ₂), K, lt_min hδ₀ (lt_min hδ₁ hδ₂), hK, ?_⟩
  intro S Q B u a E hu t r ha w j x
  dsimp only
  let Z := fun y => densityValuePerturbation (baseDensityValues c (E.amplitude t) (a t) (r • y))
  let D := fun y => scaleRates r (baseDensityRates c (E.amplitude t) (a t) (r • y))
  let V := fun y => valueSource c (perturbValues (Z y)) (D y) (D y) j
  let O := Z ⁻¹' Metric.ball 0 (min δ₀ (min δ₁ δ₂))
  change ContDiff ℝ ∞ Z → (∀ i, ContDiff ℝ ∞ (fun y => (D y).entry i)) →
    _
  intro hZ hD hx P J hP hTop hR
  have hO : IsOpen O := Metric.isOpen_ball.preimage hZ.continuous
  have hxO : x ∈ O := by
    change Z x ∈ Metric.ball 0 (min δ₀ (min δ₁ δ₂))
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hB (k : Axis) (i : RateIndex) : ContDiffOn ℝ (↑(w.length + 1) : ℕ∞ω)
      (entranceNewtonFluxCoeff c j k i ∘ Z) O := by
    apply ((hAnalytic j k i).contDiffOn Metric.isOpen_ball.uniqueDiffOn).comp
      (hZ.of_le (by simp)).contDiffOn
    intro y hy
    exact Metric.ball_subset_ball ((min_le_right δ₀ _).trans (min_le_left δ₁ δ₂)) hy
  have hD' (i : RateIndex) : ContDiffOn ℝ (↑(w.length + 1) : ℕ∞ω)
      (fun y => (D y).entry i) O := ((hD i).of_le (by simp)).contDiffOn
  have hVcoeff (i l : RateIndex) : ContDiffOn ℝ (w.length : ℕ∞ω)
      (valueCoefficientAt c (j,i,l) ∘ Z) O := by
    apply ((hAnalyticV (j,i,l)).contDiffOn Metric.isOpen_ball.uniqueDiffOn).comp
      (hZ.of_le (by simp)).contDiffOn
    intro y hy
    exact Metric.ball_subset_ball ((min_le_right δ₀ _).trans (min_le_right δ₁ δ₂)) hy
  have hV : ContDiffOn ℝ (w.length : ℕ∞ω) V O := by
    change ContDiffOn ℝ (w.length : ℕ∞ω) (fun y => ∑ i, ∑ l,
      valueCoefficientAt c (j,i,l) (Z y) * (D y).entry i * (D y).entry l) O
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun l _ =>
      ((hVcoeff i l).mul ((hD i).of_le (by simp)).contDiffOn).mul
        ((hD l).of_le (by simp)).contDiffOn
  let F (k : Axis) : Function3 := fun y => fluxSource c (perturbValues (Z y)) (D y) (j,k)
  have hF (k : Axis) : ContDiffOn ℝ (↑(w.length + 1) : ℕ∞ω) (F k) O := by
    simp_rw [F, fluxSource_eq_rate_sum c j k]
    exact ContDiffOn.sum fun i _ => (hB k i).mul (hD' i)
  have hF' (k : Axis) : ContDiffOn ℝ (w.length : ℕ∞ω) (partialD (F k) k) O :=
    ((hF k).fderiv_of_isOpen hO (m := w.length) (by norm_cast)).clm_apply contDiffOn_const
  have hDiv : ContDiffOn ℝ (w.length : ℕ∞ω) (fun y => ∑ k, partialD (F k) k y) O :=
    ContDiffOn.sum fun k _ => hF' k
  have hEq := E.dilatedNewtonEquation_word hu t r ha w j
  change _ = spatialDifferentialWord (fun y => V y - ∑ k, partialD (F k) k y) w at hEq
  rw [congrFun hEq x, entranceSpatial_sub hO w hV hDiv hxO,
    entranceSpatial_finset_sum Finset.univ hO w _ (fun k _ => hF' k) hxO]
  refine (norm_sub_le _ _).trans (add_le_add (le_refl _) ?_)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ =>
    (Fintype.card RateIndex : ℝ) * (K * ‖Z x‖ * J + (2 : ℝ) ^ (w.length + 1) * P))
      fun k _ => ?_).trans_eq ?_)
  · have hFlux := entranceNewtonFlux_word_bound hO w j k Z D (hB k) hD' hxO hP (hR k)
    refine hFlux.trans ((Finset.sum_le_sum (g := fun _ =>
      K * ‖Z x‖ * J + (2 : ℝ) ^ (w.length + 1) * P) fun i _ => ?_).trans_eq ?_)
    · exact add_le_add (mul_le_mul (hCoeff (Z x) (hx.trans_le (min_le_left _ _)) j k i)
        (hTop k i) (norm_nonneg _) (by positivity)) (le_refl _)
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · change _ = (Fintype.card Axis : ℝ) * (Fintype.card RateIndex : ℝ) *
      (K * ‖Z x‖ * J + (2 : ℝ) ^ (w.length+1) * P)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

open private dilatedRates_entry from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedLoad

open private spatialDifferentialWord_add spatialDifferentialWord_const_smul from
  QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets

/-- The full word on the rates is the free wave word plus one derivative
of the same word on the original auxiliary field. -/
theorem CarrierEntranceSlice.dilatedRate_word
    {c : Constants} {Q : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (t r : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
    (w : List Axis) (i : RateIndex) (x : Space3) :
    let b := dilatedAux (a t) r
    let D₀ := fun y => scaleRates r (baseDensityRates c (E.amplitude t) 0 (r • y))
    let D := fun y => scaleRates r (baseDensityRates c (E.amplitude t) (a t) (r • y))
    ContDiff ℝ ∞ (fun y => (D₀ y).entry i) →
    ContDiff ℝ ∞ (fun y => (D y).entry i) ∧
    spatialDifferentialWord (fun y => (D y).entry i) w x =
      spatialDifferentialWord (fun y => (D₀ y).entry i) w x +
        ∑ l : AuxiliarySlot × Axis,
          partialD (auxiliarySlot (entranceSpatialAuxWord w b) l.1) l.2 x * rateGradientEntry l i := by
  dsimp only
  let b := dilatedAux (a t) r
  let d₀ : Function3 := fun y => (scaleRates r (baseDensityRates c (E.amplitude t) 0 (r • y))).entry i
  let d : Function3 := fun y => (scaleRates r (baseDensityRates c (E.amplitude t) (a t) (r • y))).entry i
  let v (l : AuxiliarySlot × Axis) := partialD (auxiliarySlot b l.1) l.2
  let g : Function3 := fun y => ∑ l, v l y * rateGradientEntry l i
  change ContDiff ℝ ∞ d₀ → ContDiff ℝ ∞ d ∧ spatialDifferentialWord d w x = _
  intro hd₀
  have hb (j : AuxiliarySlot) : ContDiff ℝ ∞ (auxiliarySlot b j) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha j).comp (contDiff_id.const_smul r)
  have hv (l : AuxiliarySlot × Axis) : ContDiff ℝ ∞ (v l) :=
    ((hb l.1).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hg : ContDiff ℝ ∞ g := ContDiff.sum fun l _ => (hv l).mul contDiff_const
  have he : d = d₀ + g :=
    funext (dilatedRates_entry c (E.slice t).smooth (fun j => (ha j).of_le (by simp)) r i)
  rw [he]
  refine ⟨hd₀.add hg, ?_⟩
  rw [spatialDifferentialWord_add (fun n => hd₀.of_le (by simp)) (fun n => hg.of_le (by simp))]
  change spatialDifferentialWord d₀ w x + spatialDifferentialWord g w x = _
  congr 1
  dsimp only [g]
  rw [entranceSpatial_finset_sum Finset.univ isOpen_univ _ _
    (fun l _ => (((hv l).of_le (by simp)).mul contDiff_const).contDiffOn) (mem_univ x)]
  apply Finset.sum_congr rfl
  intro l _
  have hmul : (fun y => v l y * rateGradientEntry l i) = rateGradientEntry l i • v l := by
    funext y
    exact mul_comm _ _
  rw [hmul, spatialDifferentialWord_const_smul,
    auxiliarySlot_entranceSpatialAuxWord, ← entranceSpatialWord_partialD_comm w l.2
      ((hb l.1).of_le (by simp))]
  exact mul_comm _ _

/-- When the flux contributes its exterior derivative, the principal
rate word reads a Cartesian Hessian of the word on the same auxiliary
field. The free wave contribution is kept separately. -/
theorem CarrierEntranceSlice.dilatedRate_word_hessian
    {c : Constants} {Q : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (t r : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
    (w : List Axis) (k : Axis) (i : RateIndex) (x : Space3) :
    let b := dilatedAux (a t) r
    let D₀ := fun y => scaleRates r (baseDensityRates c (E.amplitude t) 0 (r • y))
    let D := fun y => scaleRates r (baseDensityRates c (E.amplitude t) (a t) (r • y))
    ContDiff ℝ ∞ (fun y => (D₀ y).entry i) →
    spatialDifferentialWord (fun y => (D y).entry i) (w ++ [k]) x =
      spatialDifferentialWord (fun y => (D₀ y).entry i) (w ++ [k]) x +
        ∑ l : AuxiliarySlot × Axis,
          partialD (partialD (auxiliarySlot (entranceSpatialAuxWord w b) l.1) k) l.2 x *
            rateGradientEntry l i := by
  dsimp only
  intro hD₀
  rw [(E.dilatedRate_word t r ha (w ++ [k]) i x hD₀).2]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have hb : ContDiff ℝ ∞ (auxiliarySlot (dilatedAux (a t) r) l.1) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact (ha l.1).comp (contDiff_id.const_smul r)
  simp only [auxiliarySlot_entranceSpatialAuxWord, ← entranceSpatial_partialD_eq_append,
    entranceSpatialWord_partialD_comm w k (hb.of_le (by simp))]

end QG.Scalar.Geometry.AuxiliaryPrice
