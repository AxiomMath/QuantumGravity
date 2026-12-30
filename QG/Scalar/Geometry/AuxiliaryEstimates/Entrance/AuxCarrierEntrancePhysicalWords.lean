import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceAllSpatialWords
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntrancePhysicalJet

/-! Analytic Cauchy readouts on the rescaled Newton entrance. -/

noncomputable section
open Filter Metric Set MeasureTheory Matrix QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private analytic_family_fderiv_bounds analytic_comp_word_tame analytic_comp_word_bound
  fderiv_norm_le_words word_product_uniform from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceTameWords
open private entranceSpatial_finset_sum from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceWordLoad
open private covariantValue covariantValue_zero analyticAt_covariantValue CarrierValueSlot from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitialValues
open private scalarTimeRateCoeff analyticAt_scalarTimeRateCoeff from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitialRates

private theorem analytic_value_words {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (F : I → E → ℝ) (hF : ∀ i, AnalyticAt ℝ (F i) 0) (hF₀ : ∀ i, F i 0 = 0)
    (n : ℕ) : ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ (Z : Space3 → E) (x : Space3), ContDiff ℝ ∞ Z →
      ∀ {G : ℝ}, 0 < G → (3 : ℝ)^n * G ≤ 1 → ‖Z x‖ < δ →
      (∀ w : List Axis, w.length ≤ n → ‖spatialDifferentialWord Z w x‖ ≤ G) →
      ∀ i (w : List Axis), w.length ≤ n →
        ‖spatialDifferentialWord (F i ∘ Z) w x‖ ≤ K*G := by
  obtain ⟨δ,B,hδ,hB,hFn,hJet⟩ := analytic_family_fderiv_bounds F hF (max 1 n)
  let K := (n.factorial : ℝ) * B * 3^n
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨δ,K,hδ,hK,fun Z x hZ G hG hSmall hx hWords i w hw => ?_⟩
  have hx' : Z x ∈ ball 0 δ := by simpa only [mem_ball,dist_zero_right]
  have h3 (k : ℕ) (hk : k ≤ n) : (3 : ℝ)^k ≤ 3^n :=
    pow_le_pow_right₀ (by norm_num) hk
  cases w with
  | nil =>
    have h := (convex_ball (0 : E) δ).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hFn i z hz).differentiableAt)
      (fun z hz => by
        simpa only [norm_iteratedFDeriv_one] using hJet z hz i 1 (le_max_left 1 n))
      (mem_ball_self hδ) hx'
    rw [hF₀, sub_zero, sub_zero] at h
    have hBk : B ≤ K := by
      calc
        _ ≤ (n.factorial : ℝ) * B := le_mul_of_one_le_left hB (by exact_mod_cast Nat.factorial_pos n)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
    change ‖F i (Z x)‖ ≤ K*G
    exact h.trans (mul_le_mul hBk (hWords [] (by simp)) (norm_nonneg _) hK)
  | cons j w =>
    let l := j :: w
    have hL : l.length ≤ n := hw
    have hBound := analytic_comp_word_tame hZ hx' (hFn i) l (by simp [l]) hG le_rfl
      ((mul_le_mul_of_nonneg_right (h3 _ hL) hG.le).trans hSmall)
      (fun m hm => hJet _ hx' i m (hm.trans (hL.trans (le_max_right _ _))))
      (fun s hs => hWords s (hs.le.trans hL))
      (fun s hs => hWords s (hs ▸ hL))
    refine hBound.trans ?_
    have hFact : (l.length.factorial : ℝ) ≤ n.factorial := by exact_mod_cast (Nat.factorial_le hL)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hFact hB) (h3 _ hL) (by positivity) (by positivity)) hG.le

private theorem analytic_rate_words
    {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]
    (F : I → J → E → ℝ) (hF : ∀ i j, AnalyticAt ℝ (F i j) 0)
    (n : ℕ) : ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ (Z : Space3 → E) (D : J → Function3) (x : Space3), ContDiff ℝ ∞ Z →
      (∀ j, ContDiff ℝ ∞ (D j)) → ∀ {G : ℝ}, 0 < G → (3 : ℝ)^n * G ≤ 1 → ‖Z x‖ < δ →
      (∀ w : List Axis, w.length ≤ n → ‖spatialDifferentialWord Z w x‖ ≤ G) →
      (∀ j (w : List Axis), w.length ≤ n → ‖spatialDifferentialWord (D j) w x‖ ≤ G) →
      ∀ i (w : List Axis), w.length ≤ n →
        ‖spatialDifferentialWord (fun y => ∑ j, F i j (Z y) * D j y) w x‖ ≤ K*G := by
  obtain ⟨δ,B,hδ,hB,hFn,hJet⟩ := analytic_family_fderiv_bounds (fun ij : I × J => F ij.1 ij.2)
    (fun ij => hF ij.1 ij.2) n
  let K := (Fintype.card J : ℝ) * (2^n * (n.factorial : ℝ) * B)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨δ,K,hδ,hK,fun Z D x hZ hD G hG hSmall hx hWords hRates i w hw => ?_⟩
  let O := Z ⁻¹' ball 0 δ
  have hO : IsOpen O := isOpen_ball.preimage hZ.continuous
  have hx' : Z x ∈ ball 0 δ := by simpa only [mem_ball,dist_zero_right]
  have hOx : x ∈ O := hx'
  have hCd (j : J) : ContDiffOn ℝ (w.length : ℕ∞ω) (F i j ∘ Z) O :=
    ((hFn (i,j)).contDiffOn_of_completeSpace).comp (hZ.of_le (by simp)).contDiffOn (fun _ hz => hz)
  have hDd (j : J) : ContDiffOn ℝ (w.length : ℕ∞ω) (D j) O := (hD j).of_le (by simp) |>.contDiffOn
  have hBnd (j : J) (l : List Axis) (hl : l.length ≤ n) :
      ‖spatialDifferentialWord (F i j ∘ Z) l x‖ ≤ (n.factorial : ℝ) * B := by
    have h := analytic_comp_word_bound (D := 1) hZ hx' (hFn (i,j)) l
      (fun m hm => hJet _ hx' (i,j) m (hm.trans hl)) ?_
    · simp only [one_pow,mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hl) hB)
    · intro m _ hm
      rw [one_pow]
      exact (fderiv_norm_le_words (hZ.of_le (by simp)) hG.le
        (fun l' hl' => hWords l' (hl' ▸ hm.trans hl))).trans
          ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
            (hm.trans hl)) hG.le).trans hSmall)
  change ‖spatialDifferentialWord (fun y => ∑ j, (F i j ∘ Z) y * D j y) w x‖ ≤ K*G
  rw [entranceSpatial_finset_sum Finset.univ hO w _ (fun j _ => (hCd j).mul (hDd j)) hOx]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : J, (2 : ℝ)^n * ((n.factorial : ℝ)*B*G) := by
      apply Finset.sum_le_sum
      intro j _
      refine (word_product_uniform hO w (hCd j) (hDd j) x hOx (A := (n.factorial : ℝ)*B*G) ?_).trans ?_
      · intro p hp
        have hp' := (productLists_spec hp).2.2
        rw [norm_mul]
        exact mul_le_mul (hBnd j p.1 (by omega)) (hRates j p.2 (by omega)) (norm_nonneg _) (by positivity)
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) (by positivity)
    _ = K*G := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,K]; ring

private def readPerturbation : ValueCoordinates →L[ℝ] (ValueIndex → ℝ) :=
  let P₁ := ContinuousLinearMap.fst ℝ (Axis → Axis → ℝ) (ℝ × (Axis → ℝ))
  let P₂ := ContinuousLinearMap.snd ℝ (Axis → Axis → ℝ) (ℝ × (Axis → ℝ))
  ContinuousLinearMap.pi fun i =>
    match i with
    | .inl (j,k) => (ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.proj j).comp P₁)
    | .inr (.inl ()) => (ContinuousLinearMap.fst ℝ ℝ (Axis → ℝ)).comp P₂
    | .inr (.inr j) => (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℝ ℝ (Axis → ℝ)).comp P₂)

private theorem readPerturbation_densityValuePerturbation (H : DensityValues) :
    readPerturbation (densityValuePerturbation H) = densityValueOffset H := by
  funext i
  rcases i with ⟨j,k⟩ | ⟨⟩ | j
  · change H.metric j k - (1 : Mat3) j k = H.metric j k - kr j k
    rw [Matrix.one_apply]
    rfl
  · rfl
  · rfl

private def configReadMap : ValueCoordinates × ℝ →L[ℝ] (CarrierValueSlot → ℝ) :=
  ContinuousLinearMap.pi fun i => match i with
    | .inl j => (ContinuousLinearMap.proj j).comp (readPerturbation.comp (ContinuousLinearMap.fst ℝ _ _))
    | .inr () => ContinuousLinearMap.snd ℝ _ _

private def configReadout (j : ReducedComponent) : ValueCoordinates × ℝ → ℝ :=
  covariantValue j ∘ configReadMap

private def timeRateReadout (c : Constants) (j : ReducedComponent) (i : RateIndex) :
    ValueCoordinates → ℝ :=
  (j.elim (fun l => metricCauchyCoefficient c (0,l.1,l.2) i) (fun _ => scalarTimeRateCoeff i)) ∘
    readPerturbation

private theorem analyticAt_configReadout (j : ReducedComponent) : AnalyticAt ℝ (configReadout j) 0 :=
  (analyticAt_covariantValue j).comp_of_eq (configReadMap.analyticAt _) configReadMap.map_zero

private theorem configReadout_zero (j : ReducedComponent) : configReadout j 0 = 0 := by
  change covariantValue j (configReadMap 0) = 0
  rw [map_zero,covariantValue_zero]

private theorem analyticAt_timeRateReadout (c : Constants) (j : ReducedComponent) (i : RateIndex) :
    AnalyticAt ℝ (timeRateReadout c j i) 0 := by
  cases j with
  | inl j =>
    exact (analyticAt_metricCauchyCoefficient c (0,j.1,j.2) i).comp_of_eq
      (readPerturbation.analyticAt _) readPerturbation.map_zero
  | inr u =>
    exact (analyticAt_scalarTimeRateCoeff i).comp_of_eq
      (readPerturbation.analyticAt _) readPerturbation.map_zero

open private slotValueMap from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedLoad
open private CarrierEntranceSlice.dilatedDensity_word_bounds entrance_dilatedWord_bound from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceAnnularWords
open private entry_scaleRates from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedEquation
open private norm_spatialDifferentialWord_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFreeWords
open private spatialDifferentialWord_prodMk spatialDifferentialWord_const_smul from
  QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets

private theorem configReadout_eq_carrierField {c : Constants} {y : Amp} {a : Aux}
    {F : Development} (hF : developsFrom F (-1) c y a) (j : ReducedComponent) (x : Space3) :
    configReadout j (densityValuePerturbation (baseDensityValues c y a x), position y sc x) =
      carrierField F j (-1,x) := by
  cases j with
  | inl j =>
    have hval : (fun i => configReadMap (densityValuePerturbation (baseDensityValues c y a x),
        position y sc x) (.inl i)) = densityValueOffset (baseDensityValues c y a x) :=
      readPerturbation_densityValuePerturbation _
    dsimp only [configReadout,Function.comp_apply,covariantValue,Sum.elim_inl,carrierField]
    rw [hval,perturbValues_densityValueOffset,(hF x).1]
    simp only [liftMetric,baseDensityValues,densityValues,Energy.metric_data]
    rfl
  | inr v =>
    cases v
    exact (hF x).2.1.symm

private theorem scaledReadout_eq_timeRate {c : Constants} {y : Amp} {a : Aux}
    {F : Development} (hF : CylinderInitialSlice c a y F) (j : ReducedComponent) (r : ℝ) (x : Space3) :
    (∑ i, timeRateReadout c j i
        (densityValuePerturbation (baseDensityValues c y a (r • x))) *
      (scaleRates r (baseDensityRates c y a (r • x))).entry i) =
        r * d4 (carrierField F j) 0 (-1,r • x) := by
  obtain ⟨hm,hφ⟩ := hF.timeRate_eq_coefficients (r • x)
  simp only [entry_scaleRates,timeRateReadout,Function.comp_apply,readPerturbation_densityValuePerturbation,
    mul_left_comm _ r,← Finset.mul_sum]
  cases j with
  | inl ij =>
    obtain ⟨i,j⟩ := ij
    simp only [Sum.elim_inl, hm]
  | inr v =>
    cases v
    simp only [Sum.elim_inr, hφ]

/-- Both the value and the scaled physical time rate have inverse-distance
rescaled derivatives. The position bound is uniform over the rescaled end
at a fixed carrier, phase, frequency and finite order. -/
theorem CarrierEntranceSlice.sharp_rescaled_physical_words
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
    (hL2 : ∀ i : RateIndex, MemLp
      (fun x => (baseDensityRates c (E.amplitude t) (a t) x).entry i) 2 volume) (n : ℕ) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (r : ℝ) (x : Space3), R ≤ r → 1 ≤ ‖x‖ →
      ∀ (j : ReducedComponent) (w : List Axis), w.length ≤ n →
        ‖spatialDifferentialWord (fun y => carrierField (E.development t) j (-1,r • y)) w x‖ ≤ C/r ∧
        ‖spatialDifferentialWord (fun y => r * d4 (carrierField (E.development t) j) 0 (-1,r • y)) w x‖ ≤
          C/r := by
  classical
  obtain ⟨T,A,hT,hA,hAux⟩ := E.sharp_spatial_words hu t ha hL2 (n+1)
  obtain ⟨F,hF,hFree⟩ := E.rapid_dilatedFree_words hu zero_lt_one 1 n
  choose P hP hPhi using fun (m : Fin (n+1)) =>
    rapid_annular_iteratedFDeriv (hu.2 sc).1 (u.regular sc).1 Q zero_lt_one 1 (m : ℕ) 0
  obtain ⟨δ₁,K₁,hδ₁,hK₁,hConfig⟩ :=
    analytic_value_words configReadout analyticAt_configReadout configReadout_zero n
  obtain ⟨δ₂,K₂,hδ₂,hK₂,hVelocity⟩ :=
    analytic_rate_words (timeRateReadout c) (analyticAt_timeRateReadout c) n
  let L := ‖slotValueMap‖ + ∑ i : RateIndex, ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖
  have hs : 0 ≤ ∑ i : RateIndex, ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hL : 0 ≤ L := add_nonneg (norm_nonneg _) hs
  have hLv : ‖slotValueMap‖ ≤ L := le_add_of_nonneg_right hs
  have hLr (i : RateIndex) : (∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖) ≤ L :=
    (Finset.single_le_sum
      (f := fun i : RateIndex => ∑ l : AuxiliarySlot × Axis, ‖rateGradientEntry l i‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (norm_nonneg _))
  let M := 1 + (F + L*A) + ∑ m, P m
  have hPs : 0 ≤ ∑ m, P m := Finset.sum_nonneg fun m _ => hP m
  have hM : 0 < M := by dsimp [M]; positivity
  have hAM : F + L*A ≤ M :=
    (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right hPs)
  have hPM (m : Fin (n+1)) : P m ≤ M :=
    (Finset.single_le_sum (fun m _ => hP m) (Finset.mem_univ m)).trans
      (le_add_of_nonneg_left (by positivity))
  let ε := min (δ₁/2) (min (δ₂/2) ((1 : ℝ)/3^n))
  have hε : 0 < ε := lt_min (half_pos hδ₁) (lt_min (half_pos hδ₂) (by positivity))
  let R := max T (M/ε)
  refine ⟨R,(max K₁ K₂)*M,hT.trans (le_max_left _ _),
    mul_nonneg (hK₁.trans (le_max_left _ _)) hM.le,?_⟩
  intro r x hr hx j w hw
  have hrT : T ≤ r := (le_max_left T _).trans hr
  have hrp : 0 < r := zero_lt_one.trans_le (hT.trans hrT)
  let G := M/r
  have hG : 0 < G := div_pos hM hrp
  have hGε : G ≤ ε := (div_le_iff₀ hrp).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp ((le_max_right T _).trans hr))
  have hSmall : (3 : ℝ)^n * G ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < 3^n)]
    exact hGε.trans ((min_le_right _ _).trans (min_le_right _ _))
  let b := dilatedAux (a t) r
  let Z₀ := fun y => densityValuePerturbation (baseDensityValues c (E.amplitude t) 0 (r • y))
  let D₀ := fun y => scaleRates r (baseDensityRates c (E.amplitude t) 0 (r • y))
  let Z := fun y => densityValuePerturbation (baseDensityValues c (E.amplitude t) (a t) (r • y))
  let D := fun y => scaleRates r (baseDensityRates c (E.amplitude t) (a t) (r • y))
  let Φ := fun y => position (E.amplitude t) sc (r • y)
  obtain ⟨hZ₀,hD₀,hFreeWords⟩ := hFree t r x hrp hx
  obtain ⟨hZ,hD,_,_⟩ := CarrierEntranceSlice.dilatedDensity_word_bounds E t r ha [] x hZ₀ hD₀
  have hΦeq : Φ = fun y => alongCarrier Q t (u.q sc) (r • y) :=
    congrArg (fun f : Function3 => fun y => f (r • y)) (E.data t sc).1
  have hΦ : ContDiff ℝ ∞ Φ := by
    obtain ⟨g,hg⟩ := (hu.2 sc).1.trace (u.regular sc).1 Q t
    rw [hΦeq, show (fun y => alongCarrier Q t (u.q sc) (r • y)) = fun y => (g : Function3) (r • y) from
      funext fun y => congrFun hg.symm (r • y)]
    exact g.smooth'.comp (contDiff_id.const_smul r)
  have hB (w : List Axis) (hw : w.length ≤ n+1) (j : AuxiliarySlot) :
      ‖spatialDifferentialWord (auxiliarySlot b j) w x‖ ≤ A/r := by
    apply entrance_dilatedWord_bound ha hrp hA hx
    apply hAux _ _ w hw j
    rw [norm_smul,Real.norm_of_nonneg hrp.le]
    exact hrT.trans (le_mul_of_one_le_right hrp.le hx)
  have hCombine {m : ℝ} (hm : m ≤ L) : F/r + m*(A/r) ≤ G := by
    refine (add_le_add_right (mul_le_mul_of_nonneg_right hm (div_nonneg hA hrp.le)) _).trans ?_
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right hAM hrp.le
  have hZword (w : List Axis) (hw : w.length ≤ n) : ‖spatialDifferentialWord Z w x‖ ≤ G :=
    ((CarrierEntranceSlice.dilatedDensity_word_bounds E t r ha w x hZ₀ hD₀).2.2.1 (div_nonneg hA hrp.le)
      (div_nonneg hF hrp.le) ((le_div_iff₀ hrp).mpr (by simpa [pow_one,mul_comm] using (hFreeWords w hw).1))
      (hB w (hw.trans (Nat.le_succ _)))).trans (hCombine hLv)
  have hDword (j : RateIndex) (w : List Axis) (hw : w.length ≤ n) :
      ‖spatialDifferentialWord (fun y => (D y).entry j) w x‖ ≤ G :=
    ((CarrierEntranceSlice.dilatedDensity_word_bounds E t r ha w x hZ₀ hD₀).2.2.2 j (div_nonneg hA hrp.le)
      (div_nonneg hF hrp.le) ((le_div_iff₀ hrp).mpr (by simpa [pow_one,mul_comm] using (hFreeWords w hw).2 j))
      (fun j k => hB (w ++ [k]) (by simpa using Nat.succ_le_succ hw) j)).trans (hCombine (hLr j))
  have hΦword (w : List Axis) (hw : w.length ≤ n) : ‖spatialDifferentialWord Φ w x‖ ≤ G := by
    let m : Fin (n+1) := ⟨w.length, Nat.lt_succ_of_le hw⟩
    refine (norm_spatialDifferentialWord_le w (hΦ.of_le (by simp)) x).trans ?_
    apply (le_div_iff₀ hrp).mpr
    have hb := hPhi m t r x hrp hx
    rw [← hΦeq] at hb
    simpa only [m,Nat.add_zero,pow_one,mul_comm] using hb.trans (hPM m)
  let V := fun y => (Z y,Φ y)
  have hVword (w : List Axis) (hw : w.length ≤ n) : ‖spatialDifferentialWord V w x‖ ≤ G := by
    rw [show V = fun y => (Z y, Φ y) from rfl,
      spatialDifferentialWord_prodMk (fun m => hZ.of_le (by simp)) (fun m => hΦ.of_le (by simp)), Prod.norm_def]
    exact max_le (hZword w hw) (hΦword w hw)
  have hZδ : ‖Z x‖ < δ₂ := (hZword [] (by simp)).trans_lt
    ((hGε.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hδ₂))
  have hVδ : ‖V x‖ < δ₁ := (hVword [] (by simp)).trans_lt
    ((hGε.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁))
  have hvalue := hConfig V x (hZ.prodMk hΦ) hG hSmall hVδ hVword j w hw
  have hrate := hVelocity Z (fun i y => (D y).entry i) x hZ hD hG hSmall hZδ hZword hDword j w hw
  rw [show configReadout j ∘ V = fun y => carrierField (E.development t) j (-1,r • y) from
      funext fun y => configReadout_eq_carrierField (E.slice t).develops j (r • y)] at hvalue
  rw [show (fun y => ∑ i, timeRateReadout c j i (Z y) * (D y).entry i) =
      fun y => r * d4 (carrierField (E.development t) j) 0 (-1,r • y) from
      funext fun y => scaledReadout_eq_timeRate (E.slice t) j r y] at hrate
  have hCap {K : ℝ} (hK : K ≤ max K₁ K₂) : K*G ≤ (max K₁ K₂)*M/r := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hK hG.le
  exact ⟨hvalue.trans (hCap (le_max_left _ _)),hrate.trans (hCap (le_max_right _ _))⟩

end QG.Scalar.Geometry.AuxiliaryPrice
