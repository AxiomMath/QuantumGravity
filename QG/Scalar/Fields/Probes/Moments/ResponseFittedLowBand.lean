import QG.Scalar.Fields.Probes.Moments.ResponseLowInterior

/-! The dyadic passage from the fitted second-form estimates to the signed
    physical residual on incident energies through `L^(2/3)`. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel QG.Boson QG.Recognition QG.Spectral
open private response_norm_of_form response_projection_supported response_projection_contract
  response_residual_add response_projection_three from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private boundedAdd from QG.Spectral.Continuous

private theorem response_fitted_lowBand_norm {c : Constants} {x : Realized c} {R : ℝ}
    (hR : 0 < R) {v z : x.H.E}
    (hBand : ∀ᵐ e ∂x.F.energy.law v, R ≤ 1 + e)
    (hz : Graph (x.F.energy.power (46 / 15)) v z) :
    ‖v‖ ≤ R ^ (-(46 / 15) : ℝ) * ‖z‖ := by
  let A := x.F.energy
  obtain ⟨u, hu, hun⟩ := graphOfDomination bbOne.1 (powerMeas (46 / 15)) hz
    (Real.rpow_nonneg hR.le _) (hBand.mono fun e he => by
      have hBase : 0 ≤ 1 + e := hR.le.trans he
      have hpow := Real.rpow_le_rpow hR.le he (by norm_num : (0 : ℝ) ≤ 46 / 15)
      simp only [Pi.one_apply, norm_one, powerSymbol, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hBase _)]
      calc
        1 = R ^ (-(46 / 15) : ℝ) * R ^ (46 / 15 : ℝ) := by
          rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hR.le _))
  rwa [graphUnique hu (graphOne A v)] at hun

/-- A signed fitted comparison on a single incident band pays the order
    `46/15` spectral weight there. The scalar error and the true-minus-ideal
    derivative error can be supplied with different constants. -/
theorem response_fitted_lowBand_annulus {c : Constants} {x : Realized c}
    (w : Field x) (e : Canonical.Background x) (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E)
    {L b R ε M : ℝ} (hL : 0 < L) (hb : b ≠ 0) (hR : 0 < R) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hD : SlopeAt w s L (D L)) {v z : x.H.E}
    (hBand : ∀ᵐ r ∂x.F.energy.law v, R ≤ 1 + r) (hz : Graph (x.F.energy.power (46 / 15)) v z)
    (hFit : ∀ a : x.H.E, ResponseSecondFormBound w e s L b a v
      ((ε + M / L * R ^ (9 / 2 : ℝ)) * ‖a‖ * ‖v‖)) :
    ‖Canonical.residual w e s D L b v‖ ≤
      (ε * R ^ (-(46 / 15) : ℝ) + M / L * R ^ (43 / 30 : ℝ)) * ‖z‖ := by
  have hDom := powerDomainAnti (freeOrbit x.F c.quantum).positive
    (by norm_num : (23 / 15 : ℝ) ≤ 46 / 15) hz.choose
  have hn := response_fitted_lowBand_norm hR hBand hz
  apply response_norm_of_form (by positivity)
  intro a
  have hs := hFit a
  refine (response_residual_of_centered_second_form w e s D hb hD a v hDom
    (fun t ht => (hs t ht).1) (fun t ht => (hs t ht).2)).trans ?_
  calc
    _ ≤ (ε + M / L * R ^ (9 / 2 : ℝ)) * ‖a‖ * (R ^ (-(46 / 15) : ℝ) * ‖z‖) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by
      rw [show R ^ (43 / 30 : ℝ) = R ^ (9 / 2 : ℝ) * R ^ (-(46 / 15) : ℝ) by
        rw [← Real.rpow_add hR]; norm_num]
      ring

private theorem response_projection_split {c : Constants} {x : Realized c} (A : Spectrum x.H)
    {R T : ℝ} (hRT : R ≤ T) (v : x.H.E) :
    A.P (Iic R) v + A.P (Ioc R T) v = A.P (Iic T) v := by
  have hSplit : ind (Iic R) + ind (Ioc R T) = ind (Iic T) := by
    ext r
    by_cases hr : r ≤ R
    · simp [ind, hr, hr.trans hRT, not_lt_of_ge hr]
    · by_cases ht : r ≤ T
      · simp [ind, hr, ht, lt_of_not_ge hr]
      · simp [ind, hr, ht]
  rw [← boundedInd A measurableSet_Iic, ← boundedInd A measurableSet_Ioc,
    ← boundedAdd A (indBB measurableSet_Iic) (indBB measurableSet_Ioc), hSplit,
    boundedInd A measurableSet_Iic]

private theorem response_fitted_dyadic_sum (n : ℕ) {L ε M : ℝ} (hL : 1 ≤ L)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hTop : (2 : ℝ) ^ n ≤ L ^ (2 / 3 : ℝ)) :
    let q := (2 : ℝ) ^ (-(46 / 15) : ℝ)
    let Q := (2 : ℝ) ^ (43 / 30 : ℝ)
    ∑ i ∈ Finset.range (n + 1), (ε * ((2 : ℝ) ^ i) ^ (-(46 / 15) : ℝ) +
      M / L * ((2 : ℝ) ^ i) ^ (43 / 30 : ℝ)) ≤
      ε / (1 - q) + (Q / (Q - 1)) * M * L ^ (-(2 / 45) : ℝ) := by
  dsimp only
  let q := (2 : ℝ) ^ (-(46 / 15) : ℝ)
  let Q := (2 : ℝ) ^ (43 / 30 : ℝ)
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hQ : 1 < Q := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hQn : Q ^ n ≤ L ^ (43 / 45 : ℝ) := by
    have hh := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 2 ^ n) hTop
      (by norm_num : (0 : ℝ) ≤ 43 / 30)
    have hpow : (L ^ (2 / 3 : ℝ)) ^ (43 / 30 : ℝ) = L ^ (43 / 45 : ℝ) := by
      rw [← Real.rpow_mul hL'.le]; norm_num
    rw [hpow] at hh
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm] at hh
    dsimp [Q]
    rwa [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have hqSum : (∑ i ∈ Finset.range (n + 1), q ^ i) ≤ (1 - q)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (sub_pos.mpr hq')).mpr
    have hgeom := geom_sum_mul q (n + 1)
    have hqn : 0 ≤ q ^ (n + 1) := pow_nonneg hq _
    linarith only [hgeom, hqn]
  have hQSum : (∑ i ∈ Finset.range (n + 1), Q ^ i) ≤ (Q * L ^ (43 / 45 : ℝ)) / (Q - 1) := by
    apply (le_div_iff₀ (sub_pos.mpr hQ)).mpr
    rw [geom_sum_mul, pow_succ]
    linarith [mul_le_mul_of_nonneg_right hQn (le_of_lt (zero_lt_one.trans hQ))]
  have hExp : L ^ (43 / 45 : ℝ) / L = L ^ (-(2 / 45) : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hL']; norm_num
  simp_rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm (_ : ℝ) (-(46 / 15) : ℝ), mul_comm (_ : ℝ) (43 / 30 : ℝ),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  change (∑ i ∈ Finset.range (n + 1), (ε * q ^ i + M / L * Q ^ i)) ≤ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ ε * (1 - q)⁻¹ + M / L * ((Q * L ^ (43 / 45 : ℝ)) / (Q - 1)) :=
      add_le_add (mul_le_mul_of_nonneg_left hqSum hε)
        (mul_le_mul_of_nonneg_left hQSum (div_nonneg hM hL'.le))
    _ = _ := by
      rw [← hExp]
      dsimp only [q, Q]
      ring

/-- Assemble fitted second-form comparisons on the dyadic incident bands
    through `L^(2/3)`. The cutoff band is projected exactly. Uniformity in
    the strength and scale is inherited from the fitted comparison premise. -/
theorem response_fitted_lowBand_of_annuli {c : Constants} {x : Realized c}
    (w : Field x) (e : Canonical.Background x) (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E)
    {L b ε M : ℝ} (hL : 1 ≤ L) (hb : b ≠ 0) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hD : SlopeAt w s L (D L))
    (hFit : ∀ R : ℝ, 1 ≤ R → R ≤ L ^ (2 / 3 : ℝ) → ∀ v : x.H.E,
      (∀ᵐ r ∂x.F.energy.law v, R ≤ 1 + r ∧ r ≤ 2 * R ∧ r ≤ L ^ (2 / 3 : ℝ)) →
      ∀ a : x.H.E, ResponseSecondFormBound w e s L b a v
        ((ε + M / L * R ^ (9 / 2 : ℝ)) * ‖a‖ * ‖v‖))
    {v z : x.H.E} (hSupport : ∀ᵐ r ∂x.F.energy.law v, r ≤ L ^ (2 / 3 : ℝ))
    (hz : Graph (x.F.energy.power (46 / 15)) v z) :
    let q := (2 : ℝ) ^ (-(46 / 15) : ℝ)
    let Q := (2 : ℝ) ^ (43 / 30 : ℝ)
    ‖Canonical.residual w e s D L b v‖ ≤
      ((1 + (1 - q)⁻¹) * ε + (1 + Q / (Q - 1)) * M * L ^ (-(2 / 45) : ℝ)) * ‖z‖ := by
  dsimp only
  let A := x.F.energy
  let T := Canonical.residual w e s D L b
  let cap := L ^ (2 / 3 : ℝ)
  let W (i : ℕ) : ℝ := ε * ((2 : ℝ) ^ i) ^ (-(46 / 15) : ℝ) +
    M / L * ((2 : ℝ) ^ i) ^ (43 / 30 : ℝ)
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hCap : 1 ≤ cap := Real.one_le_rpow hL (by norm_num)
  have hlaw : A.nonnegative := (freeOrbit x.F c.quantum).positive
  have hDom {F : Set ℝ} (hF : MeasurableSet F) : A.P F v ∈ (A.power (23 / 15)).domain :=
    powerDomainAnti hlaw (by norm_num : (23 / 15 : ℝ) ≤ 46 / 15)
      (projectionGraph hF (powerMeas (46 / 15)) hz).choose
  have hProj {F : Set ℝ} (hF : MeasurableSet F) {i : ℕ} (hi : (2 : ℝ) ^ i ≤ cap)
      (hBand : ∀ᵐ r ∂A.law (A.P F v), (2 : ℝ) ^ i ≤ 1 + r ∧ r ≤ 2 * 2 ^ i ∧ r ≤ cap) :
      ‖T (A.P F v)‖ ≤ W i * ‖z‖ := by
    have hi₀ : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hh := response_fitted_lowBand_annulus w e s D hL' hb (zero_lt_one.trans_le hi₀) hε hM hD
      (hBand.mono fun _ hr => hr.1) (projectionGraph hF (powerMeas (46 / 15)) hz) (hFit _ hi₀ hi _ hBand)
    have hW : 0 ≤ W i := by dsimp [W]; positivity
    exact hh.trans (mul_le_mul_of_nonneg_left (response_projection_contract A hF z) hW)
  have hBase : ‖T (A.P (Iic (1 : ℝ)) v)‖ ≤ W 0 * ‖z‖ := by
    apply hProj measurableSet_Iic (by simpa only [pow_zero] using hCap)
    filter_upwards [response_projection_supported A measurableSet_Iic v, positiveAE hlaw (A.P (Iic (1 : ℝ)) v)]
      with r hr hr₀
    have hr' : r ≤ 1 := hr
    simp only [pow_zero, mul_one]
    exact ⟨by linarith, by linarith, hr'.trans hCap⟩
  have hStep {i : ℕ} {U : ℝ} (hi : (2 : ℝ) ^ i ≤ U) (hU : U ≤ cap)
      (hU' : U ≤ (2 : ℝ) ^ (i + 1)) :
      ‖T (A.P (Ioc ((2 : ℝ) ^ i) U) v)‖ ≤ W i * ‖z‖ := by
    apply hProj measurableSet_Ioc (hi.trans hU)
    filter_upwards [response_projection_supported A measurableSet_Ioc v] with r hr
    change _ < r ∧ r ≤ U at hr
    refine ⟨by linarith [hr.1], hr.2.trans ?_, hr.2.trans hU⟩
    simpa only [pow_succ, mul_comm (2 : ℝ)] using hU'
  have hSplit {R U : ℝ} (hRU : R ≤ U) :
      ‖T (A.P (Iic U) v)‖ ≤ ‖T (A.P (Iic R) v)‖ + ‖T (A.P (Ioc R U) v)‖ := by
    have he := response_residual_add w e s D (b := b) hD
      (hDom (F := Iic R) measurableSet_Iic) (hDom (F := Ioc R U) measurableSet_Ioc)
    change T (_ + _) = T _ + T _ at he
    rw [← response_projection_split A hRU v, he]
    exact norm_add_le _ _
  have hGrid (i : ℕ) (hi : (2 : ℝ) ^ i ≤ cap) :
      ‖T (A.P (Iic ((2 : ℝ) ^ i)) v)‖ ≤ (W 0 + ∑ j ∈ Finset.range i, W j) * ‖z‖ := by
    induction i with
    | zero => simpa only [pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] using hBase
    | succ i ih =>
      have hi' : (2 : ℝ) ^ i ≤ 2 ^ (i + 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ i)
      refine (hSplit hi').trans (add_le_add (ih (hi'.trans hi)) (hStep hi' hi le_rfl) |>.trans_eq ?_)
      rw [Finset.sum_range_succ]
      ring
  have hExists : ∃ i : ℕ, cap < (2 : ℝ) ^ i := pow_unbounded_of_one_lt cap (by norm_num)
  let m := Nat.find hExists
  have hm : cap < (2 : ℝ) ^ m := Nat.find_spec hExists
  have hm₀ : m ≠ 0 := by
    intro hzero
    rw [hzero, pow_zero] at hm
    exact hm.not_ge hCap
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm₀
  have hTop : (2 : ℝ) ^ n ≤ cap := le_of_not_gt (Nat.find_min hExists (by omega : n < m))
  have hTop' : cap ≤ (2 : ℝ) ^ (n + 1) := by simpa only [hn] using hm.le
  have hZero : A.P (Ioi cap) v = 0 := (lawZero A measurableSet_Ioi v).mp
    (by
      change (A.law v) {r | cap < r} = 0
      simpa only [not_le] using ae_iff.mp hSupport)
  have hId : A.P (Iic cap) v = v := by
    have hh := response_projection_three A (R := cap) (L := cap) le_rfl v
    have he : A.P ∅ v = 0 := (lawZero A MeasurableSet.empty v).mp measure_empty
    simpa only [Ioc_self, he, hZero, add_zero] using hh
  rw [← hId] at ⊢
  have hSum := response_fitted_dyadic_sum n hL hε hM hTop
  have hW₀ : W 0 ≤ ε + M * L ^ (-(2 / 45) : ℝ) := by
    simp only [W, pow_zero, Real.one_rpow, mul_one]
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    have hPower : L ^ (-1 : ℝ) ≤ L ^ (-(2 / 45) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    exact add_le_add_right (mul_le_mul_of_nonneg_left hPower hM) ε
  change ‖T (A.P (Iic cap) v)‖ ≤ _
  refine (hSplit hTop).trans ((add_le_add (hGrid n hTop) (hStep hTop le_rfl hTop')).trans ?_)
  rw [← add_mul, add_assoc, ← Finset.sum_range_succ]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  let q := (2 : ℝ) ^ (-(46 / 15) : ℝ)
  let Q := (2 : ℝ) ^ (43 / 30 : ℝ)
  calc
    _ ≤ (ε + M * L ^ (-(2 / 45) : ℝ)) +
      (ε / (1 - q) + Q / (Q - 1) * M * L ^ (-(2 / 45) : ℝ)) := add_le_add hW₀ hSum
    _ = (1 + (1 - q)⁻¹) * ε + (1 + Q / (Q - 1)) * M * L ^ (-(2 / 45) : ℝ) := by
      rw [div_eq_mul_inv ε]
      ring

end QG.Scalar.Fields
