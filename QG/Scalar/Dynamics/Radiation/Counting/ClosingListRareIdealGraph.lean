import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareOriented

/-! Spectral cutoff for the normalized rare residual. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private graphBound_add_rare graphBound_smul_rare
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private boundedAdd from QG.Spectral.Continuous

variable {H : Hilbert}

private theorem ideal_projection_supported (E : Spectrum H) {U : Set ℝ}
    (hU : MeasurableSet U) (v : H.E) : ∀ᵐ r ∂E.law (E.P U v), r ∈ U := by
  change U ∈ ae (E.law (E.P U v))
  rw [mem_ae_iff, lawZero E hU.compl]
  change (E.P Uᶜ * E.P U) v = 0
  rw [← E.inter _ _ hU.compl hU, compl_inter_self]
  exact (lawZero E MeasurableSet.empty v).mp measure_empty

private theorem ideal_projection_contract (E : Spectrum H) {U : Set ℝ}
    (hU : MeasurableSet U) (v : H.E) : ‖E.P U v‖ ≤ ‖v‖ := by
  rw [← boundedInd E hU, ← one_mul ‖v‖]
  exact (E.bounded (ind U)).le_of_opNorm_le (boundedNorm E (indBB hU) zero_le_one
    (fun r => by by_cases hr : r ∈ U <;> simp [ind, hr])) v

private theorem ideal_projection_split (E : Spectrum H) (R : ℝ) (v : H.E) :
    E.P (Iic R) v + E.P (Ioi R) v = v := by
  have hSum : ind (Iic R) + ind (Ioi R) = (1 : ℝ → ℂ) := by
    ext t
    by_cases ht : t ≤ R <;> simp [ind, ht, not_lt_of_ge, lt_of_not_ge]
  rw [← boundedInd E measurableSet_Iic, ← boundedInd E measurableSet_Ioi,
    ← boundedAdd E (indBB measurableSet_Iic) (indBB measurableSet_Ioi), hSum, boundedOne]

private theorem ideal_low (E : Spectrum H) (hE : E.nonnegative)
    {p R : ℝ} (hp : p ≤ 1) (hR : 1 ≤ R) (u : H.E) :
    E.graphBound p (E.P (Iic R) u) (2 * R * ‖u‖) := by
  let v := E.P (Iic R) u
  have hComp : ∀ᵐ t ∂E.law v, ‖powerSymbol p t‖ ≤ 2*R*‖(1 : ℝ → ℂ) t‖ := by
    filter_upwards [positiveAE hE v, ideal_projection_supported E (measurableSet_Iic (a := R)) u]
      with t ht hband
    have hb : 1 ≤ 1+t := by linarith
    have htR : t ≤ R := hband
    rw [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Pi.one_apply, norm_one, mul_one]
    exact (Real.rpow_le_self_of_one_le hb hp).trans (by linarith)
  obtain ⟨z,hz,hN⟩ := graphOfDomination (powerMeas p) measurable_const (graphOne E v)
    (show 0 ≤ 2*R by linarith) hComp
  exact ⟨z,hz,hN.trans (mul_le_mul_of_nonneg_left
    (ideal_projection_contract E (measurableSet_Iic (a := R)) u) (by linarith))⟩

private theorem ideal_high (E : Spectrum H) {p P R K : ℝ} (hle : p ≤ P) (hR : 0 < R)
    {u : H.E} (hu : E.graphBound P u K) :
    E.graphBound p (E.P (Ioi R) u) (R ^ (p-P) * K) := by
  obtain ⟨z,hz,hK⟩ := hu
  obtain ⟨y,hy,hN⟩ := graphOfDomination (powerMeas p) (powerMeas P)
    (projectionGraph (measurableSet_Ioi (a := R)) (powerMeas P) hz) (Real.rpow_nonneg hR.le _) (by
      filter_upwards [ideal_projection_supported E (measurableSet_Ioi (a := R)) u] with t ht
      have htR : R < t := ht
      have hb : 0 < 1+t := by linarith
      simp only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hb.le _)]
      calc
        _ = (1+t) ^ (p-P) * (1+t) ^ P := by rw [← Real.rpow_add hb, sub_add_cancel]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hR (by linarith) (sub_nonpos.mpr hle))
          (Real.rpow_nonneg hb.le _))
  exact ⟨y,hy,hN.trans (mul_le_mul_of_nonneg_left
    ((ideal_projection_contract E (measurableSet_Ioi (a := R)) z).trans hK)
    (Real.rpow_nonneg hR.le _))⟩

/-- The norm estimate lifts to a vanishing normalized energy graph. The
quiet order can depend on the target order and the lower scale bound.
The leading part spends only the fixed order P. -/
theorem closingList_ideal_graph {c : Constants} {x : Realized c} (E : Spectrum x.H) (hE : E.nonnegative)
    {L ρ : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hρ : Tendsto ρ atTop (𝓝 0))
    {M c₀ C p P η : ℝ} (hη : 0 < η) (hη₁ : η < 1) (hc : M*η < c₀)
    (hC : 0 ≤ C) (hp₁ : p ≤ 1) (hpP : p < P)
    (hRange : ∀ᶠ n in atTop, (L n)^(-M) ≤ ρ n)
    {a lead : ℕ → x.H.E}
    (hQuiet : ∀ m : ℕ, ∃ K, ∀ᶠ n in atTop, E.graphBound m (a n) K)
    (hLead : ∃ K, ∀ᶠ n in atTop, E.graphBound P (lead n) (K * ρ n))
    (hNorm : ∀ᶠ n in atTop, ‖a n-lead n‖ ≤ C*(ρ n^2+ρ n*(L n)^(-c₀))) :
    ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      E.graphBound p (((ρ n : ℂ)⁻¹) • (a n-lead n)) δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (p+1/η)
  have hmη : 1 < η*((m : ℝ)-p) := by
    have h := (div_lt_iff₀ hη).mp (show 1/η < (m : ℝ)-p by linarith)
    rwa [mul_comm] at h
  have hpm : p ≤ (m : ℝ) := by linarith [(div_pos one_pos hη)]
  obtain ⟨K,hK⟩ := hQuiet m
  obtain ⟨J,hJ⟩ := hLead
  let price (n : ℕ) := 2*C*((ρ n)^(1-η)+(L n)^(M*η-c₀)) +
    K*(ρ n)^(η*((m : ℝ)-p)-1) + J*(ρ n)^(η*(P-p))
  have hPrice : Tendsto price atTop (𝓝 0) := by
    have h₁ := hρ.rpow_const_nhds_zero (sub_pos.mpr hη₁)
    have h₂ : Tendsto (fun n => (L n)^(M*η-c₀)) atTop (𝓝 0) := by
      rw [show M*η-c₀ = -(c₀-M*η) by ring]
      exact (tendsto_rpow_neg_atTop (sub_pos.mpr hc)).comp hL
    have h₃ := hρ.rpow_const_nhds_zero (sub_pos.mpr hmη)
    have h₄ := hρ.rpow_const_nhds_zero (mul_pos hη (sub_pos.mpr hpP))
    simpa only [price, add_zero, mul_zero] using
      ((((h₁.add h₂).const_mul (2*C)).add (h₃.const_mul K)).add (h₄.const_mul J))
  intro δ hδ
  filter_upwards [hK,hJ,hNorm,hRange,hL.eventually_gt_atTop (0 : ℝ),
    hρ.eventually (gt_mem_nhds zero_lt_one),hPrice.eventually (gt_mem_nhds hδ)]
    with n hKn hJn hn hFloor hLn hSmall hPrice
  have hρn : 0 < ρ n := (Real.rpow_pos_of_pos hLn _).trans_le hFloor
  let R := (ρ n)^(-η)
  have hR : 1 ≤ R := by
    calc
      1 = (ρ n)^(0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ R := Real.rpow_le_rpow_of_exponent_ge hρn hSmall.le (neg_nonpos.mpr hη.le)
  have hRpos := zero_lt_one.trans_le hR
  have hRupper : R ≤ (L n)^(M*η) := by
    have hd := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLn _) hFloor (neg_nonpos.mpr hη.le)
    rw [← Real.rpow_mul hLn.le, neg_mul_neg] at hd
    exact hd
  have hCutLow := ideal_low E hE hp₁ hR (a n-lead n)
  have hCutHighA := ideal_high E hpm hRpos hKn
  have hCutHighB := graphBound_smul_rare (x := x) (-1 : ℂ) (ideal_high E hpP.le hRpos hJn)
  rw [norm_neg, norm_one, one_mul, neg_one_smul] at hCutHighB
  have hSum := graphBound_add_rare (graphBound_add_rare hCutLow hCutHighA) hCutHighB
  have hDecompose : E.P (Iic R) (a n-lead n) + E.P (Ioi R) (a n) +
      -(E.P (Ioi R) (lead n)) = a n - lead n := by
    have hD := ideal_projection_split E R (a n-lead n)
    rw [map_sub (E.P (Ioi R))] at hD
    convert hD using 1
    abel
  rw [hDecompose] at hSum
  have hScaled := graphBound_smul_rare ((ρ n : ℂ)⁻¹) hSum
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρn] at hScaled
  obtain ⟨out,hOut,hOutN⟩ := hScaled
  refine ⟨out,hOut,hOutN.trans ?_⟩
  refine le_trans ?_ hPrice.le
  have hLow : (ρ n)⁻¹ * (2*R*‖a n-lead n‖) ≤
      2*C*((ρ n)^(1-η)+(L n)^(M*η-c₀)) := by
    calc
      _ ≤ (ρ n)⁻¹ * (2*R*(C*(ρ n^2+ρ n*(L n)^(-c₀)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity)
      _ = 2*C*(R*ρ n+R*(L n)^(-c₀)) := by field_simp [hρn.ne']
      _ ≤ _ := by
        have hFirst : R*ρ n = (ρ n)^(1-η) := by
          change (ρ n)^(-η) * ρ n = _
          calc
            _ = (ρ n)^(-η) * (ρ n)^(1 : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hρn, show -η+1=1-η by ring]
        have hSecond := mul_le_mul_of_nonneg_right hRupper (Real.rpow_nonneg hLn.le (-c₀))
        rw [← Real.rpow_add hLn, ← sub_eq_add_neg] at hSecond
        rw [hFirst]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hSecond) (by positivity)
  have hTailA : (ρ n)⁻¹ * (R^(p-(m : ℝ))*K) =
      K*(ρ n)^(η*((m : ℝ)-p)-1) := by
    dsimp [R]
    rw [← Real.rpow_mul hρn.le, show -η*(p-(m : ℝ)) = η*((m : ℝ)-p) by ring,
      Real.rpow_sub_one hρn.ne']
    field_simp [hρn.ne']
  have hTailB : (ρ n)⁻¹ * (R^(p-P)*(J*ρ n)) =
      J*(ρ n)^(η*(P-p)) := by
    dsimp [R]
    rw [← Real.rpow_mul hρn.le, show -η*(p-P) = η*(P-p) by ring]
    field_simp [hρn.ne']
  rw [mul_add, mul_add, hTailA, hTailB]
  exact add_le_add (add_le_add hLow le_rfl) le_rfl

end QG.Scalar.Dynamics.Radiation
