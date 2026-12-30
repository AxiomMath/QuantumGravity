import QG.Scalar.Fields.Probes.Moments.ResponseFittedLowBand
import QG.Scalar.Scattering.Collision.Generators.CoreDense
import QG.Spectral.PowerLimits

/-! Summation and density in the maximal outgoing energy graph. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral
open private response_projection_supported response_projection_contract response_projection_three
  from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_split from QG.Scalar.Fields.Probes.Moments.ResponseFittedLowBand
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

variable {c : Constants} {x : Realized c}

private theorem outgoing_graph_add (E : Spectrum x.H) {m C D : ℝ} {u v : x.H.E}
    (hu : E.graphBound m u C) (hv : E.graphBound m v D) : E.graphBound m (u+v) (C+D) := by
  obtain ⟨u',hu,huN⟩ := hu
  obtain ⟨v',hv,hvN⟩ := hv
  exact ⟨u'+v', graphMem.mpr ((E.power m).graph.add_mem (graphMem.mp hu) (graphMem.mp hv)),
    (norm_add_le _ _).trans (add_le_add huN hvN)⟩

private theorem closing_band_incident_norm (E : Spectrum x.H) {p R : ℝ}
    (hp : 0 ≤ p) (hR : 0 < R) {v z : x.H.E}
    (hSupport : ∀ᵐ e ∂E.law v, R ≤ 1+e) (hz : Graph (E.power p) v z) :
    ‖v‖ ≤ R^(-p)*‖z‖ := by
  obtain ⟨y,hy,hN⟩ := graphOfDomination (S := E) bbOne.1 (powerMeas p) hz
    (Real.rpow_nonneg hR.le _) (by
      filter_upwards [hSupport] with e he
      have hPos : 0 < 1+e := hR.trans_le he
      simp only [Pi.one_apply,norm_one,powerSymbol,Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hPos.le _)]
      calc
        1 = R^(-p)*R^p := by rw [← Real.rpow_add hR,neg_add_cancel,Real.rpow_zero]
        _ ≤ R^(-p)*(1+e)^p := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hR.le he hp) (by positivity))
  rwa [graphUnique hy (graphOne E v)] at hN

set_option maxHeartbeats 1000000 in
/-- On the closed shifted-energy cap, add the dyadic outgoing graphs. A
strict gap between the input weight and the band growth pays the sum. -/
theorem rareReturn_outgoing_dyadic_cap (E : Spectrum x.H) (hE : E.nonnegative)
    (U : Op x.H) {m p a cap C : ℝ} (hp : 0 ≤ p) (ha : a < p)
    (hcap : 1 ≤ cap) (hC : 0 ≤ C)
    (hBand : ∀ j : ℕ, (2 : ℝ)^j ≤ cap → ∀ v : x.H.E,
      (∀ᵐ e ∂E.law v, (2 : ℝ)^j ≤ 1+e ∧ 1+e ≤ 2*(2 : ℝ)^j ∧ 1+e ≤ cap) →
      E.graphBound m (U v) (C*((2 : ℝ)^j)^a*‖v‖))
    {v z : x.H.E} (hz : Graph (E.power p) v z) :
    E.graphBound m (U (E.P (Iic (cap-1)) v))
      (C*(1+(1-(2 : ℝ)^(a-p))⁻¹)*‖z‖) := by
  let R (j : ℕ) := (2 : ℝ)^j
  let D (j : ℕ) := min cap (R j)
  let r := (2 : ℝ)^(a-p)
  have hR (j : ℕ) : 0 < R j := by dsimp [R]; positivity
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr ha)
  have hPrice {F : Set ℝ} (hF : MeasurableSet F) (j : ℕ) (hj : R j ≤ cap)
      (hS : ∀ᵐ e ∂E.law (E.P F v), R j ≤ 1+e ∧ 1+e ≤ 2*R j ∧ 1+e ≤ cap) :
      E.graphBound m (U (E.P F v)) (C*r^j*‖z‖) := by
    obtain ⟨y,hy,hyN⟩ := hBand j hj (E.P F v) hS
    have hN := closing_band_incident_norm E hp (hR j) (hS.mono fun _ he => he.1)
      (projectionGraph hF (powerMeas p) hz)
    refine ⟨y,hy,hyN.trans ?_⟩
    calc
      _ ≤ C*(R j)^a*((R j)^(-p)*‖z‖) := mul_le_mul_of_nonneg_left
        (hN.trans (mul_le_mul_of_nonneg_left (response_projection_contract E hF z)
          (Real.rpow_nonneg (hR j).le _))) (mul_nonneg hC (Real.rpow_nonneg (hR j).le _))
      _ = _ := by
        have hPow : (R j)^a*(R j)^(-p) = r^j := by
          rw [← Real.rpow_add (hR j),← sub_eq_add_neg]
          dsimp only [R,r]
          rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
            mul_comm (j : ℝ),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
        rw [← mul_assoc, mul_assoc C, hPow]
  have hBase : E.graphBound m (U (E.P (Iic (D 0-1)) v)) (C*‖z‖) := by
    have hD : D 0 = 1 := by simp [D,R,min_eq_right hcap]
    have h0 : R 0 ≤ cap := by simpa only [R,pow_zero] using hcap
    rw [hD,sub_self]
    have hS : ∀ᵐ e ∂E.law (E.P (Iic (0:ℝ)) v), R 0 ≤ 1+e ∧ 1+e ≤ 2*R 0 ∧ 1+e ≤ cap := by
      filter_upwards [response_projection_supported E measurableSet_Iic v,
        positiveAE hE (E.P (Iic (0:ℝ)) v)] with e he hPos
      have he' : e ≤ 0 := he
      simp only [R,pow_zero,mul_one]
      exact ⟨by linarith,by linarith,by linarith⟩
    simpa only [pow_zero,mul_one] using hPrice measurableSet_Iic 0 h0 hS
  have hStep (j : ℕ) : E.graphBound m (U (E.P (Ioc (D j-1) (D (j+1)-1)) v))
      (C*r^j*‖z‖) := by
    have hNext : R j ≤ R (j+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
    by_cases hj : R j ≤ cap
    · apply hPrice measurableSet_Ioc j hj
      filter_upwards [response_projection_supported E measurableSet_Ioc v] with e he
      have hLower : D j = R j := min_eq_right hj
      have hUpper : D (j+1) ≤ 2*R j := by
        exact (min_le_right cap (R (j+1))).trans_eq (by simp [R,pow_succ,mul_comm])
      exact ⟨by linarith [he.1], by linarith [he.2], by linarith [he.2,min_le_left cap (R (j+1))]⟩
    · have hEq : D j = D (j+1) := by
        dsimp only [D]
        rw [min_eq_left (le_of_not_ge hj),min_eq_left ((le_of_not_ge hj).trans hNext)]
      rw [hEq,Ioc_self,(lawZero E MeasurableSet.empty v).mp measure_empty,map_zero]
      exact ⟨0,graphMem.mpr (E.power m).graph.zero_mem,by
        rw [norm_zero]
        exact mul_nonneg (mul_nonneg hC (pow_nonneg hr₀ j)) (norm_nonneg _)⟩
  have hSum (j : ℕ) : E.graphBound m (U (E.P (Iic (D j-1)) v))
      (C*(1+∑ i ∈ Finset.range j, r^i)*‖z‖) := by
    induction j with
    | zero => simpa only [Finset.range_zero,Finset.sum_empty,add_zero,mul_one] using hBase
    | succ j ih =>
      have hMono : D j ≤ D (j+1) := min_le_min_left _
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
      have he := outgoing_graph_add E ih (hStep j)
      rw [← map_add, response_projection_split E (sub_le_sub_right hMono 1) v] at he
      simpa only [Finset.sum_range_succ,← add_assoc,add_mul,mul_add] using he
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt cap (by norm_num : (1:ℝ) < 2)
  have hD : D j = cap := min_eq_left hj.le
  obtain ⟨y,hy,hyN⟩ := hSum j
  rw [hD] at hy
  have hs := summable_geometric_of_lt_one hr₀ hr₁
  have hg : (∑ i ∈ Finset.range j, r^i) ≤ (1-r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr₀ hr₁]
    exact hs.sum_le_tsum _ (fun i _ => pow_nonneg hr₀ i)
  exact ⟨y,hy,hyN.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right hg 1) hC) (norm_nonneg _))⟩

/-- A common bound on the incident graph passes convergence from fixed
energy cuts to every vector in that graph. Both estimates act on the
same linear difference and therefore the same phase. -/
theorem rareReturn_outgoing_graph_density (E : Spectrum x.H) (A : ℕ → Op x.H)
    {m p C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ᶠ n in atTop, ∀ v z : x.H.E, Graph (E.power p) v z →
      E.graphBound m (A n v) (C*‖z‖))
    (hFinite : ∀ d : ℝ, ∀ v : x.H.E, E.P (Iic d) v = v →
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, E.graphBound m (A n v) ε)
    {v z : x.H.E} (hz : Graph (E.power p) v z) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, E.graphBound m (A n v) ε := by
  intro ε hε
  obtain ⟨d,hd⟩ := (Metric.tendsto_nhds.mp (spectrum_Iic_tendsto E z)
    (ε/(2*(C+1))) (by positivity)).exists
  let P := E.P (Iic d)
  have hP : E.P (Iic d) (P v) = P v := by
    change (E.P (Iic d) * E.P (Iic d)) v = _
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have ht := graphSub hz (projectionGraph (S := E) (measurableSet_Iic (a := (d:ℝ))) (powerMeas p) hz)
  have hSmall : C*‖z-P z‖ ≤ ε/2 := by
    rw [dist_eq_norm, norm_sub_rev] at hd
    have h := (lt_div_iff₀ (by positivity : 0 < 2*(C+1))).mp hd
    nlinarith [norm_nonneg (z-P z)]
  filter_upwards [hBound,hFinite d (P v) hP _ (half_pos hε)] with n hb hf
  have h := outgoing_graph_add E hf (hb _ _ ht)
  rw [← map_add,← add_sub_assoc,add_sub_cancel_left] at h
  obtain ⟨y,hy,hyN⟩ := h
  exact ⟨y,hy,hyN.trans (by linarith)⟩

end QG.Scalar.Fields
