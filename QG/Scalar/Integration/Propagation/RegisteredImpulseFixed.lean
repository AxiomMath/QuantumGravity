import QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
import QG.Scalar.Integration.Placement.RelativeOrders

/-! Uniform comoving graph control at the original order for a map
fixing a positive interval of laboratory energy. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredImpulse

open ScalarModel Boson Recognition Scattering QG.Spectral Fields
open private reached_scaled_lab_graph reached_projection_contract
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedRadialCarry
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail

set_option autoImplicit false

/-- A fixed laboratory interval pays for inverse dilation at the same
real graph order, uniformly over all dilations of size at least one. -/
theorem fixed {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (U : Unitary x.H x.H)
    {d p : ℝ} (hd : 0 < d) (hp : 0 < p)
    (hFix : ∀ v, boundedEnergy x d v → U v = v)
    (h : PowerOrderOn x.F.energy U Set.univ p p) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      Graph (x.F.energy.power p) v z →
      x.F.energy.graphBound p ((S.scaling L).symm (U (S.scaling L v))) (C * ‖z‖) := by
  simp only [boundedEnergy, hF] at hFix
  rw [hF] at h
  obtain ⟨K, hK, hU⟩ := h
  let E := (S.fock c.hbar).energy
  let A := (1 + d⁻¹) ^ p
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨1 + K * A, by positivity, ?_⟩
  intro L hL v z hz
  rw [hF] at hz ⊢
  have hLp := zero_lt_one.trans_le hL
  have hLpow : 0 < L ^ p := Real.rpow_pos_of_pos hLp _
  let u := S.scaling L v
  let w := S.scaling L z
  let u₀ := E.P (Iic d) u
  let u₁ := E.P (Ioi d) u
  let g (e : ℝ) := powerSymbol p (L * e)
  have hg : Measurable g := (powerMeas p).comp (measurable_const.mul measurable_id)
  have hLab : Graph (E.mult g) u w :=
    (reached_scaled_lab_graph S L p u w).mp
      ((rareReturn_ordered_scaledGraph S c hLp p u w).mpr
        (by simpa only [u, w, LinearIsometryEquiv.symm_apply_apply] using hz))
  have hSplit : u₀ + u₁ = u := rareReturn_spectral_compl E d u
  have hFix₀ : U u₀ = u₀ := by
    apply hFix
    change (E.P (Iic d) * E.P (Iic d)) u = u₀
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  let w₀ := E.P (Iic d) w
  have hLab₀ : Graph (E.mult g) (U u₀) w₀ := by
    rw [hFix₀]
    exact projectionGraph measurableSet_Iic hg hLab
  have hGraph₀ := (rareReturn_ordered_scaledGraph S c hLp p (U u₀) w₀).mp
    ((reached_scaled_lab_graph S L p (U u₀) w₀).mpr hLab₀)
  have hNorm₀ : ‖(S.scaling L).symm w₀‖ ≤ ‖z‖ := by
    rw [LinearIsometryEquiv.norm_map]
    exact (reached_projection_contract E measurableSet_Iic w).trans_eq ((S.scaling L).norm_map z)
  have hLab₁ : Graph (E.mult g) u₁ (E.P (Ioi d) w) :=
    projectionGraph measurableSet_Ioi hg hLab
  have hTail : ∀ᵐ e ∂E.law u₁, e ∈ Ioi d := by
    change ∀ᵐ e ∂E.law (E.P (Ioi d) u), e ∈ Ioi d
    rw [projLaw E measurableSet_Ioi u]
    exact ae_restrict_mem measurableSet_Ioi
  have hDom : ∀ᵐ e ∂E.law u₁, ‖powerSymbol p e‖ ≤ (A / L ^ p) * ‖g e‖ :=
    hTail.mono fun e he => by
      have he₀ : 0 ≤ e := (hd.trans (show d < e from he)).le
      have hOne : 1 ≤ d⁻¹ * e := calc
        _ = d⁻¹ * d := (inv_mul_cancel₀ hd.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left he.le (inv_nonneg.mpr hd.le)
      have hShift : 1 + e ≤ (1 + d⁻¹) * e := by rw [add_mul, one_mul]; linarith only [hOne]
      have hScale : e ≤ (1 + L * e) / L :=
        (le_div_iff₀ hLp).mpr (by rw [mul_comm e L]; exact le_add_of_nonneg_left zero_le_one)
      have hLe : 0 ≤ 1 + L * e := by positivity
      simp only [g, powerSymbol, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ 1 + e by positivity) _),
        Real.norm_of_nonneg (Real.rpow_nonneg hLe _)]
      calc
        _ ≤ ((1 + d⁻¹) * e) ^ p := Real.rpow_le_rpow (by positivity) hShift hp.le
        _ = A * e ^ p := Real.mul_rpow (by positivity) he₀
        _ ≤ A * ((1 + L * e) / L) ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow he₀ hScale hp.le) hA
        _ = _ := by rw [Real.div_rpow hLe hLp.le]; ring
  have hPrice : 0 ≤ A / L ^ p := div_nonneg hA hLpow.le
  obtain ⟨y, hy, hyN⟩ := graphOfDomination (powerMeas p) hg hLab₁ hPrice hDom
  have hyBound : ‖y‖ ≤ A / L ^ p * ‖z‖ :=
    hyN.trans (mul_le_mul_of_nonneg_left
      ((reached_projection_contract E measurableSet_Ioi w).trans_eq ((S.scaling L).norm_map z)) hPrice)
  obtain ⟨y', hy', hy'N⟩ := hU u₁ (mem_univ _) y hy
  obtain ⟨w₁, hGraph₁, hNorm₁⟩ := sharpReturn_inverseScaling_power c S hLp hp.le hy'
  rw [max_eq_right hL] at hNorm₁
  have hn₁ : ‖w₁‖ ≤ (K * A) * ‖z‖ := calc
    _ ≤ L ^ p * ‖y'‖ := hNorm₁
    _ ≤ L ^ p * (K * (A / L ^ p * ‖z‖)) :=
      mul_le_mul_of_nonneg_left (hy'N.trans (mul_le_mul_of_nonneg_left hyBound hK)) hLpow.le
    _ = (L ^ p * (A / L ^ p)) * (K * ‖z‖) := by ring
    _ = _ := by rw [mul_comm (L ^ p), div_mul_cancel₀ _ hLpow.ne']; ring
  have hAdd : (S.scaling L).symm (U u) =
      (S.scaling L).symm (U u₀) + (S.scaling L).symm (U u₁) := by
    conv_lhs => rw [← hSplit]
    simp only [map_add]
  change E.graphBound p ((S.scaling L).symm (U u)) _
  rw [hAdd]
  refine ⟨(S.scaling L).symm w₀ + w₁,
    graphMem.mpr ((E.power p).graph.add_mem (graphMem.mp hGraph₀) (graphMem.mp hGraph₁)), ?_⟩
  exact ((norm_add_le _ _).trans (add_le_add hNorm₀ hn₁)).trans_eq (by ring)

end QG.Scalar.Integration.RegisteredImpulse
