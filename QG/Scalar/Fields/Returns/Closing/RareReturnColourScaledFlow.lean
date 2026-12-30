import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledOrbit
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialComoving

/-! Transfer homogeneous colour-flow control to the scaled shifted graph
used by the signed closing comparison. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private rareReturn_scaled_power_add from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialComoving

private theorem colour_scaled_lab_graph {H : Hilbert} (S : Sectors H) (c : Constants)
    (L p : ℝ) (v w : H.E) :
    Graph ((S.fock (L*c.hbar)).energy.power p) v w ↔
      Graph ((S.fock c.hbar).energy.mult (fun e => powerSymbol p (L*e))) v w := by
  change Graph ((S.fock (L*c.hbar)).energy.mult (powerSymbol p)) v w ↔ _
  have hSymbol : Measurable (fun e : ℝ => powerSymbol p (L*e)) :=
    (powerMeas p).comp (by fun_prop)
  rw [S.energy_graph (powerMeas p) v w, S.energy_graph hSymbol v w]
  simp only [freeTotal_time, Finset.mul_sum, mul_assoc]

/-- A unitary colour line preserving the homogeneous energy graph also
preserves the shifted graph of the laboratory energy multiplied by any
positive dilation. The constant is uniform in the dilation. -/
theorem rareReturn_colour_scaledPowerFlow {H : Hilbert} (S : Sectors H) (c : Constants)
    (U : ℝ → Unitary H H) {L p K : ℝ} (hL : 0 < L) (hp : 0 ≤ p) (hK : 0 ≤ K)
    (hHom : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ {v w : H.E},
      Graph ((S.fock c.hbar).energy.mult (fun e => (|e|^p : ℝ))) v w →
      ∃ z, Graph ((S.fock c.hbar).energy.mult (fun e => (|e|^p : ℝ))) (U t v) z ∧
        ‖z‖ ≤ K * ‖w‖) :
    RareReturnOrderedPowerFlow (S.fock (L*c.hbar)).energy U p ((2 : ℝ)^p * (1+K)) := by
  let E := (S.fock c.hbar).energy
  let f : ℝ → ℂ := fun e => (|e|^p : ℝ)
  let g (e : ℝ) := powerSymbol p (L*e)
  let a : ℝ := L^p
  have ha : 0 < a := Real.rpow_pos_of_pos hL _
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  have hEL := (S.energyScale (mul_pos hL c.quantum)).nonnegative
  have hf : Measurable f := Complex.continuous_ofReal.measurable.comp
    ((Real.continuous_rpow_const hp).comp continuous_abs).measurable
  have hg : Measurable g := (powerMeas p).comp (measurable_const.mul measurable_id)
  intro t ht v w hv
  have hv' : Graph (E.mult g) v w := (colour_scaled_lab_graph S c L p v w).mp hv
  obtain ⟨v₀, hv₀, hnv₀⟩ := powerMono hEL hp hv
  have hnv : ‖v‖ ≤ ‖w‖ := by rwa [← (powerZero _ _ _).mp hv₀] at hnv₀
  obtain ⟨y, hy, hny⟩ := graphOfDomination hf hg hv' (inv_nonneg.mpr ha.le) (by
    filter_upwards [positiveAE hE v] with e he
    have hLe : 0 ≤ L*e := mul_nonneg hL.le he
    simp only [f, g, powerSymbol, abs_of_nonneg he, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg he _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1+L*e) _)]
    calc
      _ = a⁻¹ * (L*e)^p := by rw [Real.mul_rpow hL.le he, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hLe (le_add_of_nonneg_left zero_le_one) hp) (inv_nonneg.mpr ha.le))
  obtain ⟨z, hz, hnz⟩ := hHom t ht hy
  have hBoth := graphAdd (measurable_const (a := (1 : ℂ))) (hf.const_smul (a : ℂ))
    (graphConst E (U t v) 1) (graphSmul hf hz (a : ℂ))
  obtain ⟨b, hb, hnb⟩ := graphOfDomination hg
    (measurable_const.add (hf.const_smul (a : ℂ))) hBoth
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by
      filter_upwards [positiveAE hE (U t v)] with e he
      have h₀ : 0 ≤ (1+L*e)^p := by positivity
      have h₁ : 0 ≤ 1+a*e^p := by positivity
      simp only [f, g, powerSymbol, abs_of_nonneg he, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg h₀, Real.norm_of_nonneg h₁]
      exact rareReturn_scaled_power_add hL he hp)
  refine ⟨b, (colour_scaled_lab_graph S c L p _ _).mpr hb, hnb.trans ?_⟩
  have hScaled : a * ‖z‖ ≤ K * ‖w‖ := by
    calc
      _ ≤ a * (K * (a⁻¹ * ‖w‖)) :=
        mul_le_mul_of_nonneg_left (hnz.trans (mul_le_mul_of_nonneg_left hny hK)) ha.le
      _ = _ := by rw [← mul_assoc a K, mul_comm a K, mul_assoc K, mul_inv_cancel_left₀ ha.ne']
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((norm_add_le ((1 : ℂ) • U t v) ((a : ℂ) • z)).trans (by
      rw [one_smul, (U t).norm_map, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le,
        add_mul, one_mul]
      exact add_le_add hnv hScaled)) (by positivity)

end QG.Scalar.Fields
