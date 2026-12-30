import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingHighRadial
import QG.Scalar.Scattering.LowerClock.LowerGainApplied

/-! The strict lower radial column obtained from the bounded inverse-count norm. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Witness Boson Recognition Scattering Canonical QG.Spectral
open private energy_bounded_wave from QG.Boson.JointFlight

variable {H : Hilbert}

/-- On the exact lower energy cap, the marked positive energy factor
costs a constant times the bounded inverse count. -/
theorem rareReturn_outgoing_lower_weight_of_inverse_count (S : Sectors H)
    {h D p : ℝ} (hh : 0 ≤ h) (hD : 0 ≤ D) (hp : 0 ≤ p) (m : ℕ) {v : H.E}
    (hv : (S.fock h).energy.P (Iio D) v = v) :
    ∃ z, Graph (((markedEnergyOccupation h).spectral S).mult
      (fun q => ((q.1^p/(1+q.2)^m : ℝ) : ℂ))) v z ∧
      ‖z‖ ≤ D^p * ‖closingInverseNumber S h m v‖ := by
  let A := markedEnergyOccupation h
  let M := A.spectral S
  let E := (S.fock h).energy
  let Q : Set (ℝ × ℝ) := Ico 0 D ×ˢ Ici 0
  have hQ : MeasurableSet Q := measurableSet_Ico.prod measurableSet_Ici
  have hFix : M.P Q v = v := by
    apply S.ext
    intro n
    have hw := energy_bounded_wave S (h := h) (indBB (measurableSet_Iio (a := D))) n v
    rw [boundedInd _ measurableSet_Iio, hv] at hw
    filter_upwards [A.spectral_event S Q hQ n v, hw] with k hk he
    have he₀ : 0 ≤ (freeTotal h k).1 := by
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg hh (norm_nonneg _)
    have hMem : A.value n k ∈ Q ↔ (freeTotal h k).1 ∈ Iio D := by
      change ((freeTotal h k).1 ∈ Ico 0 D ∧ (n : ℝ) ∈ Ici 0) ↔ _
      simp [he₀, mem_Ico, mem_Ici, mem_Iio]
    rw [hk]
    by_cases hcut : (freeTotal h k).1 ∈ Iio D
    · rw [ite_eq_left (hMem.mpr hcut)]
    · rw [ite_eq_right (hMem.not.mpr hcut)]
      simpa only [ind, indicator_of_notMem hcut, zero_smul] using he.symm
  have hLaw : ∀ᵐ q ∂M.law v, q ∈ Q := by
    conv in M.law v => rw [← hFix, projLaw M hQ]
    exact ae_restrict_mem hQ
  let f (q : ℝ × ℝ) : ℂ := ((q.1^p/(1+q.2)^m : ℝ) : ℂ)
  let g (q : ℝ × ℝ) : ℂ := closingInverseNumberSymbol m q.2
  have hF : Measurable f := by dsimp only [f]; fun_prop
  have hG : Measurable g := (closingInverseNumberSymbol_borel m).1.comp measurable_snd
  have hGraph : Graph (M.mult g) v (closingInverseNumber S h m v) :=
    (A.spectral_graph S hG _ _).mpr fun n =>
      (S.number_graph (hbar := h) (closingInverseNumberSymbol_borel m).1 _ _).mp
        (graphBounded _ (closingInverseNumberSymbol_borel m) _) n
  refine graphOfDomination hF hG hGraph (Real.rpow_nonneg hD _) ?_
  filter_upwards [hLaw] with q hq
  have he₀ : 0 ≤ q.1 := hq.1.1
  have heD : q.1 ≤ D := hq.1.2.le
  have hn₀ : 0 ≤ q.2 := hq.2
  rw [show ‖f q‖ = q.1^p/(1+q.2)^m from by
      simp only [f, Complex.norm_real, Real.norm_of_nonneg
        (by positivity : 0 ≤ q.1^p/(1+q.2)^m)],
    show ‖g q‖ = ((1+q.2)^m)⁻¹ from by
      simp only [g, closingInverseNumberSymbol, abs_of_nonneg hn₀, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ ((1+q.2)^m)⁻¹)], ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow he₀ heD hp) (by positivity)

variable {c : Constants} {x : Realized c} {factors : Factors x}
variable {pack : Packets x} {collision : CollisionData}

/-- The actual lower radial column has its applied defect bound at any
inverse-count order. The bound holds on the whole strict lower cap. -/
theorem rareReturn_outgoing_lower_radial_of_inverse_count
    (R : RadialProduct.Data pack collision factors) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {loss : ℝ} (hLoss : loss ≤ 3) (m : ℕ) (hGain : AppliedLowerGain R S loss 0 m) :
    ∃ K ≥ (0 : ℝ), ∀ {v y : x.H.E}, x.F.energy.P (Iio (c.mass*R.M.B)) v = v →
      Graph x.F.energy.operator v y →
      ∃ e, Graph x.F.energy.operator (factors.radial v) (factors.radial y + e) ∧
        ‖e‖ ≤ K * ‖closingInverseNumber S c.hbar m v‖ := by
  obtain ⟨K, _, hK, _, _, hRaw⟩ := hGain
  let D := c.mass*R.M.B
  have hD : 0 < D := mul_pos (planck_pos c) R.M.low
  refine ⟨K*D^(3-loss), by positivity, fun {v y} hLower hy => ?_⟩
  obtain ⟨z, hz, hzN⟩ := rareReturn_outgoing_lower_weight_of_inverse_count S c.quantum.le hD.le
    (sub_nonneg.mpr hLoss) m (by rwa [← hF])
  obtain ⟨a, ha, haN⟩ := hRaw hLower (i := 0) le_rfl (by simpa using hz)
  simp only [pow_zero, Complex.ofReal_one] at ha
  rw [graphUnique ha (graphOne x.F.energy _)] at haN
  obtain ⟨hY, hRadial, _⟩ := rareReturn_closing_radial_lower_column R hD hLower
  let k := R.low.apply.symm (coarseFreeEnergy x (D/32) (R.low.apply v)) - coarseFreeEnergy x (D/32) v
  have hTransport : Transported (Witness.carriedPVM factors.radial.symm x.F.energy).spectral
      x.F.energy factors.radial := by
    simpa only [LinearIsometryEquiv.symm_symm] using
      transportSymm (Witness.carried factors.radial.symm x.F.energy)
  have hGraph := (transportGraph hTransport freqMeas _ _).mp hRadial
  change Graph x.F.energy.operator (factors.radial v)
    (factors.radial (coarseFreeEnergy x (D/32) v + k)) at hGraph
  rw [map_add, graphUnique hY hy] at hGraph
  refine ⟨factors.radial k, hGraph, ?_⟩
  rw [factors.radial.norm_map]
  change ‖k‖ ≤ K * ‖z‖ at haN
  exact haN.trans ((mul_le_mul_of_nonneg_left hzN hK).trans_eq (by ring))

end QG.Scalar.Fields
