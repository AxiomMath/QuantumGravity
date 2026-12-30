import QG.Scalar.Laboratory.Controls.LabTranslationPacket
import QG.Boson.Cone
import QG.Spectral.Powers

/-! The actual Fock charge law controls the radial momentum graph on a reached column. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace QG.Scalar.Laboratory.LabTriangle.PositionPacket

open QG.ScalarModel QG.ScalarModel.Lab QG.Boson QG.Recognition QG.Spectral

variable {c : Constants} (x : Realized c)

/-- Every column of the actual free Fock resolution has charge in the closed future cone. -/
theorem chargeLaw_cone_ae (v : x.H.E) :
    ∀ᵐ q ∂x.F.charge.law v, ‖q.2‖ ≤ q.1 := by
  change ∀ᵐ q ∂x.F.charge.law v, q ∈ cone
  rw [ae_iff]
  exact (lawZero _ measurableCone.compl v).mpr (by rw [charge_future x.F c.quantum.le, zero_apply])

private theorem radial_measurable : Measurable (fun q : Four => (‖q.2‖ : ℂ)) := by fun_prop

/-- The graph uses the maximal radial multiplier of the same physical joint charge as the energy. -/
theorem centeredMomentum_of_freeEnergyGraph {v z : x.H.E}
    (hz : Graph x.F.energy.operator v z) :
    ∃ p, Graph (centeredMomentum x 0) v p ∧ ‖p‖ ≤ ‖z‖ := by
  have he : Measurable (fun q : Four => (q.1 : ℂ)) := freqMeas.comp measurable_fst
  have h := graphOfDomination radial_measurable he ((energyGraph x.F v z).mp hz)
    zero_le_one ((chargeLaw_cone_ae x v).mono fun q hq => by
      simp only [one_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q.2)]
      exact hq.trans (le_abs_self q.1))
  simpa only [centeredMomentum, sub_zero, one_mul] using h

/-- A finite squared spectral moment supplies the same graph and bounds its squared norm. -/
theorem centeredMomentum_of_freeEnergyMoment {v : x.H.E}
    (h₂ : Integrable (fun e : ℝ => e ^ 2) (x.F.energy.law v)) :
    ∃ p, Graph (centeredMomentum x 0) v p ∧ ‖p‖ ^ 2 ≤ ∫ e, e ^ 2 ∂x.F.energy.law v := by
  have he : (fun e : ℝ => ‖freq e‖ ^ 2) = fun e : ℝ => e ^ 2 := by
    funext e
    rw [freq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hd : v ∈ x.F.energy.operator.domain :=
    (x.F.energy.domain freq freqMeas v).mpr (he.symm ▸ h₂)
  obtain ⟨z, hz⟩ := graphExists.mp hd
  obtain ⟨p, hp, hnorm⟩ := centeredMomentum_of_freeEnergyGraph x hz
  have hnorm₂ := graphNorm x.F.energy freqMeas hz
  rw [he] at hnorm₂
  exact ⟨p, hp, (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq hnorm₂⟩

/-- Original continuum energy is carried to the free-energy graph by the spectral identification. -/
theorem centeredMomentum_of_trueEnergyGraph {v z : x.H.E}
    (hz : Graph x.D.energy.operator v z) :
    ∃ p, Graph (centeredMomentum x 0) (x.energyMap v) p ∧ ‖p‖ ≤ ‖z‖ := by
  have hT : Transported x.D.energy x.F.energy x.energyMap := by
    intro s hs u
    rw [x.C.energy s hs, x.F.totalEnergy s hs]
    exact x.Q.charges _ (measurable_fst hs) u
  obtain ⟨p, hp, hb⟩ := centeredMomentum_of_freeEnergyGraph x
    ((transportGraph hT freqMeas v z).mp hz)
  exact ⟨p, hp, by simpa only [LinearIsometryEquiv.norm_map] using hb⟩

/-- Exact physical units of the origin shift, with either sign of the scale. -/
theorem rescaledMomentum_of_freeEnergyGraph (S : ℝ) {v z : x.H.E}
    (hz : Graph x.F.energy.operator v z) :
    ∃ p, Graph (rescaledMomentum x S 0) v p ∧ ‖p‖ ≤ (|S * c.length| / c.hbar) * ‖z‖ := by
  obtain ⟨p, hp, hn⟩ := centeredMomentum_of_freeEnergyGraph x hz
  have hS : 0 ≤ |S * c.length| / c.hbar := div_nonneg (abs_nonneg _) c.quantum.le
  refine ⟨_, rescaledMomentum_graph x S 0 hp, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hS]
  exact mul_le_mul_of_nonneg_left hn hS

/-- A sharp free-energy support bound gives the spatial graph at the same cap. -/
theorem centeredMomentum_of_freeEnergyProjection {D : ℝ} (hD : 0 ≤ D) {v : x.H.E}
    (hv : x.F.energy.P (Iic D) v = v) :
    ∃ p, Graph (centeredMomentum x 0) v p ∧ ‖p‖ ≤ D * ‖v‖ := by
  let U : Set Four := Prod.fst ⁻¹' Iic D
  have hU : MeasurableSet U := measurable_fst measurableSet_Iic
  have hP : x.F.charge.P U v = v := (congrArg (fun A : Op x.H => A v)
    (x.F.totalEnergy (Iic D) measurableSet_Iic)).symm.trans hv
  have hLaw := projLaw x.F.charge hU v
  rw [hP] at hLaw
  have hAE : ∀ᵐ q ∂x.F.charge.law v, q ∈ U := hLaw.symm ▸ ae_restrict_mem hU
  have h := graphOfDomination radial_measurable measurable_const (graphOne x.F.charge v) hD (by
    filter_upwards [chargeLaw_cone_ae x v, hAE] with q hq hcap
    change ‖(‖q.2‖ : ℂ)‖ ≤ D * ‖(1 : ℂ)‖
    simp only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q.2), norm_one, mul_one]
    exact hq.trans (show q.1 ≤ D from hcap))
  simpa only [centeredMomentum, sub_zero] using h

/-- Sharp support at $D/S$ cancels the scale in the actual rescaled graph. -/
theorem rescaledMomentum_of_inverseScale_freeEnergyProjection {S D : ℝ} (hS : 0 < S) (hD : 0 ≤ D)
    {v : x.H.E} (hv : x.F.energy.P (Iic (D / S)) v = v) :
    ∃ p, Graph (centeredMomentum x 0) v p ∧ ‖p‖ ≤ (D / S) * ‖v‖ ∧
      ∃ q, Graph (rescaledMomentum x S 0) v q ∧ ‖q‖ ≤ D * (c.length / c.hbar) * ‖v‖ := by
  obtain ⟨p, hp, hn⟩ := centeredMomentum_of_freeEnergyProjection x (div_nonneg hD hS.le) hv
  have hL : 0 ≤ c.length := Real.sqrt_nonneg _
  have hscale : 0 ≤ S * c.length / c.hbar := div_nonneg (mul_nonneg hS.le hL) c.quantum.le
  refine ⟨p, hp, hn, _, rescaledMomentum_graph x S 0 hp, ?_⟩
  rw [abs_of_nonneg (mul_nonneg hS.le hL), norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hscale]
  calc
    _ ≤ (S * c.length / c.hbar) * ((D / S) * ‖v‖) :=
      mul_le_mul_of_nonneg_left hn hscale
    _ = _ := by field_simp [hS.ne', c.quantum.ne']

/-- The origin part of the physical packet bound, summed on the same columns. -/
theorem originGraph_sum_le_freeEnergy {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (E : Envelopes) (j : ℕ) (v p z : ι → x.H.E)
    (hp : ∀ i ∈ s, Graph (centeredMomentum x 0) (v i) (p i))
    (hz : ∀ i ∈ s, Graph x.F.energy.operator (v i) (z i)) :
    (∑ i ∈ s, a i * (2 * (E.ξ ^ 2 * originSecondMoment E) *
      (physicalS j * c.length / c.hbar) ^ 2 * ‖p i‖ ^ 2)) ≤
      2 * (E.ξ ^ 2 * originSecondMoment E) * (physicalS j * c.length / c.hbar) ^ 2 *
        ∑ i ∈ s, a i * ‖z i‖ ^ 2 := by
  let K := 2 * (E.ξ ^ 2 * originSecondMoment E) * (physicalS j * c.length / c.hbar) ^ 2
  have hM : 0 ≤ originSecondMoment E := integral_nonneg fun r => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  change (∑ i ∈ s, a i * (K * ‖p i‖ ^ 2)) ≤ K * ∑ i ∈ s, a i * ‖z i‖ ^ 2
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨p', hp', hn⟩ := centeredMomentum_of_freeEnergyGraph x (hz i hi)
  rw [← graphUnique (hp i hi) hp'] at hn
  calc
    _ ≤ a i * (K * ‖z i‖ ^ 2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hK) (ha i hi)
    _ = _ := mul_left_comm _ _ _

/-- The envelope, carrier scale, weights, and retained columns vary on the same filter. -/
theorem originGraph_sum_tendsto_zero_of_freeEnergy {ι η : Type*} {l : Filter η}
    (s : η → Finset ι) (a : η → ι → ℝ) (ha : ∀ n i, i ∈ s n → 0 ≤ a n i)
    (E : η → Envelopes) (j : η → ℕ) (v p z : η → ι → x.H.E)
    (hp : ∀ n i, i ∈ s n → Graph (centeredMomentum x 0) (v n i) (p n i))
    (hz : ∀ n i, i ∈ s n → Graph x.F.energy.operator (v n i) (z n i))
    (hsmall : Tendsto (fun n =>
      2 * ((E n).ξ ^ 2 * originSecondMoment (E n)) * (physicalS (j n) * c.length / c.hbar) ^ 2 *
        ∑ i ∈ s n, a n i * ‖z n i‖ ^ 2) l (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ s n, a n i * (2 * ((E n).ξ ^ 2 * originSecondMoment (E n)) *
      (physicalS (j n) * c.length / c.hbar) ^ 2 * ‖p n i‖ ^ 2)) l (𝓝 0) := by
  refine squeeze_zero (fun n => ?_)
    (fun n => originGraph_sum_le_freeEnergy x (s n) (a n) (ha n) (E n) (j n)
      (v n) (p n) (z n) (hp n) (hz n)) hsmall
  have hM : 0 ≤ originSecondMoment (E n) :=
    integral_nonneg fun r => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  exact Finset.sum_nonneg fun i hi => by have := ha n i hi; positivity

end QG.Scalar.Laboratory.LabTriangle.PositionPacket
