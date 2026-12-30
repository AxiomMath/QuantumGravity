import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadGateAgreement
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadGateStone
import QG.Scalar.Scattering.Collision.Generators.CoreDense
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Transfer the gated graph comparison to the exact signed evolution
using exponential confinement of the incident colour band. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (Interval)
open QG.Scalar.Laboratory (NewtonColourForm newtonColourBand newton_colour_energy newton_colour_mono)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private response_stone_group from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private orbit_graph from QG.Boson.Propagation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private theorem broad_exp_price {M : ℝ} (hM : 0 < M) (k p : ℕ) :
    ∀ᶠ d : ℝ in atTop, M * d^k * Real.exp (-d/2000) ≤ (d^p)⁻¹ := by
  have h := (isLittleO_pow_exp_pos_mul_atTop (k + p)
    (by norm_num : (0 : ℝ) < 1/2000)).bound (inv_pos.mpr hM)
  filter_upwards [eventually_gt_atTop (0 : ℝ), h] with d hd h
  have hExp : 0 < Real.exp ((1/2000 : ℝ)*d) := Real.exp_pos _
  have hBound : d^(k + p) ≤ M⁻¹ * Real.exp ((1/2000 : ℝ)*d) := by
    simpa only [Real.norm_of_nonneg (pow_nonneg hd.le _), Real.norm_of_nonneg hExp.le] using h
  rw [← one_div, le_div_iff₀ (pow_pos hd p)]
  calc
    M * d^k * Real.exp (-d/2000) * d^p =
        (M * (Real.exp ((1/2000 : ℝ)*d))⁻¹) * d^(k + p) := by
      rw [show -d/2000 = -((1/2000 : ℝ)*d) by ring, Real.exp_neg, pow_add]
      ring
    _ ≤ (M * (Real.exp ((1/2000 : ℝ)*d))⁻¹) * (M⁻¹ * Real.exp ((1/2000 : ℝ)*d)) :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = 1 := by field_simp

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
  {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
  {C : ℝ} {A : Set ℝ}

private theorem broad_interval_tail (D : Interval c s visible first stage K near T C A)
    {d t q : ℝ} (hd : 0 < d) (hq₀ : 0 ≤ q) (hq₂ : q ≤ 2)
    (form : NewtonColourForm c D.generator d) (ht : |t| ≤ c.hbar⁻¹)
    {v : completedHilbert.E} (hv : (base c).F.energy.P (newtonColourBand d q) v = v) :
    let E : Spectrum completedHilbert := (base c).F.energy
    ‖D.flow t v - E.P (newtonColourBand d (q + 1)) (D.flow t v)‖ ≤
      2 * Real.exp (-d/2000) * ‖v‖ := by
  intro E
  let a := d - q*(d/1000)
  let b := d + q*(d/1000)
  have hWidth : 0 ≤ q*(d/1000) := mul_nonneg hq₀ (by positivity)
  have hUpper : q*(d/1000) ≤ 2*(d/1000) := mul_le_mul_of_nonneg_right hq₂ (by positivity)
  have ha : d/1000 ≤ a := by dsimp only [a]; linarith only [hUpper, hd]
  have hab : a ≤ b := by dsimp only [a, b]; linarith only [hWidth]
  have hb : b + d/1000 ≤ 4*d := by dsimp only [b]; linarith only [hUpper, hd]
  have hBand : Icc (a - d/1000) (b + d/1000) = newtonColourBand d (q + 1) := by
    unfold newtonColourBand a b
    congr 1 <;> ring
  rw [← hBand]
  exact newton_colour_energy D hd ht form ha hab hb hv

/-- The signed interval evolution from band one has an arbitrarily
small inverse-power tail outside band two. -/
theorem broad_interval_energy (c : Constants) (p : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∀ {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
      {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert} {C : ℝ}
      {A : Set ℝ} (D : Interval c s visible first stage K near T C A),
      NewtonColourForm c D.generator d → ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ →
      ∀ {v : completedHilbert.E}, (base c).F.energy.P (newtonColourBand d 1) v = v →
        let E : Spectrum completedHilbert := (base c).F.energy
        ‖D.flow t v - E.P (newtonColourBand d 2) (D.flow t v)‖ ≤
          (d^p)⁻¹ * ‖v‖ := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    broad_exp_price (by norm_num : (0 : ℝ) < 2) 0 p] with d hd hPrice
  intro s visible first stage K near T C A D hForm t ht v hv E
  have hTail := broad_interval_tail D hd (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
    hForm ht hv
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at hTail
  exact hTail.trans (mul_le_mul_of_nonneg_right
    (by simpa only [pow_zero, mul_one] using hPrice) (norm_nonneg v))

/-- A graph defect controlled by the band-three residual gives
inverse-power agreement of the two flows on band-two inputs. -/
theorem broad_gate_evolution (c : Constants) (p : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∀ {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
      {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert} {C : ℝ}
      {A : Set ℝ} (D : Interval c s visible first stage K near T C A)
      (F : Spectrum completedHilbert) {U : ℝ → Unitary completedHilbert completedHilbert},
      Stone F U → NewtonColourForm c D.generator d →
      let G := broadGate c d (13/4) (15/4)
      let P : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 3)
      (∀ v w, Graph D.generator.operator v w →
        ∃ z, Graph F.operator (G v) z ∧ ‖G w-z‖ ≤ d^32*‖v-P v‖) →
      ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ →
      ∀ {v : completedHilbert.E}, (base c).F.energy.P (newtonColourBand d 2) v = v →
        ‖D.flow t v - U t v‖ ≤ (d^p)⁻¹ * ‖v‖ := by
  have hM : 0 < 2 * (2 + c.hbar⁻¹) := by positivity [c.quantum]
  filter_upwards [eventually_ge_atTop (1 : ℝ), broad_exp_price hM 32 p] with d hd₁ hPrice
  intro s visible first stage K near T C A D F U hU hForm G P hGraph t ht v hv
  have hd : 0 < d := zero_lt_one.trans_le hd₁
  let E : Spectrum completedHilbert := (base c).F.energy
  let I := newtonColourBand d 2
  let τ := 2 * Real.exp (-d/2000)
  have hI : MeasurableSet I := measurableSet_Icc
  have hP : MeasurableSet (newtonColourBand d 3) := measurableSet_Icc
  have hNorm : ‖G‖ ≤ 1 :=
    (broad_gate c (α := 13/4) (β := 15/4) hd (by norm_num) (by norm_num) (by norm_num)).1
  have hContract (u : completedHilbert.E) : ‖G u‖ ≤ ‖u‖ := by
    simpa only [one_mul] using G.le_of_opNorm_le hNorm u
  have hOnGraph (u w : completedHilbert.E) (hu : E.P I u = u)
      (hw : Graph D.generator.operator u w) : ‖D.flow t u - U t u‖ ≤ (d^p)⁻¹ * ‖u‖ := by
    have hBand : P u = u := by
      have hFix := outer_projection_of_subset E (I := I) (J := newtonColourBand d 3)
        hI hP (newton_colour_mono hd (by norm_num : (2 : ℝ) ≤ 3)) u
      exact (congrArg P hu.symm).trans (hFix.trans hu)
    have hGu : G u = u := broad_gate_band c hd u hBand
    have hTail {r : ℝ} (hr : |r| ≤ c.hbar⁻¹) : ‖D.flow r u - P (D.flow r u)‖ ≤ τ * ‖u‖ := by
      have h := broad_interval_tail D hd (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
        hForm hr hu
      simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using h
    have hGateError : ‖D.flow t u - G (D.flow t u)‖ ≤ 2 * (τ * ‖u‖) := by
      let y := D.flow t u
      have hGP : G (P y) = P y := broad_gate_band c hd (P y)
        (outer_projection_of_subset E hP hP Subset.rfl y)
      have hResidual : y - G y = (y - P y) - G (y - P y) := by
        rw [map_sub, hGP]
        abel
      change ‖y - G y‖ ≤ _
      rw [hResidual]
      calc
        _ ≤ ‖y - P y‖ + ‖G (y - P y)‖ := norm_sub_le _ _
        _ ≤ τ * ‖u‖ + τ * ‖u‖ := add_le_add (hTail ht) ((hContract _).trans (hTail ht))
        _ = _ := by ring
    have hIntertwine : ‖G (D.flow t u) - U t u‖ ≤ |t| * (d^32 * (τ * ‖u‖)) := by
      have h' := broad_gate_stone F D.generator hU D.stone G hw t
        (M := d^32 * (τ * ‖u‖)) (fun r hr => by
          have hTime : |t*r| ≤ c.hbar⁻¹ := by
            rw [abs_mul, abs_of_nonneg hr.1]
            exact (mul_le_of_le_one_right (abs_nonneg _) hr.2).trans ht
          obtain ⟨z, hz, hBound⟩ := hGraph _ _
            (orbit_graph D.stone (response_stone_group D.stone) hw (t*r)).2
          exact ⟨z, hz, hBound.trans (mul_le_mul_of_nonneg_left (hTail hTime) (by positivity))⟩)
      simpa only [hGu] using h'
    have hSize : 2 + |t| * d^32 ≤ (2 + c.hbar⁻¹) * d^32 := by
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hd₁))
        (mul_le_mul_of_nonneg_right ht (by positivity))
    calc
      ‖D.flow t u - U t u‖ ≤ ‖D.flow t u - G (D.flow t u)‖ + ‖G (D.flow t u) - U t u‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * (τ * ‖u‖) + |t| * (d^32 * (τ * ‖u‖)) := add_le_add hGateError hIntertwine
      _ = (2 + |t| * d^32) * (τ * ‖u‖) := by ring
      _ ≤ ((2 + c.hbar⁻¹) * d^32) * (τ * ‖u‖) :=
        mul_le_mul_of_nonneg_right hSize (by positivity)
      _ = (2 * (2 + c.hbar⁻¹) * d^32 * Real.exp (-d/2000)) * ‖u‖ := by dsimp only [τ]; ring
      _ ≤ (d^p)⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_right hPrice (norm_nonneg u)
  let x (n : ℕ) := E.P (Iic (n : ℝ)) ((base c).F.number.P (Iic (n : ℝ)) v)
  let u (n : ℕ) := E.P I (x n)
  have hu : Tendsto u atTop (𝓝 v) := by
    have h := ((E.P I).continuous.tendsto v).comp (collisionCore_project_tendsto (base c) v)
    change Tendsto u atTop (𝓝 (E.P I v)) at h
    rwa [show E.P I v = v from hv] at h
  have hLeft : Tendsto (fun n => ‖D.flow t (u n) - U t (u n)‖) atTop
      (𝓝 ‖D.flow t v - U t v‖) :=
    ((((D.flow t).continuous.tendsto v).comp hu).sub (((U t).continuous.tendsto v).comp hu)).norm
  refine le_of_tendsto_of_tendsto hLeft (hu.norm.const_mul _) (Eventually.of_forall fun n => ?_)
  obtain ⟨m, _, _, hxCount⟩ := collisionCore_project_mem (base c) n (n : ℝ) v
  have huCount : finiteCount (base c) m (u n) := outer_energy_project_finiteCount hI hxCount
  have huEnergy : boundedEnergy (base c) (d + 2*(d/1000)) (u n) :=
    outer_projection_of_subset E hI measurableSet_Iic Icc_subset_Iic_self (x n)
  obtain ⟨w, hw, _⟩ := D.step m (u n) ⟨m, _, huEnergy, huCount⟩ huCount
  exact hOnGraph (u n) w (outer_projection_of_subset E hI hI Subset.rfl (x n)) hw

end QG.Scalar.Dynamics.Radiation
