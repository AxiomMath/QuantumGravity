import QG.Scalar.Fields.Newton.Profiles.NewtonBandScaling
import QG.Scalar.Fields.Newton.Profiles.NewtonColourCharge
import QG.Scalar.Fields.Transfers.MovingAdditiveCenter
import QG.Scalar.Integration.Calibration.WeightedAnnihilationParseval
import QG.Spectral.Transport

/-! The capped Newton charge and its first centered graph in comoving coordinates. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open private moving_additive_normalized_action from QG.Scalar.Fields.Transfers.MovingAdditiveCenter
open private weightAmp_of_bound from QG.Scalar.Integration.Calibration.WeightedAnnihilationParseval

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The comoving one-particle charge before division by the square of the scale. -/
def newtonChargeWeight (c : Constants) (L B t : ℝ) (k : Space3) : ℝ :=
  if frequency c k ≤ L * (Real.sqrt B)⁻¹ then min (frequency c k ^ 2) ((L*t)^2) else 0

theorem newtonChargeWeight_measurable (c : Constants) (L B t : ℝ) :
    Measurable (newtonChargeWeight c L B t) := by
  have h : Measurable (frequency c) := measurable_const.mul measurable_norm
  exact ((h.pow_const 2).min measurable_const).ite
    (measurableSet_le h measurable_const) measurable_const

theorem newtonChargeWeight_le_square (c : Constants) (L B t : ℝ) (k : Space3) :
    newtonChargeWeight c L B t k ≤ frequency c k ^ 2 := by
  unfold newtonChargeWeight
  split
  · exact min_le_left _ _
  · exact sq_nonneg _

private theorem newtonChargeWeight_abs_le_cap (c : Constants) (L B t : ℝ) (k : Space3) :
    |newtonChargeWeight c L B t k| ≤ (L*t)^2 := by
  unfold newtonChargeWeight
  split
  · rw [abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
    exact min_le_right _ _
  · rw [abs_zero]
    exact sq_nonneg _

/-- The additive charge measured before the Fock dilation. -/
def newtonChargeComoving (c : Constants) (L B t : ℝ) : ShellObservable ℝ :=
  sharpAdditiveObservable (newtonChargeWeight c L B t) (newtonChargeWeight_measurable c L B t)

private theorem newtonChargeWeight_dilate (c : Constants) {L : ℝ} (hL : 0 < L)
    (B t : ℝ) (k : Space3) :
    newtonChargeWeight c L B t (L • k) =
      L^2 * (if frequency c k ≤ (Real.sqrt B)⁻¹ then min (frequency c k ^ 2) (t^2) else 0) := by
  have hFreq : frequency c (L • k) = L * frequency c k := by
    unfold frequency
    rw [norm_smul, Real.norm_of_nonneg hL.le]
    ring
  simp only [newtonChargeWeight, hFreq, mul_le_mul_iff_right₀ hL]
  split
  · rw [mul_pow, mul_pow, mul_min_of_nonneg _ _ (sq_nonneg L)]
  · rw [mul_zero]

private theorem newton_charge_scaling_transport {H : Hilbert} (S : Sectors H)
    (c : Constants) {L : ℝ} (hL : 0 < L) (B t : ℝ) :
    Transported
      (marginal ((newtonChargeComoving c L B t).spectral S)
        (measurable_id.div_const (L^2))).spectral
      ((newtonColourCharge c B t).spectral S) (S.scaling L) := by
  apply transportMarginal
  intro D hD v
  let q (r : ℝ) := r / L^2
  let w := newtonChargeWeight c L B t
  let hw := newtonChargeWeight_measurable c L B t
  let C := sharpAdditiveObservable (fun k => w (L • k)) (hw.comp (measurable_const_smul L))
  let P := newtonColourCharge c B t
  let u := S.scaling L v
  have hq : Measurable q := measurable_id.div_const _
  have hPre : MeasurableSet (q ⁻¹' D) := hq hD
  have hValue (n : ℕ) (k : Shell n) : C.value n k / L^2 = P.value n k := by
    change (∑ i, newtonChargeWeight c L B t (L • k i)) / L^2 = P.value n k
    simp_rw [newtonChargeWeight_dilate c hL B t]
    rw [← Finset.mul_sum, mul_div_cancel_left₀ _ (pow_ne_zero 2 hL.ne')]
    rfl
  have hProject : (C.spectral S).P (q ⁻¹' D) u = (P.spectral S).P D u := by
    apply S.ext
    intro n
    filter_upwards [C.spectral_event S _ hPre n u, P.spectral_event S D hD n u] with k hC hP
    have hMem : C.value n k ∈ q ⁻¹' D ↔ P.value n k ∈ D := by
      change C.value n k / L^2 ∈ D ↔ P.value n k ∈ D
      rw [hValue]
    rw [hC, hP, hMem]
  exact (newton_band_scaling S hw hL hPre v).symm.trans hProject

/-- The physical charge law after scaling is the comoving law pushed forward by
division by the square of the scale. -/
theorem newton_charge_scaling_law {H : Hilbert} (S : Sectors H)
    (c : Constants) {L : ℝ} (hL : 0 < L) (B t : ℝ) (v : H.E) :
    ((newtonColourCharge c B t).spectral S).law (S.scaling L v) =
      (((newtonChargeComoving c L B t).spectral S).law v).map (fun q => q / L^2) :=
  transportLaw (newton_charge_scaling_transport S c hL B t) v

/-- The measurable multiplier has the same maximal graph after transporting
both vectors and dividing the spectral argument by the square of the scale. -/
theorem newton_charge_scaling_graph {H : Hilbert} (S : Sectors H)
    (c : Constants) {L : ℝ} (hL : 0 < L) (B t : ℝ) {g : ℝ → ℂ} (hg : Measurable g)
    (v y : H.E) :
    Graph (((newtonChargeComoving c L B t).spectral S).mult (fun q => g (q / L^2))) v y ↔
      Graph (((newtonColourCharge c B t).spectral S).mult g) (S.scaling L v) (S.scaling L y) :=
  (marginalGraph _ (measurable_id.div_const (L^2)) hg v y).symm.trans
    (transportGraph (newton_charge_scaling_transport S c hL B t) hg v y)

/-- The first centered physical charge graph on the displaced and scaled input.
The additive and linear Stone outputs carry the inverse-square and inverse
dilation factors, respectively. -/
theorem newton_charge_centered_graph {H : Hilbert} (S : Sectors H)
    (c : Constants) {L : ℝ} (hL : 0 < L) (B t : ℝ) {f : Amp} (hf : Amplitude f)
    (hfW : ∀ j, Amplitude (weightAmp (labelWeight j) f)) {X : Spectrum H}
    (hX : Stone X (fun s => S.displacement
      (s • (Complex.I • weightAmp (newtonChargeWeight c L B t) f))))
    {v z e l : H.E} (hz : Graph ((S.fock c.hbar).energy.power 1) v z)
    (he : Graph (Spectrum.operator ((newtonChargeComoving c L B t).spectral S)) v e)
    (hl : Graph X.operator v l) :
    let a := (pairAmp f (weightAmp (newtonChargeWeight c L B t) f)).re
    let U (x : H.E) := S.scaling L (S.displacement (L • f) x)
    Graph (((newtonColourCharge c B t).spectral S).mult (fun q => ((q - a : ℝ) : ℂ)))
      (U v) (U ((L⁻¹)^2 • e + L⁻¹ • l)) := by
  let hw := newtonChargeWeight_measurable c L B t
  let hCap := newtonChargeWeight_abs_le_cap c L B t
  let a := (pairAmp f (weightAmp (newtonChargeWeight c L B t) f)).re
  have hWeight := weightAmp_of_bound hf hw (sq_nonneg (L*t)) hCap
  have hWeight₁ := weightAmp_of_bound (hfW 1) hw (sq_nonneg (L*t)) hCap
  have h := moving_additive_normalized_action S c.quantum hw hf (hfW 1) hWeight
    hWeight₁ (β := 1) hX (inv_pos.mpr hL) hz he hl
  have hBorel : Measurable (fun q : ℝ => ((q - a : ℝ) : ℂ)) :=
    (measurable_id.sub_const a).complex_ofReal
  apply (newton_charge_scaling_graph S c hL B t hBorel _ _).mp
  simpa only [newtonChargeComoving, a, one_mul, inv_inv, one_smul, ← inv_pow, div_eq_inv_mul] using h

end QG.Scalar.Fields
