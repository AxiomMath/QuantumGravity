import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryLimits
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionEnds
import QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents
import Mathlib.MeasureTheory.Integral.Layercake

/-! An affine energy band bound gives a uniform bound on each positive energy
power graph. This upgrades the two strong fitted limits to graph limits. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral Canonical.RadialGroup

open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
open private jointEvent_compl from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents
open private translates_of_strong_and_graphBounds from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionEnds

variable {c : Constants} {x : Realized c}

private theorem spectralLaw_apply {H : Hilbert} (A : Spectrum H) (v : H.E)
    {s : Set ℝ} (hs : MeasurableSet s) :
    A.law v s = ENNReal.ofReal (‖A.P s v‖ ^ 2) := by
  let := A.finite v
  rw [← A.mass v s hs, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem energyTail_le_of_boundedEnergy (U : Unitary x.H x.H) {C : ℝ}
    (hU : ∀ D ≥ (0 : ℝ), ∀ v,
      boundedEnergy x D v → boundedEnergy x (C * (1 + D)) (U v))
    {D : ℝ} (hD : 0 ≤ D) (v : x.H.E) :
    x.F.energy.law (U v) (Ioi (C * (1 + D))) ≤ x.F.energy.law v (Ioi D) := by
  let A := x.F.energy
  let s := C * (1 + D)
  have hP : boundedEnergy x D (A.P (Iic D) v) := by
    change (A.P (Iic D) * A.P (Iic D)) v = A.P (Iic D) v
    rw [← A.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hlow : A.P (Iic s) (U (A.P (Iic D) v)) = U (A.P (Iic D) v) := hU D hD _ hP
  have hcomp (d : ℝ) (w : x.H.E) : A.P (Ioi d) w = w - A.P (Iic d) w := by
    rw [← compl_Iic, jointEvent_compl A measurableSet_Iic, sub_apply, one_apply_eq_self]
  have htail : A.P (Ioi s) (U v) = A.P (Ioi s) (U (A.P (Ioi D) v)) := by
    rw [hcomp D v, map_sub, map_sub, hcomp s (U (A.P (Iic D) v)), hlow, sub_self, sub_zero]
  change A.law (U v) (Ioi s) ≤ A.law v (Ioi D)
  calc
    _ = A.law (U (A.P (Ioi D) v)) (Ioi s) := by
      rw [spectralLaw_apply A _ measurableSet_Ioi,
        spectralLaw_apply A _ measurableSet_Ioi, htail]
    _ ≤ A.law (U (A.P (Ioi D) v)) univ := measure_mono (subset_univ _)
    _ = A.law v (Ioi D) := by
      rw [spectralLaw_apply A _ MeasurableSet.univ, A.unit, one_apply_eq_self,
        U.norm_map, spectralLaw_apply A _ measurableSet_Ioi]

private theorem shiftedEnergyTail_le (U : Unitary x.H x.H) {C : ℝ} (hC : 1 ≤ C)
    (hU : ∀ D ≥ (0 : ℝ), ∀ v,
      boundedEnergy x D v → boundedEnergy x (C * (1 + D)) (U v))
    (v : x.H.E) (y : ℝ) :
    x.F.energy.law (U v) {e | y < 1 + e} ≤
      x.F.energy.law v {e | y < (1 + C) * (1 + e)} := by
  let A := x.F.energy
  let D := y / (1 + C) - 1
  have hK : 0 < 1 + C := by linarith
  have hy : (1 + C) * (1 + D) = y := by
    rw [show 1 + D = y / (1 + C) by dsimp [D]; ring, mul_div_cancel₀ _ hK.ne']
  have hout : {e : ℝ | y < 1 + e} = Ioi (y - 1) := by
    ext e
    change (y < 1 + e) ↔ y - 1 < e
    constructor <;> intro h <;> linarith
  have hin : {e : ℝ | y < (1 + C) * (1 + e)} = Ioi D := by
    ext e
    change (y < (1 + C) * (1 + e)) ↔ D < e
    rw [← hy, mul_lt_mul_iff_right₀ hK]
    constructor <;> intro h <;> linarith
  rw [hout, hin]
  by_cases hD : 0 ≤ D
  · have hle : C * (1 + D) ≤ y - 1 := by linarith [hy]
    exact (measure_mono (Ioi_subset_Ioi hle)).trans
      (energyTail_le_of_boundedEnergy U hU hD v)
  · have hfull : A.law v (Ioi D) = A.law v univ := by
      apply measure_congr
      filter_upwards [positiveAE (fockEnergy_nonnegative x.F) v] with e he
      exact eq_true ((lt_of_not_ge hD).trans_le he)
    have hmass : A.law (U v) univ = A.law v univ := by
      simp only [spectralLaw_apply A _ MeasurableSet.univ, A.unit, one_apply_eq_self, U.norm_map]
    exact (measure_mono (subset_univ _)).trans_eq (hmass.trans hfull.symm)

private theorem measure_rpow_superlevel {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : 0 ≤ᵐ[μ] f) {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    μ {e | t < f e ^ q} = μ {e | t ^ q⁻¹ < f e} := by
  apply measure_congr
  filter_upwards [hf] with e he
  apply propext
  calc
    (t < f e ^ q) ↔ (t ^ q⁻¹) ^ q < f e ^ q := by rw [Real.rpow_inv_rpow ht.le hq.ne']
    _ ↔ t ^ q⁻¹ < f e := Real.rpow_lt_rpow_iff (Real.rpow_nonneg ht.le _) he hq

/-- The affine support law preserves each positive energy power domain.
The bound at order `p` is `(1+C)^p` times the input power norm. -/
theorem graphBound_of_boundedEnergy (U : Unitary x.H x.H) {C : ℝ} (hC : 1 ≤ C)
    (hU : ∀ D ≥ (0 : ℝ), ∀ v,
      boundedEnergy x D v → boundedEnergy x (C * (1 + D)) (U v))
    (p : ℝ) (hp : 0 < p) {v w : x.H.E} (hw : Graph (x.F.energy.power p) v w) :
    x.F.energy.graphBound p (U v) ((1 + C) ^ p * ‖w‖) := by
  let A := x.F.energy
  let K := 1 + C
  let q := 2 * p
  have hK : 0 ≤ K := by dsimp [K]; linarith
  have hq : 0 < q := by dsimp [q]; positivity
  have hA : A.nonnegative := fockEnergy_nonnegative x.F
  let f (e : ℝ) : ℝ := (1 + e) ^ q
  let g (e : ℝ) : ℝ := (K * (1 + e)) ^ q
  have hf (u : x.H.E) : 0 ≤ᵐ[A.law u] fun e : ℝ => 1 + e :=
    (positiveAE hA u).mono fun e he => by positivity
  have hg : 0 ≤ᵐ[A.law v] fun e : ℝ => K * (1 + e) :=
    (hf v).mono fun e he => mul_nonneg hK he
  have hf₀ (u : x.H.E) : 0 ≤ᵐ[A.law u] f :=
    (hf u).mono fun _ he => Real.rpow_nonneg he q
  have hg₀ : 0 ≤ᵐ[A.law v] g := hg.mono fun _ he => Real.rpow_nonneg he q
  have hfm : Measurable f := by unfold f; fun_prop
  have hgm : Measurable g := by unfold g; fun_prop
  have hle : (∫⁻ e, ENNReal.ofReal (f e) ∂A.law (U v)) ≤
      ∫⁻ e, ENNReal.ofReal (g e) ∂A.law v := by
    rw [lintegral_eq_lintegral_meas_lt _ (hf₀ (U v)) hfm.aemeasurable,
      lintegral_eq_lintegral_meas_lt _ hg₀ hgm.aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    dsimp only [f, g]
    rw [measure_rpow_superlevel (hf (U v)) hq ht, measure_rpow_superlevel hg hq ht]
    exact shiftedEnergyTail_le U hC hU v (t ^ q⁻¹)
  have hv : Integrable f (A.law v) := (powerMoment hA p v).mp hw.choose
  have hg_eq : g =ᵐ[A.law v] fun e => K ^ q * f e :=
    (hf v).mono fun _ he => Real.mul_rpow hK he
  have hgi : Integrable g (A.law v) :=
    (hv.const_mul (K ^ q)).congr hg_eq.symm
  have hfi : Integrable f (A.law (U v)) :=
    ⟨hfm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (hf₀ (U v))).mpr
      (hle.trans_lt ((hasFiniteIntegral_iff_ofReal hg₀).mp hgi.2))⟩
  obtain ⟨z, hz⟩ := graphExists.mp ((powerMoment hA p (U v)).mpr hfi)
  refine ⟨z, hz, (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hK p)
    (norm_nonneg _))).mp ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (hf₀ (U v)),
    ← ofReal_integral_eq_lintegral_ofReal hgi hg₀] at hle
  apply ENNReal.toReal_mono (by simp : ENNReal.ofReal (∫ e, g e ∂A.law v) ≠ ∞) at hle
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae (hf₀ (U v))),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hg₀)] at hle
  rw [integral_congr_ae hg_eq, integral_const_mul] at hle
  change (∫ e, (1 + e) ^ (2 * p) ∂A.law (U v)) ≤
    K ^ (2 * p) * (∫ e, (1 + e) ^ (2 * p) ∂A.law v) at hle
  rw [← powerNorm hA hz, ← powerNorm hA hw] at hle
  rw [mul_pow, ← Real.rpow_two (K ^ p), ← Real.rpow_mul hK, mul_comm p 2]
  exact hle

/-- At either end the energy graph bound holds uniformly under free translation. -/
theorem uniformTranslateGraphBound_of_boundedEnergy (U : Unitary x.H x.H) {C : ℝ}
    (hC : 1 ≤ C) (hU : ∀ D ≥ (0 : ℝ), ∀ v,
      boundedEnergy x D v → boundedEnergy x (C * (1 + D)) (U v))
    (out : Bool) : UniformTranslateGraphBound x U out :=
  uniformTranslateGraphBound_of_graphBound U
    (fun p hp => ⟨(1 + C) ^ p, Real.rpow_nonneg (by linarith) p,
      fun _ _ hw => graphBound_of_boundedEnergy U hC hU p hp hw⟩) out

/-- The fitted factor has trivial ends when both directions have affine
energy support bounds. The constants may differ between the directions. -/
theorem FittedUnitarySum.trivialEnds_of_boundedEnergy
    {ι : Type*} {X Z L : ι → Op x.H} {U : Unitary x.H x.H}
    (h : FittedUnitarySum X Z L U)
    (hSum : ∀ v, HasSum (fun i => Z i v) v)
    (hComm : ∀ i t, Commute (Z i) (x.F.free t))
    (hDecay : ∀ i, Canonical.CellFrame.decaysOnFree x ((L i).adjoint - Z i))
    {C C' : ℝ} (hC : 1 ≤ C) (hC' : 1 ≤ C')
    (hU : ∀ D ≥ (0 : ℝ), ∀ v,
      boundedEnergy x D v → boundedEnergy x (C * (1 + D)) (U v))
    (hInv : ∀ D ≥ (0 : ℝ), ∀ v,
      boundedEnergy x D v → boundedEnergy x (C' * (1 + D)) (U.symm v)) :
    trivialEnds x U := by
  intro out
  refine ⟨translates_of_strong_and_graphBounds U out 1 ?_
    (uniformTranslateGraphBound_of_boundedEnergy U hC hU out),
    translates_of_strong_and_graphBounds U.symm out 1 ?_
    (uniformTranslateGraphBound_of_boundedEnergy U.symm hC' hInv out)⟩
  · intro v
    simpa only [one_apply_eq_self] using (h.strong_free_ends hSum hComm hDecay out v).1
  · intro v
    simpa only [one_apply_eq_self] using (h.strong_free_ends hSum hComm hDecay out v).2

end QG.Scalar.Scattering
