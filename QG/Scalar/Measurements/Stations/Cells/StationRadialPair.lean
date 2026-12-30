import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import QG.Scalar.Measurements.Stations.Cells.StationRadialGate

/-! Pairing the gated radial kernel with an integrable source in null coordinates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def stationRadialPair (K : ℝ → ℝ → ℝ → ℝ → ℝ) (h : ℝ × ℝ → ℝ) (u v : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, K u v p.1 p.2 * h p

private theorem stationRadialPair_measurableCross (u v : ℝ) :
    Measurable (fun p : ℝ × ℝ => stationRadialCross u v p.1 p.2) :=
  ((measurable_fst.sub measurable_const).mul (measurable_snd.sub measurable_const)).div
    (measurable_const.mul (measurable_snd.sub measurable_fst))

private theorem stationRadialPair_measurableGate {K : ℝ → ℝ → ℝ → ℝ → ℝ} {u v : ℝ}
    (hK : Measurable (fun p : ℝ × ℝ => K u v p.1 p.2)) :
    Measurable (fun p : ℝ × ℝ => stationRadialGate K u v p.1 p.2) :=
  Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_const measurable_snd))) hK measurable_const

private theorem stationRadialPair_integrableGate {K : ℝ → ℝ → ℝ → ℝ → ℝ} {h : ℝ × ℝ → ℝ}
    (hh : Integrable h) {u v C : ℝ}
    (hK : Measurable (fun p : ℝ × ℝ => stationRadialGate K u v p.1 p.2))
    (hC : 0 ≤ C) (hBound : ∀ p : ℝ × ℝ, u ≤ p.1 ∧ p.1 ≤ v ∧ v ≤ p.2 → |K u v p.1 p.2| ≤ C) :
    Integrable (fun p : ℝ × ℝ => stationRadialGate K u v p.1 p.2 * h p) := by
  apply hh.bdd_mul hK.aestronglyMeasurable
  refine Eventually.of_forall fun p => ?_
  rw [Real.norm_eq_abs, stationRadialGate]
  split
  · exact hBound p ‹_›
  · simpa only [abs_zero] using hC

private theorem stationRadialPair_differentiate {K : ℝ → ℝ × ℝ → ℝ} {G h : ℝ × ℝ → ℝ}
    {s : Set ℝ} {x L : ℝ} (hs : s ∈ 𝓝 x) (hh : Integrable h) (hL : 0 ≤ L)
    (hK : ∀ w, Measurable (K w)) (hG : Measurable G)
    (hInt : Integrable (fun p => K x p * h p))
    (hLip : ∀ p, ∀ w ∈ s, ∀ z ∈ s, |K w p - K z p| ≤ L * |w-z|)
    (hDiff : ∀ᵐ p ∂volume, HasDerivAt (fun w => K w p) (G p) x) :
    HasDerivAt (fun w => ∫ p, K w p * h p) (∫ p, G p * h p) x := by
  refine (hasDerivAt_integral_of_dominated_loc_of_lip
    (bound := fun p => L * ‖h p‖) hs
    (Eventually.of_forall fun w => (hK w).aestronglyMeasurable.mul hh.aestronglyMeasurable)
    hInt (hG.aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
    (hh.norm.const_mul L) (hDiff.mono fun p hp => hp.mul_const (h p))).2
  refine Eventually.of_forall fun p => LipschitzOnWith.of_dist_le_mul fun w hw z hz => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (mul_nonneg hL (norm_nonneg _))]
  change |K w p * h p - K z p * h p| ≤ _
  rw [← sub_mul, abs_mul]
  calc
    _ ≤ (L * |w-z|) * |h p| := mul_le_mul_of_nonneg_right (hLip p w hw z hz) (abs_nonneg _)
    _ = _ := by rw [Real.norm_eq_abs]; ring

/-- The three switching lines have product measure zero. -/
private theorem stationRadialPair_ae_ne (u v : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂volume, u ≠ p.1 ∧ v ≠ p.1 ∧ v ≠ p.2 := by
  have hFst (z : ℝ) : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ z :=
    Measure.quasiMeasurePreserving_fst.ae ((volume : Measure ℝ).ae_ne z)
  have hSnd : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ v :=
    Measure.quasiMeasurePreserving_snd.ae ((volume : Measure ℝ).ae_ne v)
  filter_upwards [hFst u, hFst v, hSnd] with p hu hv₁ hv₂
  exact ⟨Ne.symm hu, Ne.symm hv₁, Ne.symm hv₂⟩

/-- Differentiation of the fixed-plane integrals uses the gated kernel derivatives. -/
theorem stationRadialPair_deriv {P : ℝ → ℝ} {a : ℝ}
    (hP : ContDiff ℝ ∞ P)
    (hODE : ∀ t : ℝ, t*(1-t)*deriv (deriv P) t + (1-2*t)*deriv P t + a*P t = 0)
    {h : ℝ × ℝ → ℝ} (hh : Integrable h) {u v : ℝ} (hu : u < v) :
    Integrable (fun p : ℝ × ℝ => stationRadialGate (stationRadialKernel P) u v p.1 p.2 * h p) ∧
    Integrable (fun p : ℝ × ℝ => stationRadialGate (stationRadialKernelU P) u v p.1 p.2 * h p) ∧
    HasDerivAt (fun w => stationRadialPair (stationRadialDelta P) h w v)
      (stationRadialPair (stationRadialGate (stationRadialKernelU P)) h u v) u ∧
    HasDerivAt (fun w => stationRadialPair (stationRadialGate (stationRadialKernelU P)) h u w)
      (-(a/(v-u)^2) * stationRadialPair (stationRadialGate (stationRadialKernel P)) h u v) v := by
  have hDP : Continuous (deriv P) := hP.continuous_deriv (by simp)
  have hMax : Continuous (fun t => max |P t| |deriv P t|) :=
    hP.continuous.abs.max hDP.abs
  obtain ⟨t, _, ht⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, le_rfl, zero_le_one⟩ hMax.continuousOn
  let C := max |P t| |deriv P t|
  have hC : 0 ≤ C := (abs_nonneg _).trans (le_max_left _ _)
  have hb (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |P x| ≤ C ∧ |deriv P x| ≤ C :=
    ⟨(le_max_left _ _).trans ((isMaxOn_iff.mp ht) x hx),
      (le_max_right _ _).trans ((isMaxOn_iff.mp ht) x hx)⟩
  have hRaw (x y : ℝ) : Measurable (fun p : ℝ × ℝ => stationRadialKernel P x y p.1 p.2) :=
    hP.continuous.measurable.comp (stationRadialPair_measurableCross x y)
  have hGate (x y : ℝ) :
      Measurable (fun p : ℝ × ℝ => stationRadialGate (stationRadialKernel P) x y p.1 p.2) :=
    stationRadialPair_measurableGate (hRaw x y)
  have hGateU (x y : ℝ) :
      Measurable (fun p : ℝ × ℝ => stationRadialGate (stationRadialKernelU P) x y p.1 p.2) := by
    apply stationRadialPair_measurableGate
    exact (hDP.measurable.comp (stationRadialPair_measurableCross x y)).mul
      (((measurable_fst.sub measurable_const).mul (measurable_snd.sub measurable_const)).div
        (measurable_const.mul (measurable_snd.sub measurable_fst)))
  have hDelta (x y : ℝ) : Measurable (fun p : ℝ × ℝ => stationRadialDelta P x y p.1 p.2) :=
    stationRadialPair_measurableGate ((hRaw x y).sub measurable_const)
  have hBnd (p : ℝ × ℝ) (hp : u ≤ p.1 ∧ p.1 ≤ v ∧ v ≤ p.2) :=
    stationRadialKernel_bound hb hu ⟨hp.1, hp.2.1⟩ hp.2.2
  have hInt : Integrable (fun p : ℝ × ℝ => stationRadialGate (stationRadialKernel P) u v p.1 p.2 * h p) :=
    stationRadialPair_integrableGate hh (hGate u v) hC (fun p hp => (hBnd p hp).1)
  have hIntU : Integrable (fun p : ℝ × ℝ =>
      stationRadialGate (stationRadialKernelU P) u v p.1 p.2 * h p) :=
    stationRadialPair_integrableGate hh (hGateU u v) (div_nonneg hC (sub_nonneg.mpr hu.le))
      (fun p hp => (hBnd p hp).2)
  have hIntDelta : Integrable (fun p : ℝ × ℝ => stationRadialDelta P u v p.1 p.2 * h p) :=
    stationRadialPair_integrableGate (K := fun x y U V => stationRadialKernel P x y U V - P 0)
      hh (hDelta u v) (add_nonneg hC (abs_nonneg _))
      (fun p hp => by
        rw [sub_eq_add_neg]
        exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (hBnd p hp).1 le_rfl))
  let δ := (v-u)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hu)
  have hDeriv (p : ℝ × ℝ) (hu₁ : u ≠ p.1) (hv₁ : v ≠ p.1) (hv₂ : v ≠ p.2) :=
    stationRadialGate_deriv hP hODE hu hu₁ hv₁ hv₂
  refine ⟨hInt, hIntU, ?_, ?_⟩
  · apply stationRadialPair_differentiate (s := Iic (v-δ))
      (Iic_mem_nhds (show u < v-δ by dsimp [δ]; linarith only [hu])) hh
      (div_nonneg hC hδ.le) (fun w => hDelta w v) (hGateU u v) hIntDelta
    · intro p w hw z hz
      have hwδ : δ ≤ v-w := by have hw' : w ≤ v-δ := hw; linarith only [hw']
      have hzδ : δ ≤ v-z := by have hz' : z ≤ v-δ := hz; linarith only [hz']
      exact (stationRadialGate_lipschitz hP hODE hb hδ z v w p.1 p.2 hzδ).1 hwδ
    · filter_upwards [stationRadialPair_ae_ne u v] with p hp
      exact (hDeriv p hp.1 hp.2.1 hp.2.2).1
  · have hSecond := stationRadialPair_differentiate
      (K := fun w p => stationRadialGate (stationRadialKernelU P) u w p.1 p.2)
      (G := fun p => -(a/(v-u)^2) * stationRadialGate (stationRadialKernel P) u v p.1 p.2)
      (s := Ici (u+δ)) (Ici_mem_nhds (show u+δ < v by dsimp [δ]; linarith only [hu])) hh
      (div_nonneg (mul_nonneg (abs_nonneg a) hC) (sq_nonneg δ)) (hGateU u)
      (measurable_const.mul (hGate u v)) hIntU
      (fun p w hw z hz => by
        have hwδ : δ ≤ w-u := by have hw' : u+δ ≤ w := hw; linarith only [hw']
        have hzδ : δ ≤ z-u := by have hz' : u+δ ≤ z := hz; linarith only [hz']
        exact (stationRadialGate_lipschitz hP hODE hb hδ u z w p.1 p.2 hzδ).2 hwδ)
      (by
        filter_upwards [stationRadialPair_ae_ne u v] with p hp
        exact (hDeriv p hp.1 hp.2.1 hp.2.2).2)
    simpa only [stationRadialPair, mul_assoc, integral_const_mul] using hSecond

end QG.Scalar.Measurements.Stations
