import QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
import QG.Scalar.Scattering.LowerClock.LowerClockSlotLimit
import QG.Scalar.Scattering.Collision.Generators.OrdinaryBalancedSchur

/-! Uncut operators and free limits for bounded two-to-two kernels. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set ContinuousLinearMap
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical Recognition

set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c}

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private LowerClockCartesian lowerClock_cartesianMeasure from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private LowerClockSlotBound lowerClock_slotTerm lowerClock_slotMeasure lowerClock_slotLeft lowerClock_slotRight
  lowerClock_slot_coords_quasi lowerClock_slotForm lowerClock_slotForm_apply lowerClock_slotBound_of_absolute
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_slotBound_compensated from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private invariant_cartesian_of_massShell from QG.Scalar.Scattering.Delay.ActiveRadialPairing
open private lowerClock_rawColumn lowerClock_conjugateColumn from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_rawColumn_ae lowerClock_pvColumn_ae
  from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
open private lowerClock_slotPair lowerClock_slotPair_inner lowerClock_slotGenerator
  lowerClock_pullback lowerClock_slotGenerator_free_tendsto
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotLimit
open private rieszBoundedForm_inner from QG.Scalar.Scattering.Delay.DelayStarGenerator
open Canonical.LogMass

private theorem conversion_slotForm_entry (p : Packets x) {m l n : ℕ}
    (K : KernelRS (2+m) (2+l)) (F : Shell n → Sector (2+m))
    (G : Shell n → Sector (2+l))
    (U : Spins (2+m) → LowerClockCartesianL2 m n) (V : Spins (2+l) → LowerClockCartesianL2 l n)
    (L : Spins (2+m) → Spins (2+l) → ℝ)
    (hK : ∀ i j, LowerClockSlotBound p K n i j (L i j))
    (hU : ∀ i, U i =ᵐ[lowerClock_cartesianMeasure m n] fun z => cartesian c (F z.1) z.2 i)
    (hV : ∀ j, V j =ᵐ[lowerClock_cartesianMeasure l n] fun z => cartesian c (G z.1) z.2 j) :
    Integrable (fun z => contraction K (F z.1) (G z.1) z.2)
      (lowerClock_slotMeasure p m l n) ∧
    (∑ i, ∑ j, lowerClock_slotForm p K n i j (hK i j) (U i) (V j)) =
      ∫ k, RadialForms.entry p K (F k) (G k) := by
  let μ := lowerClock_slotMeasure p m l n
  let q (i : Spins (2+m)) (j : Spins (2+l)) :=
    lowerClock_slotTerm c K i j (U i) (V j)
  have hq (i j) : Integrable (q i j) μ := (hK i j (U i) (V j)).1
  have hsum : Integrable (fun z => ∑ i, ∑ j, q i j z) μ :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hq i j))
  have hμ := p.coarea (2+m) (2+l) (by omega) (by omega)
  let := conservation_sigmaFinite hμ
  have hc := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Shell n)))
    (ν := p.measure (2+m) (2+l))).ae hμ.1
  obtain ⟨hL, hR⟩ := lowerClock_slot_coords_quasi p m l n
  have he : (fun z => ∑ i, ∑ j, q i j z) =ᵐ[μ]
      fun z => contraction K (F z.1) (G z.1) z.2 := by
    filter_upwards [hc, ae_all_iff.mpr (fun i => hL.ae (hU i)),
      ae_all_iff.mpr (fun j => hR.ae (hV j))] with z hz hu hv
    unfold contraction
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hleft := congrFun (invariant_cartesian_of_massShell (c := c) (F z.1) hz.1) i
    have hright := congrFun (invariant_cartesian_of_massShell (c := c) (G z.1) hz.2.1) j
    dsimp only [q, lowerClock_slotTerm]
    rw [hu i, hv j]
    unfold invariant at hleft hright
    unfold lowerClock_slotLeft lowerClock_slotRight
    rw [hleft, hright]
  refine ⟨hsum.congr he, ?_⟩
  simp only [lowerClock_slotForm_apply]
  change (∑ i, ∑ j, ∫ z, q i j z ∂μ) = _
  simp_rw [← integral_finsetSum _ (fun j _ => hq _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hq i j)),
    integral_congr_ae he]
  exact integral_prod _ (hsum.congr he)

private def conversionRestMass : ℝ := (occupationRestMeasure 0 univ).toReal

private theorem conversion_slotBound (p : Packets x) (K : KernelRS 2 2) (n : ℕ)
    (hK : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j))
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ u v i j, total u = total v → ‖K u v i j‖ ≤ B) (i j : Spins 2) :
    LowerClockSlotBound p (m := 0) (l := 0) K n i j (B * conversionRestMass) := by
  have hm := activeWeightedMarginals_of_balanced_pointwise p 0 0 K i j (hK i j) hB
    (fun u v huv => by simpa only [Nat.add_zero, pow_zero, mul_one] using hb u v i j huv)
  have htop : ENNReal.ofReal B * occupationRestMeasure 0 univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have h := lowerClock_slotBound_compensated (m := 0) (l := 0) (n := n) p K i j (hK i j) (ordinaryMassBalance 0 0)
    (measurable_ordinaryMassBalance 0 0) (positive_ordinaryMassBalance 0 0) htop htop hm
  have hs : Real.sqrt (ENNReal.ofReal B * occupationRestMeasure 0 univ).toReal *
      Real.sqrt (ENNReal.ofReal B * occupationRestMeasure 0 univ).toReal =
        B * conversionRestMass := by
    rw [← pow_two, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hB]
    rfl
  rw [hs] at h
  exact lowerClock_slotBound_of_absolute p (m := 0) (l := 0) K n i j h

private theorem conversion_slotGenerator_inner (p : Packets x) (K : KernelRS 2 2)
    (ϑ : Cutoff) (w : ℝ) {n : ℕ}
    (a : Spins n) (i j : Spins 2) {D : ℝ}
    (h : LowerClockSlotBound p (m := 0) (l := 0) K n i j D) (u v : x.H.E) :
    ⟪v, lowerClock_slotGenerator p (m := 0) (l := 0) K ϑ w a i j h u⟫_ℂ =
      (lowerClock_slotForm p (m := 0) (l := 0) K n i j h (lowerClock_rawColumn ϑ 0 n a i u)
        (lowerClock_conjugateColumn ϑ w 0 n a j 0 v) -
       lowerClock_slotForm p (m := 0) (l := 0) K n i j h (lowerClock_conjugateColumn ϑ w 0 n a i 0 u)
        (lowerClock_rawColumn ϑ 0 n a j v)) / 4 := by
  rw [lowerClock_slotGenerator, rieszBoundedForm_inner]
  simp only [lowerClock_pullback, _root_.smul_apply, _root_.sub_apply, comp_apply, compSL_apply,
    flip_apply, smul_eq_mul]
  ring

private def conversion_activeOp (p : Packets x) (K : KernelRS 2 2) (ϑ : Cutoff) (w : ℝ) (n : ℕ)
    {D : ℝ} (h : ∀ i j, LowerClockSlotBound p (m := 0) (l := 0) K n i j D) : Op x.H :=
  (RadialForms.coefficient 2 2 n : ℂ) • ∑ a : Spins n, ∑ i, ∑ j,
    lowerClock_slotGenerator p (m := 0) (l := 0) K ϑ w a i j (h i j)

private def conversion_entryOp (p : Packets x) (K : KernelRS 2 2) (ϑ : Cutoff) (n : ℕ)
    {D : ℝ} (h : ∀ i j, LowerClockSlotBound p (m := 0) (l := 0) K n i j D) : Op x.H :=
  (RadialForms.coefficient 2 2 n : ℂ) • ∑ a : Spins n, ∑ i, ∑ j,
    lowerClock_slotPair p (m := 0) (l := 0) K ϑ a i j (h i j)

private theorem conversion_activeOp_inner (p : Packets x) (K : KernelRS 2 2)
    (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w)) (n : ℕ) {D : ℝ}
    (h : ∀ i j, LowerClockSlotBound p (m := 0) (l := 0) K n i j D) (u v : x.H.E) :
    ⟪v, conversion_activeOp p K ϑ w n h u⟫_ℂ =
      RadialForms.lifted x (RadialForms.active p ϑ (some w) K) n u v := by
  simp only [conversion_activeOp, RadialForms.lifted, _root_.smul_apply, inner_smul_right,
    _root_.sum_apply, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [conversion_slotGenerator_inner p K ϑ w, ← Finset.sum_div, Finset.sum_sub_distrib,
    RadialForms.active]
  have hL := conversion_slotForm_entry p (m := 0) (l := 0) K
    (fun k => spectator x u k a) (fun k => transform ϑ (some w) (spectator x v k a))
    (fun i => lowerClock_rawColumn ϑ 0 n a i u)
    (fun j => lowerClock_conjugateColumn ϑ w 0 n a j 0 v) (fun _ _ => D) h
      (fun i => lowerClock_rawColumn_ae ϑ 0 n a i u)
      (fun j => lowerClock_pvColumn_ae ϑ hw 0 n a j v)
  have hR := conversion_slotForm_entry p (m := 0) (l := 0) K
    (fun k => transform ϑ (some w) (spectator x u k a)) (fun k => spectator x v k a)
    (fun i => lowerClock_conjugateColumn ϑ w 0 n a i 0 u)
    (fun j => lowerClock_rawColumn ϑ 0 n a j v) (fun _ _ => D) h
      (fun i => lowerClock_pvColumn_ae ϑ hw 0 n a i u)
      (fun j => lowerClock_rawColumn_ae ϑ 0 n a j v)
  let := conservation_sigmaFinite (p.coarea 2 2 le_rfl le_rfl)
  rw [hL.2, hR.2, integral_div]
  simp only [RadialForms.entry]
  rw [integral_sub hL.1.integral_prod_left hR.1.integral_prod_left]

private theorem conversion_entryOp_inner (p : Packets x) (K : KernelRS 2 2) (ϑ : Cutoff) (n : ℕ)
    {D : ℝ} (h : ∀ i j, LowerClockSlotBound p (m := 0) (l := 0) K n i j D) (u v : x.H.E) :
    ⟪v, conversion_entryOp p K ϑ n h u⟫_ℂ =
      RadialForms.lifted x (RadialForms.entry p K) n u v := by
  simp only [conversion_entryOp, RadialForms.lifted, _root_.smul_apply, inner_smul_right,
    _root_.sum_apply, inner_sum, lowerClock_slotPair_inner]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (conversion_slotForm_entry p (m := 0) (l := 0) K _ _
    (fun i => lowerClock_rawColumn ϑ 0 n a i u) (fun j => lowerClock_rawColumn ϑ 0 n a j v)
    (fun _ _ => D) h
    (fun i => lowerClock_rawColumn_ae ϑ 0 n a i u)
    (fun j => lowerClock_rawColumn_ae ϑ 0 n a j v)).2

private theorem conversion_activeOp_tendsto (p : Packets x) (K : KernelRS 2 2)
    (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w)) (n : ℕ) {D : ℝ}
    (h : ∀ i j, LowerClockSlotBound p (m := 0) (l := 0) K n i j D) (out : Bool) (u : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x (conversion_activeOp p K ϑ w n h) t u) (times out)
      (𝓝 ((if out then -Complex.I / 2 else Complex.I / 2) • conversion_entryOp p K ϑ n h u)) := by
  let γ : ℂ := RadialForms.coefficient 2 2 n
  let X a i j := lowerClock_slotGenerator p (m := 0) (l := 0) K ϑ w a i j (h i j)
  have he (t : ℝ) :
      delayFreeConjugate x (conversion_activeOp p K ϑ w n h) t u =
        γ • ∑ a, ∑ i, ∑ j, delayFreeConjugate x (X a i j) t u := by
    simp only [conversion_activeOp, X, γ, delayFreeConjugate_apply,
      _root_.smul_apply, _root_.sum_apply, _root_.map_sum, map_smul]
  simp only [he]
  have ht := tendsto_finsetSum Finset.univ (fun a _ =>
    tendsto_finsetSum Finset.univ (fun i _ =>
      tendsto_finsetSum Finset.univ (fun j _ =>
        lowerClock_slotGenerator_free_tendsto p (m := 0) (l := 0) K ϑ hw a i j (h i j) out u)))
  simpa only [X, conversion_entryOp, _root_.smul_apply, _root_.sum_apply,
    ← Finset.smul_sum, smul_comm γ] using ht.const_smul γ

end QG.Scalar.Scattering
