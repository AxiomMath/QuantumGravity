import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledProfiles
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Verify the square-integrability of the exact scattering outside profiles. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set Metric
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Recognition FittedCartesianSymmetry
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open private shiftChart shiftChart_preserving from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledProfiles

variable {c : Constants} {j : ℕ} (B : Assignment j) {L : ℝ} (e : {e // e ∈ terms c B})

local notation "o" => Fintype.card (TrialNegativeSlots (Prod.fst (Subtype.val e)))
local notation "i" => Fintype.card (TrialPositiveSlots (Prod.fst (Subtype.val e)))

private theorem stageLegSet_finite (n : ℕ) :
    (volume : Measure (Shell n)) (trialLegSet (unitBand j) n) < ⊤ := by
  refine (measure_mono (t := Metric.closedBall 0 (width j)) ?_).trans_lt
    (isCompact_closedBall (0 : Shell n) (width j)).measure_lt_top
  intro k hk
  apply mem_closedBall_zero_iff.mpr
  have hn : 0 ≤ width j := (width_pos j).le
  exact (pi_norm_le_iff_of_nonneg hn).mpr (fun t => (hk t).2.le)

private theorem memLp_attach_finiteCut {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure S} {ν : Measure T} [SFinite μ] [SFinite ν] {f : S → ℂ} {D : Set T}
    (hD : MeasurableSet D) (hDf : ν D < ⊤) (hf : MemLp f 2 μ) :
    MemLp (fun z : S × T => if z.2 ∈ D then f z.1 else 0) 2 (μ.prod ν) := by
  let : IsFiniteMeasure (ν.restrict D) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hlp := hf.comp_fst (ν.restrict D)
  have hset : MeasurableSet ((univ : Set S) ×ˢ D) := MeasurableSet.univ.prod hD
  have hIndicator : MemLp (((univ : Set S) ×ˢ D).indicator fun z : S × T => f z.1)
      2 (μ.prod ν) := by
    apply (memLp_indicator_iff_restrict hset.nullMeasurableSet).2
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    exact hlp
  refine hIndicator.ae_eq (ae_of_all _ fun z => ?_)
  change ((univ : Set S) ×ˢ D).indicator (fun z : S × T => f z.1) z =
    if z.2 ∈ D then f z.1 else 0
  by_cases hz : z.2 ∈ D
  · have hz' : z ∈ (univ : Set S) ×ˢ D := ⟨mem_univ _,hz⟩
    rw [indicator_of_mem hz', ite_eq_left hz]
  · rw [indicator_of_notMem (fun h => hz h.2), ite_eq_right hz]

private theorem einsteinOutsideWeight_measurable (c : Constants) (a : Index j) :
    Measurable (fun k => (einsteinOutsideWeight c a k : ℂ)) := by
  apply Complex.continuous_ofReal.measurable.comp
  unfold einsteinOutsideWeight
  apply Measurable.piecewise (annulus_measurable a) _ measurable_const
  exact (measurable_const.min ((measurable_id.norm.sqrt).inv)).mul
    ((measurable_const.mul measurable_id.norm).sqrt)

private theorem einsteinOutsideWeight_bound (c : Constants) (a : Index j) (k : Space3) :
    ‖(einsteinOutsideWeight c a k : ℂ)‖ ≤ Real.sqrt (c.hbar * width j) := by
  unfold einsteinOutsideWeight
  by_cases hk : k ∈ annulus a
  · rw [ite_eq_left hk, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [one_mul]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (annulus_subset_unitBand a hk).2.le c.quantum.le)
  · rw [ite_eq_right hk, Complex.ofReal_zero, norm_zero]
    exact Real.sqrt_nonneg _

private theorem einsteinInteriorCoefficient_bound (hL : 0 < L) (a : Spins (o+2)) (b : Spins (i+2)) :
    ∃ C : ℝ,
      Measurable (fun p : Shell (o+1) × Shell (i+1) =>
        einsteinInteriorCoefficient (c := c) B (L := L) e a b p.1 p.2) ∧
      (∀ u v, ‖einsteinInteriorCoefficient (c := c) B (L := L) e a b u v‖ ≤ C) ∧
      ∀ u v, u ∉ trialLegSet (unitBand j) (o+1) →
        einsteinInteriorCoefficient (c := c) B (L := L) e a b u v = 0 := by
  let P := einsteinKernel c B hL e
  obtain ⟨k, hk⟩ := exists_norm_eq Space3 (radius_pos B.1).le
  have hkA : k ∈ annulus B.1 := by
    change ‖k‖ ∈ Ico _ _
    exact ⟨hk.ge, hk ▸ by linarith [radius_pos B.1]⟩
  let z : ℂ := (einsteinOutsideWeight c B.1 k : ℂ) * (einsteinOutsideWeight c B.1 k : ℂ)
  have hz : z ≠ 0 := by
    have h : 0 < einsteinOutsideWeight c B.1 k := by
      unfold einsteinOutsideWeight
      rw [ite_eq_left hkA, hk]
      exact mul_pos (lt_min one_pos (inv_pos.mpr (Real.sqrt_pos_of_pos (radius_pos B.1))))
        (Real.sqrt_pos_of_pos (mul_pos c.quantum (radius_pos B.1)))
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h.ne') (Complex.ofReal_ne_zero.mpr h.ne')
  let M (p : Shell (o+1) × Shell (i+1)) : Shell (o+2) × Shell (i+2) :=
    (Fin.cons k p.1, Fin.cons k p.2)
  have hfac (p : Shell (o+1) × Shell (i+1)) :
      P.K a b (M p) = z * einsteinInteriorCoefficient (c := c) B (L := L) e a b p.1 p.2 :=
    einsteinKernel_outsideFactor B e hL a b p.1 p.2 k k
  have hfac' (u : Shell (o+1)) (v : Shell (i+1)) :
      einsteinInteriorCoefficient (c := c) B (L := L) e a b u v = z⁻¹ * P.K a b (M (u,v)) := by
    rw [hfac, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  have hcons (n : ℕ) : Measurable (fun t : Shell n => @Fin.cons n (fun _ => Space3) k t) := by
    apply measurable_pi_iff.mpr
    intro t
    refine Fin.cases ?_ (fun l => ?_) t
    · simpa only [Fin.cons_zero] using measurable_const (a := k)
    · simpa only [Fin.cons_succ] using measurable_pi_apply l
  have hM : Measurable M := ((hcons _).comp measurable_fst).prodMk ((hcons _).comp measurable_snd)
  refine ⟨‖z⁻¹‖ * P.C, ?_, ?_, ?_⟩
  · have he : (fun p : Shell (o+1) × Shell (i+1) => z⁻¹ * P.K a b (M p)) =
        (fun p => einsteinInteriorCoefficient (c := c) B (L := L) e a b p.1 p.2) := by
      funext p
      rcases p with ⟨u,v⟩
      exact (hfac' u v).symm
    rw [← he]
    exact ((P.measurable a b).comp hM).const_mul z⁻¹
  · intro u v
    rw [hfac', norm_mul]
    exact mul_le_mul_of_nonneg_left (P.bound a b (M (u,v))) (norm_nonneg _)
  · intro u v hu
    rw [hfac']
    have hP : P.K a b (M (u,v)) = 0 := by
      by_contra hn
      apply hu
      intro t
      have ht := (P.support a b hn).1 t.succ
      change u t ∈ unitBand j at ht
      exact ht
    rw [hP, mul_zero]

private theorem einsteinWeightedExterior_memLp (x : Realized c)
    (s q n : ℕ) (a : Spins (n+2)) (w : x.H.E) :
    MemLp (fun p : ExteriorChart s q n =>
      (einsteinOutsideWeight c B.1 p.2 : ℂ) *
        inputWave x.F (unitBand j) w (p.1.1, Fin.cons p.2 p.1.2) a)
      2 (exteriorChartMeasure (unitBand j) s q n) := by
  have hw := inputWave_cons_memLp x.F c (unitBand_measurable j) s q n w a
  refine (hw.norm.const_mul (Real.sqrt (c.hbar * width j))).mono'
    (((einsteinOutsideWeight_measurable c B.1).comp measurable_snd).aestronglyMeasurable.mul
      hw.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  simpa only [norm_mul] using
    mul_le_mul_of_nonneg_right (einsteinOutsideWeight_bound c B.1 p.2) (norm_nonneg _)

private theorem einsteinCutExterior_memLp (x : Realized c)
    (s q p n : ℕ) (a : Spins (p+2)) (w : x.H.E) :
    MemLp (fun z : InteriorChart s q p n × Space3 =>
      if z.1.2 ∈ trialLegSet (unitBand j) (n+1) then
        (einsteinOutsideWeight c B.1 z.2 : ℂ) *
          inputWave x.F (unitBand j) w (z.1.1.1, Fin.cons z.2 z.1.1.2) a
      else 0) 2 ((interiorChartMeasure (unitBand j) s q p n).prod volume) := by
  let V := unitBand j
  let f (p' : ExteriorChart s q p) :=
    (einsteinOutsideWeight c B.1 p'.2 : ℂ) *
      inputWave x.F V w (p'.1.1, Fin.cons p'.2 p'.1.2) a
  have hw : MemLp f 2 (exteriorChartMeasure V s q p) :=
    einsteinWeightedExterior_memLp B x s q p a w
  have hf := memLp_attach_finiteCut (trialLegSet_measurable (unitBand_measurable j) (n+1))
    (stageLegSet_finite (j := j) (n+1)) hw
  have h := hf.comp_measurePreserving (shiftChart_preserving V s q p n)
  change MemLp (fun z : InteriorChart s q p n × Space3 =>
    if z.1.2 ∈ trialLegSet V (n+1) then f (z.1.1,z.2) else 0) 2 _ at h
  exact h

theorem einsteinOutsideOutgoing_memLp (x : Realized c)
    (s q : ℕ) (a : Spins (o+2)) (w : x.H.E) :
    MemLp (einsteinOutsideOutgoing B e x (s := s) (q := q) w a)
      2 ((interiorChartMeasure (unitBand j) s q o i).prod volume) :=
  einsteinCutExterior_memLp B x s q o i a w

private theorem interiorSwap_preserving (V : Set Space3) (s q p n : ℕ) :
    MeasurePreserving (fun z : InteriorChart s q p n × Space3 => (((z.1.1.1,z.1.2),z.1.1.2),z.2))
      ((interiorChartMeasure V s q p n).prod volume)
      ((interiorChartMeasure V s q n p).prod volume) := by
  let τ := spectatorMeasure V s q
  let α : Measure (Shell (p+1)) := volume
  let β : Measure (Shell (n+1)) := volume
  let δ : Measure Space3 := volume
  exact ((((measurePreserving_prodAssoc τ β α).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id τ).prod (measurePreserving_swap (μ := α) (ν := β))).comp
      (measurePreserving_prodAssoc τ α β))).prod (MeasurePreserving.id δ))

private theorem einsteinCutExteriorSwap_memLp (x : Realized c)
    (s q p n : ℕ) (a : Spins (n+2)) (w : x.H.E) :
    MemLp (fun z : InteriorChart s q p n × Space3 =>
      if z.1.1.2 ∈ trialLegSet (unitBand j) (p+1) then
        (einsteinOutsideWeight c B.1 z.2 : ℂ) *
          inputWave x.F (unitBand j) w (z.1.1.1, Fin.cons z.2 z.1.2) a
      else 0) 2 ((interiorChartMeasure (unitBand j) s q p n).prod volume) := by
  have h := (einsteinCutExterior_memLp B x s q n p a w).comp_measurePreserving
    (interiorSwap_preserving (unitBand j) s q p n)
  change MemLp (fun z : InteriorChart s q p n × Space3 =>
    if z.1.1.2 ∈ trialLegSet (unitBand j) (p+1) then
      (einsteinOutsideWeight c B.1 z.2 : ℂ) *
        inputWave x.F (unitBand j) w (z.1.1.1, Fin.cons z.2 z.1.2) a
    else 0) 2 _ at h
  exact h

private theorem memLp_mul_supportedCoefficient {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P : X → Prop} [DecidablePred P] {W H U : X → ℂ}
    (hf : MemLp (fun z => if P z then W z * U z else 0) 2 μ)
    (hm : Measurable H) {C : ℝ} (hC : ∀ z, ‖H z‖ ≤ C)
    (hSupp : ∀ z, ¬ P z → H z = 0) : MemLp (fun z => W z * H z * U z) 2 μ := by
  let F (z : X) := if P z then W z * U z else 0
  have hprod : MemLp (fun z => H z * F z) 2 μ := by
    refine (hf.norm.const_mul C).mono' (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    simpa only [norm_mul] using mul_le_mul_of_nonneg_right (hC z) (norm_nonneg (F z))
  refine hprod.ae_eq (ae_of_all _ fun z => ?_)
  change H z * (if P z then W z * U z else 0) = W z * H z * U z
  by_cases hz : P z
  · rw [ite_eq_left hz, mul_left_comm, ← mul_assoc]
  · simp only [ite_eq_right hz, hSupp z hz, mul_zero, zero_mul]

private theorem einsteinCoefficientExterior_memLp (x : Realized c)
    (s q p n : ℕ) (b : Spins (n+2)) (v : x.H.E)
    (K : Shell (p+1) × Shell (n+1) → ℂ) (hk : Measurable K) (C : ℝ)
    (hb : ∀ u v, ‖K (u,v)‖ ≤ C)
    (hs : ∀ u v, u ∉ trialLegSet (unitBand j) (p+1) → K (u,v) = 0) :
    MemLp (fun z : InteriorChart s q p n × Space3 =>
      (einsteinOutsideWeight c B.1 z.2 : ℂ) * K (z.1.1.2,z.1.2) *
        inputWave x.F (unitBand j) v (z.1.1.1, Fin.cons z.2 z.1.2) b)
      2 ((interiorChartMeasure (unitBand j) s q p n).prod volume) := by
  let V := unitBand j
  let X := InteriorChart s q p n × Space3
  let P (z : X) : Prop := z.1.1.2 ∈ trialLegSet V (p+1)
  let W (z : X) : ℂ := einsteinOutsideWeight c B.1 z.2
  let U (z : X) := inputWave x.F V v (z.1.1.1, Fin.cons z.2 z.1.2) b
  let H (z : X) := K (z.1.1.2,z.1.2)
  have hF : MemLp (fun z => if P z then W z * U z else 0)
      2 ((interiorChartMeasure V s q p n).prod volume) :=
    einsteinCutExteriorSwap_memLp B x s q p n b v
  have hmodes : Measurable (fun z : X => (z.1.1.2,z.1.2)) :=
    (measurable_fst.fst.snd).prodMk measurable_fst.snd
  have hm : Measurable H := hk.comp hmodes
  change MemLp (fun z => W z * H z * U z) 2 ((interiorChartMeasure V s q p n).prod volume)
  exact memLp_mul_supportedCoefficient (P := P) (W := W) (U := U) hF hm
    (fun z => hb z.1.1.2 z.1.2) (fun z hz => hs z.1.1.2 z.1.2 hz)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem einsteinOutsideIncoming_memLp (hL : 0 < L) (x : Realized c)
    (s q : ℕ) (a : Spins (o+2)) (b : Spins (i+2)) (v : x.H.E) :
    MemLp (einsteinOutsideIncoming B (L := L) e x (s := s) (q := q) v a b)
      2 ((interiorChartMeasure (unitBand j) s q o i).prod volume) := by
  obtain ⟨C, hKm, hKb, hKs⟩ := einsteinInteriorCoefficient_bound B e hL a b
  exact einsteinCoefficientExterior_memLp B x s q o i b v
    (fun z => einsteinInteriorCoefficient (c := c) B (L := L) e a b z.1 z.2) hKm C hKb hKs

/-- The selected scattering divided slice is the seven-leg position integral on its
unchanged spectator measure and exact original occupations. -/
theorem einsteinKernel_slice_position (hL : 0 < L) (x : Realized c) (d s q : ℕ) (v w : x.H.E) :
    ⟪w, (einsteinKernel c B hL e).slice x d (s,q) v⟫_ℂ =
      (trialDividedLadderFactor (2^d) (o+2) (i+2) s : ℂ) *
        ∑ a : Spins (o+2), ∑ b : Spins (i+2),
          ∫ p : Space3, ∫ z : InteriorChart s q o i,
            conj (Fields.responseCalibrationInstalledInverseFourier
              (fun k => einsteinOutsideOutgoing B e x w a (z,k)) p) *
              (cis ⟪einsteinInteriorShift z,p⟫_ℝ *
                Fields.responseCalibrationInstalledInverseFourier
                  (fun k => einsteinOutsideIncoming B (L := L) e x v a b (z,k)) p)
            ∂interiorChartMeasure (unitBand j) s q o i :=
  einsteinKernel_slice_position_of_profiles B e x hL d s q v w
    (fun a => einsteinOutsideOutgoing_memLp B e x s q a w)
    (fun a b => einsteinOutsideIncoming_memLp B e hL x s q a b v)

end QG.Scalar.Scattering.ParticleCalibration
