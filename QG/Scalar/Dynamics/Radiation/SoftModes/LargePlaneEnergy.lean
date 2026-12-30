import QG.Scalar.Dynamics.Radiation.SoftModes.PulseSignedModes
import QG.Scalar.Fields.Returns.Laws.RareScalarFilters
import QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorSymbol
import QG.Boson.FreeFlight
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrability and exchange of the signed energy plane and time integrals. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private rarePlane_continuous from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private signedMomentumJet from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorSymbol
open private legJet phaseDirection from QG.Boson.Symbol.PlaneJet

set_option autoImplicit false

private theorem pulseLegMode_eq_zero {f : Amp} {r R : ℝ}
    (hs : ∀ k, ‖k‖ ∉ Icc r R → f k = 0) (s : ℝ) {k : Space3}
    (hk : ‖k‖ ∉ Icc r R) (b : Bool) : pulseLegMode (freeFlight s f) k b = 0 := by
  have hm : ‖-k‖ ∉ Icc r R := by simpa only [norm_neg] using hk
  funext i
  cases b <;> simp [pulseLegMode, realMate, freeFlight, hs k hk, hs (-k) hm]

private theorem pulseEnergyMode_eq_zero (c : Constants) {f : Amp} {r R : ℝ}
    (hs : ∀ k, ‖k‖ ∉ Icc r R → f k = 0) (s : ℝ) {k : Shell 3}
    (b : Fin 3 → Bool) (j : Fin 3) (hj : ‖k j‖ ∉ Icc r R) :
    pulseEnergyMode c (freeFlight s f) k b = 0 := by
  have hMode := pulseLegMode_eq_zero hs s hj (b j)
  have hTensor : pulseModeTensor (freeFlight s f) k b = 0 :=
    (symmetrizedTrilinear cubicJetDifferential).map_coord_zero j (by
      simp [hMode, pulseSignedLeg, signedMomentumJet])
  have hMixed : pulseModeMixed (freeFlight s f) k b = 0 := by
    fin_cases j
    · change pulseLegMode (freeFlight s f) (k 0) (b 0) = 0 at hMode
      simp [pulseModeMixed, hMode]
    · change pulseLegMode (freeFlight s f) (k 1) (b 1) = 0 at hMode
      simp [pulseModeMixed, hMode]
    · change pulseLegMode (freeFlight s f) (k 2) (b 2) = 0 at hMode
      simp [pulseModeMixed, hMode]
  simp [pulseEnergyMode, hTensor, hMixed]

private theorem pulseLegMode_continuous {f : Amp} (hf : Annular f) (b : Bool) :
    Continuous (fun x : ℝ × Space3 => pulseLegMode (freeFlight x.1 f) x.2 b) := by
  have hFlight : Continuous (fun x : ℝ × Space3 => freeFlight x.1 f x.2) := by
    apply continuous_pi
    intro i
    have hPhase : Continuous (fun x : ℝ × Space3 =>
        Complex.exp (-Complex.I * (x.1 * ‖x.2‖ : ℝ))) := by fun_prop
    exact hPhase.mul ((hf.2.1 i 0).continuous.comp continuous_snd)
  cases b
  · exact hFlight
  · apply continuous_pi
    intro i
    exact Complex.continuous_conj.comp (((continuous_apply i).comp hFlight).comp
      (continuous_fst.prodMk continuous_snd.neg))

private theorem pulseSignedLeg_continuousAt {X : Type} [TopologicalSpace X] {x : X}
    {r : X → ℝ} {k : X → Space3} {v : X → Fibre} (b : Bool)
    (hr : ContinuousAt r x) (hr₀ : r x ≠ 0) (hk : ContinuousAt k x)
    (hv : ContinuousAt v x) :
    ContinuousAt (fun y => pulseSignedLeg (r y) (k y) b (v y)) x := by
  have hR : ContinuousAt (fun y => (r y : ℂ)) x := Complex.continuous_ofReal.continuousAt.comp hr
  have hR₀ : (r x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀
  have hD (d : Axis) : ContinuousAt (fun y => phaseDirection (k y) d / (r y : ℂ)) x := by
    have hd := (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) d).continuousAt.comp hk
    exact (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hd)).div hR hR₀
  have hP : ContinuousAt (fun y => Complex.I * ((‖k y‖ : ℂ) / (r y : ℂ))) x :=
    continuousAt_const.mul ((Complex.continuous_ofReal.continuousAt.comp hk.norm).div hR hR₀)
  have hV : ContinuousAt (fun y => tensorEntries (v y)) x := by
    exact (show Continuous tensorEntries from continuous_matrix fun i j =>
      continuous_apply (tt i j)).continuousAt.comp hv
  simp only [pulseSignedLeg, signedMomentumJet, normalizedLeg_apply, legJet]
  exact hV.prodMk ((continuousAt_pi.mpr fun d => (hD d).smul hV).prodMk
    ((continuousAt_pi.mpr fun e => continuousAt_pi.mpr fun d => ((hD e).mul (hD d)).smul hV).prodMk
      ((hP.smul hV).const_smul (pulseLegSign b : ℂ))))

set_option maxHeartbeats 1000000 in
private theorem pulseEnergyMode_continuous (c : Constants) {f : Amp} (hf : Annular f)
    (b : Fin 3 → Bool) : Continuous (fun x : ℝ × (Space3 × Space3) =>
      pulseEnergyMode c (freeFlight x.1 f) (planeTriple x.2) b) := by
  obtain ⟨r, R, hr, _, hs⟩ := hf.2.2
  let k (x : ℝ × (Space3 × Space3)) := planeTriple x.2
  have hk (j : Fin 3) : Continuous (fun x => k x j) :=
    (continuous_apply j).comp (rarePlane_continuous.comp continuous_snd)
  have hRad : Continuous (fun x => momentumRadius (k x)) :=
    continuous_finsetSum _ fun j _ => (hk j).norm
  have hMode (j : Fin 3) : Continuous (fun x => pulseLegMode (freeFlight x.1 f) (k x j) (b j)) :=
    (pulseLegMode_continuous hf (b j)).comp (continuous_fst.prodMk (hk j))
  have hCoord (j : Fin 3) (i : Axis) : Continuous (fun x => k x j i) :=
    (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i).comp (hk j)
  have hModeCoord (j : Fin 3) (i : Component) :
      Continuous (fun x => pulseLegMode (freeFlight x.1 f) (k x j) (b j) i) :=
    (continuous_apply i).comp (hMode j)
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hBand : ∀ j, r ≤ ‖k x j‖
  · have hLeg (j : Fin 3) : 0 < ‖k x j‖ := hr.trans_le (hBand j)
    have hRad₀ : momentumRadius (k x) ≠ 0 :=
      ((hLeg 0).trans_le (norm_le_momentumRadius (k x) 0)).ne'
    have hScale (j : Fin 3) : ContinuousAt (fun y => (pulseLegScale c (k y j) : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.div
        (Real.continuous_sqrt.continuousAt.comp (hk j).norm.continuousAt)
        (Real.sqrt_pos.mpr (hLeg j)).ne')
    have hFactor : ContinuousAt (fun y => pulseModeFactor c (k y)) x := by
      simp only [pulseModeFactor, Fin.prod_univ_three]
      exact continuousAt_const.mul (((hScale 0).mul (hScale 1)).mul (hScale 2))
    have hTensor : ContinuousAt (fun y => pulseModeTensor (freeFlight y.1 f) (k y) b) x :=
      (symmetrizedTrilinear cubicJetDifferential).cont.continuousAt.comp (continuousAt_pi.mpr
        fun j => pulseSignedLeg_continuousAt (b j) hRad.continuousAt hRad₀
          (hk j).continuousAt (hMode j).continuousAt)
    have hMixed : Continuous (fun y => pulseModeMixed (freeFlight y.1 f) (k y) b) :=
      ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (hModeCoord 0 (tt i j)).mul (Complex.continuous_ofReal.comp ((hCoord 1 i).mul (hCoord 2 j)))).mul
        (hModeCoord 1 sc)).mul (hModeCoord 2 sc)
    exact hFactor.mul ((((Complex.continuous_ofReal.comp hRad).continuousAt.pow 2).mul
      hTensor).div_const 36 |>.add (hMixed.continuousAt.div_const 2))
  · push Not at hBand
    obtain ⟨j,hj⟩ := hBand
    apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [((hk j).norm.continuousAt).eventually_lt continuousAt_const hj] with y hy
    exact pulseEnergyMode_eq_zero c hs y.1 b j (fun h => hy.not_ge h.1)

private theorem pulsePlane_signed_integral (G : ℝ → Space3 × Space3 → ℂ) (T : ℝ)
    {K : Set (Space3 × Space3)} (hK : IsCompact K) (hC : Continuous (Function.uncurry G))
    (hZero : ∀ s p, p ∉ K → G s p = 0) :
    (∀ s, Integrable (G s)) ∧ Integrable (fun p => ∫ s in (0:ℝ)..T, G s p) ∧
      IntervalIntegrable (fun s => ∫ p, G s p) volume 0 T ∧
      (∫ s in (0:ℝ)..T, ∫ p, G s p) = ∫ p, ∫ s in (0:ℝ)..T, G s p := by
  have hFixed (s : ℝ) : Integrable (G s) := by
    have hCs := hC.uncurry_left s
    have hOn : IntegrableOn (G s) K volume := hCs.continuousOn.integrableOn_compact hK
    exact hOn.integrable_of_forall_notMem_eq_zero (hZero s)
  let μ := (volume : Measure ℝ).prod (volume : Measure (Space3 × Space3))
  have hJoint : IntegrableOn (Function.uncurry G) (uIoc 0 T ×ˢ K) μ := by
    have hComp : IsCompact (uIcc 0 T ×ˢ K) := isCompact_uIcc.prod hK
    have hMass : μ (uIcc 0 T ×ˢ K) ≠ ∞ := by
      dsimp only [μ]
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp [uIcc]) (hK.measure_ne_top (μ := volume))
    obtain ⟨M, hM⟩ := hComp.exists_bound_of_continuousOn hC.continuousOn
    have hOn : IntegrableOn (Function.uncurry G) (uIcc 0 T ×ˢ K) μ := by
      apply μ.integrableOn_of_bounded hMass hC.aestronglyMeasurable (M := M)
      filter_upwards [ae_restrict_mem hComp.isClosed.measurableSet] with x hx
      exact hM x hx
    exact hOn.mono_set (prod_mono uIoc_subset_uIcc Subset.rfl)
  have hInt : Integrable (Function.uncurry G) ((volume.restrict (uIoc 0 T)).prod volume) := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := univ ×ˢ K)
    · simpa only [IntegrableOn, μ, ← Measure.prod_restrict, Measure.restrict_univ] using hJoint
    · intro x hx
      exact hZero x.1 x.2 (fun h => hx ⟨mem_univ _, h⟩)
  refine ⟨hFixed, ?_, intervalIntegrable_iff.mpr hInt.integral_prod_left,
    intervalIntegral_integral_swap hInt⟩
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact hInt.integral_prod_right.smul _

/-- The energy density and its signed time integral are Bochner integrable on the momentum plane. -/
theorem pulseModeEnergy_integral (c : Constants) {f : Amp} (hf : Annular f) (T : ℝ) :
    let G (s : ℝ) (p : Space3 × Space3) :=
      ∑ b : Fin 3 → Bool, pulseEnergyMode c (freeFlight s f) (planeTriple p) b
    (∀ s, Integrable (G s)) ∧ Integrable (fun p => ∫ s in (0:ℝ)..T, G s p) ∧
      IntervalIntegrable (fun s => ∫ p, G s p) volume 0 T ∧
      (∫ s in (0:ℝ)..T, ∫ p, G s p) = ∫ p, ∫ s in (0:ℝ)..T, G s p := by
  intro G
  obtain ⟨r, R, _, _, hs⟩ := hf.2.2
  let K := Metric.closedBall (0 : Space3 × Space3) R
  have hC : Continuous (Function.uncurry G) :=
    continuous_finsetSum _ fun b _ => pulseEnergyMode_continuous c hf b
  refine pulsePlane_signed_integral G T (K := K) (isCompact_closedBall _ _) hC fun s p hp => ?_
  have hOut : R < max ‖p.1‖ ‖p.2‖ := by
    simpa only [K, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, not_le] using hp
  rw [lt_max_iff] at hOut
  apply Finset.sum_eq_zero
  intro b _
  rcases hOut with h | h
  · exact pulseEnergyMode_eq_zero c hs s b 0 (fun hh => h.not_ge hh.2)
  · exact pulseEnergyMode_eq_zero c hs s b 1 (fun hh => h.not_ge hh.2)

end QG.Scalar.Dynamics.Radiation
