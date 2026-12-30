import QG.Scalar.Laboratory.Newton.Flow.NewtonFittedPhase
import QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy

/-! Bounded Newton phase readings from low-energy tightness of the fitted column. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Spectral
open QG.Scalar.Fields (line_valid response_ordinary_half_energy_lift
  sharpReturn_firstKick_eq_ordinary)
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private cis_norm cis_dist_le from QG.Scalar.Fields.Reconstruction.ReadingTransfer
open private boundedAdd boundedSub bbSub from QG.Spectral.Continuous

variable {c : Constants} {x : Realized c}

/-- At each tolerance `η`, the ordinary comparison column has norm at most
`η` above the energy cutoff `(L * η)^2` for all sufficiently large `L`. -/
def NewtonLowEnergyFit (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (z h : Label) (t : ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
    ∃ (f : Amp) (v : x.H.E) (q : ℂ),
      Amplitude f ∧ ‖q‖ = 1 ∧
      ‖((S.fock c.hbar).energy.P (Set.Ioi ((L * η)^2))) v‖ ≤ η ∧
      |2 * (pairAmp f (amplitude c.hbar h)).im -
        ell c (amplitude c.hbar h) (e.flow (energyData c z) t)| ≤ η ∧
      ‖x.wait (L * t) (launch w z L) -
        q • x.J (S.scaling L (S.displacement (L • f) v))‖ ≤ η

private theorem low_energy_projection {H : Hilbert} (E : Spectrum H)
    (hE : E.nonnegative) (d : ℝ) (v : H.E) :
    let v₀ := E.P (Set.Iic d) v
    v - v₀ = E.P (Set.Ioi d) v ∧
      E.graphBound (1 / 2) v₀ (Real.sqrt (1 + d) * ‖v‖) := by
  intro v₀
  have hi := indBB (measurableSet_Iic (a := d))
  have ho := indBB (measurableSet_Ioi (a := d))
  have hsum : ind (Set.Iic d) + ind (Set.Ioi d) = (1 : ℝ → ℂ) := by
    ext a
    by_cases ha : a ≤ d
    · simp [ind, ha, not_lt_of_ge ha]
    · simp [ind, ha, lt_of_not_ge ha]
  have hadd : v = v₀ + E.P (Set.Ioi d) v := by
    simpa only [hsum, boundedOne, boundedInd E measurableSet_Iic,
      boundedInd E measurableSet_Ioi, v₀] using boundedAdd E hi ho v
  refine ⟨sub_eq_iff_eq_add.mpr (hadd.trans (add_comm _ _)), ?_⟩
  have hd : ∀ᵐ a ∂E.law v₀, a ∈ Set.Iic d := by
    rw [show v₀ = E.P (Set.Iic d) v from rfl, projLaw E measurableSet_Iic]
    exact ae_restrict_mem measurableSet_Iic
  have hdom : ∀ᵐ a ∂E.law v₀, ‖powerSymbol (1 / 2) a‖ ≤ Real.sqrt (1 + d) * ‖(1 : ℝ → ℂ) a‖ := by
    filter_upwards [positiveAE hE v₀, hd] with a ha had
    simp only [powerSymbol, ← Real.sqrt_eq_rpow, Complex.norm_real, Real.norm_of_nonneg
      (Real.sqrt_nonneg _), Pi.one_apply, norm_one, mul_one]
    exact Real.sqrt_le_sqrt (add_le_add_right (show a ≤ d from had) 1)
  obtain ⟨y, hy, hNorm⟩ := graphOfDomination (powerMeas (1 / 2)) bbOne.1
    (graphOne E v₀) (Real.sqrt_nonneg _) hdom
  have hcontract : ‖E.P (Set.Iic d)‖ ≤ 1 := by
    rw [← boundedInd E measurableSet_Iic]
    apply boundedNorm E hi zero_le_one
    intro a
    by_cases ha : a ∈ Set.Iic d <;> simp [ind, ha]
  have hv₀ : ‖v₀‖ ≤ ‖v‖ := by
    calc
      _ ≤ ‖E.P (Set.Iic d)‖ * ‖v‖ := (E.P (Set.Iic d)).le_opNorm v
      _ ≤ ‖v‖ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcontract (norm_nonneg v)
  exact ⟨y, hy, hNorm.trans (mul_le_mul_of_nonneg_left hv₀ (Real.sqrt_nonneg _))⟩

private theorem ordinary_weyl_sub_bound {H : Hilbert} (S : Sectors H)
    {p : Amp} {X : Spectrum H} (hX : Stone X (fun s => S.displacement (s • p)))
    {v y : H.E} (hy : Graph X.operator v y) (s : ℝ) :
    ‖S.displacement (s • p) v - v‖ ≤ |s| * ‖y‖ := by
  have hb := bbSub (waveBB s) bbOne
  have hdom : ∀ᵐ a ∂X.law v, ‖(wave s - 1) a‖ ≤ |s| * ‖freq a‖ := by
    apply ae_of_all
    intro a
    simpa [freq, Pi.sub_apply, wave] using wave_sub_bound s a 0
  obtain ⟨u, hu, hNorm⟩ := graphOfDomination hb.1 freqMeas hy (abs_nonneg s) hdom
  rw [graphUnique hu (graphBounded X hb v), boundedSub X (waveBB s) bbOne, boundedOne] at hNorm
  rw [hX.1 s v]
  exact hNorm

private theorem fitted_probe_eq (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (h : Label)
    (hc : commutingShift h = 0) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (v : x.H.E) (q : ℂ) :
    let p := amplitude c.hbar h
    let m := 2 * (pairAmp f p).im
    let T := (S.displacement (L • f)).trans ((S.scaling L).trans x.J)
    w.W (responseProbe L p) (q • T v) =
      cis m • (q • T (S.displacement (L⁻¹ • p) v)) := by
  intro p m T
  have hp : Amplitude p := amplitude_valid c.quantum h
  have hpL : Amplitude (L⁻¹ • p) := line_valid hp L⁻¹
  let D := S.displacement (L • f)
  have hLabel : (L * (L⁻¹ * L⁻¹)) • dilate L p = responseProbe L p := by
    rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul, responseProbe]
  have hDil : dilate L (L⁻¹ • p) = responseProbe L p := by
    funext k j
    simp only [responseProbe, dilate, Pi.smul_apply, Complex.real_smul]
    ring
  have hOrd := sharpReturn_firstKick_eq_ordinary A S B hx w h hc hL
    (L⁻¹ * L⁻¹) (S.scaling L (D v))
  change w.W ((L * (L⁻¹ * L⁻¹)) • dilate L p) (x.J (S.scaling L (D v))) =
    x.J (S.displacement ((L * (L⁻¹ * L⁻¹)) • dilate L p) (S.scaling L (D v))) at hOrd
  rw [hLabel, ← hDil, ← S.scaling_displacement hL hpL, hDil] at hOrd
  have hPair : pairAmp (L⁻¹ • p) (L • f) = conj (pairAmp f p) := by
    change pairAmp (((L⁻¹ : ℝ) : ℂ) • p) ((L : ℂ) • f) = _
    rw [pair_smul_left, Complex.conj_ofReal, pair_smul_right, ← mul_assoc,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hL.ne', Complex.ofReal_one, one_mul, pair_conj]
  have hPhase : Complex.exp (-2 * Complex.I * (pairAmp (L⁻¹ • p) (L • f)).im) = cis m := by
    rw [hPair, Complex.conj_im, cis]
    congr 1
    dsimp only [m]
    push_cast
    ring
  change w.W (responseProbe L p) (q • x.J (S.scaling L (D v))) =
    cis m • (q • x.J (S.scaling L (D (S.displacement (L⁻¹ • p) v))))
  rw [map_smul, hOrd, S.displacement_swap hpL (line_valid hf L), hPhase, map_smul,
    map_smul, smul_comm q (cis m)]

/-- On a commuting ray, low-energy tightness and Hilbert and scalar fit
accuracy imply convergence of the actual waited phase reading. -/
theorem phaseProbe_tendsto_of_low_energy_fit (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    {z h : Label} {t : ℝ} (hc : commutingShift h = 0) (hFit : NewtonLowEnergyFit w e S z h t) :
    Tendsto (fun L : ℝ => phaseProbe w L t z h) atTop
      (𝓝 (cis (ell c (amplitude c.hbar h) (e.flow (energyData c z) t)))) := by
  let p := amplitude c.hbar h
  let b := ell c p (e.flow (energyData c z) t)
  let E := (S.fock c.hbar).energy
  have hp : Amplitude p := amplitude_valid c.quantum h
  have hpW : Amplitude (weightAmp (labelWeight 1) p) := weighted_amplitude_valid 1 c.quantum h
  obtain ⟨X, hX⟩ := ordinaryStone_exists S hp
  obtain ⟨C, hC, hLift⟩ := response_ordinary_half_energy_lift (c := c) S 1
  let K := C * normAmp (weightAmp (labelWeight 1) p)
  have hK : 0 ≤ K := mul_nonneg hC.le (Real.sqrt_nonneg _)
  apply phaseProbe_tendsto_of_macroscopic w
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := min 1 (ε / (6 + 4 * K))
  have hDen : 0 < 6 + 4 * K := by positivity
  have hη : 0 < η := lt_min one_pos (div_pos hε hDen)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hBudget : (6 + 4 * K) * η ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hDen).mp (min_le_right _ _)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop η⁻¹, hFit η hη]
    with L hL hLarge hFitL
  have hInv : L⁻¹ ≤ η := by
    rw [← inv_inv η]
    exact (inv_le_inv₀ hL (inv_pos.mpr hη)).mpr hLarge
  obtain ⟨f, v, q, hf, hq, hTail, hScalar, hErr⟩ := hFitL
  let u := x.wait (L * t) (launch w z L)
  let d := (L * η)^2
  let v₀ := E.P (Set.Iic d) v
  let T := (S.displacement (L • f)).trans ((S.scaling L).trans x.J)
  let r := q • T v₀
  let m := 2 * (pairAmp f p).im
  let W := w.W (responseProbe L p)
  have hu : ‖u‖ = 1 := by
    simpa only [u, launch, LinearIsometryEquiv.norm_map] using QG.Cutoffs.vacuumNorm x.D
  change |m - b| ≤ η at hScalar
  change ‖u - q • T v‖ ≤ η at hErr
  obtain ⟨hComp, y, hy, hyNorm⟩ := low_energy_projection E
    (S.energyScale c.quantum).nonnegative d v
  change v - v₀ = E.P (Set.Ioi d) v at hComp
  have hv : ‖v‖ ≤ 1 + η := by
    have h := norm_le_insert' (q • T v) u
    rw [norm_smul, hq, one_mul, T.norm_map, norm_sub_rev, hu] at h
    linarith only [h, hErr]
  have hr : ‖u - r‖ ≤ 2 * η := by
    refine (norm_sub_le_norm_sub_add_norm_sub u (q • T v) r).trans ?_
    dsimp only [r]
    rw [← smul_sub, norm_smul, hq, one_mul, ← map_sub, T.norm_map, hComp]
    exact (add_le_add hErr hTail).trans_eq (by ring)
  obtain ⟨a, ha, a₀, ha₀, haNorm⟩ := hLift 0 le_rfl (by norm_num) hp hpW hX
    (v := v₀) (u := y) (by simpa only [zero_add] using hy)
  rw [← (powerZero E a a₀).mp ha₀] at haNorm
  have hCutoff : Real.sqrt (1 + d) ≤ 1 + L * η := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · dsimp only [d]
      nlinarith only [mul_nonneg hL.le hη.le]
  have hScale : L⁻¹ * Real.sqrt (1 + d) ≤ 2 * η := by
    calc
      _ ≤ L⁻¹ * (1 + L * η) := mul_le_mul_of_nonneg_left hCutoff (by positivity)
      _ = L⁻¹ + η := by
        rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
      _ ≤ _ := by linarith only [hInv]
  have hMotion : ‖S.displacement (L⁻¹ • p) v₀ - v₀‖ ≤ 4 * K * η := by
    calc
      _ ≤ L⁻¹ * ‖a‖ := by
        simpa only [abs_of_nonneg (inv_nonneg.mpr hL.le)] using ordinary_weyl_sub_bound S hX ha L⁻¹
      _ ≤ L⁻¹ * (K * (Real.sqrt (1 + d) * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (haNorm.trans (mul_le_mul_of_nonneg_left hyNorm hK))
          (inv_nonneg.mpr hL.le)
      _ = K * ((L⁻¹ * Real.sqrt (1 + d)) * ‖v‖) := by ring
      _ ≤ K * ((2 * η) * 2) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul hScale (hv.trans (by linarith only [hη₁]))
          (norm_nonneg _) (by positivity)) hK
      _ = _ := by ring
  have hPlaced : ‖W r - cis m • r‖ ≤ 4 * K * η := by
    change ‖w.W (responseProbe L p) (q • T v₀) - cis m • (q • T v₀)‖ ≤ _
    rw [fitted_probe_eq w A S B hx h hc hL hf, ← smul_sub (cis m), norm_smul, cis_norm,
      one_mul, ← smul_sub q, norm_smul, hq, one_mul, ← map_sub, T.norm_map]
    exact hMotion
  have hCentre : ‖cis m • u - cis b • u‖ ≤ η := by
    rw [← sub_smul, norm_smul, hu, mul_one]
    exact (cis_dist_le m b).trans (by simpa only [Real.norm_eq_abs] using hScalar)
  have hReading : ‖W u - cis b • u‖ ≤ (5 + 4 * K) * η := by
    calc
      _ ≤ ‖W u - W r‖ + (‖W r - cis m • r‖ +
          (‖cis m • r - cis m • u‖ + ‖cis m • u - cis b • u‖)) :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le_rfl
          ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
            (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))))
      _ ≤ _ := by
        rw [← map_sub, W.norm_map, ← smul_sub, norm_smul, cis_norm, one_mul, norm_sub_rev r u]
        linarith only [hr, hPlaced, hCentre]
  let U := run w L [(z,t)]
  rw [dist_eq_norm]
  change ‖U.symm (W (U x.o)) - cis b • x.o‖ < ε
  rw [← U.norm_map, map_sub, map_smul, U.apply_symm_apply]
  change ‖W u - cis b • u‖ < ε
  exact hReading.trans_lt (by linarith only [hBudget, hη])

/-- The ordinary first-graph fit implies tightness at the low-energy cutoff. -/
theorem NewtonOrdinaryFit.toLowEnergyFit {w : Field x} {e : Canonical.Background x}
    {S : Sectors x.H} {z h : Label} {t : ℝ} (hFit : NewtonOrdinaryFit w e S z h t) :
    NewtonLowEnergyFit w e S z h t := by
  intro η hη
  filter_upwards [eventually_ge_atTop (η^2)⁻¹, hFit η hη] with L hLarge hFitL
  obtain ⟨f, v, y, q, hf, hq, hy, hyNorm, hScalar, hErr⟩ := hFitL
  let E := (S.fock c.hbar).energy
  let d := (L * η)^2
  have hd : 0 < 1 + d := by dsimp only [d]; positivity
  have hb := indBB (measurableSet_Ioi (a := d))
  have hdom : ∀ᵐ a ∂E.law v, ‖ind (Set.Ioi d) a‖ ≤ (1 + d)⁻¹ * ‖powerSymbol 1 a‖ := by
    apply ae_of_all
    intro a
    by_cases ha : a ∈ Set.Ioi d
    · have hda : d < a := ha
      have ha₁ : 0 ≤ 1 + a := hd.le.trans (add_le_add_right hda.le 1)
      simp only [ind, Set.indicator_of_mem ha, Pi.one_apply, norm_one, powerSymbol,
        Real.rpow_one, Complex.norm_real, Real.norm_of_nonneg ha₁]
      rw [← div_eq_inv_mul, le_div_iff₀ hd, one_mul]
      exact add_le_add_right hda.le 1
    · simp only [ind, Set.indicator_of_notMem ha, norm_zero]
      positivity
  obtain ⟨u, hu, hNorm⟩ := graphOfDomination hb.1 (powerMeas 1) hy (inv_nonneg.mpr hd.le) hdom
  rw [graphUnique hu (graphBounded E hb v), boundedInd E measurableSet_Ioi] at hNorm
  refine ⟨f, v, q, hf, hq, hNorm.trans ?_, hScalar, hErr⟩
  refine (mul_le_mul_of_nonneg_left hyNorm (inv_nonneg.mpr hd.le)).trans ?_
  have hL : 0 ≤ L := (inv_nonneg.mpr (sq_nonneg η)).trans hLarge
  have hLη : 1 ≤ L * η^2 := (inv_le_iff_one_le_mul₀ (by positivity : 0 < η^2)).mp hLarge
  have hScale : L ≤ 1 + d := by
    have h := mul_le_mul_of_nonneg_left hLη hL
    dsimp only [d]
    nlinarith only [h]
  rw [← div_eq_inv_mul, div_le_iff₀ hd]
  simpa only [mul_comm L η] using mul_le_mul_of_nonneg_left hScale hη.le

end QG.Scalar.Laboratory
