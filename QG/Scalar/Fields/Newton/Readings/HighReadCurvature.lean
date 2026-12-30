import QG.Scalar.Fields.Newton.Readings.HighAdditiveHessian
import QG.Scalar.Fields.Newton.Readings.HighReadingDifferential
import QG.Scalar.Fields.Newton.Readings.HighReadCurve
import QG.Scalar.Fields.Newton.Readings.HighReadFirstVariation
import QG.Scalar.Fields.Newton.Readings.HighReadVariation
import QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

/-! The continuous Stone directions and free part of the second reading layer. -/

noncomputable section

open scoped ContDiff InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Radiation
open private additive_linear_budget from QG.Scalar.Integration.Propagation.RegisteredAdditivePower
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

set_option quotPrecheck false in
local notation "EndJ[" c "]" =>
  Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy (Constants.hbar c) 1))

private theorem read_continuous_of_dist_le {I : Set ℝ} {F G : ℝ → RealFrameAmbient}
    (hG : ContinuousOn G I) {K : ℝ}
    (hDist : ∀ s ∈ I, ∀ t ∈ I, dist (F s) (F t) ≤ K * dist (G s) (G t)) :
    ContinuousOn F I := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hNear := (tendsto_iff_dist_tendsto_zero.mp (hG t ht).tendsto).const_mul K
  rw [mul_zero] at hNear
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hNear
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hDist s hs t ht

/-- Each pulled Stone direction is smooth on weighted paths. -/
theorem HighReadCurve.directions {c : Constants} {d : ℕ} {L r κ K : ℝ}
    {w : Fin d → Space3 → ℝ} {hw' : ∀ j, Measurable (newtonPulledWeight L r (w j))}
    {I : Set ℝ} {f : ℝ → Amp} {A : Fin d → EndJ[c]} {U : Fin d → ℝ → EndJ[c]}
    (h : HighReadCurve c L r w hw' I f K A U)
    (hf : BroadSmoothCurve I f)
    (hκ : 0 ≤ κ) (hW : ∀ j k, |newtonPulledWeight L r (w j) k| ≤ κ * (c.hbar * ‖k‖)) :
    ∀ j, BroadSmoothCurve I (fun s => Complex.I • weightAmp (newtonPulledWeight L r (w j)) (f s)) := by
  let W (j : Fin d) := newtonPulledWeight L r (w j)
  let u (s : ℝ) (j : Fin d) := Complex.I • weightAmp (W j) (f s)
  have hLine (j : Fin d) (s : ℝ) (hs : s ∈ I) : BroadLine c (u s j) (U j s) := h.line j s hs
  have hInput (m : ℕ) (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) :
      Amplitude (weightAmp (labelWeight (m + 1)) (f s - f t)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (hf.weighted s hs (m + 1)) (hf.weighted t ht (m + 1))
  have hBudget (j : Fin d) (m : ℕ) (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) :
      Amplitude (weightAmp (labelWeight m) (u s j - u t j)) ∧
        normAmp (weightAmp (labelWeight m) (u s j - u t j)) ≤
          (κ * c.hbar) * normAmp (weightAmp (labelWeight (m + 1)) (f s - f t)) := by
    simpa only [u, weightAmp_sub, smul_sub] using
      additive_linear_budget (hw' j) hκ (hW j) (amplitude_sub (hf.valid s hs) (hf.valid t ht))
        (show m + 1 ≤ m + 1 from le_rfl) (hInput m s hs t ht)
  have hWeightedCont (j : Fin d) (m : ℕ) :
      ContinuousOn (fun s => ampLp (weightAmp (labelWeight m) (u s j))) I := by
    apply read_continuous_of_dist_le (hf.continuousWeighted (m + 1)) (K := κ * c.hbar)
    intro s hs t ht
    simp only [dist_eq_norm, ← ampLp_sub ((hLine j s hs).weighted m) ((hLine j t ht).weighted m),
      ← ampLp_sub (hf.weighted s hs (m + 1)) (hf.weighted t ht (m + 1)), ← weightAmp_sub,
      ampLp_norm (hBudget j m s hs t ht).1, ampLp_norm (hInput m s hs t ht)]
    exact (hBudget j m s hs t ht).2
  intro j
  refine ⟨fun s hs => (hLine j s hs).amplitude, fun s hs => (hLine j s hs).weighted,
    ?_, hWeightedCont j⟩
  apply read_continuous_of_dist_le (hWeightedCont j 0) (K := 1)
  intro s hs t ht
  have hAmp := amplitude_sub (hLine j s hs).amplitude (hLine j t ht).amplitude
  have hWeight := (hBudget j 0 s hs t ht).1
  change dist (ampLp (u s j)) (ampLp (u t j)) ≤ _
  simp only [one_mul, dist_eq_norm, ← ampLp_sub (hLine j s hs).amplitude (hLine j t ht).amplitude,
    ← ampLp_sub ((hLine j s hs).weighted 0) ((hLine j t ht).weighted 0), ← weightAmp_sub,
    ampLp_norm hAmp, ampLp_norm hWeight]
  exact bare_norm_le_weighted hAmp 0 hWeight

/-- The exact second-order reading layer has the sum of its additive and
quadratic physical differentials, with the unrestricted free direction split off. -/
theorem HighReadCurve.hessian {c : Constants} {d : ℕ} {L r κ K : ℝ}
    {w : Fin d → Space3 → ℝ} {hw' : ∀ j, Measurable (newtonPulledWeight L r (w j))}
    {I : Set ℝ} {f : ℝ → Amp} {A : Fin d → EndJ[c]} {U : Fin d → ℝ → EndJ[c]}
    (h : HighReadCurve c L r w hw' I f K A U) {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hf : BroadSmoothCurve I f)
    (hκ : 0 ≤ κ) (hW : ∀ j k, |newtonPulledWeight L r (w j) k| ≤ κ * (c.hbar * ‖k‖))
    (ρ : Fin d → ℝ)
    (hSupp : ∀ j,
      (ρ j = 0 ∧ ∃ M : ℝ, ∀ k, newtonPulledWeight L r (w j) k ≠ 0 → ‖k‖ ≤ M) ∨
      (∀ k, newtonPulledWeight L r (w j) k = ρ j * (c.hbar * ‖k‖))) :
    let x (s : ℝ) (j : Fin d) := newtonReading (f s) L r (w j)
    let Q (s : ℝ) := newtonReadLayer g (x s) A 1 + newtonReadLayer g (x s) (fun j => U j s) 2
    ContinuousOn (fun s => fderiv ℝ g (x s) ρ) I ∧
      ∃ R : ℝ → ValidAmp → Amp, BroadDifferential I R ∧ ∀ s ∈ I,
        BroadHessianAt c
          (fun v => (fderiv ℝ g (x s) ρ) • (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) v.val) +
            R s v) (Q s) := by
  intro x Q
  let W (j : Fin d) := newtonPulledWeight L r (w j)
  let u (s : ℝ) (j : Fin d) := Complex.I • weightAmp (W j) (f s)
  let p (v : ValidAmp) : Amp := Complex.I • weightAmp (fun k => c.hbar * ‖k‖) v.val
  let R₁ (j : Fin d) (v : ValidAmp) : Amp := Complex.I • weightAmp (W j) v.val - ρ j • p v
  have hx : ContinuousOn x I := h.centre
  have ha : ContinuousOn (fun s => fderiv ℝ g (x s) ρ) I :=
    ((hg.continuous_fderiv (by simp)).clm_apply (continuous_const (y := ρ))).comp_continuousOn hx
  have hLine (j : Fin d) (s : ℝ) (hs : s ∈ I) : BroadLine c (u s j) (U j s) := h.line j s hs
  have hu := h.directions hf hκ hW
  have hR₁ (j : Fin d) : BroadDifferential I (fun _ => R₁ j) := by
    rcases hSupp j with ⟨hZero, hBound⟩ | hGlobal
    · change BroadDifferential I (fun _ v => R₁ j v)
      simpa only [R₁, hZero, zero_smul, sub_zero] using
        high_reading_differential c (hw' j) hκ (hW j) hBound I
    · have hExact (v : ValidAmp) : Complex.I • weightAmp (W j) v.val = ρ j • p v := by
        funext k i
        simp only [W, p, weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
          hGlobal, Complex.ofReal_mul]
        ring
      change BroadDifferential I (fun _ v => R₁ j v)
      simpa only [R₁, hExact, sub_self] using BroadDifferential.zero I
  let R (s : ℝ) (v : ValidAmp) :=
    newtonReadDirection g (x s) (fun j => R₁ j v) + highReadVariation g (x s) (u s) v
  refine ⟨ha, R, (high_read_first_differential hg hx hR₁).add
    (high_read_variation_differential hg hx hu), ?_⟩
  intro s hs
  have hAdditive (j : Fin d) :
      BroadHessianAt c (fun v => ρ j • p v + R₁ j v) (A j) := by
    intro v hv
    have hSplit : ρ j • p v + R₁ j v = Complex.I • weightAmp (W j) v.val := by
      dsimp only [R₁]
      abel
    change BroadHessian c v.val (ρ j • p v + R₁ j v) (A j)
    rw [hSplit]
    exact high_additive_hessian c (hw' j) hκ (hW j) (h.graph j) v.2 hv
  have hFirst := high_read_first_variation c g (x s) ρ R₁ A hAdditive
  have hSecond := high_read_variation c g (x s) (u s) (fun j => U j s) (fun j => hLine j s hs)
  change BroadHessianAt c (fun v => (fderiv ℝ g (x s) ρ) • p v + R s v) (Q s)
  simpa only [R, Q, p, add_assoc] using hFirst.add hSecond

end QG.Scalar.Fields
