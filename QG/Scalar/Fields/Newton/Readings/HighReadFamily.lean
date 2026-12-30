import QG.Scalar.Fields.Newton.Readings.HighReadJoint
import QG.Scalar.Fields.Newton.Readings.NewtonReadColumns
import QG.Scalar.Fields.Newton.Readings.NewtonReadCoordinate

/-! A fixed laboratory reading along a continuous weighted centre path. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open private weightAmp_budget labelWeight_nonneg labelWeight_ge_one frequency_labelWeight_le
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The pulled additive part is constant along the path. Together with the
continuous Stone line it acts as the exact centred reading on every joint
core vector in the laboratory frame. -/
theorem high_read_family (c : Constants) {L r κ K : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hκ : 0 ≤ κ) (hK : L/r*κ ≤ K)
    {w : Space3 → ℝ} (hw : Measurable w) (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖))
    {I : Set ℝ} (hI : IsCompact I) {f : ℝ → Amp} (hf : ∀ s, Amplitude (f s))
    (hfW : ∀ s m, Amplitude (weightAmp (labelWeight m) (f s)))
    (hc : ∀ m, ContinuousOn (fun s => ampLp (weightAmp (labelWeight m) (f s))) I) :
    let S := completedSectors
    let J := S.jointEnergy c.hbar 1
    let E := (S.fock c.hbar).energy
    let w' := newtonPulledWeight L r w
    let hw' := (newton_pulled_weight (c := c) hL hr hw hW).1
    ∃ (A : Module.End ℂ (movingEnergyCore J)) (B : ℝ → Module.End ℂ (movingEnergyCore J)),
      (∀ v, Graph (Spectrum.operator ((sharpAdditiveObservable w' hw').spectral S)) v.1 (A v).1) ∧
      (∀ m, movingCoreBound A m (m+1) K) ∧
      (∀ G : Spectrum completedHilbert, G = J ∨ G = E → ∀ p, BroadImaginary J G p A 0) ∧
      BroadRegular J I 1 B ∧
      ∀ s ∈ I, BroadLine c (Complex.I • weightAmp w' (f s)) (B s) ∧
        let V := (S.displacement (L • f s)).trans (S.scaling L)
        let T := ((L⁻¹ : ℝ) : ℂ) • B s + ((L⁻¹ : ℝ) : ℂ)^2 • A
        ∀ v n, ∀ᵐ k ∂volume, S.wave n (V (T v).val) k =
          (((∑ j, w (k j)) / r - newtonReading (f s) L r w : ℝ) : ℂ) • S.wave n (V v.val) k := by
  intro S J E w' hw'
  let price := L/r*κ
  have hPrice : 0 ≤ price := by dsimp only [price]; positivity
  have hDom (k : Space3) : |w' k| ≤ price * (c.hbar * ‖k‖) :=
    (newton_pulled_weight (c := c) hL hr hw hW).2.1 k
  obtain ⟨A,hA,hAPrice,hForm⟩ := high_read_joint c hw' hPrice hDom
  obtain ⟨B,hLine,hRegular,_⟩ := high_read_line c hw' hPrice hDom hI hf hfW hc
  obtain ⟨_,_,hColumns⟩ := newton_read_columns S c 0
  refine ⟨A,B,hA,fun m => movingCoreBound_mono hK (hAPrice m),hForm,hRegular,?_⟩
  intro s hs
  refine ⟨hLine s hs,?_⟩
  intro V T v n
  let ι := newtonJointToFree S c
  have hDom' (k : Space3) : |w' k| ≤ (1+price) * (c.hbar * ‖k‖) :=
    (hDom k).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity [c.quantum]))
  obtain ⟨A',X,B',hX,hA',hB',_⟩ := hColumns (show 0 < 1+price by positivity) hw' hDom' (hf s) (hfW s)
  have hRestrictA : BroadRestriction c A A' := fun z => graphUnique (hA z) (hA' (ι z))
  have hRestrictB := (hLine s hs).restrict hX hB'
  let a : ℂ := ((L⁻¹ : ℝ) : ℂ)
  have hRestrict : BroadRestriction c T (a • B' + a^2 • A') :=
    (hRestrictB.smul a).add (hRestrictA.smul (a^2))
  have hWave := newton_read_coordinate S hL hr hκ hw hW (hf s) (hfW s)
    A' B' X hX hA' hB' (ι v) n
  change (∀ᵐ k ∂volume, S.wave n (V (((a • B' + a^2 • A') (ι v)).val)) k = _) at hWave
  rw [← hRestrict v] at hWave
  exact hWave

/-- The classical reading is continuous when the centre and its first
label-weighted amplitude are continuous in their Hilbert norms. -/
theorem high_read_centre_continuous (c : Constants) {L r κ : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hκ : 0 ≤ κ) {w : Space3 → ℝ} (hw : Measurable w)
    (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖))
    {I : Set ℝ} {f : ℝ → Amp} (hf : ∀ s, Amplitude (f s))
    (hfW : ∀ s, Amplitude (weightAmp (labelWeight 1) (f s)))
    (hc : ContinuousOn (fun s => ampLp (f s)) I)
    (hcW : ContinuousOn (fun s => ampLp (weightAmp (labelWeight 1) (f s))) I) :
    ContinuousOn (fun s => newtonReading (f s) L r w) I := by
  let price := L/r*κ
  let w' := newtonPulledWeight L r w
  obtain ⟨hw',hDom,_⟩ := newton_pulled_weight (c := c) hL hr hw hW
  have hPrice : 0 ≤ price := by dsimp only [price]; positivity
  have hBudget {a : Amp} (ha : Amplitude a) (haW : Amplitude (weightAmp (labelWeight 1) a)) :
      Amplitude (weightAmp w' a) ∧
        normAmp (weightAmp w' a) ≤ price*c.hbar*normAmp (weightAmp (labelWeight 1) a) := by
    apply weightAmp_budget ha hw' haW (mul_nonneg hPrice c.quantum.le)
    intro k
    rw [abs_of_nonneg (labelWeight_nonneg 1 k)]
    have hFreq : c.hbar * ‖k‖ ≤ c.hbar * labelWeight 1 k :=
      (le_mul_of_one_le_right (mul_nonneg c.quantum.le (norm_nonneg _)) (labelWeight_ge_one 0 k)).trans
        (frequency_labelWeight_le c.quantum.le (by decide : 0+1 ≤ 1) k)
    exact (hDom k).trans ((mul_le_mul_of_nonneg_left hFreq hPrice).trans_eq (mul_assoc ..).symm)
  have hValid (s : ℝ) := (hBudget (hf s) (hfW s)).1
  have hCont : ContinuousOn (fun s => ampLp (weightAmp w' (f s))) I := by
    intro t ht
    apply (ampLp_tendsto hValid (hValid t)).2
    have hInput := (ampLp_tendsto hfW (hfW t)).1 (hcW t ht)
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun s => ?_)
      (by simpa only [mul_zero] using hInput.const_mul (price*c.hbar))
    have hSub : Amplitude (weightAmp (labelWeight 1) (f s - f t)) := by
      rw [weightAmp_sub]
      exact amplitude_sub (hfW s) (hfW t)
    simpa only [weightAmp_sub] using (hBudget (amplitude_sub (hf s) (hf t)) hSub).2
  have hInner : ContinuousOn (fun s => (⟪ampLp (f s), ampLp (weightAmp w' (f s))⟫_ℂ).re) I :=
    Complex.continuous_re.comp_continuousOn (hc.inner hCont)
  refine hInner.congr fun s _ => ?_
  exact (congrArg Complex.re (ampLp_inner (hf s) (hValid s))).symm

end QG.Scalar.Fields
