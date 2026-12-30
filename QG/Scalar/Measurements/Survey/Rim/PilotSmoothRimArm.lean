import QG.Scalar.Measurements.Survey.Rim.PilotSmoothTrain
import QG.Scalar.Measurements.Survey.Apparatus.PilotStationaryRimArm
import QG.Scalar.Measurements.Survey.Apparatus.PilotNumberCutSample

/-! The stationary rim arm with compact smooth switch pieces at the registered level count.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Interval NNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Recognition QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel.Stations (levels frequency gridScale)
open private rimAxis rimAxis_valid rimSaturation rimSaturation_norm_symmetric
  rimQuadratic_nonneg scaled_profile_zero from QG.Scalar.Measurements.Survey.Apparatus.PilotStationaryRimArm

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}

/-- Positive stationary Hamiltonians on the original TT axis, with
the signed pulse, the exact sum of positive offsets, the common
registered grid sample and the physical integral equation. -/
theorem exists_pilotSmoothRimArm (hL : 0 < L) {N : ℕ} {M : ℝ}
    (hN : max 2 ⌈2 * M⌉₊ ≤ N)
    (D : PilotSettings.Design) (i : Fin 6) (hi : i.val < 2) (f : TT)
    {K : ℝ} (hK : 0 < K) (start : ℝ) {h₀ : ℝ → ℝ} (shape : ScalarModel.Stations.probeShape h₀)
    (train : StationRimTrain h₀) (hScale : K ≤ M * frequency N i)
    {B : ℝ} (hB : ∀ s, |D.saturation s| ≤ B)
    (hOffset : ∀ j, B * |train.weight j| ≤ D.offset i) :
    ∃ a : Arm w L,
      a.start = start ∧ a.P = levels N i K ∧ a.P = ⌊(N : ℝ)^4 * gridScale N / K⌋₊ ∧
      K * (a.stop - a.start) = D.rimX (decide (i ≠ 0)) * gridScale N ∧
      a.h = (fun t => h₀ ((t-a.start)/(a.stop-a.start))/(a.stop-a.start)) ∧
      (∀ t, a.axis t = if i = 0 then Real.sqrt (c.hbar/K) • amplitude c.hbar ((f,0),0)
        else Real.sqrt (c.hbar*K) • amplitude c.hbar (0,f,0)) ∧
      (∀ t, a.cut t = 1) ∧
      (∀ t, a.generator t = (w.Φ (dilate L (a.axis t))).bounded
        (fun r => ↑(Real.sqrt a.P * D.saturation (r/Real.sqrt a.P)))) ∧
      stationRimOffset a train (D.offset i) ∧
      a.sample = pilotRegisterSample ∧ (∀ j : Fin a.P,
        a.weights j = pilotRegisterSample ((j.val : ℝ) / a.P) /
          Real.sqrt (∑ k : Fin a.P, pilotRegisterSample ((k.val : ℝ) / a.P)^2)) ∧
      (∀ j v, Continuous (fun t => a.U j t v)) ∧
      (∀ r < a.P, a.branch r =
        ∑ j, ((a.weights j / Real.sqrt a.P : ℝ) * cis (-2*Real.pi*r*j.val/a.P)) •
          unitaryOp (a.U j (L*a.stop))) := by
  have hNp : 0 < N := by omega
  obtain ⟨hsmooth, hsupport, hsampled⟩ := pilotRegisterSample_inputs hN i hK hScale
  let sample := pilotRegisterSample
  let p := levels N i K
  let τ := D.rimX (decide (i ≠ 0)) * gridScale N / K
  have hz : 0 < gridScale N := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hNp) _
  have hτ : 0 < τ := div_pos (mul_pos (D.rimXPositive _) hz) hK
  have hdiff : start + τ - start = τ := by ring
  let h (t : ℝ) := h₀ ((t-start)/τ)/τ
  have hh (n : ℕ) : ContDiff ℝ n h :=
    ((shape.1 n).comp (by fun_prop)).div_const _
  have hSupp : tsupport h ⊆ Icc start (start+τ) := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra ht'
    exact ht (by simp [h, scaled_profile_zero shape.2.1 hτ ht'])
  let axis := rimAxis (c := c) i K f
  let gen := (w.Φ (dilate L axis)).bounded (rimSaturation D p)
  obtain ⟨hGen, hSymm⟩ := rimSaturation_norm_symmetric (w := w) (L := L) D axis p hB
  let offset (t : ℝ) := (c.hbar / L * ((p : ℝ) / τ)) *
    train.offsetProfile (D.offset i) ((t / L - start) / τ)
  let force (j : Fin p) (t : ℝ) := -c.hbar/L * Real.sqrt j.val * h (t/L)
  let V (j : Fin p) (t : ℝ) := offset t • (1 : Op x.H) + force j t • gen
  have hOff : 0 ≤ c.hbar / L * ((p : ℝ) / τ) :=
    mul_nonneg (div_nonneg c.quantum.le hL.le) (div_nonneg (Nat.cast_nonneg _) hτ.le)
  have hDom (j : Fin p) (t : ℝ) : |force j t| * ‖gen‖ ≤ offset t := by
    let u := (t/L-start)/τ
    have hMono : Real.sqrt j.val * ‖gen‖ ≤ (p : ℝ) * B := calc
      _ ≤ Real.sqrt p * (Real.sqrt p * B) :=
        mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr j.isLt.le)) hGen
          (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by rw [← mul_assoc, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      |force j t| * ‖gen‖ =
          (c.hbar/L/τ) * ((Real.sqrt j.val * ‖gen‖) * |h₀ u|) := by
        simp only [force, h, u, abs_mul, abs_div, abs_neg, abs_of_pos c.quantum,
          abs_of_pos hL, abs_of_pos hτ, abs_of_nonneg (Real.sqrt_nonneg _)]
        ring
      _ ≤ (c.hbar/L/τ) * (((p : ℝ) * B) * |h₀ u|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMono (abs_nonneg _))
          (div_nonneg (div_nonneg c.quantum.le hL.le) hτ.le)
      _ = (c.hbar/L*((p : ℝ)/τ)) * (|h₀ u| * B) := by ring
      _ ≤ offset t := mul_le_mul_of_nonneg_left
        (train.dominates ((abs_nonneg _).trans (hB 0)) hOffset u) hOff
  have hV (j : Fin p) : Continuous (V j) := by
    have hoff : Continuous offset := continuous_const.mul
      ((train.offsetProfile_smooth (D.offset i)).continuous.comp (by fun_prop))
    have hforce : Continuous (force j) := continuous_const.mul ((hh 0).continuous.comp (by fun_prop))
    exact (hoff.smul continuous_const).add (hforce.smul continuous_const)
  have hSym (j : Fin p) (t : ℝ) : IsSelfAdjoint (V j t) := by
    have hStar : star gen = gen := hSymm.star_eq
    simp [V, IsSelfAdjoint, star_add, star_smul, hStar]
  have hCompact (j : Fin p) : HasCompactSupport (V j) := by
    refine (isCompact_Icc (a := L*start) (b := L*(start+τ))).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ isClosed_Icc)
    intro t ht
    by_contra ho
    have ho' : t/L ∉ Icc start (start+τ) := by
      intro hm
      exact ho ⟨by simpa only [mul_comm L] using (le_div_iff₀ hL).mp hm.1,
        by simpa only [mul_comm L] using (div_le_iff₀ hL).mp hm.2⟩
    exact ht (by simp [V, offset, force, h, scaled_profile_zero shape.2.1 hτ ho',
      scaled_profile_zero (train.offsetProfile_support (D.offset i)) hτ ho'])
  have hFlight (j : Fin p) :
      ∃ U : ℝ → Unitary x.H x.H, (∀ v, Continuous (fun t => U t v)) ∧
        ∀ t v, let g := fun s => x.wait (L*start-s) (V j s (U s v))
          IntervalIntegrable g volume (L*start) t ∧
            x.wait (L*start-t) (U t v) =
              v + (-Complex.I/c.hbar) • (∫ s in (L*start)..t, g s) := by
    obtain ⟨M, hM⟩ := (hCompact j).exists_bound_of_continuous (hV j)
    exact pilotFlight_of_bounded_continuous (x := x) (B := M.toNNReal)
      (fun t => (hM t).trans M.le_coe_toNNReal) (hV j) (hSym j) (L*start)
  choose U hU hFlight using hFlight
  let mass := ∑ j : Fin p, sample ((j.val : ℝ)/p)^2
  have hMass : 0 < mass := by
    obtain ⟨j, hj⟩ := hsampled
    exact (sq_pos_of_ne_zero hj).trans_le
      (Finset.single_le_sum (f := fun k : Fin p => sample ((k.val : ℝ)/p)^2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j))
  let weights (j : Fin p) := sample ((j.val : ℝ)/p) / Real.sqrt mass
  have hnorm : (∑ j, weights j ^ 2) = 1 := by
    simp_rw [weights, div_pow]
    rw [← Finset.sum_div, Real.sq_sqrt hMass.le, div_self hMass.ne']
  let a : Arm w L :=
    { start := start
      stop := start + τ
      forward := lt_add_of_pos_right _ hτ
      h := h
      axis := fun _ => axis
      valid := ⟨hh, hSupp, fun _ => rimAxis_valid _ _ _⟩
      P := p
      sample := sample
      bump := ⟨hsmooth, hsupport⟩
      weights := weights
      normalized := ⟨hnorm, (Real.sqrt mass)⁻¹, inv_pos.mpr (Real.sqrt_pos.2 hMass),
        fun _ => by simp only [weights, div_eq_mul_inv, mul_comm]⟩
      generator := fun _ => gen
      H := V
      cut := fun _ => 1
      projection := fun _ => by simp
      offset := offset
      force := fun j t => ⟨by simp [V, force], rimQuadratic_nonneg gen (hDom j t)⟩
      U := U
      flight := fun j t _ v => hFlight j t v }
  refine ⟨a, rfl, rfl, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, rfl,
    fun _ => rfl, hU, ?_⟩
  · simp [a, p, levels, hi]
  · change K * (start + τ - start) = _
    rw [hdiff, mul_comm, div_mul_cancel₀ _ hK.ne']
  · change h = (fun t => h₀ ((t-start)/(start+τ-start))/(start+τ-start))
    rw [hdiff]
  · change offset = fun t => (c.hbar / L * ((p : ℝ) / (start+τ-start))) *
      train.offsetProfile (D.offset i) ((t/L-start)/(start+τ-start))
    rw [hdiff]
  · intro r hr
    simp only [Arm.branch, ite_eq_left hr]

end QG.Scalar.Measurements.Stations
