import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentWickKernel
import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentWaitSuffix

/-! Closing the fixed-scale initial cut estimate on the original incident bands. -/

noncomputable section

namespace QG.Scalar.Fields
open ScalarModel QG.Boson Recognition QG.Spectral
open private clipSpectrum clipMomentGraph_iff from QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentWickKernel

variable {c : Constants} {x : Realized c}

/-- Uniform initial estimates on the literal dilated finite-band vectors
give the full laboratory input comparison. The graph-core extension is
performed on the undilated incident bands before undoing the fixed dilation. -/
theorem response_initial_cut_of_dilated_bands (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hBands : ∀ (n : ℕ) (v y : x.H.E), x.F.energy.P (band freq n) v = v →
      Graph (x.F.energy.power (23 / 15)) v y →
      let u := x.J.symm (x.F.scaling L v)
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1 / 2)) u z ∧
        ResponseMomentGraph S 2 u m ∧ ‖z‖ + ‖m‖ ≤ C * ‖y‖) :
    let D := (max 1 L) ^ (23 / 15 : ℝ)
    ∀ u y : x.H.E, Graph (x.F.energy.power (23 / 15)) u y →
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.J.symm u) z ∧
        ResponseMomentGraph S 2 (x.J.symm u) m ∧ ‖z‖ + ‖m‖ ≤ (2 * C * D) * ‖y‖ := by
  intro D u y hy
  let I := x.F.energy
  let E := (S.fock c.hbar).energy
  let U := (x.F.scaling L).trans x.J.symm
  let T := unitaryOp U
  have hCore := responseFiniteBands_core I (23 / 15)
  have hInv : I.graphBound (23 / 15) ((x.F.scaling L).symm u) (D * ‖y‖) := by
    change x.F.energy.graphBound (23 / 15) ((x.F.scaling L).symm u) (D * ‖y‖)
    rw [hF] at hy ⊢
    exact sharpReturn_inverseScaling_power c S hL (by norm_num) hy
  obtain ⟨v, hv, hvn⟩ := hInv
  have hHalf : ∃ z, Graph (E.power (1 / 2)) (T ((x.F.scaling L).symm u)) z ∧ ‖z‖ ≤ C * ‖v‖ := by
    apply extendGraphBound hCore (multClosed E (powerMeas (1 / 2))) T hC ?_ hv
    rintro w ⟨n, hw⟩ o ho
    obtain ⟨z, m, hz, _, hn⟩ := hBands n w o hw ho
    exact ⟨z, hz, (le_add_of_nonneg_right (norm_nonneg m)).trans hn⟩
  have hMoment :
      ∃ m, Graph ((clipSpectrum S).power 1) (T ((x.F.scaling L).symm u)) m ∧ ‖m‖ ≤ C * ‖v‖ := by
    apply extendGraphBound hCore (multClosed (clipSpectrum S) (powerMeas 1)) T hC ?_ hv
    rintro w ⟨n, hw⟩ o ho
    obtain ⟨z, m, _, hm, hn⟩ := hBands n w o hw ho
    exact ⟨m, (clipMomentGraph_iff S _ _).mp hm, (le_add_of_nonneg_left (norm_nonneg z)).trans hn⟩
  have hApply : T ((x.F.scaling L).symm u) = x.J.symm u := by
    change x.J.symm (x.F.scaling L ((x.F.scaling L).symm u)) = x.J.symm u
    rw [LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨z, hz, hzn⟩ := hHalf
  obtain ⟨m, hm, hmn⟩ := hMoment
  rw [hApply] at hz hm
  refine ⟨z, m, hz, (clipMomentGraph_iff S _ _).mpr hm, ?_⟩
  have hn := mul_le_mul_of_nonneg_left hvn hC
  calc
    _ ≤ C * (D * ‖y‖) + C * (D * ‖y‖) := add_le_add (hzn.trans hn) (hmn.trans hn)
    _ = _ := by ring

/-- On the actual laboratory input, the inverse field identification
starts with the inverse particle map and traverses all assigned factors.
This identity also applies to the literal dilated incident vectors. -/
theorem response_assigned_initial_cut_eq {f : Factors x} (h : Assigned x f) (u : x.H.E) :
    x.J.symm u = f.emission.symm (f.occupied.symm (f.clockRotation
      (f.binding.symm (f.placement.symm (f.regular.symm (f.particle.symm u)))))) := by
  rw [h.2.1]
  rfl

/-- An ordinary raised cap alone cannot supply the order-`23/15`
clipped moment. The violating configurations fill a nonempty open set
in one actual shell rather than a single degenerate momentum tuple. -/
theorem response_ordinary_cap_without_clipped_bound (C : ℝ) :
    ∃ A ≥ (1 : ℝ), ∃ (n : ℕ) (D : Set (Shell n)), IsOpen D ∧ D.Nonempty ∧
      ∀ k ∈ D, (∑ i, ‖k i‖) ≤ A ^ (5 / 3 : ℝ) ∧
        C * A ^ (23 / 15 : ℝ) < responseMomentObservable.value n k := by
  let m := (1 / 2 : ℝ) ^ (23 / 15 : ℝ)
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨j, hj⟩ := exists_nat_gt (max 1 (C / m))
  let b : ℝ := j
  have hb : 1 ≤ b := (le_max_left _ _).trans hj.le
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hCb : C < b * m := (div_lt_iff₀ hm).mp ((le_max_right _ _).trans_lt hj)
  have hb2 : b ≤ b^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hb) hb₀.le]
  let n := j^25
  let D : Set (Shell n) := {k | ∀ i, ‖k i‖ ∈ Set.Ioo (1 / 2 : ℝ) 1}
  have hA₅ : (b^15) ^ (5 / 3 : ℝ) = b^25 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb₀.le,
      show ((15 : ℕ) : ℝ) * (5 / 3) = (25 : ℕ) by norm_num, Real.rpow_natCast]
  have hA₂₃ : (b^15) ^ (23 / 15 : ℝ) = b^23 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb₀.le,
      show ((15 : ℕ) : ℝ) * (23 / 15) = (23 : ℕ) by norm_num, Real.rpow_natCast]
  refine ⟨b^15, one_le_pow₀ hb, n, D, ?_, ?_, ?_⟩
  · have hD : D = ⋂ i : Fin n, (fun k : Shell n => ‖k i‖) ⁻¹' Set.Ioo (1 / 2 : ℝ) 1 := by
      ext k
      simp [D]
    rw [hD]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage ((continuous_apply i).norm)
  · let u : Space3 := EuclideanSpace.single (0 : Axis) (3 / 4 : ℝ)
    have hu : ‖u‖ = 3 / 4 := by norm_num [u, EuclideanSpace.single, PiLp.norm_single]
    exact ⟨fun _ => u, fun i => by change ‖u‖ ∈ Set.Ioo _ _; rw [hu]; norm_num⟩
  · intro k hk
    have hN : (n : ℝ) = b^25 := by simp only [n, b, Nat.cast_pow]
    refine ⟨?_, ?_⟩
    · rw [hA₅, ← hN]
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
        Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin n => (1 : ℝ)) (fun i _ => (hk i).2.le)
    · have hMoment : (n : ℝ) * m ≤ responseMomentObservable.value n k := by
        change (n : ℝ) * m ≤ ∑ i, responseRemovalLeg (k i)
        calc
          _ = ∑ _ : Fin n, m := by simp [nsmul_eq_mul]
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro i _
            rw [responseRemovalLeg, ite_eq_left ((hk i).2.le.trans (by norm_num))]
            exact Real.rpow_le_rpow (by norm_num) (hk i).1.le (by norm_num)
      refine lt_of_lt_of_le ?_ hMoment
      rw [hA₂₃, hN]
      calc
        C * b^23 < (b^2 * m) * b^23 := mul_lt_mul_of_pos_right
          (hCb.trans_le (mul_le_mul_of_nonneg_right hb2 hm.le)) (pow_pos hb₀ _)
        _ = b^25 * m := by ring

end QG.Scalar.Fields
