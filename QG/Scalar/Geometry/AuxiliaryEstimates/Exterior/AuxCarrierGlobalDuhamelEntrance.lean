import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderWaveBudget

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 2400000 in
/-- The signed Duhamel formula uses only the square-integrable free
entrance and the square-integrable shifted gradients of the retained tail.
The full initial configuration remains the coefficient input `a`. -/
theorem cylinderCompressedIncrement_eq_duhamel_of_split_entrance {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s n : ℕ) (Q t : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (u : ℝ → CylinderReducedState) (j : ReducedComponent) (zFree : CylinderL2)
    (v₀ : ReducedRate → CylinderL2) (gTail : Axis → CylinderL2)
    (hproj : cylinderCut n (u t (.inl j)) = u t (.inl j))
    (h₀ : u 0 (.inl j) = 0) (hv₀ : u 0 (.inr (0, j)) = cylinderCut n (v₀ (0,j)))
    (hgrad₀ : ∀ i : Axis,
      cylinderCut n (v₀ (i.succ,j)) =
        cylinderCutDerivative Q n i (cylinderCut n zFree) + cylinderCut n (gTail i))
    (htraj : ∀ x ∈ uIcc 0 t,
      P.Fits s (configurationSources s n a (u x)) ∧
      M.Fits s (configurationSources s n a (u x)) ∧
      ‖cylinderMassSource M s (configurationSources s n a (u x))‖ < 1 ∧
      (∀ k, HasDerivAt (fun y => u y (.inl k)) (u x (.inr (0,k))) x) ∧
      (∀ k i, u x (.inr (i.succ,k)) = cylinderCut n (v₀ (i.succ,k)) +
        cylinderCutDerivative Q n i (u x (.inl k))) ∧
      (∀ k, HasDerivAt (fun y => u y (.inr (0,k)))
        (cylinderCompressedField P M s n Q a (u x) (.inr (0,k))) x)) :
    cylinderCut n zFree + u t (.inl j) =
      cylinderCutWaveCos Q n t (cylinderCut n zFree) +
      cylinderCutWaveSine Q n t (cylinderCut n (v₀ (0,j))) +
      ∫ x in 0..t, cylinderCutWaveSine Q n (t-x)
        (cylinderCompressedWaveForcing P M s n Q a (u x) j +
          ∑ i : Axis, cylinderCutDerivative Q n i (cylinderCut n (gTail i))) := by
  let z (x : ℝ) := cylinderCut n zFree + u x (.inl j)
  let v (x : ℝ) := u x (.inr (0,j))
  let L := ∑ i : Axis, cylinderCutDerivative Q n i (cylinderCut n (gTail i))
  let F (x : ℝ) := cylinderCompressedWaveForcing P M s n Q a (u x) j + L
  have hz (x : ℝ) (hx : x ∈ uIcc 0 t) : HasDerivAt z (v x) x :=
    ((htraj x hx).2.2.2.1 j).const_add _
  have hg (x : ℝ) (hx : x ∈ uIcc 0 t) (i : Axis) :
      u x (.inr (i.succ,j)) = cylinderCutDerivative Q n i (z x) + cylinderCut n (gTail i) := by
    dsimp only [z]
    rw [(htraj x hx).2.2.2.2.1 j i, hgrad₀, map_add]
    abel
  have hv (x : ℝ) (hx : x ∈ uIcc 0 t) :
      HasDerivAt v (-cylinderCutWaveFrequencySq Q n (z x) + F x) x := by
    refine ((htraj x hx).2.2.2.2.2 j).congr_deriv ?_
    have hdiv : (∑ i : Axis, cylinderCutDerivative Q n i (u x (.inr (i.succ,j)))) =
        -cylinderCutWaveFrequencySq Q n (z x) + L := by
      calc
        _ = ∑ i : Axis, (cylinderCutDerivative Q n i (cylinderCutDerivative Q n i (z x)) +
            cylinderCutDerivative Q n i (cylinderCut n (gTail i))) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hg x hx i, map_add]
        _ = _ := by rw [Finset.sum_add_distrib, sum_cylinderCutDerivative_sq]
    dsimp only [F, cylinderCompressedWaveForcing]
    rw [hdiv]
    abel
  have hc (x : ℝ) (hx : x ∈ uIcc 0 t) : ContinuousWithinAt u (uIcc 0 t) x := by
    apply continuousWithinAt_pi.mpr
    intro k
    rcases k with k | ⟨b,k⟩
    · exact ((htraj x hx).2.2.2.1 k).continuousAt.continuousWithinAt
    · induction b using Fin.cases with
      | zero => exact ((htraj x hx).2.2.2.2.2 k).continuousAt.continuousWithinAt
      | succ i =>
        apply ContinuousWithinAt.congr
          (f := fun y => cylinderCut n (v₀ (i.succ,k)) +
            cylinderCutDerivative Q n i (u y (.inl k)))
        · exact (continuousAt_const.add ((cylinderCutDerivative Q n i).continuous.continuousAt.comp
            ((htraj x hx).2.2.2.1 k).continuousAt)).continuousWithinAt
        · exact fun y hy => (htraj y hy).2.2.2.2.1 k i
        · exact (htraj x hx).2.2.2.2.1 k i
  have hF : ContinuousOn F (uIcc 0 t) := by
    intro x hx
    have h := htraj x hx
    have hfield := (contDiffAt_cylinderCompressedField P M s n Q a h.1 h.2.1 h.2.2.1).continuousAt.comp_continuousWithinAt (hc x hx)
    have hsum : ContinuousOn
        (fun y => ∑ i : Axis, cylinderCutDerivative Q n i (u y (.inr (i.succ,j)))) (uIcc 0 t) :=
      continuousOn_finsetSum _ fun i _ y hy =>
        (cylinderCutDerivative Q n i).continuous.continuousAt.comp_continuousWithinAt
          (continuousWithinAt_pi.mp (hc y hy) (.inr (i.succ,j)))
    exact ((continuousWithinAt_pi.mp hfield (.inr (0,j))).sub (hsum x hx)).add continuousWithinAt_const
  have hp : cylinderCut n (z t) = z t := by simp [z, map_add, cylinderCut_idem, hproj]
  simpa only [z, v, F, L, h₀, hv₀, add_zero] using cylinderCutValue_eq_duhamel Q n t z v F hp hz hv hF


/-- The tail contribution to the configuration increment costs its
shifted spatial gradients in rescaled weighted L² on either time sign. -/
theorem norm_cylinderCutRescaledWeight_entrance_tail_le (ε : ℝ) (m n : ℕ)
    (Q t : ℝ) (gTail : Axis → CylinderL2) (bTail : Axis → ℝ)
    (hTail : ∀ i, 0 ≤ bTail i ∧
      eLpNorm (cylinderRescaledMode ε m (fun l k => cylinderCut n (gTail i) (l,k)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (bTail i)) :
    ‖cylinderCutRescaledWeight ε m n
      (∫ x in 0..t, cylinderCutWaveSine Q n (t-x)
        (∑ i : Axis, cylinderCutDerivative Q n i (cylinderCut n (gTail i))))‖ ≤
      |t| * ∑ i : Axis, bTail i := by
  let G (i : Axis) (b : Index) (_ : ℝ) := if b = 0 then cylinderCut n (gTail i) else 0
  let g (i : Axis) (b : Index) (_ : ℝ) := if b = 0 then bTail i else 0
  have hg (x : ℝ) (_ : x ∈ uIcc 0 t) (i : Axis) (b : Index) :
      0 ≤ g i b x ∧ eLpNorm (cylinderRescaledMode ε m (fun l k => G i b x (l,k)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (g i b x) := by
    by_cases hb : b = 0
    · simpa only [g, G, hb, ite_true] using hTail i
    · simp only [g, G, ite_eq_right hb, le_refl, ENNReal.ofReal_zero, nonpos_iff_eq_zero, true_and]
      apply eLpNorm_eq_zero_of_ae_zero
      filter_upwards [Lp.coeFn_zero ℂ 2 phaseFrequencyMeasure] with p hp
      change (0 : CylinderL2) p = 0 at hp
      obtain ⟨l,k⟩ := p
      simp only [cylinderRescaledMode, hp, mul_zero, Pi.zero_apply]
  have hF (x : ℝ) (_ : x ∈ uIcc 0 t) :
      0 ≤ (0 : ℝ) ∧ eLpNorm (cylinderRescaledMode ε m
        (carrierDividedMode Q (fun l k => (0 : CylinderL2) (l,k))))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal 0 := by
    refine ⟨le_rfl, ?_⟩
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero]
    apply eLpNorm_eq_zero_of_ae_zero
    filter_upwards [Lp.coeFn_zero ℂ 2 phaseFrequencyMeasure] with p hp
    change (0 : CylinderL2) p = 0 at hp
    obtain ⟨l,k⟩ := p
    simp only [cylinderRescaledMode, carrierDividedMode, hp, mul_zero, Pi.zero_apply]
  have h := norm_cylinderCutRescaledWeight_integral_wave_le ε m n Q t G (fun _ => 0) g (fun _ => 0)
    (fun _ _ => continuousOn_const) continuousOn_const (fun _ _ => continuousOn_const)
    continuousOn_const hg hF
  have hG (x : ℝ) : (∑ i : Axis, ∑ b : Index, cylinderCutDerivative Q n i (G i b x)) =
      ∑ i : Axis, cylinderCutDerivative Q n i (cylinderCut n (gTail i)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_sum]
    simp [G]
  simpa [hG, g, setIntegral_const, Real.volume_uIoc, measureReal_def, mul_comm] using h

end QG.Scalar.Geometry.AuxiliaryPrice
