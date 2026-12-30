import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierGlobalDuhamelEntrance

/-! The order-preserving increment estimate for an entrance with a Newton tail. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private continuousAt_cylinderConfigurationFlux from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderWaveBudget

set_option maxHeartbeats 2500000 in
theorem enorm_cylinderConfigurationIncrement_split_le {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s n : ℕ) {ε : ℝ} (hε : |ε| ≤ 1) {m : ℕ} (hm : m ≤ 22)
    (Q t : ℝ) (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
    (j : ReducedComponent) (z v : CylinderL2) {V G : ModeDensity}
    (hV : ∀ l, Measurable (V l)) (hG : ∀ l, Measurable (G l))
    (hz : ⇑z =ᵐ[phaseFrequencyMeasure] fun p => V p.1 p.2)
    (hv : ⇑v =ᵐ[phaseFrequencyMeasure] fun p => G p.1 p.2)
    (B₀ B₁ : ℝ≥0∞) (hB₀ : modeSourceNorm 45 2 V ≤ B₀) (hB₁ : CarrierSlowBound Q 2 G B₁)
    (hu : ContinuousOn u (uIcc 0 t))
    (hFit : ∀ x ∈ uIcc 0 t, P.Fits s (configurationSources s n a (u x)) ∧
      M.Fits s (configurationSources s n a (u x)) ∧
      ‖cylinderMassSource M s (configurationSources s n a (u x))‖ < 1)
    (gTail : Axis → CylinderL2) (bTail : Axis → ℝ)
    (hTail : ∀ i, 0 ≤ bTail i ∧
      eLpNorm (cylinderRescaledMode ε m (fun l k => cylinderCut n (gTail i) (l,k)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (bTail i))
    (hDu : cylinderCut n z + u t (.inl j) =
      cylinderCutWaveCos Q n t (cylinderCut n z) + cylinderCutWaveSine Q n t (cylinderCut n v) +
      ∫ x in 0..t, cylinderCutWaveSine Q n (t-x) (cylinderCompressedWaveForcing P M s n Q a (u x) j +
        ∑ i : Axis, cylinderCutDerivative Q n i (cylinderCut n (gTail i))))
    (g : Axis → Index → ℝ → ℝ) (f : ℝ → ℝ)
    (hg : ∀ i b, ContinuousOn (g i b) (uIcc 0 t)) (hf : ContinuousOn f (uIcc 0 t))
    (hgp : ∀ x ∈ uIcc 0 t, ∀ i b, 0 ≤ g i b x ∧
      eLpNorm (cylinderRescaledMode ε m
        (fun l k => cylinderConfigurationFlux P s n a (u x) j i b (l,k)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (g i b x))
    (hfp : ∀ x ∈ uIcc 0 t, 0 ≤ f x ∧
      eLpNorm (cylinderRescaledMode ε m (carrierDividedMode Q
        (fun l k => cylinderConfigurationRemainder P M s n Q a (u x) j (l,k))))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (f x)) :
    ‖cylinderCutRescaledWeight ε m n (u t (.inl j))‖ₑ ≤
      (2 * B₀ + ENNReal.ofReal (1 + |t|) * B₁) +
        ENNReal.ofReal (∫ x in uIoc 0 t, (∑ i : Axis, ∑ b : Index, g i b x) + (1 + |t|) * f x) +
        ENNReal.ofReal (|t| * ∑ i : Axis, bTail i) := by
  let W := cylinderCutRescaledWeight ε m n
  let S := cylinderCutWaveSine Q n t
  let C := cylinderCutWaveCos Q n t
  let F (x : ℝ) := cylinderCompressedWaveForcing P M s n Q a (u x) j
  let L (i : Axis) (b : Index) (x : ℝ) := cylinderConfigurationFlux P s n a (u x) j i b
  let R (x : ℝ) := cylinderConfigurationRemainder P M s n Q a (u x) j
  have hL (i : Axis) (b : Index) : ContinuousOn (L i b) (uIcc 0 t) := by
    intro x hx
    exact (continuousAt_cylinderConfigurationFlux P s n a (u x) (hFit x hx).1 j i b).comp_continuousWithinAt
      (hu x hx)
  have hR : ContinuousOn R (uIcc 0 t) := by
    have hF : ContinuousOn F (uIcc 0 t) := by
      intro x hx
      have h := hFit x hx
      exact (continuousWithinAt_pi.mp ((contDiffAt_cylinderCompressedField P M s n Q a
        h.1 h.2.1 h.2.2).continuousAt.comp_continuousWithinAt (hu x hx)) _).sub
        ((continuousOn_finsetSum _ fun i _ =>
          (cylinderCutDerivative Q n i).continuous.comp_continuousOn
            (continuousOn_pi.mp hu _)) x hx)
    exact hF.sub (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun b _ =>
        (cylinderCutDerivative Q n i).continuous.comp_continuousOn (hL i b))
  have hSplit (x : ℝ) : F x =
      (∑ i : Axis, ∑ b : Index, cylinderCutDerivative Q n i (L i b x)) + R x := by
    simp [R, L, F, cylinderConfigurationRemainder]
  let J := ∫ x in (0 : ℝ)..t, cylinderCutWaveSine Q n (t-x)
    ((∑ i : Axis, ∑ b : Index, cylinderCutDerivative Q n i (L i b x)) + R x)
  let D := ∑ i : Axis, cylinderCutDerivative Q n i (cylinderCut n (gTail i))
  let JT := ∫ x in (0 : ℝ)..t, cylinderCutWaveSine Q n (t-x) D
  have hSine : Continuous (fun x : ℝ => cylinderCutWaveSine Q n (t-x)) := by
    exact (continuous_iff_continuousAt.mpr fun x =>
      (cylinderCutWaveSine_hasDerivAt Q n x).continuousAt).comp (continuous_const.sub continuous_id)
  have hF : ContinuousOn F (uIcc 0 t) := by
    have h : F = fun x => (∑ i : Axis, ∑ b : Index, cylinderCutDerivative Q n i (L i b x)) + R x :=
      funext hSplit
    rw [h]
    exact (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun b _ =>
      (cylinderCutDerivative Q n i).continuous.comp_continuousOn (hL i b)).add hR
  have hRegular : IntervalIntegrable (fun x => cylinderCutWaveSine Q n (t-x) (F x)) volume 0 t :=
    (hSine.continuousOn.clm_apply hF).intervalIntegrable
  have hTailInt : IntervalIntegrable (fun x => cylinderCutWaveSine Q n (t-x) D) volume 0 t :=
    (hSine.continuousOn.clm_apply
    (continuousOn_const : ContinuousOn (fun _ : ℝ => D) (uIcc 0 t))).intervalIntegrable
  have hIncr : u t (.inl j) =
      ((C (cylinderCut n z) - cylinderCut n z + S (cylinderCut n v)) + J) + JT := by
    have he := hDu
    change cylinderCut n z + u t (.inl j) = C (cylinderCut n z) + S (cylinderCut n v) +
      ∫ x in (0 : ℝ)..t, cylinderCutWaveSine Q n (t-x) (F x + D) at he
    simp only [map_add, intervalIntegral.integral_add hRegular hTailInt] at he
    have hJ : J = ∫ x in (0 : ℝ)..t, cylinderCutWaveSine Q n (t-x) (F x) := by
      simp only [J, ← hSplit]
    rw [← hJ] at he
    rw [← add_left_cancel_iff (a := cylinderCut n z), he]
    dsimp only [JT]
    abel
  rw [hIncr, map_add, map_add]
  refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add
    (enorm_cylinderCutRescaledWeight_homogeneous_le hε hm n Q t z v hV hG hz hv B₀ B₁ hB₀ hB₁)
    ?_)) ?_)
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      (norm_cylinderCutRescaledWeight_integral_wave_le ε m n Q t L R g f hL hR hg hf hgp hfp)
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_cylinderCutRescaledWeight_entrance_tail_le ε m n Q t gTail bTail hTail)

end QG.Scalar.Geometry.AuxiliaryPrice
