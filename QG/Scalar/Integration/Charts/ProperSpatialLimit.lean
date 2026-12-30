import QG.Scalar.Integration.Charts.ProperSliceRegularity
import QG.Scalar.Integration.Charts.ProperShiftEnd

/-! Pass from compact Hamiltonian tests to an actual proper variation by
controlling the integrated cutoff correction on the spatial end. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Integration

open QG.Canonical.ProperChange QG.ScalarModel

/-- Multiply both ADM smearing slots by the same spatial cutoff. -/
def multiplySmearing (χ : Function3) (m : Potentials) : Potentials :=
  ⟨fun r => χ r * m.u r, fun i r => χ r * m.Y i r⟩

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {old new : Set Four} {p : Four} {G F : ConstrainedFamily c Z u old new p}

/-- The pure-shift correction is integrable for a continuous test direction
at every finite cutoff of the actual moved base. -/
theorem integrable_shiftCutoffDensity_of_continuous (hF : SliceVariation F) {T : SliceData}
    (hTg : ∀ i j, Continuous (fun r => T.1 r i j))
    (hTP : ∀ i j, Continuous (fun r => T.2.1 r i j)) (hTφ : Continuous T.2.2.1)
    {V : Vector3} (hV : ∀ i, Continuous (V i)) {R : ℝ} (hR : 0 < R) :
    Integrable (shiftCutoffDensity (F.movedSlice 0) T (shiftEndCutoff R hR) V) := by
  obtain ⟨A, hA, _, hJets⟩ := exists_smooth_movedSlice hF
  have hline : Continuous (fun r : Space3 => ((0 : ℝ), r)) := continuous_const.prodMk continuous_id
  have hg (i j : Axis) : Continuous (fun r => (F.movedSlice 0).1 r i j) := by
    rw [← hA.eq_of_nhds]
    exact ((hJets 0).1 i j).continuous.comp hline
  have hP (i j : Axis) : Continuous (fun r => (F.movedSlice 0).2.1 r i j) := by
    rw [← hA.eq_of_nhds]
    exact ((hJets 0).2.1 i j).continuous.comp hline
  have hπ : Continuous (F.movedSlice 0).2.2.2 := by
    rw [← hA.eq_of_nhds]
    exact (hJets 0).2.2.2.continuous.comp hline
  have hχ (i : Axis) := QG.Geometry.partialD_continuous ((shiftEndCutoff R hR).contDiff (n := 1)) i
  let D := shiftCutoffDirection (F.movedSlice 0) (shiftEndCutoff R hR) V
  have hDg (i j : Axis) : Continuous (fun r => (D r).metric i j) := by
    exact continuous_finsetSum Finset.univ fun k _ =>
      (((hg k j).mul (hV k)).mul (hχ i)).add (((hg i k).mul (hV k)).mul (hχ j))
  have hDP (i j : Axis) : Continuous (fun r => (D r).momentum i j) := by
    exact continuous_finsetSum Finset.univ fun k _ =>
      ((((hP i j).mul (hV k)).mul (hχ k)).sub (((hP k j).mul (hV i)).mul (hχ k))).sub
        (((hP i k).mul (hV j)).mul (hχ k))
  have hDπ : Continuous (fun r => (D r).pi) :=
    continuous_finsetSum Finset.univ fun i _ => (hπ.mul (hV i)).mul (hχ i)
  let f := shiftCutoffDensity (F.movedSlice 0) T (shiftEndCutoff R hR) V
  have hf : Continuous f := by
    have hLeft := continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => (hDg i j).mul (hTP i j)
    have hRight := continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => (hDP i j).mul (hTg i j)
    have he (r : Space3) : f r = dot3 (D r).metric (T.2.1 r) -
        dot3 (D r).momentum (T.1 r) - (D r).pi * T.2.2.1 r := by
      change QG.Geometry.Hamiltonian.pairing (D r) (directionAt T r) = _
      have hphi : (D r).phi = 0 := rfl
      simp only [QG.Geometry.Hamiltonian.pairing, directionAt, hphi, zero_mul, add_zero]
    rw [show f = _ from funext he]
    exact (hLeft.sub hRight).sub (hDπ.mul hTφ)
  have hK : HasCompactSupport f := by
    apply HasCompactSupport.intro' (isCompact_closedBall (0 : Space3) (2 * R)) Metric.isClosed_closedBall
    intro r hr
    have hOutside : 2 * R < ‖r‖ := lt_of_not_ge fun hin =>
      hr (by simpa only [Metric.mem_closedBall, dist_zero_right] using hin)
    have hz (i : Axis) := shiftEndCutoff_partialD_zero hR i (Or.inr hOutside)
    simp [f, shiftCutoffDensity, shiftCutoffDirection, QG.Geometry.Hamiltonian.pairing, dot3, hz]
  exact hf.integrable_of_hasCompactSupport hK

/-- The signed pure-shift correction is integrable at every finite cutoff. -/
theorem integrable_shiftCutoffDensity_of_variation (hF : SliceVariation F) {V : Vector3}
    (hV : ∀ i, Continuous (V i)) {R : ℝ} (hR : 0 < R) :
    Integrable (shiftCutoffDensity (F.movedSlice 0) F.movedTangent (shiftEndCutoff R hR) V) := by
  obtain ⟨hTg, hTP, hTφ, _⟩ := movedTangent_spatialJets hF 0
  exact integrable_shiftCutoffDensity_of_continuous hF (fun i j => (hTg i j).continuous)
    (fun i j => (hTP i j).continuous) hTφ.continuous hV hR

/-- The full canonical pairing vanishes if the discrepancy between
cutting its density and cutting its generator has vanishing signed volume integral. -/
theorem horizontal_descent_of_cutoff_error (hF : SliceVariation F) (hn : ContDiff ℝ 3 G.smearing.u)
    (hY : ∀ i, ContDiff ℝ 2 (G.smearing.Y i))
    (χ : ℕ → Function3) (hχ : ∀ n, ContDiff ℝ 3 (χ n)) (hK : ∀ n, HasCompactSupport (χ n))
    (hB : ∀ n r, ‖χ n r‖ ≤ 1) (hTop : ∀ r, Tendsto (fun n => χ n r) atTop (𝓝 1))
    {b : ℝ} (hb : CanonicalPairing .integrable G.movedTangent F.movedTangent b)
    (hErr : Tendsto (fun n => ∫ r, pairingDensity
      (sliceGenerator c (F.movedSlice 0) (multiplySmearing (χ n) G.smearing)) F.movedTangent r -
        χ n r * pairingDensity G.movedTangent F.movedTangent r) atTop (𝓝 0)) : b = 0 := by
  let f := pairingDensity G.movedTangent F.movedTangent
  let fχ := fun n r => χ n r * f r
  let Fχ := fun n => pairingDensity
    (sliceGenerator c (F.movedSlice 0) (multiplySmearing (χ n) G.smearing)) F.movedTangent
  have hf : Integrable f := hb.1
  have hfχ (n : ℕ) : Integrable (fχ n) :=
    hf.bdd_mul (hχ n).continuous.aestronglyMeasurable (.of_forall (hB n))
  have hFχ (n : ℕ) : Integrable (Fχ n) ∧ (∫ r, Fχ n r) = 0 :=
    canonicalPairing_compact_smearing_of_variation hF (multiplySmearing (χ n) G.smearing)
      ((hχ n).mul hn) (hK n).mul_right (fun i => ((hχ n).of_le (by decide)).mul (hY i))
      (fun _ => (hK n).mul_right)
  have hpoint : ∀ᵐ r ∂volume, Tendsto (fun n => fχ n r) atTop (𝓝 (f r)) :=
    .of_forall fun r => by simpa only [fχ, one_mul] using (hTop r).mul_const (f r)
  have hBound : ∀ n, ∀ᵐ r ∂volume, ‖fχ n r‖ ≤ ‖f r‖ := fun n => .of_forall fun r => by
    change ‖χ n r * f r‖ ≤ _
    calc
      _ = ‖χ n r‖ * ‖f r‖ := norm_mul _ _
      _ ≤ 1 * ‖f r‖ := mul_le_mul_of_nonneg_right (hB n r) (norm_nonneg _)
      _ = _ := one_mul _
  have hMass := tendsto_integral_of_dominated_convergence (fun r => ‖f r‖)
    (fun n => (hfχ n).aestronglyMeasurable) hf.norm hBound hpoint
  have hEq (n : ℕ) : (∫ r, Fχ n r - fχ n r) = -(∫ r, fχ n r) := by
    rw [integral_sub (hFχ n).1 (hfχ n), (hFχ n).2, zero_sub]
  have hz : Tendsto (fun n => -(∫ r, fχ n r)) atTop (𝓝 0) :=
    hErr.congr (fun n => hEq n)
  exact hb.2.symm.trans (neg_eq_zero.mp (tendsto_nhds_unique hMass.neg hz))

/-- A vanishing canonical volume pairing gives the measured Hamilton
variation on the same constrained curve, with zero surface functional. -/
theorem measuredHamiltonVariation_of_zero_pairing (hA : GaugeGeneratorAlignment G)
    (hF : SliceVariation F) (hPair : CanonicalPairing .integrable G.movedTangent F.movedTangent 0) :
    MeasuredHamiltonVariation G F := by
  have hGenerator : G.movedTangent = sliceGenerator c (F.movedSlice 0) G.smearing := by
    unfold GaugeGeneratorAlignment at hA
    rwa [F.movedSlice_zero, ← G.movedSlice_zero]
  have hZero : (fun a => smeared c (F.movedSlice a) G.smearing +
      (0 : Four →L[ℝ] ℝ) (F.after a - F.before a)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [hF.constrained] with a ha
    simp [ha.smeared_eq_zero]
  refine ⟨0, ?_, ?_⟩
  · rw [← hGenerator]
    exact hPair.1
  · rw [← hGenerator, hPair.2]
    exact (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hZero

/-- For a vertical pure spatial gauge with the identified generator,
the actual end weights remove the compact cutoff. -/
theorem horizontal_descent_of_spatial_shift (hA : GaugeGeneratorAlignment G)
    (hG : Vertical G) (hF : SliceVariation F) (h0 : G.smearing.u = 0)
    {b : ℝ} (hb : CanonicalPairing .integrable G.movedTangent F.movedTangent b) : b = 0 := by
  have hY := (gaugeSmearing_smooth hG.1 2).2
  obtain ⟨A, hAeq, _, hJets⟩ := exists_smooth_movedSlice hF
  have hπ : ContDiff ℝ 1 (F.movedSlice 0).2.2.2 := by
    rw [← hAeq.eq_of_nhds]
    have h := (hJets 1).2.2.2.comp
      (show ContDiff ℝ (1 : WithTop ℕ∞) (fun r : Space3 => ((0 : ℝ), r)) from
        contDiff_const.prodMk contDiff_id)
    exact h
  let χ : ℕ → Function3 := fun n => shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n)
  have hχ (n : ℕ) : ContDiff ℝ 3 (χ n) := ContDiffBump.contDiff _
  have hK (n : ℕ) : HasCompactSupport (χ n) := ContDiffBump.hasCompactSupport _
  have hB (n : ℕ) (r : Space3) : ‖χ n r‖ ≤ 1 := by
    have hα : 0 ≤ χ n r := ContDiffBump.nonneg _
    rw [Real.norm_of_nonneg hα]
    exact ContDiffBump.le_one _
  have hTop (r : Space3) : Tendsto (fun n => χ n r) atTop (𝓝 1) := by
    have hOne : (fun n => χ n r) =ᶠ[atTop] (fun _ => (1 : ℝ)) := shiftEndCutoff_eventually_one r
    exact tendsto_const_nhds.congr' hOne.symm
  have hN : ContDiff ℝ 3 G.smearing.u := h0.symm ▸ contDiff_const
  refine horizontal_descent_of_cutoff_error hF hN hY χ hχ hK hB hTop hb ?_
  have hCut (n : ℕ) : multiplySmearing (χ n) G.smearing = cutSpatialShift (χ n) G.smearing.Y := by
    simp [multiplySmearing, cutSpatialShift, h0, Pi.zero_def]
  have he (n : ℕ) (r : Space3) := aligned_shiftCutoff_pairing (F := F) hA h0 (χ n) r
    ((hχ n).differentiable (by decide) r) (fun i => (hY i).differentiable (by decide) r)
    (hπ.differentiable (by decide) r)
  have hf (n : ℕ) (r : Space3) :
      pairingDensity (sliceGenerator c (F.movedSlice 0) (multiplySmearing (χ n) G.smearing)) F.movedTangent r -
        χ n r * pairingDensity G.movedTangent F.movedTangent r =
      shiftCutoffDensity (F.movedSlice 0) F.movedTangent (χ n) G.smearing.Y r := by
    rw [hCut n, he n r, add_sub_cancel_left]
  simp_rw [hf]
  have hNorm := shiftCutoff_integral_tendsto F hG.2.2
  have hBound (n : ℕ) := norm_integral_le_integral_norm (μ := volume)
    (shiftCutoffDensity (F.movedSlice 0) F.movedTangent (χ n) G.smearing.Y)
  exact squeeze_zero_norm hBound hNorm

end QG.Scalar.Integration
