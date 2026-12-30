import QG.Scalar.Integration.Charts.ProperSpatialLimit
import QG.Scalar.Integration.Charts.ProperLapseEnd

/-! Join the signed cutoff corrections on the same moved slice. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Integration

open QG.Canonical.ProperChange QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph ScalarModel.Four ScalarModel.Four}
  {old new : Set ScalarModel.Four} {p : ScalarModel.Four} {G F : ConstrainedFamily c Z u old new p}

/-- Cutting the smearing adds the lapse and shift corrections against any
test direction on the actual moved base. -/
theorem movedSlice_smearingCutoff_pairing_direction (hF : SliceVariation F)
    (m : Potentials) (T : SliceData)
    (hn : ContDiff ℝ 2 m.u) (hY : ∀ i, ContDiff ℝ 1 (m.Y i))
    {χ : Function3} (hχ : ContDiff ℝ 2 χ)
    (hFlux : ∀ i, Differentiable ℝ (fun r => m.u r * lapseScalarFlux (F.movedSlice 0) i r))
    (r : Space3) :
    pairingDensity (sliceGenerator c (F.movedSlice 0) (multiplySmearing χ m)) T r -
        χ r * pairingDensity (sliceGenerator c (F.movedSlice 0) m) T r =
      lapseCutoffDensity c (F.movedSlice 0) T χ m.u r +
        shiftCutoffDensity (F.movedSlice 0) T χ m.Y r := by
  let A := F.movedSlice 0
  have hR := movedSlice_baseRegularState hF
  have hPair (m' : Potentials) (hn' : ContDiff ℝ 2 m'.u) (hY' : ∀ i, ContDiff ℝ 1 (m'.Y i)) :
      pairingDensity (sliceGenerator c A m') T r =
        pairingDensity (sliceGenerator c A ⟨m'.u, 0⟩) T r +
          pairingDensity (sliceGenerator c A ⟨0, m'.Y⟩) T r := by
    exact pairing_lapse_shift hR hn' hY' r (directionAt T r)
  have hCut : pairingDensity (sliceGenerator c A (multiplySmearing χ m)) T r =
      pairingDensity (sliceGenerator c A ⟨fun x => χ x * m.u x, 0⟩) T r +
        pairingDensity (sliceGenerator c A (cutSpatialShift χ m.Y)) T r := by
    exact hPair (multiplySmearing χ m) (hχ.mul hn) (fun i => (hχ.of_le (by decide)).mul (hY i))
  obtain ⟨A', hA', _, hJets⟩ := exists_smooth_movedSlice hF
  have hπ : ContDiff ℝ 1 A.2.2.2 := by
    change ContDiff ℝ 1 (F.movedSlice 0).2.2.2
    rw [← hA'.eq_of_nhds]
    exact (hJets 1).2.2.2.comp (contDiff_const.prodMk contDiff_id)
  have hL := lapseCutoff_pairing c A T hχ hn r (fun i => hFlux i r)
  have hS := shiftCutoff_pairing c A T χ m.Y r (hχ.differentiable (by decide) r)
    (fun i => (hY i).differentiable one_ne_zero r) (hπ.differentiable one_ne_zero r)
  change pairingDensity (sliceGenerator c A (multiplySmearing χ m)) T r -
    χ r * pairingDensity (sliceGenerator c A m) T r = _
  rw [hCut, hPair m hn hY, hL, hS]
  ring

/-- The cutoff error for a complete smearing is the sum of its lapse
and shift corrections, evaluated against one actual moved test tangent. -/
theorem movedSlice_smearingCutoff_pairing (hF : SliceVariation F) (m : Potentials)
    (hn : ContDiff ℝ 2 m.u) (hY : ∀ i, ContDiff ℝ 1 (m.Y i))
    {χ : Function3} (hχ : ContDiff ℝ 2 χ)
    (hFlux : ∀ i, Differentiable ℝ (fun r => m.u r * lapseScalarFlux (F.movedSlice 0) i r))
    (r : Space3) :
    pairingDensity (sliceGenerator c (F.movedSlice 0) (multiplySmearing χ m)) F.movedTangent r -
        χ r * pairingDensity (sliceGenerator c (F.movedSlice 0) m) F.movedTangent r =
      lapseCutoffDensity c (F.movedSlice 0) F.movedTangent χ m.u r +
        shiftCutoffDensity (F.movedSlice 0) F.movedTangent χ m.Y r := by
  exact movedSlice_smearingCutoff_pairing_direction hF m F.movedTangent hn hY hχ hFlux r

/-- Once the signed lapse correction vanishes, the already controlled shift
correction gives horizontal descent with the full smearing. -/
theorem horizontal_descent_of_signed_lapse_end (hA : GaugeGeneratorAlignment G) (hG : Vertical G)
    (hF : SliceVariation F)
    (hFlux : ∀ i, Differentiable ℝ
      (fun r => G.smearing.u r * lapseScalarFlux (F.movedSlice 0) i r))
    (hL : Tendsto (fun n => ∫ r, lapseCutoffDensity c (F.movedSlice 0) F.movedTangent
      (shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n)) G.smearing.u r) atTop (𝓝 0))
    {b : ℝ} (hb : CanonicalPairing .integrable G.movedTangent F.movedTangent b) : b = 0 := by
  let χ (n : ℕ) := shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n)
  let f := pairingDensity G.movedTangent F.movedTangent
  let g (n : ℕ) := pairingDensity (sliceGenerator c (F.movedSlice 0) (multiplySmearing (χ n) G.smearing))
    F.movedTangent
  let L (n : ℕ) := lapseCutoffDensity c (F.movedSlice 0) F.movedTangent (χ n) G.smearing.u
  let S (n : ℕ) := shiftCutoffDensity (F.movedSlice 0) F.movedTangent (χ n) G.smearing.Y
  have hN := (gaugeSmearing_smooth hG.1 3).1
  have hY := (gaugeSmearing_smooth hG.1 2).2
  have hGen : G.movedTangent = sliceGenerator c (F.movedSlice 0) G.smearing := by
    unfold GaugeGeneratorAlignment at hA
    rwa [F.movedSlice_zero, ← G.movedSlice_zero]
  have hE (n : ℕ) : (fun r => g n r - χ n r * f r) = fun r => L n r + S n r := by
    funext r
    change _ - χ n r * pairingDensity G.movedTangent F.movedTangent r = _
    rw [hGen]
    exact movedSlice_smearingCutoff_pairing hF G.smearing (hN.of_le (by decide))
      (fun i => (hY i).of_le (by decide)) ((χ n).contDiff) hFlux r
  have hχB (n : ℕ) (r : Space3) : ‖χ n r‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (χ n).nonneg]
    exact (χ n).le_one
  have hTop (r : Space3) : Tendsto (fun n => χ n r) atTop (𝓝 1) := by
    have he : (fun n => χ n r) =ᶠ[atTop] (fun _ => (1 : ℝ)) := shiftEndCutoff_eventually_one r
    exact tendsto_const_nhds.congr' he.symm
  have hSInt (n : ℕ) : Integrable (S n) :=
    integrable_shiftCutoffDensity_of_variation hF (fun i => (hY i).continuous) _
  have hLInt (n : ℕ) : Integrable (L n) := by
    have hCompact : Integrable (g n) :=
      (canonicalPairing_compact_smearing_of_variation hF (multiplySmearing (χ n) G.smearing)
        ((χ n).contDiff.mul hN) ((χ n).hasCompactSupport.mul_right)
        (fun i => (χ n).contDiff.mul (hY i)) (fun _ => (χ n).hasCompactSupport.mul_right)).1
    have hCut : Integrable (fun r => χ n r * f r) :=
      hb.1.bdd_mul (χ n).continuous.aestronglyMeasurable (.of_forall (hχB n))
    have hi := (hCompact.sub hCut).sub (hSInt n)
    have he : g n - (fun r => χ n r * f r) - S n = L n := by
      funext r
      simp only [Pi.sub_apply]
      rw [congrFun (hE n) r, add_sub_cancel_right]
    rwa [he] at hi
  have hS : Tendsto (fun n => ∫ r, S n r) atTop (𝓝 0) := by
    have hNorm := shiftCutoff_integral_tendsto F hG.2.2
    exact squeeze_zero_norm (fun n => norm_integral_le_integral_norm (S n)) hNorm
  refine horizontal_descent_of_cutoff_error hF hN hY (fun n => χ n)
    (fun n => (χ n).contDiff) (fun n => (χ n).hasCompactSupport) hχB hTop hb ?_
  have hIntegrals (n : ℕ) : (∫ r, g n r - χ n r * f r) = (∫ r, L n r) + ∫ r, S n r := by
    rw [hE n, integral_add (hLInt n) (hSInt n)]
  exact (by simpa only [zero_add] using (hL.add hS).congr fun n => (hIntegrals n).symm)

/-- The signed cutoff pairing vanishes for an exterior-weighted test
direction annihilated by compactly cut smearings. -/
theorem smearing_pairing_cutoff_tendsto_of_exterior (hF : SliceVariation F)
    (m : Potentials) {T : SliceData}
    (hN : ContDiff ℝ 2 m.u) (hY : Current m.Y)
    (hEndN : Tendsto m.u (cocompact Space3) (𝓝 0))
    (hEndY : ∀ i, Tendsto (m.Y i) (cocompact Space3) (𝓝 0))
    (hTg : MatSmooth 1 T.1) (hTP : ∀ i j, Continuous (fun r => T.2.1 r i j))
    (hTφ : ContDiff ℝ 1 T.2.2.1) {R C RD CD : ℝ} (hC : 0 ≤ C)
    (hExterior : MovedSliceExterior (F.movedSlice 0) T R C)
    (hTDer : ∀ r, RD < ‖r‖ → ∀ k i j, ScalarModel.bracket r ^ 2 * ‖entryD T.1 k i j r‖ ≤ CD)
    (hCompact : ∀ n, CanonicalPairing .integrable
      (sliceGenerator c (F.movedSlice 0)
        (multiplySmearing (shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n)) m)) T 0) :
    Tendsto (fun n => ∫ r, shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n) r *
      pairingDensity (sliceGenerator c (F.movedSlice 0) m) T r) atTop (𝓝 0) := by
  let A := F.movedSlice 0
  let χ (n : ℕ) := shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n)
  let L (n : ℕ) := lapseCutoffDensity c A T (χ n) m.u
  let S (n : ℕ) := shiftCutoffDensity A T (χ n) m.Y
  have hN₁ : ContDiff ℝ 1 m.u := hN.of_le (by decide)
  have hR := movedSlice_baseRegularState hF
  have hM : RegularMetric A.1 := by simpa only [sliceFields_metric] using hR.metric
  have hFlux (i : Axis) : Differentiable ℝ (fun r => m.u r * lapseScalarFlux A i r) :=
    (hN₁.mul (lapseScalarFlux_smooth hM hR.scalar i)).differentiable one_ne_zero
  obtain ⟨hB, hD, hEnd⟩ := movedSlice_lapse_weights_of_exterior hF hTg hTφ hExterior hTDer
  have hSum (n : ℕ) :
      (∫ r, χ n r * pairingDensity (sliceGenerator c A m) T r) = -(∫ r, L n r) - ∫ r, S n r := by
    have hLInt : Integrable (L n) :=
      integrable_lapseCutoffDensity c A T (χ n).contDiff (χ n).hasCompactSupport hN₁ hB hD
    have hSInt : Integrable (S n) :=
      integrable_shiftCutoffDensity_of_continuous hF (fun i j => (hTg i j).continuous)
        hTP hTφ.continuous (fun i => (hY i).continuous) _
    have hZero := hCompact n
    let f := pairingDensity (sliceGenerator c A (multiplySmearing (χ n) m)) T
    have hId (r : Space3) : χ n r * pairingDensity (sliceGenerator c A m) T r =
        f r - L n r - S n r := by
      have h := movedSlice_smearingCutoff_pairing_direction hF m T hN
        hY (χ n).contDiff hFlux r
      change f r - χ n r * pairingDensity (sliceGenerator c A m) T r = L n r + S n r at h
      linarith
    have hfInt : Integrable f := hZero.1
    have hfZero : (∫ r, f r) = 0 := hZero.2
    calc
      _ = ∫ r, f r - L n r - S n r := integral_congr_ae (.of_forall hId)
      _ = (∫ r, f r - L n r) - ∫ r, S n r := integral_sub (hfInt.sub hLInt) hSInt
      _ = _ := by rw [integral_sub hfInt hLInt, hfZero, zero_sub]
  have hL := lapseCutoff_integral_tendsto_of_weights c A T hN₁ hEndN hB hD hEnd
  have hS : Tendsto (fun n => ∫ r, S n r) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => norm_integral_le_integral_norm (S n))
      (shiftCutoff_integral_tendsto_of_exterior hExterior hC hEndY)
  exact (by simpa only [neg_zero, sub_zero] using (hL.neg.sub hS).congr (fun n => (hSum n).symm))

/-- The signed gauge-transverse cutoff integrals vanish for any smooth
smearing that tends to zero at the spatial end of the test slice. -/
theorem smearing_pairing_cutoff_tendsto (hF : SliceVariation F) (m : Potentials)
    (hN : ContDiff ℝ 3 m.u) (hY : ∀ i, ContDiff ℝ 2 (m.Y i))
    (hEndN : Tendsto m.u (cocompact Space3) (𝓝 0))
    (hEndY : ∀ i, Tendsto (m.Y i) (cocompact Space3) (𝓝 0)) :
    Tendsto (fun n => ∫ r, shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n) r *
      pairingDensity (sliceGenerator c (F.movedSlice 0) m) F.movedTangent r)
      atTop (𝓝 0) := by
  obtain ⟨hTg, hTP, hTφ, _⟩ := movedTangent_spatialJets hF 1
  obtain ⟨R, _, C, hC, hExterior⟩ := movedSlice_exterior F
  obtain ⟨RD, _, CD, _, hDer⟩ := movedSlice_lapse_derivative_exterior F
  apply smearing_pairing_cutoff_tendsto_of_exterior hF m (hN.of_le (by decide))
    (fun i => (hY i).of_le (by decide)) hEndN hEndY hTg
    (fun i j => (hTP i j).continuous) hTφ hC.le hExterior
    (fun r hr k i j => ((hDer r hr k).1 i j).2)
  intro n
  let χ := shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n)
  exact canonicalPairing_compact_smearing_of_variation hF (multiplySmearing χ m)
    (χ.contDiff.mul hN) χ.hasCompactSupport.mul_right
    (fun i => χ.contDiff.mul (hY i)) (fun _ => χ.hasCompactSupport.mul_right)

/-- Signed compact integrals of the physical vertical pairing tend to zero
on the full spatial exhaustion. -/
theorem vertical_pairing_cutoff_tendsto (hA : GaugeGeneratorAlignment G) (hG : Vertical G)
    (hF : SliceVariation F) :
    Tendsto (fun n => ∫ r, shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n) r *
      pairingDensity G.movedTangent F.movedTangent r) atTop (𝓝 0) := by
  have hEq : G.movedTangent = sliceGenerator c (F.movedSlice 0) G.smearing := by
    unfold GaugeGeneratorAlignment at hA
    rwa [F.movedSlice_zero, ← G.movedSlice_zero]
  rw [hEq]
  exact smearing_pairing_cutoff_tendsto hF G.smearing (gaugeSmearing_smooth hG.1 3).1
    (gaugeSmearing_smooth hG.1 2).2 hG.2.1 hG.2.2

/-- Every vertically aligned gauge is horizontal on a qualifying marked
test slice for the integrable canonical volume pairing. -/
theorem horizontal_descent_of_vertical (hA : GaugeGeneratorAlignment G) (hG : Vertical G)
    (hF : SliceVariation F) {b : ℝ}
    (hb : CanonicalPairing .integrable G.movedTangent F.movedTangent b) : b = 0 := by
  have hR := movedSlice_baseRegularState hF
  have hm : RegularMetric (F.movedSlice 0).1 := by
    simpa only [sliceFields_metric] using hR.metric
  have hN := (gaugeSmearing_smooth hG.1 1).1
  have hFlux (i : Axis) : Differentiable ℝ
      (fun r => G.smearing.u r * lapseScalarFlux (F.movedSlice 0) i r) :=
    (hN.mul (lapseScalarFlux_smooth hm hR.scalar i)).differentiable one_ne_zero
  exact horizontal_descent_of_signed_lapse_end hA hG hF hFlux
    (movedSlice_lapseCutoff_integral_tendsto hF hN hG.2.1) hb

end QG.Scalar.Integration
