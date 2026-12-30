import QG.Scalar.Integration.Charts.ProperCompactShift
import QG.Scalar.Geometry.Dirichlet.MixedLocalization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Use compact lapse and shift tests on the same constrained curve. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Integration

open QG.Canonical.ProperChange QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian
open QG.Scalar.Geometry (HamiltonianFamily)

/-- The canonical pairing with an ADM generator is additive in the lapse and shift. -/
theorem pairing_lapse_shift {c : Constants} {z : Fields} {P : Potentials}
    (H : RegularState c z P) {m : Function3} {V : Vector3}
    (hm : ContDiff ℝ 2 m) (hV : Current V) (r : Space3) (D : Direction) :
    pairing (generator c z P m V r) D =
      pairing (generator c z P m 0 r) D + pairing (generator c z P 0 V r) D := by
  have hflow : scalarFlow (z.metric c P) z m V =
      scalarFlow (z.metric c P) z m 0 + scalarFlow (z.metric c P) z 0 V := by
    funext i x
    simp [scalarFlow]
  have hdiv : divergence (scalarFlow (z.metric c P) z m V) r =
      divergence (scalarFlow (z.metric c P) z m 0) r +
        divergence (scalarFlow (z.metric c P) z 0 V) r := by
    rw [hflow]
    exact (scalarFlow_smooth H hm (fun _ => contDiff_const)).div_add
      (scalarFlow_smooth H contDiff_const hV) r
  have hg : metricLie (z.metric c P) 0 r = 0 := by ext i j; simp [metricLie, lieMetric]
  have hp : momentumLie (z.momentum c P) 0 r = 0 := by ext i j; simp [momentumLie]
  have hess : CurvatureChange.hessian (z.metric c P) 0 r = 0 := by
    ext i j
    simp [CurvatureChange.hessian, covHess]
  have hs : stress c z P 0 r = 0 := by
    ext i j
    simp [Hamiltonian.stress, CurvatureChange.load, hess, dot3, raised]
  simp only [pairing, generator, hg, hp, hs, hdiv, Pi.zero_apply, zero_smul,
    zero_mul, Finset.sum_const_zero, zero_add, add_zero, zero_sub, sub_zero,
    dot3_add_left, dot3_sub_left]
  have hneg (A B : Mat3) : dot3 (-A) B = -dot3 A B := by
    simp only [dot3, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rw [hneg]
  ring

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph ScalarModel.Four ScalarModel.Four}
  {old new : Set ScalarModel.Four} {p : ScalarModel.Four} {F : ConstrainedFamily c Z u old new p}

/-- The actual constrained test curve is orthogonal in the canonical
pairing to every compact smooth lapse and shift generator at its base slice. -/
theorem canonicalPairing_compact_smearing_of_curve {A : ℝ → SliceData}
    (hC : ∀ᶠ a in 𝓝 (0 : ℝ), SliceConstrained c (A a))
    (hR : ∀ᶠ a in 𝓝 (0 : ℝ), RegularState c (sliceFields c (A a)) slicePotentials)
    (hJ : HamiltonianFamily c (fun a => sliceFields c (A a)) (fun _ => slicePotentials))
    (hh : MatSmooth 3 (A 0).1) (hP : MatSmooth 2 (A 0).2.1)
    (hφ : ContDiff ℝ 3 (A 0).2.2.1) (hπ : ContDiff ℝ 2 (A 0).2.2.2)
    (m : Potentials) (hn : ContDiff ℝ 3 m.u) (hnK : HasCompactSupport m.u)
    (hY : ∀ i, ContDiff ℝ 2 (m.Y i)) (hYK : ∀ i, HasCompactSupport (m.Y i)) :
    CanonicalPairing .integrable (sliceGenerator c (A 0) m) (sliceDerivative A) 0 := by
  let z := fun a => sliceFields c (A a)
  let P := fun _ : ℝ => slicePotentials
  have H := hR.self_of_nhds
  have hh' := (sliceFields_metric c (A 0)).symm ▸ hh
  have hP' := (sliceFields_momentum c (A 0)).symm ▸ hP
  obtain ⟨hni, hnd⟩ := compact_lapse_first_variation_data hJ H hR hh' hP' hφ hn hnK
  obtain ⟨hYi, hYd⟩ := compact_shift_residual_first_variation_data hJ H hR hP' hπ hY hYK
  have hn₀ : (∫ r, pairing (generator c (z 0) (P 0) m.u 0 r) (direction c z P r)) = 0 := by
    apply hnd.unique
    apply (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hC] with a ha
    simp only [(ha _).1, (hC.self_of_nhds _).1, sub_self, mul_zero, integral_zero]
  have hY₀ : (∫ r, pairing (generator c (z 0) (P 0) 0 m.Y r) (direction c z P r)) = 0 := by
    apply hYd.unique
    apply (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hC] with a ha
    have hz (r : Space3) : shiftDensity c (sliceFields c (A a)) slicePotentials m.Y r = 0 := by
      simp [shiftDensity, (ha r).2]
    have hz₀ (r : Space3) : shiftDensity c (sliceFields c (A 0)) slicePotentials m.Y r = 0 := by
      simp [shiftDensity, (hC.self_of_nhds r).2]
    simp only [hz, hz₀, sub_self, integral_zero]
  have he (r : Space3) :
      pairingDensity (sliceGenerator c (A 0) m) (sliceDerivative A) r =
      pairing (generator c (z 0) (P 0) m.u 0 r) (direction c z P r) +
        pairing (generator c (z 0) (P 0) 0 m.Y r) (direction c z P r) := by
    rw [show direction c z P r = directionAt (sliceDerivative A) r from sliceDerivative_direction c A r]
    exact pairing_lapse_shift H (hn.of_le (by decide)) (fun i => (hY i).of_le (by decide)) r _
  refine ⟨(hni.add hYi).congr (.of_forall fun r => (he r).symm), ?_⟩
  rw [integral_congr_ae (.of_forall he), integral_add hni hYi, hn₀, hY₀, add_zero]

/-- The actual constrained test curve is orthogonal in the canonical
pairing to every compact smooth lapse and shift generator at its base slice. -/
theorem canonicalPairing_compact_smearing (hF : SliceVariation F)
    (hJ : HamiltonianFamily c (fun a => sliceFields c (F.movedSlice a)) (fun _ => slicePotentials))
    (hh : MatSmooth 3 (F.movedSlice 0).1) (hP : MatSmooth 2 (F.movedSlice 0).2.1)
    (hφ : ContDiff ℝ 3 (F.movedSlice 0).2.2.1) (hπ : ContDiff ℝ 2 (F.movedSlice 0).2.2.2)
    (m : Potentials) (hn : ContDiff ℝ 3 m.u) (hnK : HasCompactSupport m.u)
    (hY : ∀ i, ContDiff ℝ 2 (m.Y i)) (hYK : ∀ i, HasCompactSupport (m.Y i)) :
    CanonicalPairing .integrable (sliceGenerator c (F.movedSlice 0) m) F.movedTangent 0 :=
  canonicalPairing_compact_smearing_of_curve hF.constrained (movedSlice_regularState hF hJ)
    hJ hh hP hφ hπ m hn hnK hY hYK

private def smearingBump (n : ℕ) : ContDiffBump (0 : Space3) :=
  ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩

/-- Cut off both canonical multipliers on the same spatial ball. -/
def compactSmearing (m : Potentials) (n : ℕ) : Potentials :=
  ⟨fun r => smearingBump n r * m.u r, fun i r => smearingBump n r * m.Y i r⟩

private theorem compactSmearing_generator_eventually (m : Potentials) (A : SliceData) (r : Space3) :
    ∀ᶠ n in atTop, directionAt (sliceGenerator c A (compactSmearing m n)) r =
      directionAt (sliceGenerator c A m) r := by
  obtain ⟨N, hN⟩ := exists_nat_gt (dist r 0)
  filter_upwards [eventually_ge_atTop N] with n h
  have hr : r ∈ Metric.ball (0 : Space3) (smearingBump n).rIn := by
    exact Metric.mem_ball.mpr ((hN.trans_le (Nat.cast_le.mpr h)).trans (by simp [smearingBump]))
  have hb := (smearingBump n).eventuallyEq_one_of_mem_ball hr
  change generator c (sliceFields c A) slicePotentials (compactSmearing m n).u (compactSmearing m n).Y r = _
  apply generator_congr_germ
  · exact hb.mono fun x hx => by simp [compactSmearing, hx]
  · intro i
    exact hb.mono fun x hx => by simp [compactSmearing, hx]

/-- The noncompact horizontal pairing vanishes if the compact smearings of
the same gauge generator have a common integrable spatial majorant. -/
theorem horizontal_descent_of_smearing_domination {G : ConstrainedFamily c Z u old new p}
    (hA : GaugeGeneratorAlignment G) (hF : SliceVariation F)
    (hJ : HamiltonianFamily c (fun a => sliceFields c (F.movedSlice a)) (fun _ => slicePotentials))
    (hh : MatSmooth 3 (F.movedSlice 0).1) (hP : MatSmooth 2 (F.movedSlice 0).2.1)
    (hφ : ContDiff ℝ 3 (F.movedSlice 0).2.2.1) (hπ : ContDiff ℝ 2 (F.movedSlice 0).2.2.2)
    (hn : ContDiff ℝ 3 G.smearing.u) (hY : ∀ i, ContDiff ℝ 2 (G.smearing.Y i))
    {bound : Space3 → ℝ} (hbound : Integrable bound)
    (hdom : ∀ n, ∀ᵐ r ∂volume, ‖pairingDensity
      (sliceGenerator c (F.movedSlice 0) (compactSmearing G.smearing n)) F.movedTangent r‖ ≤ bound r)
    {b : ℝ} (hb : CanonicalPairing .integrable G.movedTangent F.movedTangent b) : b = 0 := by
  let A := F.movedSlice 0
  let X := sliceGenerator c A G.smearing
  let f := fun n => pairingDensity (sliceGenerator c A (compactSmearing G.smearing n)) F.movedTangent
  have hc (n : ℕ) : Integrable (f n) ∧ (∫ r, f n r) = 0 :=
    canonicalPairing_compact_smearing hF hJ hh hP hφ hπ (compactSmearing G.smearing n)
      ((smearingBump n).contDiff.mul hn) ((smearingBump n).hasCompactSupport.mul_right)
      (fun i => (smearingBump n).contDiff.mul (hY i))
      (fun _ => (smearingBump n).hasCompactSupport.mul_right)
  have hl (r : Space3) : Tendsto (fun n => f n r) atTop (𝓝 (pairingDensity X F.movedTangent r)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [compactSmearing_generator_eventually (c := c) G.smearing A r] with n he
    change pairing (directionAt X r) _ = _
    rw [← he]
    rfl
  have hI := tendsto_integral_of_dominated_convergence bound (fun n => (hc n).1.aestronglyMeasurable)
    hbound hdom (.of_forall hl)
  have hconstant : (fun n => ∫ r, f n r) = fun _ => 0 := funext fun n => (hc n).2
  rw [hconstant] at hI
  have hv : (∫ r, pairingDensity X F.movedTangent r) = 0 :=
    tendsto_nhds_unique hI tendsto_const_nhds
  rw [GaugeGeneratorAlignment, G.movedSlice_zero, ← F.movedSlice_zero] at hA
  rw [hA] at hb
  exact hb.2.symm.trans hv

end QG.Scalar.Integration
