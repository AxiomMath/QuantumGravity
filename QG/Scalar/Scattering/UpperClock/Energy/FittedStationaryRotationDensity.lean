import QG.Boson.LabelDensity
import QG.Scalar.Geometry.Normalization.LabelHessian

/-! Density of Schwartz-label energy data in the screened order-two space. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology ContDiff

namespace QG.Scalar.Scattering.FittedStationaryRotation
open ScalarModel Boson Boson.TensorTests QG.Scalar.Geometry
open private screenSpace screenSpace_closed ampPoint point_valid point_inner projected_pair
  amplitude_zero_of_projected_tests from QG.Boson.LabelDensity
open private energyData_add from QG.Scalar.Geometry.Normalization.LabelHessian

private local instance : InnerProductSpace ℝ RealFrameAmbient :=
  InnerProductSpace.rclikeToReal ℂ RealFrameAmbient

private local instance : InnerProductSpace ℝ screenSpace := Submodule.innerProductSpace screenSpace
private local instance : CompleteSpace screenSpace := screenSpace_closed.completeSpace_coe

theorem weight_sub (m : ℕ) (y v : Amp) :
    xWeight m (y - v) = xWeight m y - xWeight m v := by
  funext k
  exact smul_sub _ _ _

private def energyWeight (c : Constants) (k : Space3) : ℝ :=
  bracket k ^ 2 * Real.sqrt (c.hbar * ‖k‖)

private theorem energyWeight_pos (c : Constants) {k : Space3} (hk : k ≠ 0) :
    0 < energyWeight c k := by
  unfold energyWeight bracket
  positivity [c.quantum, norm_pos_iff.mpr hk]

private theorem weighted_projected_bump (c : Constants) (a : Component) (b : Space3 → ℂ)
    (hs : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (h0 : 0 ∉ tsupport b) :
    ∃ z : Label, xWeight 2 (energyData c z) = fun k => b k • screenCoordinate a k := by
  let d (k : Space3) := ((energyWeight c k : ℝ) : ℂ)⁻¹ * b k
  have hd : HasCompactSupport d := hc.mul_left
  have hd0 : 0 ∉ tsupport d := fun h => h0 (tsupport_mul_subset_right h)
  have hds : ContDiff ℝ ∞ d := by
    apply contDiff_iff_contDiffAt.2
    intro k
    by_cases hk : k = 0
    · subst k
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h0] with k hk
      simp [d, hk]
    · have hn := contDiffAt_norm ℝ hk (n := ∞)
      have hbr : ContDiffAt ℝ ∞ (fun k : Space3 => bracket k ^ 2) k := by
        have he : (fun k : Space3 => bracket k ^ 2) = fun k => 1 + ‖k‖ ^ 2 := by
          funext k
          exact Real.sq_sqrt (by positivity)
        rw [he]
        exact contDiffAt_const.add (hn.pow 2)
      have hw : ContDiffAt ℝ ∞ (energyWeight c) k :=
        hbr.mul ((contDiffAt_const.mul hn).sqrt
          (mul_ne_zero c.quantum.ne' (norm_ne_zero_iff.mpr hk)))
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp k hw).inv
        (Complex.ofReal_ne_zero.mpr (energyWeight_pos c hk).ne')).mul hs.contDiffAt
  obtain ⟨z, hz⟩ := projected_bump_label c.quantum a d hds hd hd0
  refine ⟨z, ?_⟩
  funext k j
  change (bracket k ^ 2 : ℝ) • (Real.sqrt (c.hbar * ‖k‖) • amplitude c.hbar z k j) = _
  rw [hz]
  simp only [Complex.real_smul, Pi.smul_apply, smul_eq_mul, d]
  by_cases hk : k = 0
  · subst k
    simp [image_eq_zero_of_notMem_tsupport h0]
  · have hn : (energyWeight c k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (energyWeight_pos c hk).ne'
    rw [← mul_assoc, ← Complex.ofReal_mul]
    change (energyWeight c k : ℂ) * (((energyWeight c k : ℂ)⁻¹ * b k) *
      screenCoordinate a k j) = _
    field_simp

private def weightedLabelMap (c : Constants) : Label →ₗ[ℝ] screenSpace where
  toFun z := ampPoint (Canonical.CarrierLabels.smoothLabels c z 2)
  map_add' z w := by
    apply Subtype.ext
    change ampLp (xWeight 2 (energyData c (z + w))) =
      ampLp (xWeight 2 (energyData c z)) + ampLp (xWeight 2 (energyData c w))
    rw [energyData_add]
    have he : xWeight 2 (energyData c z + energyData c w) =
        xWeight 2 (energyData c z) + xWeight 2 (energyData c w) := by
      funext k
      exact smul_add _ _ _
    rw [he, ampLp_add (Canonical.CarrierLabels.smoothLabels c z 2)
      (Canonical.CarrierLabels.smoothLabels c w 2)]
  map_smul' t z := by
    apply Subtype.ext
    change ampLp (xWeight 2 (energyData c (t • z))) = (t : ℂ) • ampLp (xWeight 2 (energyData c z))
    rw [energyData_smul]
    have he : xWeight 2 (t • energyData c z) = (t : ℂ) • xWeight 2 (energyData c z) := by
      funext k a
      simp only [xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      ring
    rw [he, ampLp_smul _ (Canonical.CarrierLabels.smoothLabels c z 2)]

private theorem weightedLabelMap_dense (c : Constants) :
    Dense ((weightedLabelMap c).range : Set screenSpace) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply (Submodule.topologicalClosure_eq_top_iff (K := (weightedLabelMap c).range)).2
  apply (Submodule.eq_bot_iff _).2
  intro v hv
  let f := frameRep (v : RealFrameAmbient)
  have hf : Amplitude f := point_valid v
  have hpair (z : Label) : (pairAmp (xWeight 2 (energyData c z)) f).re = 0 := by
    rw [← point_inner (Canonical.CarrierLabels.smoothLabels c z 2) v]
    exact (Submodule.mem_orthogonal _ _).1 hv (weightedLabelMap c z) ⟨z, rfl⟩
  have hz : f =ᵐ[volume] 0 := by
    apply amplitude_zero_of_projected_tests hf
    intro a b hs hc h0
    let f' : Amp := fun k => b k • screenCoordinate a k
    obtain ⟨z, hz⟩ := weighted_projected_bump c a b hs hc h0
    have hr : (pairAmp f' f).re = 0 := by
      rw [show f' = xWeight 2 (energyData c z) from hz.symm]
      exact hpair z
    let ib : Space3 → ℂ := fun k => Complex.I * b k
    have hi0 : 0 ∉ tsupport ib := fun hk =>
      h0 (tsupport_mul_subset_right (f := fun _ => Complex.I) (g := b) hk)
    obtain ⟨w, hw⟩ := weighted_projected_bump c a ib (contDiff_const.mul hs)
      (hc.mul_left (f := fun _ => Complex.I)) hi0
    have he : xWeight 2 (energyData c w) = Complex.I • f' := by
      rw [hw]
      funext k j
      simp [ib, f', smul_eq_mul, mul_assoc]
    have hi := hpair w
    rw [he, pair_smul_left, Complex.conj_I] at hi
    have hi' : (pairAmp f' f).im = 0 := by
      simpa only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub, neg_neg] using hi
    rw [← projected_pair hf]
    exact Complex.ext (hr.trans Complex.zero_re.symm) (hi'.trans Complex.zero_im.symm)
  apply Subtype.ext
  exact frameRep_ext (hz.trans realFrame_rep_zero.symm)

/-- The real Schwartz labels approximate any screened order-two datum,
with distance measured in the strong physical norm. -/
theorem energyData_dense (c : Constants) {y : Amp} (hy : X 2 y) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : Label, xNorm 2 (energyData c z - y) < ε := by
  obtain ⟨p, ⟨z, rfl⟩, hp⟩ := Metric.mem_closure_iff.1 (weightedLabelMap_dense c (ampPoint hy)) ε hε
  refine ⟨z, ?_⟩
  rw [dist_comm, dist_eq_norm] at hp
  have hz := Canonical.CarrierLabels.smoothLabels c z 2
  rw [xNorm, weight_sub, ← ampLp_norm (amplitude_sub hz hy), ampLp_sub hz hy]
  exact hp

end QG.Scalar.Scattering.FittedStationaryRotation
