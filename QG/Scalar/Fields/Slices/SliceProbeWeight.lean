import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Geometry.Dirichlet.PhaseRiesz
import QG.Scalar.Geometry.Normalization.Vacuum

/-! The book's square-root normalization as a bounded map from each
sufficiently high energy coordinate to the physical probe norm. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1300000

private def coordinateFrameSingle (i : Component) : ℂ →L[ℂ] RealFrameFibre :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single i 1)

private def coordinateFrame : Phase →L[ℂ] RealFrameAmbient :=
  ∑ i : Component, (coordinateFrameSingle i).compLpL 2 (volume : Measure Space3) ∘L
    ContinuousLinearMap.proj i

private theorem coordinateFrame_ae (p : Phase) :
    frameRep (coordinateFrame p) =ᵐ[volume] fun k i => p i k := by
  let term (i : Component) := (coordinateFrameSingle i).compLpL 2 (volume : Measure Space3) (p i)
  have hsum : coordinateFrame p = ∑ i, term i := by
    simp only [coordinateFrame, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, term]
  have hterm (i : Component) : ⇑(term i) =ᵐ[volume] fun k => coordinateFrameSingle i (p i k) :=
    (coordinateFrameSingle i).coeFn_compLpL (p i)
  rw [hsum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ term, ae_all_iff.mpr hterm] with k hk hterms
  funext j
  change ((∑ i, term i) k) j = p j k
  rw [hk]
  change EuclideanSpace.proj j (∑ i, term i k) = p j k
  rw [map_sum]
  change (∑ i, (term i k) j) = p j k
  simp only [hterms, coordinateFrameSingle, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, PiLp.smul_apply, PiLp.single_apply]
  classical
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · simp

private theorem coordinates_ae {m : ℕ} {y : Amp} (hy : X m y) (i : Component) :
    ⇑(coordinates m y i) =ᵐ[volume] fun k => xWeight m y k i := by
  rw [coordinates, dite_eq_left (hy.1 i)]
  exact (hy.1 i).coeFn_toLp

/-- A bounded polynomial-growth multiplier defines a smooth map into the
physical amplitude norm from a sufficiently high weighted coordinate. -/
theorem ampLp_weighted_contDiffOn {I : Set ℝ} {u : ℝ → Amp} {n : ℕ} {w : Space3 → ℝ}
    (hu : ∀ t ∈ I, X n (u t)) (hc : ContDiffOn ℝ ∞ (coordinates n ∘ u) I)
    (hw : Measurable w) {B : ℝ} (hB : ∀ k, |w k| ≤ B * bracket k ^ n) :
    ContDiffOn ℝ ∞ (fun t => ampLp (weightedAmp (u t) w)) I := by
  let q (k : Space3) := w k / bracket k ^ n
  have hbr (k : Space3) : 0 < bracket k ^ n := by unfold bracket; positivity
  have hqm : Measurable q := hw.div (by unfold bracket; fun_prop)
  have hq := Complex.continuous_ofReal.measurable.comp hqm
  have hqB (k : Space3) : ‖(q k : ℂ)‖ ≤ B := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    change |w k / bracket k ^ n| ≤ B
    rw [abs_div, abs_of_pos (hbr k)]
    exact (div_le_iff₀ (hbr k)).mpr (hB k)
  let T := (coordinateFrame.restrictScalars ℝ).comp (mulPhase hq hqB)
  refine (T.contDiff.comp_contDiffOn hc).congr ?_
  intro t ht
  have hval := (weighted_amplitude_of_X (hu t ht) hw hB).1
  have hpt (i : Component) : ⇑(mulPhase hq hqB (coordinates n (u t)) i) =ᵐ[volume]
      fun k => weightedAmp (u t) w k i := by
    filter_upwards [mulPhase_ae hq hqB (coordinates n (u t)) i, coordinates_ae (hu t ht) i]
      with k hm hk
    rw [hm, hk]
    simp only [Function.comp_apply, xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, q,
      ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ (hbr k).ne']
  symm
  apply Lp.ext
  filter_upwards [coordinateFrame_ae (mulPhase hq hqB (coordinates n (u t))),
    ae_all_iff.mpr hpt, frameRep_ampLp hval] with k h₁ h₂ h₃
  apply PiLp.ext
  intro i
  exact (congrFun h₁ i).trans ((h₂ i).trans (congrFun h₃ i).symm)

/-- The physical representative of the energy dual with the canonical
symplectic normalization. -/
def slicePhysicalRepresentative (c : Constants) (u : Amp) : Amp :=
  (Complex.I / (c.hbar : ℂ)) • toEnergy c u

/-- The energy-dual real pairing becomes the physical symplectic pairing. -/
theorem slicePhysicalRepresentative_pair (c : Constants) (z : Label) (u : Amp) :
    2 * c.hbar * (pairAmp (amplitude c.hbar z) (slicePhysicalRepresentative c u)).im =
      2 * (pairAmp (energyData c z) u).re := by
  have he : pairAmp (energyData c z) u = pairAmp (amplitude c.hbar z) (toEnergy c u) := by
    unfold pairAmp
    congr 1
    funext k
    apply Finset.sum_congr rfl
    intro i _
    simp only [energyData, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul,
      map_mul, Complex.conj_ofReal]
    ring
  rw [he, slicePhysicalRepresentative, pair_smul_right]
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_assoc, Complex.mul_im, Complex.mul_re]
  simp only [Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.ofReal_re, Complex.ofReal_im]
  field_simp [c.quantum.ne']

/-- The same normalization applies to arbitrary smooth physical directions. -/
theorem slicePhysicalRepresentative_pair_toAmp (c : Constants) (v u : Amp) :
    2 * c.hbar * (pairAmp (toAmp c v) (slicePhysicalRepresentative c u)).im =
      2 * (pairAmp v u).re := by
  have he : pairAmp v u = pairAmp (toAmp c v) (toEnergy c u) := by
    unfold pairAmp
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    have hroot : 0 < Real.sqrt (c.hbar * ‖k‖) :=
      Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))
    apply Finset.sum_congr rfl
    intro i _
    simp only [toAmp, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul,
      map_mul, Complex.conj_ofReal]
    have he' : ((Real.sqrt (c.hbar * ‖k‖))⁻¹ : ℝ) * Real.sqrt (c.hbar * ‖k‖) = 1 :=
      inv_mul_cancel₀ hroot.ne'
    calc
      _ = (↑(1 : ℝ) : ℂ) * (conj (v k i) * u k i) := by simp
      _ = _ := by rw [← he', Complex.ofReal_mul]; ring
  rw [he, slicePhysicalRepresentative, pair_smul_right]
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_assoc, Complex.mul_im, Complex.mul_re]
  simp only [Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.ofReal_re, Complex.ofReal_im]
  field_simp [c.quantum.ne']

private def energyProbeMultiplier (c : Constants) (m : ℕ) (k : Space3) : ℝ :=
  (1 + c.hbar * ‖k‖) ^ m * (Real.sqrt (c.hbar * ‖k‖) + 1)

private theorem energyProbeMultiplier_measurable (c : Constants) (m : ℕ) :
    Measurable (energyProbeMultiplier c m) := by
  unfold energyProbeMultiplier
  fun_prop

private theorem energyProbeMultiplier_bound (c : Constants) (m : ℕ) (k : Space3) :
    |energyProbeMultiplier c m k| ≤
      ((1 + c.hbar) ^ m * (Real.sqrt c.hbar + 1)) * bracket k ^ (m + 1) := by
  have h₁ : 1 ≤ bracket k := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : ‖k‖ ≤ bracket k := Real.le_sqrt_of_sq_le (by linarith)
  have h₃ : Real.sqrt ‖k‖ ≤ bracket k := Real.sqrt_le_iff.mpr
    ⟨by unfold bracket; positivity, by
      rw [bracket, Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (‖k‖ - 1/2)]⟩
  have h₄ : 1 + c.hbar * ‖k‖ ≤ (1 + c.hbar) * bracket k := by
    rw [add_mul, one_mul]
    exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ c.quantum.le)
  have h₅ : Real.sqrt (c.hbar * ‖k‖) + 1 ≤ (Real.sqrt c.hbar + 1) * bracket k := by
    rw [Real.sqrt_mul c.quantum.le, add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h₃ (Real.sqrt_nonneg _)) h₁
  have hpos : 0 ≤ 1 + c.hbar * ‖k‖ := by positivity [c.quantum.le]
  rw [energyProbeMultiplier, abs_of_nonneg (mul_nonneg (pow_nonneg hpos _)
    (by positivity)), pow_succ]
  calc
    _ ≤ ((1 + c.hbar) * bracket k) ^ m * ((Real.sqrt c.hbar + 1) * bracket k) :=
      mul_le_mul (pow_le_pow_left₀ hpos h₄ _) h₅ (by positivity) (by positivity [c.quantum.le])
    _ = _ := by rw [mul_pow]; ring

private theorem probeWeight_slicePhysical_ae (c : Constants) (m : ℕ) (u : Amp) :
    probeWeight c m (slicePhysicalRepresentative c u) =ᵐ[volume]
      (Complex.I / (c.hbar : ℂ)) • weightedAmp u (energyProbeMultiplier c m) := by
  have hzero : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hzero] with k hk
  have hpos : 0 < Real.sqrt (c.hbar * ‖k‖) :=
    Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))
  have hroot : (1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹) * Real.sqrt (c.hbar * ‖k‖) =
      Real.sqrt (c.hbar * ‖k‖) + 1 := by
    rw [add_mul, one_mul, inv_mul_cancel₀ hpos.ne']
  funext i
  simp only [probeWeight, slicePhysicalRepresentative, toEnergy, weightedAmp, energyProbeMultiplier,
    Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
  rw [← Complex.ofReal_mul]
  calc
    _ = (((1 + c.hbar * ‖k‖) ^ m *
        ((1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹) * Real.sqrt (c.hbar * ‖k‖)) : ℝ) : ℂ) *
        (Complex.I / (c.hbar : ℂ) * u k i) := by push_cast; ring
    _ = _ := by rw [hroot]; push_cast; ring

private theorem slicePhysical_valid (c : Constants) {u : Amp} (hu : X 1 u) :
    Amplitude (slicePhysicalRepresentative c u) := by
  apply amplitude_smul
  have hw : Measurable (fun k : Space3 => Real.sqrt (c.hbar * ‖k‖)) := by fun_prop
  refine (weighted_amplitude_of_X hu hw (B := Real.sqrt c.hbar) ?_).1
  intro k
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul c.quantum.le, pow_one]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by unfold bracket; positivity, ?_⟩)
    (Real.sqrt_nonneg _)
  rw [bracket, Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (‖k‖ - 1/2)]

/-- An all-order smooth energy dual yields a valid physical probe, with
smooth time dependence in each of the book's physical probe weights. -/
theorem slicePhysical_probe_smooth (c : Constants) {I : Set ℝ} {u : ℝ → Amp}
    (hu : ∀ t ∈ I, SmoothEnergy (u t)) (hc : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ u) I) :
    (∀ t ∈ I, Probe c (slicePhysicalRepresentative c (u t))) ∧
      ∀ m, ContDiffOn ℝ ∞ (fun t => ampLp (probeWeight c m (slicePhysicalRepresentative c (u t)))) I := by
  have hvalid (m : ℕ) (t : ℝ) (ht : t ∈ I) :=
    (weighted_amplitude_of_X (hu t ht (m+1)) (energyProbeMultiplier_measurable c m)
      (energyProbeMultiplier_bound c m)).1
  have hv (m : ℕ) (t : ℝ) (ht : t ∈ I) : Amplitude (probeWeight c m (slicePhysicalRepresentative c (u t))) :=
    let he := probeWeight_slicePhysical_ae c m (u t)
    let ha := amplitude_smul (Complex.I / (c.hbar : ℂ)) (hvalid m t ht)
    ⟨fun i => (ha.1 i).ae_eq (he.symm.mono fun k hk => congrFun hk i),
      (he.and ha.2).mono fun k ⟨hk, hs⟩ => hk.symm ▸ hs⟩
  refine ⟨fun t ht => ⟨slicePhysical_valid c (hu t ht 1), fun m => hv m t ht⟩, fun m => ?_⟩
  have h := ampLp_weighted_contDiffOn (fun t ht => hu t ht (m+1)) (hc (m+1))
    (energyProbeMultiplier_measurable c m) (energyProbeMultiplier_bound c m)
  have hconstant : ContDiffOn ℝ ∞ (fun _ : ℝ => Complex.I / (c.hbar : ℂ)) I := contDiffOn_const
  apply (hconstant.smul h).congr
  intro t ht
  change ampLp (probeWeight c m (slicePhysicalRepresentative c (u t))) =
    (Complex.I / (c.hbar : ℂ)) • ampLp (weightedAmp (u t) (energyProbeMultiplier c m))
  rw [← ampLp_smul _ (hvalid m t ht)]
  exact (ampLp_congr (hv m t ht) (amplitude_smul _ (hvalid m t ht))
    (probeWeight_slicePhysical_ae c m (u t)))

end QG.Scalar.Fields
