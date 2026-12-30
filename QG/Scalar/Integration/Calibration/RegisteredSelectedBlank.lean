import QG.Scalar.Integration.Calibration.RegisteredReceiverSchedule
import QG.Scalar.Geometry.Normalization.CalibrationRecenterConfiguration
import QG.Witness.Frames
import QG.Boson.Irreducible
import Mathlib.Analysis.Normed.Operator.Extend

/-! The exact blank energy law of the selected registered controls. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Recognition Witness Boson QG.Approximation
open Canonical.BH.Calibration

private theorem columns_on_vacuum_line {H : Hilbert} (S : Sectors H) (ρ : State H)
    (h : ∀ f, Amplitude f →
      ρ.read (unitaryOp (S.displacement f)) = ⟪S.vac, S.displacement f S.vac⟫_ℂ) :
    ∀ j, ∃ z : ℂ, ρ.vec j = z • S.vac := by
  let W (f : ValidAmp) : Op H := unitaryOp (S.displacement f)
  let V := Submodule.span ℂ (Set.range W)
  have hw (f : ValidAmp) : W f ∈ V := Submodule.subset_span (Set.mem_range_self f)
  have hWmul (f g : ValidAmp) :
      W f * W g = ordinaryPhase f g • W ⟨f + g, amplitude_add f.property g.property⟩ := by
    apply ContinuousLinearMap.ext
    exact S.displacement_mul f.property g.property
  have hleft (f : ValidAmp) {A : Op H} (hA : A ∈ V) : W f * A ∈ V := by
    induction hA using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨g, rfl⟩ := hx
        rw [hWmul]
        exact V.smul_mem _ (hw _)
    | zero => rw [mul_zero]; exact V.zero_mem
    | add x y hx hy ihx ihy => rw [mul_add]; exact V.add_mem ihx ihy
    | smul a x hx ihx => rw [mul_smul_comm]; exact V.smul_mem _ ihx
  have hmul {A B : Op H} (hA : A ∈ V) (hB : B ∈ V) : A * B ∈ V := by
    induction hA using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨f, rfl⟩ := hx
        exact hleft f hB
    | zero => rw [zero_mul]; exact V.zero_mem
    | add x y hx hy ihx ihy => rw [add_mul]; exact V.add_mem ihx ihy
    | smul a x hx ihx => rw [smul_mul_assoc]; exact V.smul_mem _ ihx
  have hstar {A : Op H} (hA : A ∈ V) : star A ∈ V := by
    induction hA using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨f, rfl⟩ := hx
        change (unitaryOp (S.displacement f)).adjoint ∈ V
        rw [show (unitaryOp (S.displacement f)).adjoint =
          unitaryOp (S.displacement f).symm from (S.displacement f).adjoint_eq_symm,
          S.displacement_symm f.property]
        exact hw ⟨-f, amplitude_neg f.property⟩
    | zero => rw [star_zero]; exact V.zero_mem
    | add x y hx hy ihx ihy => rw [star_add]; exact V.add_mem ihx ihy
    | smul a x hx ihx => rw [star_smul]; exact V.smul_mem _ ihx
  have hread {A : Op H} (hA : A ∈ V) : ρ.read A = ⟪S.vac, A S.vac⟫_ℂ := by
    induction hA using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨f, rfl⟩ := hx
        exact h f f.property
    | zero => simp [Density.read]
    | add x y hx hy ihx ihy => rw [readAdd, ihx, ihy, add_apply, inner_add_right]
    | smul a x hx ihx => rw [readScale, ihx, smul_apply, inner_smul_right]
  have hnorm (A : V) : HasSum (fun j => ‖(A : Op H) (ρ.vec j)‖ ^ 2)
      (‖(A : Op H) S.vac‖ ^ 2) := by
    let L : Op H := A
    have hL : ρ.read (star L * L) = ⟪S.vac, (star L * L) S.vac⟫_ℂ :=
      hread (hmul (hstar A.property) A.property)
    have hDiag (v : H.E) : (⟪v, (star L * L) v⟫_ℂ).re = ‖L v‖ ^ 2 := by
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    simpa only [hL, hDiag] using Complex.hasSum_re (readSum ρ (star L * L))
  let ev (v : H.E) : V →ₗ[ℂ] H.E :=
    ((ContinuousLinearMap.apply ℂ H.E v).toLinearMap).comp V.subtype
  have hDense : DenseRange (ev S.vac) := by
    change Dense (LinearMap.range (ev S.vac) : Set H.E)
    apply ((totalSpan _).mp S.translate_total).mono
    apply Submodule.span_le.mpr
    rintro _ ⟨f, rfl⟩
    exact ⟨⟨W f, hw f⟩, rfl⟩
  intro j
  have hBound (A : V) : ‖ev (ρ.vec j) A‖ ≤ 1 * ‖ev S.vac A‖ := by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖(A : Op H) (ρ.vec j)‖ ^ 2 ≤ ‖(A : Op H) S.vac‖ ^ 2
    rw [← (hnorm A).tsum_eq]
    exact (hnorm A).summable.le_tsum j (fun i _ => sq_nonneg _)
  let T : Op H := (ev (ρ.vec j)).extendOfNorm (ev S.vac)
  have hT (A : V) : T ((A : Op H) S.vac) = (A : Op H) (ρ.vec j) :=
    LinearMap.extendOfNorm_eq hDense ⟨1, hBound⟩ A
  have hComm (f : Amp) (hf : Amplitude f) (v : H.E) :
      T (S.displacement f v) = S.displacement f (T v) := by
    let g : ValidAmp := ⟨f, hf⟩
    have he : (fun w => T (W g w)) = fun w => W g (T w) := by
      apply hDense.equalizer (T.continuous.comp (W g).continuous)
        ((W g).continuous.comp T.continuous)
      funext A
      change T ((W g * (A : Op H)) S.vac) = W g (T ((A : Op H) S.vac))
      rw [hT A, hT ⟨W g * (A : Op H), hleft g A.property⟩]
      rfl
    exact congrFun he v
  obtain ⟨z, hz⟩ := S.ordinary_commutant T hComm
  have hv := hT ⟨W ⟨0, zero_amplitude⟩, hw ⟨0, zero_amplitude⟩⟩
  change T (S.displacement 0 S.vac) = S.displacement 0 (ρ.vec j) at hv
  rw [S.displacement_zero, S.displacement_zero, hz] at hv
  exact ⟨z, hv.symm⟩


private theorem sameState_of_column_scalars {H : Hilbert} {ρ : State H} {u : H.E}
    (hu : ‖u‖ = 1) (h : ∀ j, ∃ z : ℂ, ρ.vec j = z • u) :
    SameState ρ (Density.pure u hu) := by
  choose z hz using h
  have hNorm (j : ℕ) : ‖ρ.vec j‖ ^ 2 = ‖z j‖ ^ 2 := by rw [hz, norm_smul, hu, mul_one]
  have hTrace : (∑' j, ((‖z j‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_tsum]
    simp_rw [← hNorm]
    rw [ρ.trace_one.tsum_eq, Complex.ofReal_one]
  intro O
  rw [Witness.pureRead, Density.read]
  calc
    _ = ∑' j, ((‖z j‖ ^ 2 : ℝ) : ℂ) * ⟪u, O u⟫_ℂ := by
      apply tsum_congr
      intro j
      rw [hz, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
        mul_comm (conj (z j)) (z j), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = _ := by rw [tsum_mul_right, hTrace, one_mul]

private theorem pure_stateLaw {H : Hilbert} (A : Spectrum H) (u : H.E) (hu : ‖u‖ = 1) :
    stateLaw (Density.pure u hu) A = A.law u := by
  ext B hB
  rw [stateLaw, Measure.sum_apply _ hB, tsum_eq_single 0]
  · simp [Density.pure]
  intro i hi
  simpa only [Density.pure, ite_eq_right hi] using (lawZero A hB 0).2 (map_zero _)

private theorem prepared_blank_energy_law {c : Constants} {x : Realized c} {factors : Factors x}
    (hAssigned : Assigned x factors) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {w : Field x} {A : Canonical.BH.Continuation g J} {a : ℝ} {p : Prior} {n : ℕ}
    (T : Control p w A a n) {R : ℝ} (hR : 0 < R)
    (hBlank : ∀ i, T.diff.weight i = 0) (hPrepared : prepared T T.diff T.mass T.velocity R) :
    moments (T.ρ R) x.D.energy = x.D.energy.law (fresh w R (A.y a)) := by
  obtain ⟨s, hs, hCharacteristic⟩ := hPrepared
  let L := length c R
  let U := loadOrder w R (A.y a) s (multiplier T.diff T.mass • T.velocity)
  let ρ := inFrame U.symm (T.ρ R)
  have hL : 0 < L := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have hD (b : Amp) : x.F.D b = S.displacement b := by rw [hF]; rfl
  have hvac : x.F.o = S.vac := by rw [hF]; rfl
  have hVacuum (b : Amp) (hb : Amplitude b) :
      ρ.read (unitaryOp (S.displacement b)) = ⟪S.vac, S.displacement b S.vac⟫_ℂ := by
    let q := dilate L⁻¹ b
    have hq : Amplitude q := dilate_valid (inv_pos.mpr hL) hb
    have hbq : dilate L q = b := dilate_inverse hL b
    have hSquare := T.diff.square q hq
    simp only [hBlank, zero_mul, Finset.sum_const_zero, sub_eq_zero] at hSquare
    have hReading := hCharacteristic q hq
    change (T.ρ R).read (pullOp U.symm (unitaryOp (x.F.D (dilate L q)))) = _ at hReading
    rw [hbq, hD, hSquare] at hReading
    rw [show ρ.read (unitaryOp (S.displacement b)) =
      (T.ρ R).read (pullOp U.symm (unitaryOp (S.displacement b))) from
      pushed U.symm (T.ρ R) _, hReading]
    rw [Sectors.vac, S.displacement_expect hb, ← hbq, dilate_pair hL, pair_norm_sq hq]
    push_cast
    ring_nf
  have hsZero : recentered T.diff x R 0 := by
    have hE : toEnergy units (0 : Amp) = 0 := by ext k i; simp [toEnergy, weightedAmp]
    refine ⟨zero_amplitude, ?_, fun b _ => ?_⟩
    · rw [hE]
      intro m
      have hz : xWeight m (0 : Amp) = 0 := by ext k i; simp [xWeight, weightedAmp]
      exact show Amplitude (xWeight m 0) from hz.symm ▸ zero_amplitude
    · simp [signal, pairAmp, Difference.contract, hBlank]
  have hShift : dilate L s =ᵐ[volume] (0 : Amp) := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae
      (QG.Scalar.Geometry.recentered_eq_ae T.diff R hs hsZero)] with k hk
    funext i
    simp only [dilate, hk, Pi.zero_apply, mul_zero]
  have hDisp : x.F.D (dilate L s) S.vac = S.vac := by
    rw [hD, S.displacement_congr (dilate_valid hL hs.1) zero_amplitude hShift, S.displacement_zero]
  have hWzero (u : x.H.E) : w.W 0 u = u := by
    have hh := (w.physical 0 zero_amplitude).1 0 u
    simp only [zero_smul, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hh
    simpa only [show (fun _ : ℝ => (1 : ℂ)) = 1 from rfl, boundedOne] using hh
  have hJ : x.J S.vac = x.o := by
    rw [← hvac]
    exact (x.J.symm_apply_eq.mp (Canonical.BH.assignedCutGround hAssigned)).symm
  have hZero : dilate L (0 : Amp) = 0 := by ext k i; simp [dilate]
  have hLoad : U S.vac = fresh w R (A.y a) := by
    simp only [U, loadOrder, blank T.diff T.mass hBlank, zero_smul, smul_zero, LinearIsometryEquiv.trans_apply]
    change w.W (dilate L 0) (w.W (R • dilate L (toAmp units (A.y a)))
      (x.J (x.F.D (dilate L s) S.vac))) = _
    rw [hZero, hWzero, hDisp, hJ, fresh]
  have hColumns (j : ℕ) : ∃ z : ℂ, (T.ρ R).vec j = z • fresh w R (A.y a) := by
    obtain ⟨z, hz⟩ := columns_on_vacuum_line S ρ hVacuum j
    refine ⟨z, ?_⟩
    change U.symm ((T.ρ R).vec j) = z • S.vac at hz
    rw [← U.apply_symm_apply ((T.ρ R).vec j), hz, map_smul, hLoad]
  have hu : ‖fresh w R (A.y a)‖ = 1 := by rw [← hLoad, U.norm_map, S.vac_norm]
  change stateLaw (T.ρ R) x.D.energy = _
  rw [Witness.sameLaw _ (sameState_of_column_scalars hu hColumns), pure_stateLaw]


/-- At every positive radius where the covariance weights vanish, the
published paired control has exactly the fresh state's full energy law.
The energy comparison therefore vanishes pointwise at that same stage. -/
theorem RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen_blank
    {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)} {p : CutPlan F.finalLaws P m}
    {q : CutPlan F.stopLaws P k} {o s : OperatingData completedHilbert}
    {J : ℝ} {barrier : Barrier} {prior : Prior}
    (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
    (h : RegisteredPair F p q o s)
    (D : ∀ i a n, Difference prior n ((B.pair.ref i).evolution.tangent a prior.date))
    (M : ∀ i a, ℕ → Branch ((B.pair.ref i).evolution.y a) ((B.pair.ref i).evolution.a a))
    (v : Bool → ℝ → ℕ → Amp)
    (hScale : ∀ i a n, scaleGen (toAmp units ((B.pair.ref i).evolution.y a)) (v i a n))
    (hSmooth : ∀ i a n, SmoothEnergy (toEnergy units (v i a n)))
    (i : Bool) (a : ℝ) (n : ℕ) {R : ℝ} (hR : 0 < R) (hBlank : ∀ j, (D i a n).weight j = 0) :
    let T := RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D M v hScale hSmooth i a n
    let A := (B.pair.ref i).evolution
    let x := finalCut F p o
    moments (T.ρ R) x.D.energy = x.D.energy.law (fresh (Fields.field F.finalLaws p o) R (A.y a)) ∧
      energyError T R = 0 := by
  intro T A x
  have hSpec := RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen_spec
    B h D M v hScale hSmooth i a n
  have hWeights : ∀ j, T.diff.weight j = 0 := by
    change ∀ j, (RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D M v hScale hSmooth
      i a n).diff.weight j = 0
    rw [hSpec.1]
    exact hBlank
  have hLaw := prepared_blank_energy_law h.1.2.2 completedSectors rfl T hR hWeights
    ((hSpec.2.2.2 R hR).1)
  exact ⟨hLaw, by rw [energyError, hLaw, rawMean, sub_self, mul_zero]⟩

end QG.Scalar.Integration
