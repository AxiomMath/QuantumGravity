import QG.Scalar.BlackHoles.Binding.Receipts.AxialLoadComplement
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorDerivatives
import QG.Boson.Invariance

/-! Ordinary axial parity in real white coordinates and its exact test on
the Wick form of the scalar load. -/

noncomputable section

open Filter MeasureTheory Matrix Set
open scoped Classical ComplexConjugate ContDiff InnerProductSpace Matrix Topology

set_option maxHeartbeats 1600000

namespace QG.Scalar.Binding.AxialWickParity

open ScalarModel ScalarModel.BH ScalarModel.Null Boson QG.Geometry
open Canonical.BH.AxialInput AxialParity

open private flipAmp flipAmp_valid flipAmp_lp flip_weyl eq_of_ampLp unitary_exists
  from QG.Scalar.BlackHoles.Binding.Receipts.AxialParity
open private rep_valid_of_mem ampLp_rep axial_valid fock_D_congr from QG.Scalar.BlackHoles.Binding.Receipts.AxialParity
open private span_tensor from QG.Scalar.BlackHoles.Binding.Receipts.AxialLoadComplement

private theorem project_neg (n : Space3) : Project (-n) = Project n := by
  ext i j
  simp [Project, PiLp.neg_apply]

private theorem crossMatrix_neg (n : Space3) : crossMatrix (-n) = -crossMatrix n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix, PiLp.neg_apply]

private theorem odd_tensor_neg (H : Harmonics) (m : ℕ) (j : Fin (2*(m+2)+1))
    (h : 2 ≤ m + 2) (n : Space3) :
    let M : ModeIndex := ⟨.odd, m+2, j, fun _ => h⟩
    tensorHarmonic H M (-n) = (-((-1 : ℝ) ^ m)) • tensorHarmonic H M n := by
  let M : ModeIndex := ⟨.odd, m+2, j, fun _ => h⟩
  let Y := H.atMode M
  let s := (-1 : ℝ) ^ m
  let T := sphereHess Y n
  have hY : ContDiff ℝ 2 Y := H.smooth (m+2) j 2
  have hhom : ∀ (a : ℝ) x, Y (a • x) = a ^ ((m+1)+1) * Y x := H.homogeneous (m+2) j
  have h₂ (i j : Axis) : partialD (partialD Y i) j (-n) = s * partialD (partialD Y i) j n := by
    rw [← neg_one_smul ℝ n]
    exact Barriers.partialD_homogeneous (partialD_smooth (m := 1) hY i)
      (Barriers.partialD_homogeneous (hY.of_le (by decide)) hhom i) j (-1) n
  have hess : (Matrix.of fun i j => partialD (partialD Y i) j (-n)) =
      s • (Matrix.of fun i j => partialD (partialD Y i) j n) := by
    ext i j
    exact h₂ i j
  have hT : sphereHess Y (-n) = s • T := by
    change sphereHess Y (-n) = s • sphereHess Y n
    simp only [sphereHess, TTproject, project_neg, hess, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_smul, smul_sub]
    congr 1
    rw [smul_smul]
    congr 1
    change s * _ / 2 = s * (_ / 2)
    ring
  have hX : crossMatrix (-n) * sphereHess Y (-n) = (-s) • (crossMatrix n * T) := by
    rw [crossMatrix_neg, hT, Matrix.mul_smul, neg_mul, neg_smul, smul_neg]
  change tensorHarmonic H M (-n) = (-s) • tensorHarmonic H M n
  unfold tensorHarmonic
  change Real.sqrt _ • ((2 : ℝ)⁻¹ • (crossMatrix (-n) * sphereHess Y (-n) + _ᵀ)) =
    (-s) • (Real.sqrt _ • ((2 : ℝ)⁻¹ • (crossMatrix n * T + _ᵀ)))
  rw [hX, Matrix.transpose_smul, ← smul_add, smul_comm (2 : ℝ)⁻¹ (-s), smul_comm (Real.sqrt _) (-s)]

private theorem mate_annular (H : Harmonics) {a : Amp} (ha : a ∈ annularAxial H) :
    realMate a ∈ annularAxial H := by
  obtain ⟨l, j, hl, f, hf, ⟨u, v, hu, hv⟩, rfl⟩ := ha
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = m + 2 := ⟨l-2, (Nat.sub_add_cancel hl).symm⟩
  let s : ℝ := -((-1 : ℝ) ^ m)
  let g (r : ℝ) := (s : ℂ) * conj (f r)
  refine ⟨m+2, j, hl, g, ?_, ⟨u, v, hu, ?_⟩, ?_⟩
  · exact contDiff_const.mul (Complex.conjCLE.contDiff.comp hf)
  · refine (closure_mono ?_).trans hv
    intro r hr
    exact Function.mem_support.mpr (fun hz => Function.mem_support.mp hr (by simp [g, hz]))
  · funext k a
    cases a with
    | inl ij =>
      have h := congrArg (fun M : Mat3 => M ij.1 ij.2) (odd_tensor_neg H m j hl (‖k‖⁻¹ • k))
      simp only [realMate, Canonical.BH.AxialInput.harmonic, norm_neg, smul_neg, Sum.elim_inl,
        map_mul, Complex.conj_ofReal]
      change conj (f ‖k‖) * (tensorHarmonic H _ (-(‖k‖⁻¹ • k)) ij.1 ij.2 : ℝ) = _
      rw [h]
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, g, s]
      ring
    | inr _ => simp [realMate, Canonical.BH.AxialInput.harmonic]

private theorem mate_span (H : Harmonics) {a : Amp}
    (ha : a ∈ Submodule.span ℂ (annularAxial H)) :
    realMate a ∈ Submodule.span ℂ (annularAxial H) := by
  induction ha using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span (mate_annular H ha)
  | zero =>
    rw [show realMate (0 : Amp) = 0 by funext k a; simp [realMate]]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [mate_add_apply]; exact Submodule.add_mem _ ha hb
  | smul z a _ ha => rw [mate_smul_apply]; exact Submodule.smul_mem _ _ ha

private theorem normAmp_mate (a : Amp) : normAmp (realMate a) = normAmp a := by
  simp only [normAmp, mate_pair, Complex.conj_re]

theorem axial_mate {H : Harmonics} {a : Amp} (ha : axial H a) : axial H (realMate a) := by
  obtain ⟨u, hu, hA, hv, hlim⟩ := ha
  refine ⟨fun n => realMate (u n), fun n => mate_span H (hu n), mate_valid hA,
    hv.mono fun _ hn => mate_valid hn, ?_⟩
  have hs (n : ℕ) : realMate (u n) - realMate a = realMate (u n - a) := by
    funext k i
    simp [realMate]
  simp_rw [hs, normAmp_mate]
  exact hlim

theorem axial_tensor {H : Harmonics} {a : Amp} (ha : axial H a) : TensorOnly a := by
  obtain ⟨u, hu, ha, hv, hlim⟩ := ha
  let v n := if Amplitude (u n) then u n else 0
  have hA (n : ℕ) : Amplitude (v n) := by
    by_cases h : Amplitude (u n) <;> simp [v, h, zero_amplitude]
  have hT (n : ℕ) : TensorOnly (v n) := by
    by_cases h : Amplitude (u n)
    · simpa only [v, ite_eq_left h] using span_tensor (hu n)
    · simp only [v, ite_eq_right h]
      exact ae_of_all _ fun _ => rfl
  have hEq : (fun n => normAmp (u n - a)) =ᶠ[atTop] fun n => normAmp (v n - a) := by
    filter_upwards [hv] with n hn
    simp [v, hn]
  have ht := (ampLp_tendsto hA ha).mpr (hlim.congr' hEq)
  obtain ⟨j, _, hj⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hzero : ∀ᵐ k ∂volume, ∀ n, frameRep (ampLp (v (j n))) k sc = 0 := ae_all_iff.mpr fun n => by
    filter_upwards [frameRep_ampLp (hA (j n)), hT (j n)] with k hk hz
    rw [hk, hz]
  filter_upwards [hj, hzero, frameRep_ampLp ha] with k hk hz hrep
  have hh := (PiLp.continuous_apply 2 (fun _ : Component => ℂ) sc).continuousAt.tendsto.comp hk
  have h : (fun n => (ampLp (v (j n)) k) sc) = fun _ => (0 : ℂ) := funext hz
  rw [Function.comp_def, h] at hh
  have he := tendsto_nhds_unique hh tendsto_const_nhds
  exact (congrFun hrep sc).symm.trans he

private theorem complement_orthogonal {H : Harmonics} {b : Amp} (hb : complement H b) :
    ampLp b ∈ (axialSpace H)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  have hW := rep_valid_of_mem hw
  rw [← ampLp_rep hW, ampLp_inner hW hb.1]
  exact hb.2 _ ((axial_iff hW).mpr ((ampLp_rep hW).symm ▸ hw))

private theorem flipAmp_split {H : Harmonics} {u a b : Amp} (hu : Amplitude u)
    (ha : axial H a) (hb : complement H b) (he : u =ᵐ[volume] a + b) :
    flipAmp H u =ᵐ[volume] -a + b := by
  have hA := axial_valid ha
  apply eq_of_ampLp (flipAmp_valid H hu) (amplitude_add (amplitude_neg hA) hb.1)
  rw [flipAmp_lp H hu, ampLp_congr hu (amplitude_add hA hb.1) he, ampLp_add hA hb.1,
    map_add, ampLp_add (amplitude_neg hA) hb.1, ampLp_neg hA,
    Submodule.reflection_mem_subspace_eq_self (complement_orthogonal hb),
    Submodule.reflection_orthogonal_apply,
    Submodule.reflection_mem_subspace_eq_self ((axial_iff hA).mp ha)]

private theorem complement_mate {H : Harmonics} {b : Amp} (hb : complement H b) :
    complement H (realMate b) := by
  refine ⟨mate_valid hb.1, fun a ha => ?_⟩
  calc
    pairAmp a (realMate b) = pairAmp (realMate (realMate a)) (realMate b) := by rw [mate_involutive]
    _ = 0 := by rw [mate_pair, hb.2 _ (axial_mate ha), map_zero]

private theorem flipAmp_real (H : Harmonics) {u : Amp} (hu : RealSection u) :
    RealSection (flipAmp H u) := by
  obtain ⟨a, b, ha, hb, he⟩ := decomposition H hu.1
  have h := flipAmp_split hu.1 ha hb he
  have hm : u =ᵐ[volume] realMate a + realMate b := by
    exact hu.2.symm.trans ((realMate_congr he).trans (EventuallyEq.of_eq (mate_add_apply a b)))
  refine ⟨flipAmp_valid H hu.1, (realMate_congr h).trans ?_⟩
  have hn : realMate (-a + b) = -realMate a + realMate b := by
    funext k i
    simp [realMate]
  exact (EventuallyEq.of_eq hn).trans (flipAmp_split hu.1 (axial_mate ha) (complement_mate hb) hm).symm

private def whiteFlipFn (H : Harmonics) (u : realFrameSpace) : realFrameSpace :=
  realFrameOfAmp (flipAmp H (frameRep u)) (flipAmp_real H (frameRep_real u))

private theorem whiteFlipFn_val (H : Harmonics) (u : realFrameSpace) :
    (whiteFlipFn H u : RealFrameAmbient) = (axialSpace H)ᗮ.reflection (u : RealFrameAmbient) := by
  have h := frameRep_ext (realFrameOfAmp_rep _ (flipAmp_real H (frameRep_real u)))
  change (whiteFlipFn H u : RealFrameAmbient) =
    (axialSpace H)ᗮ.reflection (ampLp (frameRep u)) at h
  rwa [ampLp_rep (frameRep_real u).1] at h

/-- The canonical axial reflection restricts to an orthogonal involution of
the real white coordinates. -/
def whiteFlip (H : Harmonics) : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace where
  toFun := whiteFlipFn H
  invFun := whiteFlipFn H
  left_inv u := Subtype.ext (by rw [whiteFlipFn_val, whiteFlipFn_val, Submodule.reflection_reflection])
  right_inv u := Subtype.ext (by rw [whiteFlipFn_val, whiteFlipFn_val, Submodule.reflection_reflection])
  map_add' u v := Subtype.ext (by
    change (whiteFlipFn H (u+v) : RealFrameAmbient) = _
    rw [whiteFlipFn_val, Submodule.coe_add, map_add, Submodule.coe_add, whiteFlipFn_val, whiteFlipFn_val])
  map_smul' r u := Subtype.ext (by
    change (whiteFlipFn H (r • u) : RealFrameAmbient) = _
    rw [whiteFlipFn_val, Submodule.coe_smul, Submodule.coe_smul, whiteFlipFn_val]
    exact map_smulₛₗ ((axialSpace H)ᗮ.reflection) (r : ℂ) (u : RealFrameAmbient))
  norm_map' u := by
    change ‖(whiteFlipFn H u : RealFrameAmbient)‖ = ‖(u : RealFrameAmbient)‖
    rw [whiteFlipFn_val, LinearIsometryEquiv.norm_map]

private theorem whiteFlip_rep (H : Harmonics) (u : realFrameSpace) :
    frameRep (whiteFlip H u) =ᵐ[volume] flipAmp H (frameRep u) :=
  realFrameOfAmp_rep _ (flipAmp_real H (frameRep_real u))

private theorem undo_axial {H : Harmonics} {a : Amp} (ha : axial H a) :
    undoScalar a =ᵐ[volume] a := by
  filter_upwards [axial_tensor ha] with k hk
  funext j
  by_cases hj : j = sc <;> simp [undoScalar, hj, hk]

private theorem undo_complement {H : Harmonics} {b : Amp} (hb : complement H b) :
    complement H (undoScalar b) := by
  refine ⟨undo_valid hb.1, fun a ha => ?_⟩
  calc
    pairAmp a (undoScalar b) = pairAmp (undoScalar a) (undoScalar b) :=
      realFrame_pair_congr (undo_axial ha).symm EventuallyEq.rfl
    _ = 0 := (undo_pair a b).trans (hb.2 a ha)

private theorem whiteFlip_configuration (H : Harmonics) (u : realFrameSpace) :
    configuration (whiteFlip H u) =ᵐ[volume] flipAmp H (configuration u) := by
  obtain ⟨a, b, ha, hb, he⟩ := decomposition H (frameRep_real u).1
  have hc : configuration u =ᵐ[volume] a + undoScalar b := by
    refine (undo_congr he).trans ?_
    rw [undo_add]
    exact (undo_axial ha).add EventuallyEq.rfl
  refine (undo_congr (whiteFlip_rep H u)).trans ?_
  apply (undo_congr (flipAmp_split (frameRep_real u).1 ha hb he)).trans
  rw [undo_add, ← neg_one_smul ℂ a, undo_smul, neg_one_smul ℂ (undoScalar a)]
  exact ((undo_axial ha).neg.add EventuallyEq.rfl).trans
    (flipAmp_split (config_valid u) ha (undo_complement hb) hc).symm

private theorem whiteFlip_vac {c : Constants} {x : Realized c} (H : Harmonics)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b) :
    (parity x H).flip S.vac = S.vac := by
  have hF : x.F = S.fock c.hbar := by unfold Realized.F; rw [hx]; rfl
  have hz : flipAmp H 0 =ᵐ[volume] 0 := by
    apply eq_of_ampLp (flipAmp_valid H zero_amplitude) zero_amplitude
    rw [flipAmp_lp H zero_amplitude, ampLp_zero, map_zero]
  have h := (unitary_exists x H).choose_spec 0 zero_amplitude
  change (parity x H).flip (x.F.expVec 0) = _ at h
  rw [hF] at h
  exact h.trans (S.expVec_congr (flipAmp_valid H zero_amplitude) zero_amplitude hz)

theorem whiteFlip_M {c : Constants} {x : Realized c} (H : Harmonics)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (u : realFrameSpace) (z : x.H.E) :
    (parity x H).flip (S.M u z) = S.M (whiteFlip H u) ((parity x H).flip z) := by
  have hD : S.displacement = x.F.D := by unfold Realized.F; rw [hx]; rfl
  have he := DFunLike.congr_fun (flip_weyl x H (config_valid u)) z
  change (parity x H).flip (x.F.D (configuration u) z) =
    x.F.D (flipAmp H (configuration u)) ((parity x H).flip z) at he
  rw [← fock_D_congr x.F (config_valid (whiteFlip H u))
    (flipAmp_valid H (config_valid u)) (whiteFlip_configuration H u)] at he
  simpa only [Sectors.M, hD] using he

private theorem whiteFlip_difference (H : Harmonics) (u : realFrameSpace) :
    axial H (frameRep (u - whiteFlip H u : realFrameSpace)) := by
  obtain ⟨a, b, ha, hb, hu⟩ := decomposition H (frameRep_real u).1
  have h := (whiteFlip_rep H u).trans (flipAmp_split (frameRep_real u).1 ha hb hu)
  let e := u - whiteFlip H u
  have hRep : frameRep e =ᵐ[volume] (2 : ℂ) • a := by
    filter_upwards [frameRep_sub u (whiteFlip H u), hu, h] with k hk hu' ho
    rw [hk, Pi.sub_apply, hu', ho]
    funext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hA := axial_valid ha
  apply (axial_iff (frameRep_real e).1).mpr
  rw [ampLp_congr (frameRep_real e).1 (amplitude_smul _ hA) hRep, ampLp_smul _ hA]
  exact Submodule.smul_mem _ _ ((axial_iff hA).mp ha)

private theorem scalar_shift {f : Amp} (hf : Amplitude f) (hs : ScalarOnly f) :
    ScalarOnly (frameRep (shift f)) := by
  filter_upwards [shift_rep hf, hs,
    (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hs]
    with k hk h₁ h₂
  intro i j
  rw [hk]
  have hts : tt i j ≠ sc := by simp [tt, sc]
  simp [shiftAmp, rotateScalar, signAmp, undoScalar, realMate, hts, h₁ i j, h₂ i j]

private theorem signFrame_of_tensor {u : realFrameSpace} (hu : TensorOnly (frameRep u)) :
    signFrame u = u := by
  apply Subtype.ext
  apply frameRep_ext
  refine (signFrame_rep u).trans ?_
  filter_upwards [hu] with k hk
  funext i
  by_cases h : i = sc <;> simp [signAmp, h, hk]

private theorem signFrame_of_scalar {u : realFrameSpace} (hu : ScalarOnly (frameRep u)) :
    signFrame u = -u := by
  apply Subtype.ext
  apply frameRep_ext
  have hn : frameRep (-(u : RealFrameAmbient)) =ᵐ[volume] -frameRep u := by
    simpa only [neg_one_smul ℂ] using frameRep_smul (-1 : ℂ) (u : RealFrameAmbient)
  refine (signFrame_rep u).trans (EventuallyEq.trans ?_ hn.symm)
  filter_upwards [hu] with k hk
  funext i
  rcases i with ⟨i,j⟩ | i
  · change signAmp (frameRep u) k (tt i j) = -frameRep u k (tt i j)
    have he : signAmp (frameRep u) k (tt i j) = frameRep u k (tt i j) := rfl
    rw [he, hk i j, neg_zero]
  · cases i
    rfl

private theorem signFrame_scalar_part (u : realFrameSpace) :
    ScalarOnly (frameRep (u - signFrame u : realFrameSpace)) := by
  filter_upwards [frameRep_sub u (signFrame u), signFrame_rep u] with k hk hs
  intro i j
  rw [hk, Pi.sub_apply, Pi.sub_apply, hs]
  exact sub_self _

private theorem sign_cubic {c : Constants} (a : Shear c) (d e u : realFrameSpace) :
    a.A (signFrame d) (signFrame e) (signFrame u) = a.A d e u := by
  have h : ∀ d u, a.A (signFrame d) (signFrame u) (signFrame u) = a.A d u u := a.sign_invariant
  have he := h d (e+u)
  simp only [map_add, _root_.add_apply] at he
  rw [a.swap₂ (signFrame d) (signFrame u) (signFrame e), a.swap₂ d u e] at he
  linarith [h d e, h d u]

/-- The two scalar placements in the cut cubic on the physical momentum
plane. The first argument supplies the tensor leg. -/
def scalarMixedDensity (c : Constants) (cut : ShearCut) (v d s : Amp)
    (q : Space3 × Space3) : ℂ :=
  let k := planeTriple q
  (cut.weight k : ℂ) * ((c.kappa : ℂ) * ((2 * Real.pi) ^ (-3/2 : ℝ) : ℝ) *
    (((∑ i, ∑ j, v (k 0) (tt i j) * (k 1 i * k 2 j : ℝ)) *
      (d (k 1) sc * s (k 2) sc + s (k 1) sc * d (k 2) sc)) /
    (2 * (∏ j, ‖k j‖ : ℝ))) / (∑ j, ‖k j‖ : ℝ))

private theorem scalar_cut_rectangle (c : Constants) (cut : ShearCut) (v d s : Amp)
    (q : Space3 × Space3) (hd : ∀ i a b, d (planeTriple q i) (tt a b) = 0)
    (hs : ∀ i a b, s (planeTriple q i) (tt a b) = 0) :
    cutDensity c cut (v+d+s) q - cutDensity c cut (v+d) q - cutDensity c cut (v+s) q +
      cutDensity c cut v q = scalarMixedDensity c cut v d s q := by
  let k := planeTriple q
  have hwd (i : Fin 3) : waveTensor (v+d) (k i) = waveTensor v (k i) := by
    funext x a b
    simp [waveTensor, hd i a b, k]
  have hws (i : Fin 3) : waveTensor (v+s) (k i) = waveTensor v (k i) := by
    funext x a b
    simp [waveTensor, hs i a b, k]
  have hwa (i : Fin 3) : waveTensor (v+d+s) (k i) = waveTensor v (k i) := by
    funext x a b
    simp [waveTensor, hd i a b, hs i a b, k]
  have hdk (a b : Axis) : d (k 0) (tt a b) = 0 := hd 0 a b
  have hsk (a b : Axis) : s (k 0) (tt a b) = 0 := hs 0 a b
  change (cut.weight k : ℂ) * cubicKernel c (v+d+s) k -
    (cut.weight k : ℂ) * cubicKernel c (v+d) k -
      (cut.weight k : ℂ) * cubicKernel c (v+s) k + (cut.weight k : ℂ) * cubicKernel c v k = _
  simp only [cubicKernel, hwa, hwd, hws, Pi.add_apply, hdk, hsk, add_zero, scalarMixedDensity]
  ring

private theorem white_frame_add (c : Constants) (u v : realFrameSpace) :
    white c.hbar (frameRep (u+v : realFrameSpace)) =ᵐ[volume]
      white c.hbar (frameRep u) + white c.hbar (frameRep v) :=
  (white_congr c.hbar (frameRep_add u v)).trans (EventuallyEq.of_eq (white_add _ _ _))

private theorem scalar_cube_rectangle {c : Constants} (a : Shear c) (d e s : realFrameSpace)
    (hd : ScalarOnly (frameRep d)) (hs : ScalarOnly (frameRep s)) :
    a.A (e+d+s) (e+d+s) (e+d+s) - a.A (e+d) (e+d) (e+d) -
      a.A (e+s) (e+s) (e+s) + a.A e e e = 6 * a.A d e s := by
  have hdds := sign_cubic a d d s
  have hssd := sign_cubic a s s d
  rw [signFrame_of_scalar hd, signFrame_of_scalar hs] at hdds
  rw [signFrame_of_scalar hd, signFrame_of_scalar hs] at hssd
  simp only [map_neg, _root_.neg_apply] at hdds hssd
  rw [a.expand (e+d) s, a.expand e s]
  simp only [map_add, _root_.add_apply]
  have hA : a.A s d e = a.A d e s := (a.swap₁ s d e).trans (a.swap₂ d s e)
  have hB : a.A s e d = a.A d e s := (a.swap₂ s e d).trans hA
  have hC : a.A s d d = a.A d d s := (a.swap₁ s d d).trans (a.swap₂ d s d)
  simp only [hA, hB, hC]
  linarith

private theorem scalar_mixed_integral {c : Constants} (a : Shear c) (d e s : realFrameSpace)
    (hd : ScalarOnly (frameRep d)) (hs : ScalarOnly (frameRep s)) :
    let density := scalarMixedDensity c a.cut (white c.hbar (frameRep e))
      (white c.hbar (frameRep d)) (white c.hbar (frameRep s))
    Integrable density ∧ 6 * a.A d e s = (∫ q, density q).re := by
  let E := white c.hbar (frameRep e)
  let D := white c.hbar (frameRep d)
  let T := white c.hbar (frameRep s)
  let P := cutDensity c a.cut
  have hA : white c.hbar (frameRep (e+d+s : realFrameSpace)) =ᵐ[volume] E+D+T :=
    (white_frame_add c (e+d) s).trans ((white_frame_add c e d).add EventuallyEq.rfl)
  have hD : white c.hbar (frameRep (e+d : realFrameSpace)) =ᵐ[volume] E+D := white_frame_add c e d
  have hT : white c.hbar (frameRep (e+s : realFrameSpace)) =ᵐ[volume] E+T := white_frame_add c e s
  have hI (u : realFrameSpace) {v : Amp}
      (hv : white c.hbar (frameRep u) =ᵐ[volume] v) : Integrable (P v) :=
    (a.integrable _ (frameRep_real u).1).congr (cutDensity_congr c a.cut hv)
  have h₁ := hI _ hA
  have h₂ := hI _ hD
  have h₃ := hI _ hT
  have h₄ : Integrable (P E) := hI e EventuallyEq.rfl
  have hdw : ∀ᵐ k ∂volume, ∀ i j, D k (tt i j) = 0 := by
    filter_upwards [hd] with k hk
    intro i j
    simp [D, white, hk i j]
  have htw : ∀ᵐ k ∂volume, ∀ i j, T k (tt i j) = 0 := by
    filter_upwards [hs] with k hk
    intro i j
    simp [T, white, hk i j]
  have hd' : ∀ᵐ q : Space3 × Space3 ∂volume, ∀ i a b, D (planeTriple q i) (tt a b) = 0 :=
    ae_all_iff.mpr fun i => (plane_leg_quasiMeasurePreserving i).ae hdw
  have hs' : ∀ᵐ q : Space3 × Space3 ∂volume, ∀ i a b, T (planeTriple q i) (tt a b) = 0 :=
    ae_all_iff.mpr fun i => (plane_leg_quasiMeasurePreserving i).ae htw
  have hpoint : (fun q => P (E+D+T) q - P (E+D) q - P (E+T) q + P E q) =ᵐ[volume]
      scalarMixedDensity c a.cut E D T := by
    filter_upwards [hd', hs'] with q hq gq
    exact scalar_cut_rectangle c a.cut E D T q hq gq
  refine ⟨(((h₁.sub h₂).sub h₃).add h₄).congr hpoint, ?_⟩
  change 6 * a.A d e s = (∫ q, scalarMixedDensity c a.cut E D T q).re
  have hAdd := integral_add ((h₁.sub h₂).sub h₃) h₄
  have hSub := integral_sub (h₁.sub h₂) h₃
  simp only [Pi.sub_apply] at hAdd hSub
  rw [← integral_congr_ae hpoint, hAdd, hSub, integral_sub h₁ h₂,
    Complex.add_re, Complex.sub_re, Complex.sub_re]
  change 6 * a.A d e s = primitive c a.cut (E+D+T) - primitive c a.cut (E+D) -
    primitive c a.cut (E+T) + primitive c a.cut E
  rw [a.diag_of_ae hA, a.diag_of_ae hD, a.diag_of_ae hT, a.diag_of_ae (u := e) EventuallyEq.rfl]
  exact (scalar_cube_rectangle a d e s hd hs).symm

/-- The two scalar placements have an integrable joint density on the
Lebesgue momentum plane. -/
theorem scalar_mixed_integrable {c : Constants} (a : Shear c) (d e s : realFrameSpace)
    (hd : ScalarOnly (frameRep d)) (hs : ScalarOnly (frameRep s)) :
    Integrable (scalarMixedDensity c a.cut (white c.hbar (frameRep e))
      (white c.hbar (frameRep d)) (white c.hbar (frameRep s))) :=
  (scalar_mixed_integral a d e s hd hs).1

/-- The installed continuous cubic coefficient is exactly the integral of
the tensor leg against the two scalar placements of the physical cut. -/
theorem scalar_mixed_coefficient {c : Constants} (a : Shear c) (d e s : realFrameSpace)
    (hd : ScalarOnly (frameRep d)) (hs : ScalarOnly (frameRep s)) :
    6 * a.A d e s = (∫ q, scalarMixedDensity c a.cut (white c.hbar (frameRep e))
      (white c.hbar (frameRep d)) (white c.hbar (frameRep s)) q).re :=
  (scalar_mixed_integral a d e s hd hs).2

private theorem contraction_of_scalar_test {c : Constants} (a : Shear c) {H : Harmonics}
    {d : realFrameSpace} (hd : ScalarOnly (frameRep d))
    (hMixed : ∀ e s : realFrameSpace, axial H (frameRep e) → ScalarOnly (frameRep s) →
      a.A d e s = 0) (e : realFrameSpace) (he : axial H (frameRep e)) (u : realFrameSpace) :
    a.A d e u = 0 := by
  have h := sign_cubic a d e u
  rw [signFrame_of_scalar hd, signFrame_of_tensor (axial_tensor he)] at h
  simp only [map_neg, _root_.neg_apply] at h
  have hz := hMixed e (u - signFrame u) he (signFrame_scalar_part u)
  rw [map_sub] at hz
  linarith

/-- For a scalar displacement only the trilinear coefficient with one
axial tensor and two scalar inputs is needed. The real white reflection
then leaves both Wick coefficients unchanged. -/
theorem scalar_twist_of_mixed {c : Constants} {x : Realized c} (H : Harmonics)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    {f : Amp} (hf : Amplitude f) (hs : ScalarOnly f)
    (hMixed : ∀ e s : realFrameSpace, axial H (frameRep e) → ScalarOnly (frameRep s) →
      a.A (shift f) e s = 0) (z : x.H.E) :
    (parity x H).flip (a.twist S b (shift f) z) =
      a.twist S b (shift f) ((parity x H).flip z) := by
  let d := shift f
  let O := whiteFlip H
  let P := a.form d
  have hz (e : realFrameSpace) (he : axial H (frameRep e)) (u : realFrameSpace) :
      a.A d e u = 0 := contraction_of_scalar_test a (scalar_shift hf hs) hMixed e he u
  change (parity x H).flip (P.action S b (-1 / c.hbar) z) = _
  refine P.action_unitary S b b P O (parity x H).flip (whiteFlip_vac H a S b hx)
    (whiteFlip_M H a S b hx) (fun u => ?_) _ z
  let e := u - O u
  have he : axial H (frameRep e) := whiteFlip_difference H u
  have hO : O u = u - e := by dsimp only [e]; abel
  have hL : a.A d d (O u) = a.A d d u := by
    rw [hO, map_sub, a.swap₂ d d e, hz e he d, sub_zero]
  have hB : a.A d (O u) (O u) = a.A d u u := by
    simp only [hO, map_sub, _root_.sub_apply, hz e he u, hz e he e, sub_zero]
    rw [a.swap₂ d u e, hz e he u, sub_zero]
  simp only [WickForm.fourier, gaussFactor, LinearIsometryEquiv.norm_map, P, Shear.form_L,
    Shear.form_B, hL, hB]

variable {c : Constants} {x : Realized c} {w : Field x} {fac : Factors x}
  {J : ℝ} {F : Barrier}

/-- The exact amplitude of the marked scalar load at radius `R`. -/
def loadAmp (B : Canonical.BH.System w fac J F) (i : Bool) (R : ℝ) : Amp :=
  R • dilate (length c R) (Canonical.BH.initial (B.pair.ref i) 8)

theorem loadAmp_scalar (B : Canonical.BH.System w fac J F) (i : Bool)
    {R : ℝ} (hR : 0 < R) : ScalarOnly (loadAmp B i R) := by
  let A := B.pair.ref i
  let T := A.evolution.launch 8
  have hs : ScalarOnly (Canonical.BH.initial A 8) := by
    filter_upwards [(A.evolution.lift T).1] with k hk
    intro a b
    change toAmp units (A.evolution.y T) k (tt a b) = 0
    simp [toAmp, weightedAmp, hk a b]
  have hL : 0 < length c R := mul_pos hR (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum))
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hs]
    with k hk
  intro a b
  change (R • dilate (length c R) (Canonical.BH.initial A 8)) k (tt a b) = 0
  simp [dilate, hk a b]

/-- The actual marked load test follows from the scalar mixed coefficient
of its installed cut shear, with all ordinary Fock identifications fixed. -/
theorem loadEven_of_mixed (B : Canonical.BH.System w fac J F) (i : Bool) {R : ℝ}
    (hR : 0 < R) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    (hMixed : ∀ e s : realFrameSpace, axial B.H (frameRep e) → ScalarOnly (frameRep s) →
      a.A (shift (loadAmp B i R)) e s = 0) : AxialColumnAssembly.LoadEven B i R := by
  have ha : complement B.H (loadAmp B i R) := AxialLoadComplement.physical_complement B i hR
  exact AxialColumnAssembly.loadEven_of_twist a S b hx ha
    (scalar_twist_of_mixed B.H a S b hx ha.1 (loadAmp_scalar B i hR) hMixed)

/-- An exact momentum-plane selection rule suffices for the actual load
parity. The premise contains only the ordinary screened tensor leg, the
actual scalar white shift and an arbitrary scalar white test. -/
theorem loadEven_of_matter_selection (B : Canonical.BH.System w fac J F) (i : Bool) {R : ℝ}
    (hR : 0 < R) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    (hSelection : ∀ e s : realFrameSpace, axial B.H (frameRep e) → ScalarOnly (frameRep s) →
      (∫ q, scalarMixedDensity c a.cut (white c.hbar (frameRep e))
        (white c.hbar (frameRep (shift (loadAmp B i R)))) (white c.hbar (frameRep s)) q).re = 0) :
    AxialColumnAssembly.LoadEven B i R := by
  apply loadEven_of_mixed B i hR a S b hx
  intro e s he hs
  have hf : Amplitude (loadAmp B i R) := (AxialLoadComplement.physical_complement B i hR).1
  have hd := scalar_shift hf (loadAmp_scalar B i hR)
  have h := scalar_mixed_coefficient a (shift (loadAmp B i R)) e s hd hs
  rw [hSelection e s he hs] at h
  linarith

end QG.Scalar.Binding.AxialWickParity
