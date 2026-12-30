import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorExchangeKernel

/-! The ordinary Weyl plane and the selected-mode product on the same carrier. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology
open QG.ScalarModel QG.Boson QG.Witness QG.Approximation QG.Oscillator
open QG.Recognition hiding selected
open QG.Scalar.Laboratory QG.Scalar.Fields QG.Scalar.Records

namespace QG.Scalar.Binding.ReceiptPrecursorCarrierChart

open private axis selected Selected Remainder axis_ortho modeSplit spectrum_pair
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursor
open private faceCoherent_total faceSwap_pairTotal from QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock
open private sector_expVec_eq from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorPhase
open ReceiptPrecursorCompactPair (weylScale exchange)
open ReceiptPrecursorSwapComparison (exchangeSign)

variable {H P K : Hilbert} {h : ℝ}

private def realAxis (a : Amp) : Fin (1 + 0) → Amp := fun _ => (weylScale : ℂ) • a
private def imaginaryAxis (a : Amp) : Fin (1 + 0) → Amp := fun _ =>
  ((weylScale : ℂ) * Complex.I) • a

private theorem scale_sq : weylScale ^ 2 = (2 : ℝ)⁻¹ := by
  rw [weylScale, inv_pow, Real.sq_sqrt (by norm_num)]

/-- The literal unit axis and its imaginary quadrature give the canonical Weyl frame. -/
private theorem ordinaryShift (a : Amp) (ha : Amplitude a) (hn : pairAmp a a = 1) :
    Shift (realAxis a) (imaginaryAxis a) := by
  refine ⟨fun _ => ⟨amplitude_smul _ ha, amplitude_smul _ ha⟩, fun i j => ?_⟩
  have hij : i = j := by
    change Fin 1 at i j
    exact Subsingleton.elim i j
  subst j
  have hself (f : Amp) : (pairAmp f f).im = 0 := by
    have he := congrArg Complex.im (pair_conj f f)
    rw [Complex.conj_im] at he
    linarith
  refine ⟨hself _, hself _, ?_⟩
  simp only [ite_true, realAxis, imaginaryAxis, pair_smul_left, pair_smul_right, hn, mul_one,
    Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, zero_add, sub_zero]
  nlinarith [scale_sq]

private def zeta (t : PhaseSpace (1 + 0)) : ℂ :=
  ((t.fst 0 : ℂ) + Complex.I * (t.snd 0 : ℝ)) / (Real.sqrt 2 : ℂ)

private theorem zeta_onto : Function.Surjective zeta := by
  intro z
  let c := z * (Real.sqrt 2 : ℂ)
  refine ⟨WithLp.toLp 2 (EuclideanSpace.single 0 c.re, EuclideanSpace.single 0 c.im), ?_⟩
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  change (((EuclideanSpace.single (0 : Fin (1 + 0)) c.re 0 : ℝ) : ℂ) + Complex.I *
    ((EuclideanSpace.single (0 : Fin (1 + 0)) c.im 0 : ℝ) : ℂ)) / _ = _
  simp only [EuclideanSpace.single, PiLp.single_apply, ite_true]
  rw [mul_comm Complex.I, Complex.re_add_im, mul_div_cancel_right₀ _ hn]

private theorem planeAmp_axis (a : Amp) (t : PhaseSpace (1 + 0)) :
    planeAmp (realAxis a) (imaginaryAxis a) t = zeta t • a := by
  rw [planeAmp, Fin.sum_univ_one, realAxis, imaginaryAxis]
  simp only [← Complex.coe_smul, smul_smul, ← add_smul, zeta, weylScale, Complex.ofReal_inv]
  congr 1
  ring

private theorem zeta_sq (t : PhaseSpace (1 + 0)) : ‖zeta t‖ ^ 2 = ‖t‖ ^ 2 / 2 := by
  have ht : ‖t‖ ^ 2 = t.fst 0 ^ 2 + t.snd 0 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    change ⟪t.fst, t.fst⟫_ℝ + ⟪t.snd, t.snd⟫_ℝ = _
    simp only [PiLp.inner_apply, Real.inner_apply, pow_two]
    change (∑ i : Fin 1, t.fst i * t.fst i) + (∑ i : Fin 1, t.snd i * t.snd i) = _
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
  rw [zeta, norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num), mul_comm Complex.I, Complex.sq_norm, Complex.normSq_add_mul_I, ht]

private theorem gaussian_axis (a : Amp) (hn : pairAmp a a = 1) (t : PhaseSpace (1 + 0)) :
    Complex.exp (-pairAmp (zeta t • a) (zeta t • a) / 2) = (weightG 1 t : ℂ) := by
  rw [pair_smul_left, pair_smul_right, hn, mul_one, Complex.conj_mul', weightG,
    Complex.ofReal_exp]
  congr 1
  rw [← Complex.ofReal_pow, zeta_sq]
  unfold temp
  push_cast
  ring

variable (F : Fock H h) (a : Amp) (ha : Amplitude a) (hn : pairAmp a a = 1)

/-- Ordinary Weyl displacements in the literal mode, transported through the
recorded carrier unitary. -/
def ordinaryAction (L : Unitary P H) : PlaneAction P (1 + 0) where
  W t := (L.trans ((ordinaryPlane (faceFockSectors F) (ordinaryShift a ha hn)).W t)).trans L.symm
  zero v := by rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    PlaneAction.zero, LinearIsometryEquiv.symm_apply_apply]
  cont v := L.symm.continuous.comp ((ordinaryPlane (faceFockSectors F) (ordinaryShift a ha hn)).cont (L v))
  mul t u v := by
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
      PlaneAction.mul, map_smul]

/-- Synthesis in the ordinary carrier acts by displacement of the normalized
complex coordinate times the literal axis. -/
theorem ordinaryAction_apply (L : Unitary P H) (t : PhaseSpace (1 + 0)) (v : P.E) :
    (ordinaryAction F a ha hn L).W t v =
      L.symm ((faceFockSectors F).displacement (zeta t • a) (L v)) := by
  change L.symm ((faceFockSectors F).displacement
    (planeAmp (realAxis a) (imaginaryAxis a) t) (L v)) = _
  rw [planeAmp_axis]

/-- The recorded mode split after transport to the common field carrier. -/
def carrierSplit (L : Unitary P H) : Split (Selected F a) (Remainder F a) P :=
  transportSplit (modeSplit F a ha hn) L

private def selectedExp (z : ℂ) : (Selected F a).E :=
  faceSelectedExp F (axis a) selected (fun _ => z)

private theorem selectedExp_total : Total (selectedExp F a) := by
  have hs : Function.Surjective (fun (z : ℂ) (_ : ↥selected) => z) := by
    intro f
    refine ⟨f ⟨0, Finset.mem_univ _⟩, ?_⟩
    funext i
    rw [Subsingleton.elim i ⟨0, Finset.mem_univ _⟩]
  rw [totalSpan, show Set.range (selectedExp F a) = Set.range (faceSelectedExp F (axis a) selected) from
    hs.range_comp _]
  exact (totalSpan _).mp (faceSelectedExp_total F (axis a) selected)

include ha hn in
private theorem selectedExp_vac_norm : ‖selectedExp F a 0‖ = 1 := by
  have hp := faceSelectedExp_inner F (u := axis a) (s := selected) (fun _ => ha)
    (axis_ortho a hn) (fun _ => 0) (fun _ => 0)
  change ⟪selectedExp F a 0, selectedExp F a 0⟫_ℂ = _ at hp
  rw [inner_self_eq_norm_sq_to_K] at hp
  have hs : ‖selectedExp F a 0‖ ^ 2 = 1 := by
    exact_mod_cast (by simpa using hp : ((‖selectedExp F a 0‖ : ℝ) : ℂ) ^ 2 = 1)
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hs, one_pow])

private def remainderExp (f : {f : Amp // Amplitude f}) : (Remainder F a).E :=
  faceRemainderExp F (axis a) selected f

private theorem displacement_vacuum_factor (L : Unitary P H) (t : PhaseSpace (1 + 0))
    (v : (Remainder F a).E) :
    (ordinaryAction F a ha hn L).W t ((carrierSplit F a ha hn L).pair (selectedExp F a 0) v) =
      (weightG 1 t : ℂ) • (carrierSplit F a ha hn L).pair (selectedExp F a (zeta t)) v := by
  let D := carrierSplit F a ha hn L
  let f := (unitaryOp ((ordinaryAction F a ha hn L).W t)).comp (pairWith (swapLegs D) (selectedExp F a 0))
  let g := (weightG 1 t : ℂ) • pairWith (swapLegs D) (selectedExp F a (zeta t))
  have he : f = g := by
    apply onTotal (faceCoherent_total _ : Total (remainderExp F a))
    intro u
    let b := (u : Amp) - faceFamilyAmplitude (axis a) selected u
    have hb : Amplitude b := amplitude_sub u.2 (faceFamilyAmplitude_valid (fun _ => ha) selected u)
    have hab : pairAmp a b = 0 := faceFamilyAmplitude_remainder_orthogonal (fun _ => ha)
      (axis_ortho a hn) u.2 0 (Finset.mem_univ _)
    have hrem : faceRemainderExp F (axis a) selected ⟨b, hb⟩ = remainderExp F a u := by
      apply Subtype.ext
      change F.expVec (b - faceFamilyAmplitude (axis a) selected b) = F.expVec b
      rw [faceFamilyAmplitude_zero_of_orthogonal (fun _ _ => hab), sub_zero]
    have hpair (z : ℂ) : F.expVec (z • a + b) =
        (modeSplit F a ha hn).pair (selectedExp F a z) (remainderExp F a u) := by
      rw [← hrem]
      exact spectrum_pair F a ha hn hb hab z
    change (ordinaryAction F a ha hn L).W t (L.symm ((modeSplit F a ha hn).pair
      (selectedExp F a 0) (remainderExp F a u))) = _
    rw [ordinaryAction_apply, L.apply_symm_apply, ← hpair, zero_smul, zero_add,
      ← sector_expVec_eq F hb, (faceFockSectors F).ordinary (amplitude_smul _ ha) hb,
      sector_expVec_eq F (amplitude_add (amplitude_smul _ ha) hb), shiftCoeff,
      pair_smul_left (zeta t) a b, hab, mul_zero, sub_zero, gaussian_axis a hn, map_smul, hpair]
    rfl
  exact DFunLike.congr_fun he v


variable (L : Unitary P H)

private def scaledExp (t : PhaseSpace (1 + 0)) : (Selected F a).E :=
  (weightG 1 t : ℂ) • selectedExp F a (zeta t)

private theorem scaledExp_total (B : Resolution 1 0) :
    Total (fun z : Label => scaledExp F a (PlaneAction.point B z)) := by
  rw [totalSpan]
  refine ((totalSpan _).mp (selectedExp_total F a)).mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨c, rfl⟩
  obtain ⟨t, rfl⟩ := zeta_onto c
  obtain ⟨z, rfl⟩ := PlaneAction.point_onto B t
  have hn : (weightG 1 (PlaneAction.point B z) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (weightG_pos 1 _).ne'
  have hm := Submodule.subset_span (R := ℂ) (Set.mem_range_self z :
    scaledExp F a (PlaneAction.point B z) ∈ Set.range (fun z : Label => scaledExp F a (PlaneAction.point B z)))
  change selectedExp F a (zeta (PlaneAction.point B z)) ∈
    Submodule.span ℂ (Set.range (fun z : Label => scaledExp F a (PlaneAction.point B z)))
  simpa only [scaledExp, inv_smul_smul₀ hn] using
    (Submodule.span ℂ _).smul_mem (weightG 1 (PlaneAction.point B z) : ℂ)⁻¹ hm

private theorem W_vacuum_pair (t : PhaseSpace (1 + 0)) (v : (Remainder F a).E) :
    (ordinaryAction F a ha hn L).W t ((carrierSplit F a ha hn L).pair (selectedExp F a 0) v) =
      (carrierSplit F a ha hn L).pair (scaledExp F a t) v := by
  rw [displacement_vacuum_factor]
  change _ = pairWith (carrierSplit F a ha hn L) v ((weightG 1 t : ℂ) • selectedExp F a (zeta t))
  rw [map_smul]
  rfl

private def vacuumEmbedding : Iso (Remainder F a) P :=
  { (pairWith (swapLegs (carrierSplit F a ha hn L)) (selectedExp F a 0)).toLinearMap with
    norm_map' := fun v => by
      change ‖(carrierSplit F a ha hn L).pair (selectedExp F a 0) v‖ = ‖v‖
      rw [pairNorm, selectedExp_vac_norm F a ha hn, one_mul] }

private theorem vacuumEmbedding_mem (v : (Remainder F a).E) :
    vacuumEmbedding F a ha hn L v ∈ (ordinaryAction F a ha hn L).ground := by
  let e := vacuumEmbedding F a ha hn L
  let A := ordinaryAction F a ha hn L
  change e v ∈ A.ground
  by_cases hv : v = 0
  · simp [hv]
  let c : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv))
  let w := c • v
  have hw : ‖w‖ = 1 := by
    rw [show w = c • v from rfl, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have he : ∀ t, ⟪e w, A.W t (e w)⟫_ℂ = (weightG 1 t : ℂ) := by
    intro t
    change ⟪(carrierSplit F a ha hn L).pair (selectedExp F a 0) w,
      A.W t ((carrierSplit F a ha hn L).pair (selectedExp F a 0) w)⟫_ℂ = _
    rw [W_vacuum_pair, (carrierSplit F a ha hn L).inner, scaledExp, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hw]
    change (weightG 1 t : ℂ) * ⟪faceSelectedExp F (axis a) selected (fun _ => 0),
      faceSelectedExp F (axis a) selected (fun _ => zeta t)⟫_ℂ * (1 : ℂ) ^ 2 = _
    rw [faceSelectedExp_inner F (fun _ => ha) (axis_ortho a hn)]
    simp
  have hm := resetGaussianVacuum_mem_ground A (e w) he
  change e (c • v) ∈ A.ground at hm
  rw [map_smul] at hm
  exact (Submodule.smul_mem_iff _ hc).mp hm

private def groundEmbedding : Iso (Remainder F a) (ordinaryAction F a ha hn L).spectator where
  toFun v := ⟨vacuumEmbedding F a ha hn L v, vacuumEmbedding_mem F a ha hn L v⟩
  map_add' v w := Subtype.ext (map_add (vacuumEmbedding F a ha hn L) v w)
  map_smul' c v := Subtype.ext (map_smul (vacuumEmbedding F a ha hn L) c v)
  norm_map' v := (vacuumEmbedding F a ha hn L).norm_map v

private theorem orbit_groundEmbedding (B : Resolution 1 0) (v : (Remainder F a).E) (z : Label) :
    (ordinaryAction F a ha hn L).orbit B (groundEmbedding F a ha hn L v) z =
      (carrierSplit F a ha hn L).pair (scaledExp F a (PlaneAction.point B z)) v :=
  W_vacuum_pair F a ha hn L _ v

private theorem groundEmbedding_onto (B : Resolution 1 0) :
    Function.Surjective (groundEmbedding F a ha hn L) := by
  let A := ordinaryAction F a ha hn L
  let e := groundEmbedding F a ha hn L
  let S := LinearMap.range e.toLinearMap
  have hS : IsClosed (S : Set A.spectator.E) := e.isometry.isClosedEmbedding.isClosed_range
  let : CompleteSpace S := hS.completeSpace_coe
  change Function.Surjective e.toLinearMap
  apply LinearMap.range_eq_top.mp
  change S = ⊤
  apply (Submodule.orthogonal_eq_bot_iff (K := S)).mp
  refine le_antisymm (fun u hu => ?_) bot_le
  rw [Submodule.mem_bot]
  apply Subtype.ext
  change A.includeGround u = 0
  apply eqByTotal (faceSwap_pairTotal (carrierSplit F a ha hn L) (scaledExp_total F a B)
    (faceCoherent_total _ : Total (remainderExp F a)))
  rintro ⟨z, v⟩
  rw [← orbit_groundEmbedding F a ha hn L B, inner_zero_right, PlaneAction.orbit, A.undo]
  have hs := A.vacuum (e (remainderExp F a v)) u (-PlaneAction.point B z)
  have hz : ⟪e (remainderExp F a v), u⟫_ℂ = 0 :=
    hu _ (LinearMap.mem_range_self _ _)
  change ⟪A.includeGround (e (remainderExp F a v)), (A.W (-PlaneAction.point B z))
    (A.includeGround u)⟫_ℂ = 0
  simpa only [hz, mul_zero] using hs

/-- The Gaussian spectator is exactly the complementary Fock factor of the
recorded one-mode split. -/
def spectatorChart (B : Resolution 1 0) :
    Unitary (ordinaryAction F a ha hn L).spectator (Remainder F a) :=
  (LinearIsometryEquiv.ofSurjective (groundEmbedding F a ha hn L)
    (groundEmbedding_onto F a ha hn L B)).symm

private theorem spectatorChart_symm (B : Resolution 1 0) (v : (Remainder F a).E) :
    (spectatorChart F a ha hn L B).symm v = groundEmbedding F a ha hn L v := rfl

private theorem remainderVacuum_norm : ‖remainderExp F a ⟨0, zero_amplitude⟩‖ = 1 := by
  change ‖F.expVec ((0 : Amp) - faceFamilyAmplitude (axis a) selected 0)‖ = 1
  rw [faceFamilyAmplitude_zero, sub_zero]
  have hp := faceFock_exp_pair F zero_amplitude zero_amplitude
  rw [inner_self_eq_norm_sq_to_K] at hp
  have hs : ‖F.expVec 0‖ ^ 2 = 1 := by
    exact_mod_cast (by simpa [pairAmp] using hp : ((‖F.expVec 0‖ : ℝ) : ℂ) ^ 2 = 1)
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hs, one_pow])

variable (B : Resolution 1 0) (J : K.E ≃ₗᵢ[ℂ] Osc (1 + 0))
  (ht : Total (ket one_pos B J))

include ha hn L ht in
private theorem selectedChart_exists :
    ∃ T : Unitary K (Selected F a), ∀ z, T (ket one_pos B J z) =
      scaledExp F a (PlaneAction.point B z) := by
  apply totalEquiv ht (scaledExp_total F a B)
  ext z w
  simp only [Matrix.gram_apply]
  let A := ordinaryAction F a ha hn L
  let v := remainderExp F a ⟨0, zero_amplitude⟩
  let u := groundEmbedding F a ha hn L v
  have hu : ⟪u,u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖groundEmbedding F a ha hn L v‖ : ℝ) : ℂ) ^ 2 = 1
    rw [(groundEmbedding F a ha hn L).norm_map, remainderVacuum_norm, Complex.ofReal_one, one_pow]
  have hv : ⟪v,v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖remainderExp F a ⟨0, zero_amplitude⟩‖ : ℝ) : ℂ) ^ 2 = 1
    rw [remainderVacuum_norm, Complex.ofReal_one, one_pow]
  have hg := A.orbit_gram B J u u z w
  change ⟪A.orbit B (groundEmbedding F a ha hn L v) z,
    A.orbit B (groundEmbedding F a ha hn L v) w⟫_ℂ = _ at hg
  rw [orbit_groundEmbedding, orbit_groundEmbedding, (carrierSplit F a ha hn L).inner, hv, hu,
    mul_one, mul_one] at hg
  exact hg.symm

private def selectedChart : Unitary K (Selected F a) :=
  (selectedChart_exists F a ha hn L B J ht).choose

include ht in
private theorem selectedChart_ket (z : Label) :
    selectedChart F a ha hn L B J ht (ket one_pos B J z) = scaledExp F a (PlaneAction.point B z) :=
  (selectedChart_exists F a ha hn L B J ht).choose_spec z

/-- The ordinary Hilbert-space chart into the recorded occupation basis. -/
def memoryChart : Unitary K (ReceiptApparatus.Memory 1) :=
  (selectedChart F a ha hn L B J ht).trans (ReceiptPrecursor.modeChart F a ha hn)

include ht in
/-- The chart takes each reference Weyl ket to the normalized ordinary
coherent vector in the recorded mode. -/
theorem memoryChart_ket (z : Label) :
    memoryChart F a ha hn L B J ht (ket one_pos B J z) = projectionCoeff one_pos B J z 0 •
      ReceiptOrdinaryExchange.memoryCoherent (ReceiptApparatus.basis 1)
        (fun _ => zeta (PlaneAction.point B z)) := by
  rw [memoryChart, LinearIsometryEquiv.trans_apply, selectedChart_ket, scaledExp, map_smul,
    projection_zero, ← PlaneAction.point_weight]
  unfold selectedExp
  rw [ReceiptPrecursor.modeChart_exp]

include ht in
/-- The product chart holds on the entire carrier and on its full spectator. -/
theorem carrier_copy (v : (ordinaryAction F a ha hn L).spectator.E) (u : K.E) :
    (ordinaryAction F a ha hn L).copy B J v u = (carrierSplit F a ha hn L).pair
      ((ReceiptPrecursor.modeChart F a ha hn).symm (memoryChart F a ha hn L B J ht u))
      (spectatorChart F a ha hn L B v) := by
  let A := ordinaryAction F a ha hn L
  let D := carrierSplit F a ha hn L
  let r := spectatorChart F a ha hn L B
  obtain ⟨w, rfl⟩ := r.symm.surjective v
  let G := (pairWith D w).comp ((selectedChart F a ha hn L B J ht).toLinearIsometry.toContinuousLinearMap)
  have he : A.copy B J (r.symm w) = G := by
    apply onTotal ht
    intro z
    change A.copy B J (r.symm w) (ket one_pos B J z) =
      D.pair (selectedChart F a ha hn L B J ht (ket one_pos B J z)) w
    rw [A.copy_ket B J ht, show r.symm w = _ from spectatorChart_symm F a ha hn L B w,
      orbit_groundEmbedding, selectedChart_ket]
  have h := DFunLike.congr_fun he u
  change A.copy B J (r.symm w) u = D.pair (selectedChart F a ha hn L B J ht u) w at h
  rw [r.apply_symm_apply, memoryChart, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]
  exact h


/-- The exact recorded precursor transported to the common field carrier. -/
def carrierPrecursor : Unitary P P :=
  (L.trans (ReceiptPrecursor.precursor F a ha hn)).trans L.symm

include ht in
/-- The recorded ordinary precursor has the signed occupation action on
every column of the literal ordinary Weyl plane. -/
theorem carrierPrecursor_signed (i : Occupation 1)
    (v : (ordinaryAction F a ha hn L).spectator.E) :
    carrierPrecursor F a ha hn L (((ordinaryAction F a ha hn L).columns B J ht).V i v) =
      exchangeSign (-1) i • ((ordinaryAction F a ha hn L).columns B J ht).V (exchange i) v := by
  let A := ordinaryAction F a ha hn L
  let T := memoryChart F a ha hn L B J ht
  let r := spectatorChart F a ha hn L B v
  have phases := ReceiptPrecursorSwapComparison.reference_memory_chart_phases B J ht T
    (memoryChart_ket F a ha hn L B J ht)
  change carrierPrecursor F a ha hn L (A.copy B J v (occupationBasis one_pos J i)) =
    exchangeSign (-1) i • A.copy B J v (occupationBasis one_pos J (exchange i))
  rw [carrier_copy F a ha hn L B J ht, carrier_copy F a ha hn L B J ht]
  change L.symm (ReceiptPrecursor.precursor F a ha hn (L (L.symm ((modeSplit F a ha hn).pair
    ((ReceiptPrecursor.modeChart F a ha hn).symm (T (occupationBasis one_pos J i))) r)))) = _
  rw [L.apply_symm_apply, ReceiptPrecursor.precursor, QG.Scalar.Integration.splitUnitary_pair]
  change L.symm ((modeSplit F a ha hn).pair ((ReceiptPrecursor.modeChart F a ha hn).symm
    (ReceiptPrecursor.modeSwap ((ReceiptPrecursor.modeChart F a ha hn)
      ((ReceiptPrecursor.modeChart F a ha hn).symm (T (occupationBasis one_pos J i)))))) r) = _
  rw [LinearIsometryEquiv.apply_symm_apply,
    ReceiptPrecursorSwapComparison.dated_modeSwap_signed J T phases.1 phases.2 i, map_smul]
  change L.symm (pairWith (modeSplit F a ha hn) r (_ • _)) = _
  rw [map_smul, map_smul]
  rfl

/-- The ordinary plane on the actual dated radial axis, transported to the
physical carrier. -/
def datedOrdinaryAction {c : Constants} (x : Realized c) (Harm : QG.ScalarModel.Null.Harmonics)
    {R : ℝ} (hR : 0 < R) : PlaneAction x.H (1 + 0) :=
  ordinaryAction x.F (ReceiptPrecursorAxis.datedAxis c Harm hR)
    (ReceiptPrecursorAxis.axis_valid Harm (ReceiptPrecursorAxis.lowerEdge_pos c hR))
    (ReceiptPrecursorAxis.axis_unit Harm (ReceiptPrecursorAxis.lowerEdge_pos c hR)) x.J.symm

include ht in
/-- A Weyl comparison on a common input controls the exact compact signed
swap and the recorded dated precursor on that input. -/
theorem dated_exchange_difference {c : Constants} (x : Realized c)
    (Harm : QG.ScalarModel.Null.Harmonics) {R : ℝ} (hR : 0 < R)
    (A : PlaneAction x.H (1 + 0)) (U : Unitary x.H x.H)
    (hU : ∀ i v, U ((A.columns B J ht).V i v) =
      exchangeSign (-1) i • (A.columns B J ht).V (exchange i) v)
    (v : x.H.E) (m : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hW : ∀ t, ‖A.W t v - (datedOrdinaryAction x Harm hR).W t v‖ ≤ ε * (1 + ‖t‖) ^ m) :
    let a := ReceiptPrecursorAxis.datedAxis c Harm hR
    let ha := ReceiptPrecursorAxis.axis_valid Harm (ReceiptPrecursorAxis.lowerEdge_pos c hR)
    let hn := ReceiptPrecursorAxis.axis_unit Harm (ReceiptPrecursorAxis.lowerEdge_pos c hR)
    ‖U v - ReceiptPrecursor.fieldPrecursor x a ha hn v‖ ≤
      (1 + ReceiptPrecursorExchangeKernel.atomScale) ^ 2 * (‖(gVolume 1 (1 + 0))⁻¹‖ *
        (ε * 3 ^ m) * ReceiptPrecursorExchangeKernel.gaussianExchangeMoment m) := by
  apply ReceiptPrecursorExchangeKernel.signed_exchange_difference B J ht A
    (datedOrdinaryAction x Harm hR) U _ hU _ v m ε hε hW
  exact carrierPrecursor_signed _ _ _ _ _ B J ht

end QG.Scalar.Binding.ReceiptPrecursorCarrierChart
