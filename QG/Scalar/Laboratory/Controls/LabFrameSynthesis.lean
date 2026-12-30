import QG.Scalar.Laboratory.Controls.PacketEnvelopes
import QG.Scalar.Laboratory.Controls.LabFrameNorm
import QG.Boson.Coordinates
import QG.Scalar.Scattering.PhaseSpace.Spectator
import QG.ScalarModel.LabCompression
import Mathlib.MeasureTheory.Integral.Pi

/-! Inversion of the literal forty labelled packets and the resulting synthesis column. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate ENNReal FourierTransform InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab QG.Canonical.InstalledSupply

open private envelopeTransform_fourier from QG.Scalar.Laboratory.Controls.PacketEnvelopes

private def positionScale (c : Constants) (j : ℕ) : ℝ :=
  physicalS j * c.length / (2 * Real.pi)

private theorem positionScale_pos (c : Constants) (j : ℕ) : 0 < positionScale c j := by
  unfold positionScale physicalS Constants.length
  positivity [c.gravity, c.quantum, Real.pi_pos]

private def positionLegRow (c : Constants) (j : ℕ) (p X : Space3) : ℂ :=
  (positionScale c j ^ (3 / 2 : ℝ) : ℝ) *
    cis (physicalS j * c.length * ⟪p, X⟫_ℝ)

private theorem positionLeg_continuous (E : Envelopes) (j : ℕ) (i : Fin 40) :
    Continuous (positionLeg E j i) := by
  have hF : Continuous (E.F i) := ((E.smooth i).1 0).continuous
  unfold positionLeg cis
  fun_prop

private theorem positionLeg_integrable (E : Envelopes) (j : ℕ) (i : Fin 40) :
    Integrable (positionLeg E j i) := by
  let f : Space3 → ℂ := fun X => E.F i (E.ξ⁻¹ • (X - centres i))
  have hf : Integrable f :=
    (((E.smooth i).2.1).comp_smul (inv_ne_zero E.scale.ne')).comp_sub_right _
  refine (hf.norm.const_mul (E.ξ ^ (-3 / 2 : ℝ))).mono'
    (positionLeg_continuous E j i).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  have hphase : ‖cis (physicalS j * side i * bandSlot j i * X 2)‖ = 1 := by
    exact Complex.norm_exp_I_mul_ofReal _
  simp only [positionLeg, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (Real.rpow_nonneg E.scale.le _), hphase, mul_one, f]
  exact le_rfl

private theorem positionLeg_fourier_integrable (E : Envelopes) (j : ℕ) (i : Fin 40) :
    Integrable (𝓕 (positionLeg E j i)) := by
  let K : ℝ := 2 * Real.pi
  have hK : K ≠ 0 := by dsimp [K]; positivity
  let f := positionLeg E j i
  let g := envelopeTransform (E.F i)
  let t := (physicalS j * side i * bandSlot j i) • axis 2
  have hg : HasCompactSupport g := (E.smooth i).2.2.2.1
  have hcomp : HasCompactSupport (fun k : Space3 => g (E.ξ • (K • k - t))) :=
    ((hg.comp_smul E.scale.ne').comp_homeomorph (Homeomorph.subRight t)).comp_smul hK
  have hFourier (k : Space3) : 𝓕 f k = envelopeTransform f (K • k) := by
    rw [envelopeTransform_fourier, smul_smul, inv_mul_cancel₀ hK, one_smul]
  have hsupp : HasCompactSupport (𝓕 f) := by
    apply hcomp.mono
    intro k hk
    contrapose! hk
    rw [Function.mem_support] at hk ⊢
    rw [hFourier, positionLeg_transform]
    have h : envelopeTransform (E.F i) (E.ξ • packetShift j i (K • k)) = 0 :=
      not_ne_iff.mp hk
    simp [h]
  have hf := positionLeg_integrable E j i
  have hfc : Continuous (𝓕 f) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
    exact BoundedContinuousFunction.continuous _
  exact hfc.integrable_of_hasCompactSupport hsupp

/-- The physical position row inverts the installed packet at every position. -/
theorem positionLeg_inverse (c : Constants) (E : Envelopes) (j : ℕ) (i : Fin 40)
    (X : Space3) :
    (∫ p : Space3, (((physicalS j * c.length / (2 * Real.pi)) ^ (3 / 2 : ℝ) : ℝ) *
      cis (physicalS j * c.length * ⟪p, X⟫_ℝ)) * packetAmp c E j i p sc) =
        positionLeg E j i X := by
  change (∫ p, positionLegRow c j p X * packetAmp c E j i p sc) = _
  let q := positionScale c j
  let f := positionLeg E j i
  let g : Space3 → ℂ := fun k =>
    Complex.exp (↑(2 * Real.pi * ⟪k, X⟫_ℝ) * Complex.I) * 𝓕 f k
  have hq : 0 < q := positionScale_pos c j
  have hscale : 2 * Real.pi * q = physicalS j * c.length := by
    dsimp [q, positionScale]
    field_simp [Real.pi_ne_zero]
  have hpow : q ^ (3 / 2 : ℝ) * q ^ (3 / 2 : ℝ) = q ^ 3 := by
    rw [← Real.rpow_add hq, show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num]
    exact Real.rpow_natCast q 3
  have hnorm (p : Space3) :
      positionLegRow c j p X * packetAmp c E j i p sc = (q ^ 3 : ℝ) • g (q • p) := by
    simp only [positionLegRow, packetAmp, ite_true, g, cis]
    have hphase : 2 * Real.pi * ⟪q • p, X⟫_ℝ = physicalS j * c.length * ⟪p, X⟫_ℝ := by
      rw [real_inner_smul_left, ← mul_assoc, hscale]
    have harg : (2 * Real.pi)⁻¹ * (physicalS j * c.length) = q := by
      simp only [q, positionScale, div_eq_inv_mul]
    rw [envelopeTransform_fourier, smul_smul, harg, hphase, mul_comm Complex.I]
    change (↑(q ^ (3 / 2 : ℝ)) : ℂ) * _ *
      (↑(q ^ (3 / 2 : ℝ)) * 𝓕 f (q • p)) = _
    rw [Complex.real_smul, ← hpow, Complex.ofReal_mul]
    push_cast
    ring
  have hd : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  have hinv : 𝓕⁻ (𝓕 f) = f :=
    (positionLeg_continuous E j i).fourierInv_fourier_eq
      (positionLeg_integrable E j i) (positionLeg_fourier_integrable E j i)
  simp_rw [hnorm]
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume g q (hR := hq.le),
    hd, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hq.ne'), one_smul]
  have hInvAt := congrFun hinv X
  rw [Real.fourierInv_eq'] at hInvAt
  exact hInvAt

private theorem positionRow_prod (c : Constants) (j : ℕ) (p X : Forty) :
    positionRow c (physicalS j) p X = ∏ i, positionLegRow c j (p i) (X i) := by
  let q := positionScale c j
  have hq : 0 < q := positionScale_pos c j
  have hpow : (q ^ (3 / 2 : ℝ)) ^ (40 : ℕ) = q ^ (60 : ℕ) := by
    rw [← Real.rpow_mul_natCast hq.le, ← Real.rpow_natCast q 60]
    congr 1
    norm_num
  unfold positionRow positionLegRow cis
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.ofReal_pow, hpow, ← Complex.exp_sum, Finset.mul_sum, Complex.ofReal_sum,
    Finset.mul_sum]
  rfl

variable {c : Constants} {x : Realized c} {j : ℕ}

/-- A supplied scalar momentum product gives the literal position packet for every frame point. -/
theorem labels_atFrame_packet (D : Labels x j) (E : Envelopes) {v u : x.H.E}
    (hMomentum : D.momentum v =ᵐ[volume] fun p =>
      (∏ i, packetAmp c E j i (p i) sc) • u) (X : Forty) :
    D.atFrame v X = packet E j X • u := by
  let f (i : Fin 40) (p : Space3) := positionLegRow c j p (X i) * packetAmp c E j i p sc
  calc
    D.atFrame v X = ∫ p : Forty, (∏ i, f i (p i)) • u := by
      apply integral_congr_ae
      filter_upwards [hMomentum] with p hp
      rw [hp, positionRow_prod, ← mul_smul, ← Finset.prod_mul_distrib]
    _ = (∏ i, ∫ p, f i p) • u := by
      rw [integral_smul_const, integral_fintype_prod_volume_eq_prod]
    _ = packet E j X • u := by
      simp only [f, positionLegRow, positionScale, positionLeg_inverse, packet, positionLeg]

private def labelSectors (x : Realized c) : QG.Boson.Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private theorem splitHigh_pull {m : ℕ} {P : Shell (40 + m) → Prop}
    (h : ∀ᵐ k ∂volume, P k) :
    ∀ᵐ p : Forty ∂volume, ∀ᵐ k : Shell m ∂volume, P (Fin.append p k) :=
  Measure.ae_ae_of_ae_prod
    ((Scattering.fin_append_volume_preserving (V := Space3) 40 m).quasiMeasurePreserving.ae h)

private theorem labels_momentum_add (D : Labels x j) (v w : x.H.E) :
    D.momentum (v + w) =ᵐ[volume] D.momentum v + D.momentum w := by
  have hSector (m : ℕ) : ∀ᵐ p ∂volume,
      x.F.wave m (D.momentum (v + w) p) =ᵐ[volume]
        x.F.wave m (D.momentum v p + D.momentum w p) := by
    have hs := splitHigh_pull ((labelSectors x).wave_add (40 + m) (D.U v) (D.U w))
    rw [← map_add] at hs
    filter_upwards [(D.reads (v + w)).2.2 m, (D.reads v).2.2 m, (D.reads w).2.2 m, hs]
      with p hvw hv hw hs
    have h := (labelSectors x).wave_add m (D.momentum v p) (D.momentum w p)
    filter_upwards [hvw, hv, hw, hs, h] with k hvw hv hw hs h
    simp only [labelSectors] at h hs
    rw [hvw, h, Pi.add_apply, hv, hw]
    funext a
    simp only [splitHigh, Pi.add_apply, hs, mul_add]
    split_ifs <;> simp
  exact (ae_all_iff.mpr hSector).mono fun p hp => (labelSectors x).ext hp

private theorem labels_momentum_smul (D : Labels x j) (a : ℂ) (v : x.H.E) :
    D.momentum (a • v) =ᵐ[volume] a • D.momentum v := by
  have hSector (m : ℕ) : ∀ᵐ p ∂volume,
      x.F.wave m (D.momentum (a • v) p) =ᵐ[volume]
        x.F.wave m (a • D.momentum v p) := by
    have hs := splitHigh_pull ((labelSectors x).wave_smul (40 + m) a (D.U v))
    rw [← map_smul] at hs
    filter_upwards [(D.reads (a • v)).2.2 m, (D.reads v).2.2 m, hs] with p hav hv hs
    have h := (labelSectors x).wave_smul m a (D.momentum v p)
    filter_upwards [hav, hv, hs, h] with k hav hv hs h
    simp only [labelSectors] at h hs
    rw [hav, h, Pi.smul_apply, hv]
    funext b
    simp only [splitHigh, Pi.smul_apply, hs, smul_eq_mul, mul_left_comm]
    split_ifs <;> simp
  exact (ae_all_iff.mpr hSector).mono fun p hp => (labelSectors x).ext hp

private theorem positionRow_integrable (D : Labels x j) (v : x.H.E) (X : Forty) :
    Integrable (fun p => positionRow c (physicalS j) p X • D.momentum v p) := by
  have hm : AEStronglyMeasurable (fun p => positionRow c (physicalS j) p X) volume := by
    apply Continuous.aestronglyMeasurable
    unfold positionRow cis
    fun_prop
  refine ((D.reads v).1.norm.const_mul (positionScale c j ^ 60)).mono'
    (hm.smul (D.reads v).1.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  have hphase : ‖cis (physicalS j * c.length * ∑ i, ⟪p i,X i⟫_ℝ)‖ = 1 := by
    exact Complex.norm_exp_I_mul_ofReal _
  change ‖((↑(positionScale c j ^ 60) : ℂ) *
    cis (physicalS j * c.length * ∑ i, ⟪p i,X i⟫_ℝ)) • D.momentum v p‖ ≤ _
  simp only [norm_smul, norm_mul, Complex.norm_real, hphase, mul_one,
    Real.norm_of_nonneg (pow_nonneg (positionScale_pos c j).le 60)]
  exact le_rfl

private def labels_atFrameLinear (D : Labels x j) : x.H.E →ₗ[ℂ] (Forty → x.H.E) where
  toFun := D.atFrame
  map_add' v w := by
    funext X
    unfold Labels.atFrame
    rw [Pi.add_apply, ← integral_add (positionRow_integrable D v X) (positionRow_integrable D w X)]
    apply integral_congr_ae
    filter_upwards [labels_momentum_add D v w] with p hp
    rw [hp, Pi.add_apply, smul_add]
  map_smul' a v := by
    funext X
    unfold Labels.atFrame
    rw [RingHom.id_apply, Pi.smul_apply, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [labels_momentum_smul D a v] with p hp
    rw [hp, Pi.smul_apply, smul_comm]

private def labels_atFrameLp (D : Labels x j) (hMem : ∀ z, MemLp (D.atFrame z) 2 volume) :
    x.H.E →ₗ[ℂ] Lp x.H.E 2 (volume : Measure Forty) where
  toFun z := (hMem z).toLp (D.atFrame z)
  map_add' v w := by
    apply Lp.ext
    filter_upwards [(hMem (v + w)).coeFn_toLp, (hMem v).coeFn_toLp,
      (hMem w).coeFn_toLp, Lp.coeFn_add ((hMem v).toLp _) ((hMem w).toLp _)]
      with X hvw hv hw hadd
    rw [hvw, hadd, Pi.add_apply, hv, hw]
    exact congrFun ((labels_atFrameLinear D).map_add v w) X
  map_smul' a v := by
    apply Lp.ext
    filter_upwards [(hMem (a • v)).coeFn_toLp, (hMem v).coeFn_toLp,
      Lp.coeFn_smul a ((hMem v).toLp _)] with X hav hv hsmul
    rw [hav, RingHom.id_apply, hsmul, Pi.smul_apply, hv]
    exact congrFun ((labels_atFrameLinear D).map_smul a v) X

/-- Polarization applies to all tests in the carrier from the squared norm of the literal
position read against the squared norm of the sharp selection. -/
theorem labels_atFrame_pairing_of_sq_norm (D : Labels x j)
    (hMem : ∀ z, MemLp (D.atFrame z) 2 volume)
    (hNorm : ∀ z, (∫ X, ‖D.atFrame z X‖ ^ 2) = ‖D.U z‖ ^ 2)
    (v w : x.H.E) :
    (∫ X, ⟪D.atFrame v X, D.atFrame w X⟫_ℂ) = ⟪D.U v, D.U w⟫_ℂ := by
  let F := labels_atFrameLp D hMem
  have hn (z : x.H.E) : ‖F z‖ ^ 2 = ‖D.U z‖ ^ 2 := by
    change ‖(hMem z).toLp (D.atFrame z)‖ ^ 2 = _
    rw [Lp.norm_toLp, ← lpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (hMem z).aestronglyMeasurable]
    norm_num
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), hNorm]
  have hInner : ⟪F v, F w⟫_ℂ = ⟪D.U v, D.U w⟫_ℂ := by
    rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four (D.U v) (D.U w)]
    simp only [← map_smul, ← map_sub, ← map_add, ← RCLike.ofReal_pow, hn]
  rw [← hInner, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hMem v).coeFn_toLp, (hMem w).coeFn_toLp] with X hv hw
  change _ = ⟪(hMem v).toLp (D.atFrame v) X, (hMem w).toLp (D.atFrame w) X⟫_ℂ
  rw [hv, hw]

/-- Sharp selection is symmetric on the full carrier Hilbert space. -/
theorem labels_selection_symmetric (D : Labels x j) (v w : x.H.E) :
    ⟪D.U v, w⟫_ℂ = ⟪v, D.U w⟫_ℂ := by
  apply (x.F.inner (D.U v) w).unique
  refine (x.F.inner v (D.U w)).congr_fun fun n => ?_
  apply integral_congr_ae
  filter_upwards [D.selects n v, D.selects n w] with k hv hw
  apply Finset.sum_congr rfl
  intro a _
  rw [hv a, hw a]
  split_ifs <;> simp

/-- High-column synthesis from the exact momentum product and the all-test frame pairing. -/
theorem labels_highColumn_of_frame_pairing (D : Labels x j) (E : Envelopes) {v u : x.H.E}
    (hSelected : D.U v = v)
    (hMomentum : D.momentum v =ᵐ[volume] fun p =>
      (∏ i, packetAmp c E j i (p i) sc) • u)
    (hMem : MemLp (D.atFrame v) 2 volume)
    (hPair : ∀ z, (∫ X, ⟪D.atFrame z X, D.atFrame v X⟫_ℂ) = ⟪D.U z, D.U v⟫_ℂ) :
    highColumn D (fun X => packet E j X • u) v := by
  have hPacket : D.atFrame v = fun X => packet E j X • u :=
    funext (labels_atFrame_packet D E hMomentum)
  rw [← hPacket]
  refine ⟨hMem, fun z => ?_⟩
  rw [hPair, hSelected, labels_selection_symmetric, hSelected]

/-- Given the labelled insertion and the full frame norm, its physical position packet
satisfies the original `highColumn` with all Hilbert-space tests. -/
theorem labels_packet_highColumn (D : Labels x j) (E : Envelopes) {v u : x.H.E}
    (hSelected : D.U v = v)
    (hMomentum : D.momentum v =ᵐ[volume] fun p =>
      (∏ i, packetAmp c E j i (p i) sc) • u)
    (hFrame : ∀ z, MemLp (D.atFrame z) 2 volume ∧
      (∫ X, ‖D.atFrame z X‖ ^ 2) = ‖D.U z‖ ^ 2) :
    highColumn D (fun X => packet E j X • u) v :=
  labels_highColumn_of_frame_pairing D E hSelected hMomentum (hFrame v).1
    (fun z => labels_atFrame_pairing_of_sq_norm D (fun w => (hFrame w).1)
      (fun w => (hFrame w).2) z v)

/-- An exact split-sector insertion law supplies the a.e. Hilbert-valued momentum product. -/
theorem labels_momentum_packet_of_splitHigh (D : Labels x j) (E : Envelopes) {v u : x.H.E}
    (hSector : ∀ m, ∀ᵐ p : Forty ∂volume,
      splitHigh x j (D.U v) p m =ᵐ[volume]
        (∏ i, packetAmp c E j i (p i) sc) • x.F.wave m u) :
    D.momentum v =ᵐ[volume] fun p => (∏ i, packetAmp c E j i (p i) sc) • u := by
  have h (m : ℕ) : ∀ᵐ p : Forty ∂volume, x.F.wave m (D.momentum v p) =ᵐ[volume]
      x.F.wave m ((∏ i, packetAmp c E j i (p i) sc) • u) := by
    filter_upwards [(D.reads v).2.2 m, hSector m] with p hread hsector
    exact hread.trans (hsector.trans ((labelSectors x).wave_smul m _ u).symm)
  exact (ae_all_iff.mpr h).mono fun p hp => (labelSectors x).ext hp

/-- The adjoint of the original position read synthesizes every square-integrable
position column on the disjoint laboratory dyads. -/
theorem labels_highColumn_exists (D : Labels x j) (hj : 2 ≤ j) {u : Forty → x.H.E}
    (hu : MemLp u 2 volume) : ∃! v, highColumn D u v := by
  let hMem (v : x.H.E) := (labels_atFrame_l2_le D v hj).1
  let L := labels_atFrameLp D hMem
  let C := L.mkContinuous 1 (fun v => by
    simpa only [L, labels_atFrameLp, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      using labels_atFrame_toLp_norm_le D v hj (hMem v))
  let b := C.adjoint (hu.toLp u)
  have hB : highColumn D u b := by
    refine ⟨hu, fun v => ?_⟩
    rw [ContinuousLinearMap.adjoint_inner_right, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hMem v).coeFn_toLp, hu.coeFn_toLp] with X hv huX
    change ⟪(hMem v).toLp (D.atFrame v) X, hu.toLp u X⟫_ℂ = _
    rw [hv, huX]
  refine ⟨b, hB, fun v hv => ?_⟩
  apply ext_inner_left ℂ
  intro z
  rw [hv.2, hB.2]

end QG.Scalar.Laboratory
