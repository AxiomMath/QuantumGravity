import QG.Scalar.Scattering.DatedPackets.DatedAnnularDense
import QG.Scalar.Scattering.DatedPackets.DatedShearFloor
import QG.Scalar.Scattering.DatedPackets.DatedResidueSpecies
import QG.Scalar.Scattering.DatedPackets.DatedRowLimit
import QG.Scalar.Scattering.Products.OrderedPacketLinear

/-! Restore a residue slot correction as the forward residue of a packet
in the original annulus and species. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

open private orderedLabels orderedLabelWave orderedLabelWave_norm
  from QG.Scalar.Scattering.Products.OrderedDense
open private datedPacket_wave_eq datedPacket_ordered datedPacket_wave_linear
  from QG.Scalar.Scattering.DatedPackets.DatedPacketPartition
open private datedAnnular_spin datedAnnular_leg datedAnnular_leg_amplitude datedAnnular_mask
  datedAnnular_mask_apply datedAnnular_mask_cartesian datedAnnular_mask_product
  datedAnnular_mask_norm_le from QG.Scalar.Scattering.DatedPackets.DatedAnnularDense
open private cartesian_rescale dilatedSector from QG.Scalar.Scattering.SoftLimits.Packets.Dilation

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
  {w : Field x} {z : Residues p f w} {S : Sectors x.H} {B : WhiteBasis}
  {n : ℕ} {j : Fin n → MarkKind}

private theorem datedRestore_congr {s : Fin n → Amp → Amp} {C : ℝ}
    (T : DatedPacketMap c s C) {u v : Sector n}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (h : cartesian c u =ᵐ[volume] cartesian c v) :
    cartesian c (T.act u) =ᵐ[volume] cartesian c (T.act v) := by
  let U : orderedLabels c n := ⟨u, hu⟩
  let V : orderedLabels c n := ⟨v, hv⟩
  let W := orderedLabelWave c n
  let T' := datedPacket_ordered T
  have hUV : W U = W V := datedPacket_wave_eq.mpr h
  have hBound (d : orderedLabels c n) : ‖W (T' d)‖ ≤ C * ‖W d‖ := by
    rw [orderedLabelWave_norm, orderedLabelWave_norm]
    exact T.bound _ d.property
  have hLinear : W (T' U) = W (T' V) + W (T' (U - V)) := by
    have he : (1 : ℂ) • V + (U - V) = U := by rw [one_smul, add_comm, sub_add_cancel]
    have h := datedPacket_wave_linear T V (U - V) 1
    rw [he, one_smul] at h
    exact h
  have hb := hBound (U - V)
  rw [map_sub, hUV, sub_self, norm_zero, mul_zero] at hb
  have hz : W (T' (U - V)) = 0 := norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  apply (datedPacket_wave_eq (u := T' U) (v := T' V)).mp
  rw [hLinear, hz, add_zero]

private def datedRestore_comp {s t : Fin n → Amp → Amp} {C D : ℝ}
    (T : DatedPacketMap c s C) (U : DatedPacketMap c t D) (hC : 0 ≤ C)
    (ht : ∀ i g, Amplitude g → Amplitude (t i g)) :
    DatedPacketMap c (fun i g => s i (t i g)) (C*D) where
  act := fun v => T.act (U.act v)
  ordered v hv := T.ordered _ (U.ordered v hv)
  bound v hv := by
    rw [mul_assoc]
    exact (T.bound _ (U.ordered v hv)).trans (mul_le_mul_of_nonneg_left (U.bound v hv) hC)
  linear v d hv hd a :=
    (datedRestore_congr T (U.ordered _ (ordered_packet_linear c hv hd a))
      (ordered_packet_linear c (U.ordered _ hv) (U.ordered _ hd) a) (U.linear v d hv hd a)).trans
      (T.linear _ _ (U.ordered _ hv) (U.ordered _ hd) a)
  product g hg := by
    have ht' (i : Fin n) := ht i (g i) (hg i)
    exact (datedRestore_congr T (U.ordered _ (ordered_productPacket c hg))
      (ordered_productPacket c ht') ((U.product g hg).trans (ae_cartesian_invariant c _).symm)).trans
      (T.product (fun i => t i (g i)) ht')

private theorem datedRestore_mask_ordered {tensor : Bool} {r R : ℝ} {v : Sector n}
    (hv : Ordered (cartesian c v)) :
    Ordered (cartesian c (datedAnnular_mask c tensor r R v)) := by
  refine ⟨fun s => ?_, ?_⟩
  · let K : Set (Shell n) := ⋂ i, {k | ‖k i‖ ∈ Icc r R ∧ datedAnnular_spin tensor (s i)}
    have hK : MeasurableSet K := by
      apply MeasurableSet.iInter
      intro i
      by_cases hi : datedAnnular_spin tensor (s i)
      · simpa only [hi, and_true, Set.preimage] using
          ((measurable_pi_apply i : Measurable (fun k : Shell n => k i)).norm measurableSet_Icc)
      · simp [hi]
    have he : (fun k => cartesian c (datedAnnular_mask c tensor r R v) k s) =
        K.indicator (fun k => cartesian c v k s) := by
      funext k
      rw [datedAnnular_mask_cartesian]
      simp only [K, Set.indicator_apply, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [he]
    exact (hv.1 s).indicator hK.nullMeasurableSet
  · filter_upwards [hv.2] with k hk s j
    let gate (a : Component) := ∀ i, ‖k i‖ ∈ Icc r R ∧
      datedAnnular_spin tensor (Function.update s j a i)
    have hgate (a b : Axis) : gate (tt a b) ↔ gate (tt 0 0) := by
      apply forall_congr'
      intro i
      by_cases hi : i = j
      · subst i
        cases tensor <;> simp [datedAnnular_spin, tt, sc]
      · simp only [Function.update_of_ne hi]
    have hApply (a b : Axis) :
        cartesian c (datedAnnular_mask c tensor r R v) k (Function.update s j (tt a b)) =
          if gate (tt 0 0) then cartesian c v k (Function.update s j (tt a b)) else 0 := by
      rw [datedAnnular_mask_cartesian]
      exact if_congr (hgate a b) rfl rfl
    by_cases hb : gate (tt 0 0)
    · simpa only [Screen, hApply, ite_eq_left hb] using hk s j
    · simp only [Screen, hApply, ite_eq_right hb, mul_zero, Finset.sum_const_zero,
        forall_const, and_self]

private def datedRestore_maskMap (c : Constants) (tensor : Bool) (r R : ℝ) (n : ℕ) :
    DatedPacketMap c (fun _ : Fin n => datedAnnular_leg tensor r R) 1 where
  act := datedAnnular_mask c tensor r R
  ordered _ hv := datedRestore_mask_ordered hv
  bound _ hv := by simpa only [one_mul] using datedAnnular_mask_norm_le tensor hv.1
  linear _ _ _ _ _ := by rw [map_add, map_smul]
  product g _ := by
    rw [datedAnnular_mask_product]
    exact ae_cartesian_invariant c _

private theorem datedRestore_maskLeg {tensor : Bool} {r R : ℝ} {g : Amp}
    (hb : inBand r R g) (ht : if tensor then TensorOnly g else ScalarOnly g) :
    datedAnnular_leg tensor r R g =ᵐ[volume] g := by
  cases tensor
  · change ScalarOnly g at ht
    filter_upwards [hb, ht] with k hk hs
    funext s
    rcases s with ⟨a,b⟩ | ⟨⟩
    · change datedAnnular_leg false r R g k (tt a b) = g k (tt a b)
      simp [datedAnnular_leg, hs a b]
    · change datedAnnular_leg false r R g k sc = g k sc
      by_cases h : ‖k‖ ∈ Icc r R
      · simp [datedAnnular_leg, datedAnnular_spin, h]
      · simp [datedAnnular_leg, h, hk h]
  · change TensorOnly g at ht
    filter_upwards [hb, ht] with k hk hs
    funext s
    by_cases h : ‖k‖ ∈ Icc r R
    · by_cases hi : s = sc <;> simp [datedAnnular_leg, datedAnnular_spin, h, hi, hs]
    · simp [datedAnnular_leg, h, hk h]

set_option maxHeartbeats 1800000 in
private theorem datedRestore_agree {s t : Fin n → Amp → Amp} {C D r R : ℝ}
    (T : DatedPacketMap c s C) (U : DatedPacketMap c t D) (tensor : Bool)
    (hp : ∀ (g : Fin n → Amp), (∀ i, Amplitude (g i)) → (∀ i, inBand r R (g i)) →
      (∀ i, if tensor then TensorOnly (g i) else ScalarOnly (g i)) →
      productLabel (fun i => s i (g i)) =ᵐ[volume] productLabel (fun i => t i (g i)))
    {v : Sector n} (hv : Ordered (cartesian c v))
    (hb : ∀ᵐ k ∂volume, cartesian c v k ≠ 0 → ∀ i, ‖k i‖ ∈ Icc r R)
    (ht : ∀ᵐ k ∂volume, ∀ a, cartesian c v k a ≠ 0 →
      ∀ i, if tensor then a i ≠ sc else a i = sc) :
    cartesian c (T.act v) =ᵐ[volume] cartesian c (U.act v) := by
  let W := orderedLabelWave c n
  let T' := datedPacket_ordered T
  let U' := datedPacket_ordered U
  let H (d : orderedLabels c n) := W (T' d) - W (U' d)
  have hBound (d : orderedLabels c n) : ‖H d‖ ≤ (C+D)*‖W d‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul, orderedLabelWave_norm, orderedLabelWave_norm, orderedLabelWave_norm]
    exact add_le_add (T.bound _ d.property) (U.bound _ d.property)
  have hLinear (d e : orderedLabels c n) (a : ℂ) : H (a • d + e) = a • H d + H e := by
    dsimp only [H, W, T', U']
    rw [datedPacket_wave_linear T, datedPacket_wave_linear U, smul_sub, add_sub_add_comm]
  let F (u : Sector n) := if hu : Ordered (cartesian c u) then H ⟨u,hu⟩ else 0
  have hF (u : Sector n) (hu : Ordered (cartesian c u)) : F u = H ⟨u,hu⟩ := dite_eq_left hu
  apply (datedPacket_wave_eq (u := T' ⟨v,hv⟩) (v := U' ⟨v,hv⟩)).mp
  apply sub_eq_zero.mp
  change H ⟨v,hv⟩ = 0
  rw [← hF v hv]
  refine datedAnnular_vanish F (K := C+D) tensor ?_ ?_ ?_ hv hb ht
  · intro u hu
    rw [hF _ hu]
    simpa only [W,orderedLabelWave_norm] using hBound ⟨u,hu⟩
  · intro u w hu hw a
    rw [hF _ (ordered_packet_linear c hu hw a), hF _ hu, hF _ hw]
    exact hLinear ⟨u,hu⟩ ⟨w,hw⟩ a
  · intro g hg hBand hTensor
    let G : orderedLabels c n := ⟨_, ordered_productPacket c hg⟩
    have he : cartesian c (T.act G) =ᵐ[volume] cartesian c (U.act G) :=
      (T.product g hg).trans ((hp g hg hBand hTensor).trans (U.product g hg).symm)
    rw [hF _ (ordered_productPacket c hg)]
    exact sub_eq_zero.mpr ((datedPacket_wave_eq (u := T' G) (v := U' G)).mpr he)

private theorem datedRestore_rescale_band {a r R : ℝ} (ha : 0 < a) {v : Sector n}
    (hb : ∀ᵐ k ∂volume, cartesian c v k ≠ 0 → ∀ i, ‖k i‖ ∈ Icc r R) :
    ∀ᵐ k ∂volume, cartesian c (rescalePacket a v) k ≠ 0 → ∀ i, ‖k i‖ ∈ Icc (a*r) (a*R) := by
  have ha' : 0 < a⁻¹ := inv_pos.mpr ha
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) ha'.ne').ae hb]
    with k hk hne i
  have hne' : cartesian c v (a⁻¹ • k) ≠ 0 := by
    intro hz
    apply hne
    rw [cartesian_rescale c a ha]
    funext s
    simp only [dilatedSector, hz, Pi.zero_apply, mul_zero]
  have hi := hk hne' i
  simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha'.le, ← div_eq_inv_mul, mem_Icc] at hi
  exact ⟨by simpa only [mul_comm r a] using (le_div_iff₀ ha).mp hi.1,
    by simpa only [mul_comm R a] using (div_le_iff₀ ha).mp hi.2⟩

private theorem datedRestore_product_ae {g h : Fin n → Amp} (he : ∀ i, g i =ᵐ[volume] h i) :
    productLabel g =ᵐ[volume] productLabel h := by
  have he' : ∀ᵐ k : Shell n ∂volume, ∀ i, g i (k i) = h i (k i) :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) i).ae (he i)
  filter_upwards [he'] with k hk
  funext s
  exact Finset.prod_congr rfl fun i _ => congrFun (hk i) (s i)

set_option maxHeartbeats 1800000 in
/-- Undo every slot of the chosen residue piece and restore the input scale.
The restored packet has the same Cartesian band and the same pure species. -/
theorem DatedResidueMaps.restore {M σ : ℝ} (P : DatedResidueMaps z j M σ)
    (hx : x.θ.boundary = (lateShear c).boundary S B) (ha : Assigned x f)
    (hv : z.vacuum = fun j g => x.J (cutMark (lateShear c) S B j g))
    (J : Finset (Fin n)) {a r R : ℝ} (ha' : 0 < a) (tensor : Bool)
    {u : Sector n} (hu : Ordered (cartesian c u)) (hb : DatedBand r R (cartesian c u))
    (ht : ∀ k s, u k s ≠ 0 → ∀ i, if tensor then s i ≠ sc else s i = sc) :
    ∃ v : Sector n, Ordered (cartesian c v) ∧ DatedBand r R (cartesian c v) ∧
      (∀ k s, v k s ≠ 0 → ∀ i, if tensor then s i ≠ sc else s i = sc) ∧
      cartesian c (P.forward.act (rescalePacket a v)) =ᵐ[volume]
        cartesian c ((P.piece J).act (rescalePacket a u)) := by
  let slot (i : Fin n) : Amp → Amp := if i ∈ J then datedResidueError z M (j i) else z.z (j i)
  let inv (i : Fin n) : Amp → Amp := z.undo (j i)
  have hSlot (i : Fin n) (g : Amp) (hg : Amplitude g) : Amplitude (slot i g) := by
    by_cases hi : i ∈ J
    · let g₀ : Amp := fun k => if ‖k‖ ≤ 1/M then g k else 0
      have hg₀ : Amplitude g₀ := (datedFlight_single_mask p (1/M) hg).1
      rw [show slot i g = datedResidueError z M (j i) g from by simp only [slot, ite_eq_left hi]]
      exact amplitude_sub hg₀ (z.positive _ _ hg₀).1
    · simpa only [slot, ite_eq_right hi] using (z.positive (j i) g hg).1
  have hInv (i : Fin n) (g : Amp) (hg : Amplitude g) : Amplitude (inv i g) :=
    (z.positive (j i) g hg).2.1
  have hSingle (i : Fin n) : ∃ D : Op x.H, ‖D‖ ≤ (2 : ℝ) ∧
      ∀ g, Amplitude g → D (p.single g) = p.single (inv i g) := by
    refine (exists_singleOperator p (fun g => p.single (inv i g)) ?_ (C := 2) (by norm_num) ?_).imp ?_
    · intro g h hg hh e
      rw [← single_linear p (hInv i g hg) (hInv i h hh)]
      exact (single_eq_iff p (hInv i _ (amplitude_add (amplitude_smul e hg) hh))
        (amplitude_add (amplitude_smul e (hInv i g hg)) (hInv i h hh))).mpr (undo_linear z _ hg hh e)
    · intro g hg
      rw [single_norm p (hInv i g hg)]
      exact undo_bound z (j i) hg
    · exact fun D hD => ⟨hD.1,hD.2.1⟩
  obtain ⟨I⟩ := datedPacket_tensor p inv (fun _ => 2) (fun _ => by norm_num) hInv hSingle
  let A : DatedPacketMap c slot (2^n*σ^(2*J.card)) := P.piece J
  let unmarked := datedRestore_comp I A (Finset.prod_nonneg fun _ _ => by norm_num) hSlot
  let r₁ := a*r
  let R₁ := a*R
  let mask := datedRestore_maskMap c tensor r₁ R₁ n
  let restored := datedRestore_comp mask unmarked zero_le_one
    (fun i g hg => hInv i _ (hSlot i g hg))
  let reapply := datedRestore_comp P.forward restored (by positivity)
    (fun i g hg => datedAnnular_leg_amplitude tensor r₁ R₁ (hInv i _ (hSlot i g hg)))
  let U := rescalePacket a u
  have hU : Ordered (cartesian c U) := ordered_rescale c a ha' u hu
  have hUband : ∀ᵐ k ∂volume, cartesian c U k ≠ 0 → ∀ i, ‖k i‖ ∈ Icc r₁ R₁ :=
    datedRestore_rescale_band ha' hb.band
  have hUspin : ∀ᵐ k ∂volume, ∀ s, cartesian c U k s ≠ 0 →
      ∀ i, if tensor then s i ≠ sc else s i = sc := by
    refine Eventually.of_forall fun k s hk => ht (a⁻¹ • (c.hbar • k)) s ?_
    intro hz
    exact hk (by simp only [U, cartesian, rescalePacket, hz, mul_zero, zero_div])
  have hEq : cartesian c (reapply.act U) =ᵐ[volume] cartesian c (A.act U) := by
    apply datedRestore_agree reapply A tensor ?_ hU hUband hUspin
    intro g hg hBand hSpecies
    apply datedRestore_product_ae
    intro i
    let d := slot i (g i)
    let v := inv i d
    have hd : Amplitude d ∧ inBand r₁ R₁ d :=
      datedResidue_band z (j i) M (hg i) (hBand i) (i ∈ J)
    have hValid : Amplitude v := hInv i d hd.1
    have hBandV : inBand r₁ R₁ v := undo_inBand z (j i) hd.1 hd.2
    have hSpeciesV : if tensor then TensorOnly v else ScalarOnly v := by
      by_cases hi : i ∈ J
      · have he : v = z.undo (j i) (datedResidueError z M (j i) (g i)) := by
          simp only [v, inv, d, slot, ite_eq_left hi]
        rw [he]
        cases tensor
        · exact (datedResidue_error_species hx ha hv (j i) (hg i) M).1 (hSpecies i)
        · exact (datedResidue_error_species hx ha hv (j i) (hg i) M).2 (hSpecies i)
      · have he : v =ᵐ[volume] g i := by
          simpa only [v, inv, d, slot, ite_eq_right hi] using undo_left z (j i) (hg i)
        cases tensor
        · change ScalarOnly v
          filter_upwards [he, show ScalarOnly (g i) from hSpecies i] with k hk hs a b
          exact (congrFun hk (tt a b)).trans (hs a b)
        · change TensorOnly v
          filter_upwards [he, show TensorOnly (g i) from hSpecies i] with k hk hs
          exact (congrFun hk sc).trans hs
    change z.z (j i) (datedAnnular_leg tensor r₁ R₁ v) =ᵐ[volume] d
    exact (residue_congr z (j i) (datedAnnular_leg_amplitude tensor r₁ R₁ hValid) hValid
      (datedRestore_maskLeg hBandV hSpeciesV)).trans (z.positive (j i) d hd.1).2.2.1
  let Y := restored.act U
  let v := rescalePacket a⁻¹ Y
  have hY : Ordered (cartesian c Y) := restored.ordered U hU
  have hV : Ordered (cartesian c v) := ordered_rescale c a⁻¹ (inv_pos.mpr ha') Y hY
  have hYband : ∀ᵐ k ∂volume, cartesian c Y k ≠ 0 → ∀ i, ‖k i‖ ∈ Icc r₁ R₁ := by
    refine Eventually.of_forall fun k hk i => ?_
    by_contra hi
    apply hk
    funext s
    change cartesian c (datedAnnular_mask c tensor r₁ R₁ (unmarked.act U)) k s = 0
    rw [datedAnnular_mask_cartesian, ite_eq_right fun h => hi (h i).1]
  have hvBand : DatedBand r R (cartesian c v) := by
    refine ⟨hV.1, ?_⟩
    simpa only [v, r₁, R₁, inv_mul_cancel_left₀ ha'.ne'] using
      datedRestore_rescale_band (inv_pos.mpr ha') hYband
  refine ⟨v,hV,hvBand,?_,?_⟩
  · intro k s hk i
    let q := (a⁻¹)⁻¹ • k
    have hq : Y q s ≠ 0 := by
      intro hz
      exact hk (by simp only [v, rescalePacket, ← show q = (a⁻¹)⁻¹ • k from rfl, hz, mul_zero])
    change datedAnnular_mask c tensor r₁ R₁ (unmarked.act U) q s ≠ 0 at hq
    rw [datedAnnular_mask_apply] at hq
    by_cases h : ∀ l, ‖q l‖ ∈ Icc (c.hbar*r₁) (c.hbar*R₁) ∧ datedAnnular_spin tensor (s l)
    · exact (h i).2
    · exact (hq (ite_eq_right h)).elim
  · have hCancel : rescalePacket a v = Y := by
      funext k s
      simp only [v, rescalePacket, inv_inv, smul_inv_smul₀ ha'.ne', ← mul_assoc,
        ← Complex.ofReal_mul, ← mul_pow, inv_mul_cancel₀ ha'.ne', one_pow, Complex.ofReal_one, one_mul]
    rw [hCancel]
    exact hEq

end QG.Scalar.Scattering
