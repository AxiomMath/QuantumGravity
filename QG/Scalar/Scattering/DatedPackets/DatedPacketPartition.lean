import QG.Scalar.Scattering.DatedPackets.DatedFlightBall
import QG.Scalar.Scattering.DatedPackets.DatedPacketMap

/-! Low-ball support and the exact partition over slot choices. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private AmbientSector sectorRep from QG.Boson.Completion
open private ambient_eq from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private orderedLabels orderedLabelWave orderedLabelWave_norm orderedLabelPoint_rep
  from QG.Scalar.Scattering.Products.OrderedDense

private theorem datedPacket_wave_eq {c : Constants} {n : ℕ} {u v : orderedLabels c n} :
    orderedLabelWave c n u = orderedLabelWave c n v ↔
      cartesian c (u : Sector n) =ᵐ[volume] cartesian c (v : Sector n) := by
  constructor
  · intro h
    refine (orderedLabelPoint_rep u).symm.trans ?_
    change sectorRep (orderedLabelWave c n u : AmbientSector n) =ᵐ[volume] _
    rw [h]
    exact orderedLabelPoint_rep v
  · intro h
    exact Subtype.ext (ambient_eq ((orderedLabelPoint_rep u).trans
      (h.trans (orderedLabelPoint_rep v).symm)))

private def datedPacket_ordered {c : Constants} {n : ℕ} {s : Fin n → Amp → Amp} {B : ℝ}
    (A : DatedPacketMap c s B) (u : orderedLabels c n) : orderedLabels c n :=
  ⟨A.act (u : Sector n), A.ordered _ u.property⟩

private theorem datedPacket_wave_linear {c : Constants} {n : ℕ} {s : Fin n → Amp → Amp} {B : ℝ}
    (A : DatedPacketMap c s B) (u v : orderedLabels c n) (a : ℂ) :
    orderedLabelWave c n (datedPacket_ordered A (a • u + v)) =
      a • orderedLabelWave c n (datedPacket_ordered A u) +
        orderedLabelWave c n (datedPacket_ordered A v) := by
  rw [← map_smul, ← map_add]
  exact datedPacket_wave_eq.mpr (A.linear _ _ u.property v.property a)

private theorem datedPacket_vanish {c : Constants} {n : ℕ} {B R : ℝ}
    (F : orderedLabels c n → QG.Scalar.Laboratory.dialOrderedSpace n)
    (hb : ∀ v, ‖F v‖ ≤ B * ‖orderedLabelWave c n v‖)
    (hl : ∀ (v d : orderedLabels c n) (a : ℂ), F (a • v + d) = a • F v + F d)
    (hp : ∀ (g : Fin n → Amp) (hg : ∀ i, Amplitude (g i)), (∀ i, inBand 0 R (g i)) →
      F ⟨invariant c (productLabel g), ordered_productPacket c hg⟩ = 0)
    (u : orderedLabels c n)
    (hs : ∀ᵐ k ∂volume, cartesian c (u : Sector n) k ≠ 0 → ∀ i, ‖k i‖ ≤ R) :
    F u = 0 := by
  let G (v : Sector n) := if hv : Ordered (cartesian c v) then F ⟨v, hv⟩ else 0
  have hG (v : orderedLabels c n) : G (v : Sector n) = F v := dite_eq_left v.property
  have hZero := datedFlight_vanish_ball G
    (B := B) (R := R) (u := (u : Sector n))
    (fun v hv => by rw [hG (⟨v, hv⟩ : orderedLabels c n), ← orderedLabelWave_norm ⟨v, hv⟩]
                    exact hb ⟨v, hv⟩)
    (fun v d hv hd a => by
      let V : orderedLabels c n := ⟨v, hv⟩
      let D : orderedLabels c n := ⟨d, hd⟩
      change G ((a • V + D : orderedLabels c n) : Sector n) =
        a • G (V : Sector n) + G (D : Sector n)
      rw [hG, hG V, hG D, hl])
    (fun g hg hBand => by
      rw [hG (⟨invariant c (productLabel g), ordered_productPacket c hg⟩ : orderedLabels c n)]
      exact hp g hg hBand)
    u.property hs
  exact (hG u).symm.trans hZero

private def datedPacket_clip (c : Constants) (n : ℕ) (R : ℝ) :
    orderedLabels c n →ₗ[ℂ] orderedLabels c n :=
  (datedFlightBallMask c R).restrict fun _ hu => datedFlightBallMask_ordered R hu

private theorem datedPacket_clip_congr {c : Constants} {n : ℕ} {R : ℝ}
    {u v : orderedLabels c n}
    (h : cartesian c (u : Sector n) =ᵐ[volume] cartesian c (v : Sector n)) :
    orderedLabelWave c n (datedPacket_clip c n R u) =
      orderedLabelWave c n (datedPacket_clip c n R v) := by
  apply datedPacket_wave_eq.mpr
  change cartesian c (datedFlightBallMask c R (u : Sector n)) =ᵐ[volume]
    cartesian c (datedFlightBallMask c R (v : Sector n))
  rw [datedFlightBallMask_cartesian, datedFlightBallMask_cartesian]
  filter_upwards [h] with k hk
  rw [hk]

private theorem datedPacket_product_support {n : ℕ} {R : ℝ} (g : Fin n → Amp)
    (h : ∀ i, inBand 0 R (g i)) :
    ∀ᵐ q ∂volume, productLabel g q ≠ 0 → ∀ j, ‖q j‖ ≤ R := by
  have hLeg : ∀ i, ∀ᵐ q : Shell n ∂volume, ‖q i‖ ∉ Set.Icc (0 : ℝ) R → g i (q i) = 0 :=
    fun i => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure Space3)) i).ae (h i)
  filter_upwards [ae_all_iff.mpr hLeg] with q hq hne j
  by_contra hj
  have hZero := hq j (fun hmem => hj hmem.2)
  apply hne
  funext i
  simpa only [productLabel, Pi.zero_apply] using
    (Finset.prod_eq_zero (Finset.mem_univ j) (congrFun hZero (i j)) :
      (∏ a, g a (q a) (i a)) = 0)

set_option maxHeartbeats 1200000 in
/-- Slot maps preserving the one-particle ball preserve the ordered product ball. -/
theorem DatedPacketMap.support {c : Constants} {n : ℕ} {s : Fin n → Amp → Amp}
    {B R : ℝ} (A : DatedPacketMap c s B)
    (h : ∀ i g, Amplitude g → inBand 0 R g → inBand 0 R (s i g))
    {u : Sector n} (hu : Ordered (cartesian c u))
    (hs : ∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ b, ‖q b‖ ≤ R) :
    ∀ᵐ q ∂volume, cartesian c (A.act u) q ≠ 0 → ∀ b, ‖q b‖ ≤ R := by
  let W := orderedLabelWave c n
  let M := datedPacket_ordered A
  let P := datedPacket_clip c n R
  let F (v : orderedLabels c n) := W (M v) - W (P (M v))
  have hZero : F (⟨u, hu⟩ : orderedLabels c n) = 0 := by
    apply datedPacket_vanish F (B := B + B) (R := R) _ _ _ _ hs
    · intro v
      have hv : ‖W (M v)‖ ≤ B * ‖W v‖ := by
        rw [orderedLabelWave_norm, orderedLabelWave_norm]
        exact A.bound _ v.property
      have hP : ‖W (P (M v))‖ ≤ ‖W (M v)‖ := by
        rw [orderedLabelWave_norm, orderedLabelWave_norm]
        exact datedFlightBallMask_norm_le R (M v).property
      exact (norm_sub_le _ _).trans ((add_le_add hv (hP.trans hv)).trans_eq (add_mul _ _ _).symm)
    · intro v d a
      have hLin : W (M (a • v + d)) = a • W (M v) + W (M d) :=
        datedPacket_wave_linear A v d a
      have hClip : W (P (M (a • v + d))) = a • W (P (M v)) + W (P (M d)) := by
        rw [← map_smul, ← map_add, ← map_smul, ← map_add]
        exact datedPacket_clip_congr (A.linear _ _ v.property d.property a)
      dsimp only [F]
      rw [hLin, hClip, smul_sub]
      exact add_sub_add_comm _ _ _ _
    · intro g hg hBand
      let v : orderedLabels c n := ⟨invariant c (productLabel g), ordered_productPacket c hg⟩
      have hProd := A.product g hg
      have hout := datedPacket_product_support (fun i => s i (g i)) (fun i => h i _ (hg i) (hBand i))
      have hSupp : ∀ᵐ q ∂volume, cartesian c ((M v : orderedLabels c n) : Sector n) q ≠ 0 →
          ∀ b, ‖q b‖ ≤ R := by
        filter_upwards [hProd, hout] with q hq hq'
        change cartesian c (A.act (invariant c (productLabel g))) q = productLabel (fun i => s i (g i)) q at hq
        change cartesian c (A.act (invariant c (productLabel g))) q ≠ 0 → _
        rw [hq]
        exact hq'
      exact sub_eq_zero.mpr (datedPacket_wave_eq.mpr (datedFlightBallMask_cartesian_ae hSupp).symm)
  have hMask := datedPacket_wave_eq.mp (sub_eq_zero.mp hZero)
  change cartesian c (A.act u) =ᵐ[volume] cartesian c (datedFlightBallMask c R (A.act u)) at hMask
  rw [datedFlightBallMask_cartesian] at hMask
  filter_upwards [hMask] with q hq hne
  by_contra hbad
  exact hne (hq.trans (ite_eq_right hbad))

private theorem datedPacket_product_partition {n : ℕ} (s t : Fin n → Amp → Amp)
    (g : Fin n → Amp) (h : ∀ i, s i (g i) + t i (g i) =ᵐ[volume] g i) :
    productLabel g =ᵐ[volume] ∑ J : Finset (Fin n),
      productLabel (fun i => (if i ∈ J then t i else s i) (g i)) := by
  have hLeg : ∀ i, ∀ᵐ q : Shell n ∂volume, (s i (g i) + t i (g i)) (q i) = g i (q i) :=
    fun i => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure Space3)) i).ae (h i)
  filter_upwards [ae_all_iff.mpr hLeg] with q hq
  funext a
  let S (i : Fin n) := s i (g i) (q i) (a i)
  let T (i : Fin n) := t i (g i) (q i) (a i)
  simp only [productLabel, Finset.sum_apply]
  calc
    (∏ i, g i (q i) (a i)) = ∏ i, (T i + S i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [add_comm]
      exact (congrFun (hq i) (a i)).symm
    _ = ∑ J : Finset (Fin n), (∏ i ∈ J, T i) * ∏ i ∈ Jᶜ, S i :=
      Fintype.prod_add T S
    _ = _ := by
      apply Finset.sum_congr rfl
      intro J _
      rw [← Finset.prod_ite_mem_eq J T, ← Finset.prod_ite_mem_eq Jᶜ S, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ J <;> simp [hi, Finset.mem_compl, S, T]

private theorem datedPacket_cartesian_sum {c : Constants} {n : ℕ}
    {ι : Type} [Fintype ι] (v : ι → orderedLabels c n) :
    cartesian c ((∑ i, v i : orderedLabels c n) : Sector n) =
      ∑ i, cartesian c (v i : Sector n) := by
  rw [Submodule.coe_sum]
  funext q a
  simp only [cartesian, Finset.sum_apply, Finset.sum_div]

set_option maxHeartbeats 1200000 in
/-- On the low ball, choosing either one-particle summand in each slot and
summing over all choices recovers the original ordered label. -/
theorem datedPacket_partition {c : Constants} {n : ℕ} {s t : Fin n → Amp → Amp}
    {B : Finset (Fin n) → ℝ} {R : ℝ}
    (A : ∀ J : Finset (Fin n), DatedPacketMap c (fun i => if i ∈ J then t i else s i) (B J))
    (h : ∀ i g, Amplitude g → inBand 0 R g → s i g + t i g =ᵐ[volume] g)
    {u : Sector n} (hu : Ordered (cartesian c u))
    (hs : ∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ b, ‖q b‖ ≤ R) :
    cartesian c u =ᵐ[volume] cartesian c (∑ J : Finset (Fin n), (A J).act u) := by
  let W := orderedLabelWave c n
  let M (J : Finset (Fin n)) := datedPacket_ordered (A J)
  let F (v : orderedLabels c n) := W v - ∑ J, W (M J v)
  let U : orderedLabels c n := ⟨u, hu⟩
  have hZero : F U = 0 := by
    apply datedPacket_vanish F (B := 1 + ∑ J, B J) (R := R) _ _ _ _ hs
    · intro v
      have hTerm (J : Finset (Fin n)) : ‖W (M J v)‖ ≤ B J * ‖W v‖ := by
        rw [orderedLabelWave_norm, orderedLabelWave_norm]
        exact (A J).bound _ v.property
      have hSum : ‖∑ J, W (M J v)‖ ≤ ∑ J, B J * ‖W v‖ :=
        (norm_sum_le Finset.univ (fun J => W (M J v))).trans
          (Finset.sum_le_sum fun J _ => hTerm J)
      calc
        ‖F v‖ ≤ ‖W v‖ + ‖∑ J, W (M J v)‖ := norm_sub_le _ _
        _ ≤ ‖W v‖ + ∑ J, B J * ‖W v‖ := add_le_add (le_refl _) hSum
        _ = (1 + ∑ J, B J) * ‖W v‖ := by
          rw [add_mul, one_mul, Finset.sum_mul Finset.univ B]
    · intro v d a
      change W (a • v + d) - (∑ J, W (M J (a • v + d))) =
        a • (W v - ∑ J, W (M J v)) + (W d - ∑ J, W (M J d))
      have hSum : (∑ J, W (M J (a • v + d))) = a • (∑ J, W (M J v)) + ∑ J, W (M J d) := by
        calc
          _ = ∑ J, (a • W (M J v) + W (M J d)) :=
            Finset.sum_congr rfl fun J _ => datedPacket_wave_linear (A J) v d a
          _ = _ := by rw [Finset.sum_add_distrib, Finset.smul_sum]
      rw [map_add W, map_smul W, hSum, smul_sub]
      exact add_sub_add_comm _ _ _ _
    · intro g hg hBand
      let v : orderedLabels c n := ⟨invariant c (productLabel g), ordered_productPacket c hg⟩
      have hIn := ae_cartesian_invariant c (productLabel g)
      have hSum : ∀ J : Finset (Fin n),
          cartesian c (M J v : Sector n) =ᵐ[volume]
            productLabel (fun i => (if i ∈ J then t i else s i) (g i)) :=
        fun J => (A J).product g hg
      have hExpansion := datedPacket_product_partition s t g (fun i => h i _ (hg i) (hBand i))
      have hRep : cartesian c (v : Sector n) =ᵐ[volume]
          cartesian c ((∑ J, M J v : orderedLabels c n) : Sector n) := by
        rw [datedPacket_cartesian_sum]
        filter_upwards [hIn, hExpansion, ae_all_iff.mpr hSum] with q hi he hq
        rw [hi, he]
        simp only [Finset.sum_apply, hq]
      change W v - (∑ J, W (M J v)) = 0
      rw [← map_sum]
      exact sub_eq_zero.mpr (datedPacket_wave_eq.mpr hRep)
  have hEq : W U = ∑ J, W (M J U) := sub_eq_zero.mp hZero
  rw [← map_sum] at hEq
  have hRep := datedPacket_wave_eq.mp hEq
  rw [Submodule.coe_sum] at hRep
  exact hRep

end QG.Scalar.Scattering
