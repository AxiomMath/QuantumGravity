import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandTriangle
import QG.Scalar.Scattering.SoftLimits.Packets.SoftProfileBound
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSchur
import QG.Scalar.Scattering.Shifts.SoftShiftSmooth
import QG.Scalar.Scattering.Shifts.SoftShiftSub
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSmoothDense

/-! The strong marked-shift comparison for moving Cartesian pair inputs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private orderedLabels from QG.Scalar.Scattering.Products.OrderedDense
open private ordered_norm_le_difference from QG.Scalar.Scattering.Products.OrderedUniform
open private softBand_sub softBand_memLp_sub softBand_triangle
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftBandTriangle
open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain

variable {c : Constants} {U V : Set (Shell 2)} {B D r R : ℝ}

private theorem softShift_error_add {a : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hsmall : B ≤ c.mass/2) (D t : ℝ) (P : Set (Shell 3)) {u v : Sector 2}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) :
    let T := softShiftImage c B D a t
    let Z := softShiftProfile c a t
    let W := fun w : Sector 3 => cartesian c (P.indicator w)
    W (T u - Z u) =ᵐ[volume] W (T (u - v)) - W (Z (u - v)) + W (T v - Z v) := by
  intro T Z W
  have hT : T (u - v) =ᵐ[volume] T u - T v := by
    simp only [T, softShiftImage_dilation c ha]
    exact softShift_sub c ha hB hsmall D t hu hv
  have hZ : Z (u - v) = Z u - Z v := by
    funext k i
    simp only [Z, softShiftProfile, Pi.sub_apply, mul_sub]
  have h : W (T (u - v)) =ᵐ[volume] W (T u) - W (T v) := by
    unfold W
    rw [← softBand_sub]
    refine hardShift_cartesian_congr c ?_
    filter_upwards [hT] with k hk
    by_cases h : k ∈ P <;> simp [h,hk]
  rw [hZ]
  simp only [W,softBand_sub]
  filter_upwards [h] with k hk
  dsimp only [W, Pi.add_apply, Pi.sub_apply] at hk ⊢
  rw [hk]
  abel

set_option maxHeartbeats 1400000 in
/-- The signed date is unrestricted. The same scale threshold works for
the whole compact family of ordered inputs on the hard pair. -/
theorem hardShift_soft_compact (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hD : 0 < D)
    (hUV : Hard U V) (hr : 0 < r) (hrR : r ≤ R)
    {F : Set (Sector 2)} (hF : PacketCompact c F) {ε : ℝ} (hε : 0 < ε) :
    let P := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ t : ℝ, ∀ u ∈ F,
      normSector (cartesian c (P.indicator
        (softShiftImage c B D a t u - softShiftProfile c a t u))) < ε := by
  intro P
  obtain ⟨C,hC,hshift⟩ := hardShift_soft_schur c hUV hr hrR
  obtain ⟨K,hK,hprofile⟩ := hardShift_soft_profile c hUV hr R
  let δ := ε / (4 * (C + K + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hprice : C * (δ + δ) + K * (δ + δ) + ε/2 ≤ ε := by
    have h : δ * (4 * (C + K + 1)) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith only [h,hδ]
  by_contra hbad
  obtain ⟨a,ha,hw⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  push Not at hw
  choose t u hu hlarge using hw
  obtain ⟨v,hv,φ,hφ,hlim⟩ := hF.2 u hu
  have hv₀ := hF.1 v hv
  obtain ⟨q,⟨A,hq⟩,hdist⟩ := softSmooth_dense c hv₀ hδ
  have hq₀ := (hq.1 q (mem_singleton _)).2.1
  have ht := ha.comp hφ.tendsto_atTop
  have hsmooth := hardShift_soft_smooth (R := R) hB hsmall hD hUV hr hq (half_pos hε)
  obtain ⟨n,hpos,hbound,hs,hnear⟩ := ((ht.eventually self_mem_nhdsWithin).and
    ((ht.eventually hshift).and ((ht.eventually hsmooth).and
      (hlim.eventually_lt_const hδ)))).exists
  let m := φ n
  have hu₀ := hF.1 _ (hu m)
  have hdiff : Ordered (cartesian c (u m - q)) := (orderedLabels c 2).sub_mem hu₀ hq₀
  have hdiff' : Ordered (cartesian c (v - q)) := (orderedLabels c 2).sub_mem hv₀ hq₀
  have hclose : normSector (cartesian c (u m - q)) ≤ δ + δ := by
    have h := ordered_norm_le_difference hdiff hdiff'
    rw [sub_sub_sub_cancel_right] at h
    exact h.trans (add_le_add hnear.le hdist.le)
  have hbound' {w : Sector 2} (hw : Ordered (cartesian c w)) := hbound hB hsmall D (t m) hw
  have hz {w : Sector 2} (hw : Ordered (cartesian c w)) := hprofile (a m) (t m) hw
  have hsub := softShift_error_add (show 0 < a m from hpos) hB hsmall D (t m) P hu₀ hq₀
  have hqmem := softBand_memLp_sub c P (hbound' hq₀).1 (hz hq₀).1
  have htri := softBand_triangle (hbound' hdiff).1 (hz hdiff).1 hqmem
  apply (hlarge m).not_gt
  rw [normSector, Boson.sectorInner_congr hsub hsub]
  refine htri.trans_lt ?_
  refine lt_of_lt_of_le (add_lt_add_of_le_of_lt ?_ (hs (t m) q (mem_singleton _))) hprice
  exact add_le_add ((hbound' hdiff).2.trans (mul_le_mul_of_nonneg_left hclose hC))
    ((hz hdiff).2.trans (mul_le_mul_of_nonneg_left hclose hK))

end QG.Scalar.Scattering
