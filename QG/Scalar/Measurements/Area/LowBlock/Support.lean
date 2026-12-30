import QG.Scalar.Measurements.Area.LowBlock.Bands
import QG.Scalar.Measurements.Area.LowBlock.Small
import QG.Scalar.Measurements.Area.Exterior.Readout

/-! Support of both remaining legs after marking the scalar. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock

open ScalarModel Boson Boson.Removal Synthesis Exterior QG.Scalar.Binding.ReceiptWickExteriorSlice
set_option maxHeartbeats 1200000

def InBand (t : ℝ) (q : realFrameSpace) : Prop :=
  ∀ᵐ k ∂volume, frameRep q k ≠ 0 → bandCore t k

def MarkedBand (t : ℝ) (q : realFrameSpace) : Prop :=
  ScalarOnly (frameRep q) ∧ InBand t q

variable {c : Constants} {a : Shear c} {L R t t' : ℝ} {q r : realFrameSpace}

theorem InBand.cut (hq : InBand t q) (b : BandScale a.cut L R t) :
    whiteInfraredCut (lowRadius R) q = q := by
  rw [whiteInfraredCut_eq_self_iff_physicalSupport]
  filter_upwards [hq] with k hk h
  by_contra hn
  have hv : 2*t ≤ R*t := mul_le_mul_of_nonneg_right (by linarith [b.large]) b.pos.le
  exact (not_le_of_gt h) ((hk hn).2.trans (hv.trans b.outer))

theorem mask_inner (β : ℝ) (x y : realFrameSpace) :
    ⟪whiteInfraredCut β x, y⟫_ℝ = ⟪x, whiteInfraredCut β y⟫_ℝ := by
  rw [← whiteRadialEquiv.inner_map_map, ← whiteRadialEquiv.inner_map_map,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  change ⟪whiteRadialEquiv (whiteInfraredCut β x) j, whiteRadialEquiv y j⟫_ℝ =
    ⟪whiteRadialEquiv x j, whiteRadialEquiv (whiteInfraredCut β y) j⟫_ℝ
  rw [whiteInfraredCut_coordinate,whiteInfraredCut_coordinate,radialCut_inner]

private theorem placement_congr (b : BandScale a.cut L R t) (hq : InBand t q)
    {x y x' y' : realFrameSpace}
    (hx : ∀ᵐ k ∂volume, bandBox R t k → frameRep x k = frameRep x' k)
    (hy : ∀ᵐ k ∂volume, bandBox R t k → frameRep y k = frameRep y' k) :
    placement c a.cut L (frameRep q) (frameRep x) (frameRep y) =ᵐ[volume]
      placement c a.cut L (frameRep q) (frameRep x') (frameRep y') := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
    Measure.quasiMeasurePreserving_snd.ae hy,
    (plane_leg_quasiMeasurePreserving 2).ae hq] with p hp hr hd
  by_cases hw : labWeight a.cut L p = 0
  · simp [placement,markedEntry,hw]
  by_cases he : frameRep q (-p.1-p.2) = 0
  · simp [placement,markedEntry,he]
  obtain ⟨h₁,h₂⟩ := b.placement_box p hw (hd he)
  simp only [placement,hp h₁,hr h₂]

theorem MarkedBand.congr (hq : MarkedBand t q) (b : BandScale a.cut L R t)
    {x y x' y' : realFrameSpace}
    (hx : ∀ᵐ k ∂volume, bandBox R t k → frameRep x k = frameRep x' k)
    (hy : ∀ᵐ k ∂volume, bandBox R t k → frameRep y k = frameRep y' k) :
    scaledKernel a b.Lpos q x y = scaledKernel a b.Lpos q x' y' := by
  simp only [scaledKernel_apply,scaledShear_scalar a b.Lpos hq.1,
    integral_congr_ae (placement_congr b hq.2 hx hy),
    integral_congr_ae (placement_congr b hq.2 hy hx)]

theorem MarkedBand.mask (hq : MarkedBand t q) (b : BandScale a.cut L R t)
    (x y : realFrameSpace) :
    scaledKernel a b.Lpos q (whiteInfraredCut (lowRadius R) x) (whiteInfraredCut (lowRadius R) y) =
      scaledKernel a b.Lpos q x y := by
  have h (u : realFrameSpace) : ∀ᵐ k ∂volume, bandBox R t k →
      frameRep (whiteInfraredCut (lowRadius R) u) k = frameRep u k := by
    filter_upwards [whiteInfraredCut_frameRep (lowRadius R) u] with k hk ht
    exact hk.trans (indicator_of_mem (show k ∈ {v : Space3 | ‖v‖ ≤ lowRadius R} from
      ht.2.trans b.outer) _)
  exact hq.congr b (h x) (h y)

theorem MarkedBand.support (hq : MarkedBand t q) (b : BandScale a.cut L R t)
    (x : realFrameSpace) :
    whiteInfraredCut (lowRadius R) (scaledShearVector a b.Lpos q x) =
      scaledShearVector a b.Lpos q x := by
  apply ext_inner_right ℝ
  intro y
  rw [mask_inner, scaledKernel_inner, scaledKernel_inner, ← hq.mask b x y,
    ← hq.mask b x (whiteInfraredCut (lowRadius R) y),whiteInfraredCut_idempotent]

theorem MarkedBand.disjoint (hq : MarkedBand t q) (b : BandScale a.cut L R t)
    (hr : InBand t' r) (h : ∀ v, bandBox R t v → ¬bandCore t' v) :
    scaledShearVector a b.Lpos q r = 0 := by
  apply ext_inner_right ℝ
  intro y
  have hu : ∀ᵐ k ∂volume, bandBox R t k → frameRep r k = frameRep (0 : realFrameSpace) k := by
    filter_upwards [hr,realFrame_rep_zero] with k hk hz hb
    rw [show frameRep (0 : realFrameSpace) k = 0 from hz]
    exact Classical.byContradiction fun hn => h k hb (hk hn)
  rw [scaledKernel_inner,hq.congr (y := y) (y' := y) b hu (ae_of_all _ fun _ _ => rfl),
    map_zero,_root_.zero_apply,inner_zero_left]

end QG.Scalar.Measurements.Area.LowBlock
