import QG.Scalar.Measurements.Stations.Cells.StationWaveBoxTest
import QG.Scalar.Measurements.Stations.Cells.StationWaveBoxSub
import QG.Scalar.Measurements.Stations.Cells.StationWaveBoxEdge
import QG.Boson.LabelShift

/-! Uniform L¹ control and linearity of the installed wave on each open
rectangle. Both follow from the same mixed flux against compact tests. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ScalarModel ScalarModel.Null Boson

theorem stationWaveBoxPrice {b C l d R K : ℝ} (hl : 0 < l) (hd : 0 < d) (hld : l+d ≤ b)
    (hR : 1 ≤ R) (hK : 0 < K) :
    ∃ L ≥ (0:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {D : Canonical.Null.Diamond e b z} {H : Harmonics}
    (V : Canonical.Null.Inverse H D true C)
    {X : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} {W : Label → ModeIndex → ℝ × ℝ → ℝ},
    StationWaveCone 0 b D.B X u v → StationWaveControl b 0 R 0 u v →
    StationWaveWard b 0 u v W → StationWaveReading V (stationWaveFace b X W) →
    (∀ s ∈ Ioo 0 D.B, K⁻¹ ≤ deriv X s ∧ deriv X s ≤ K) →
    ∀ {m : ModeIndex}, m.type = .odd →
    (∀ w, ContinuousOn (W w m) (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d)) →
    (∀ w, (∫ r in (0:ℝ)..d, ∫ t in (0:ℝ)..l, |W w m (t,r)|) ≤
      L * normAmp (amplitude c.hbar w)) ∧
    ∀ w z : Label, ∀ t ∈ Ioo (0:ℝ) l, ∀ r ∈ Ioo (0:ℝ) d,
      W (w-z) m (t,r) = W w m (t,r) - W z m (t,r) := by
  obtain ⟨M,hM,test⟩ := stationWaveBoxTest hR
  have hb := (add_pos hl hd).trans_le hld
  obtain ⟨L,hL,edge⟩ := stationWaveBoxEdge (C := C) hb (show 0 ≤ M*b^2 by positivity) hK
  refine ⟨L,hL,?_⟩
  intro c x e z D H V X u v W cone control wave read jac m hm hc
  constructor
  · intro w
    apply stationWaveBoxIntegral hl hd (hc w)
    intro f hf hs bound
    obtain ⟨k,hk,hE,pair⟩ := test V hl hd hld cone control wave read hm hf hs bound
    exact (pair w).trans_le (edge V cone jac hk hE m w)
  intro w p
  apply stationWaveBoxSub hl hd (hc w) (hc p) (hc (w-p))
  intro f hf hs bound
  obtain ⟨k,hk,_,pair⟩ := test V hl hd hld cone control wave read hm hf hs bound
  have hMap : MapsTo X (Icc 0 D.B) (Icc 0 b) := by simpa only [sub_zero] using cone.maps
  have hEdge : StationWaveEdge D.B (k ∘ X) :=
    ⟨fun s h => (hk.regular _ (hMap h)).comp s (cone.smooth s h),
      by rw [Function.comp_apply,cone.tip,hk.left],
      by rw [Function.comp_apply,cone.rim,sub_zero,hk.right]⟩
  have hf' := (V.norm _ (hEdge.single cone.length m).1).1
  have he := pair_add_left (amplitude_valid c.quantum (w-p)) (amplitude_valid c.quantum p) hf'
  rw [← amplitude_add_label,sub_add_cancel] at he
  rw [pair,pair,pair,he,Complex.add_im]
  ring

end QG.Scalar.Measurements.Stations
