import QG.Scalar.Measurements.Stations.Waves.StationWaveCausal
import QG.Scalar.Measurements.Stations.Waves.StationWaveFullAffine
import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow
import QG.Scalar.Measurements.Stations.Waves.StationWaveFinite

/-! Identify the Dirichlet traces of the causal propagator on the larger cone. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

/-- The affine radius on the larger face and the regular potential on
a neighborhood of its closed cone. -/
structure StationWaveCone (a b B : ℝ) (X : ℝ → ℝ) (u v : ℝ × ℝ → ℝ) : Prop where
  length : 0 < B
  coord : StrictMonoOn X (Icc 0 B)
  smooth : ∀ s ∈ Icc 0 B, ContDiffAt ℝ 1 X s
  tip : X 0 = 0
  rim : X B = b-a
  patch : ∃ Ω : Set (ℝ × ℝ), IsOpen Ω ∧
    (∀ p : ℝ × ℝ, a ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → p ∈ Ω) ∧
    ContDiffOn ℝ ∞ u Ω ∧ ContDiffOn ℝ ∞ v Ω

variable {a l b B : ℝ} {u v χ Y Z W : ℝ × ℝ → ℝ} {X k : ℝ → ℝ} {m : ModeIndex}

theorem StationWaveCone.maps (h : StationWaveCone a b B X u v) :
    MapsTo X (Icc 0 B) (Icc 0 (b-a)) := by
  intro s hs
  exact ⟨h.tip.ge.trans (h.coord.monotoneOn (left_mem_Icc.mpr h.length.le) hs hs.1),
    (h.coord.monotoneOn hs (right_mem_Icc.mpr h.length.le) hs.2).trans h.rim.le⟩

/-- The trace of a classical homogeneous solution is C¹ up to both ends. -/
theorem StationWaveCone.trace (h : StationWaveCone a b B X u v)
    (hW : StationWaveField b a 0 (stationWavePotential id u v m) W (fun _ => k))
    (s : ℝ) (hs : s ∈ Icc 0 B) :
    ContDiffAt ℝ 1 (fun t => W (b-X t,X t)) s := by
  have hx := h.maps hs
  have hLine := (contDiffAt_const (c := b) |>.sub (h.smooth s hs)).prodMk (h.smooth s hs)
  refine ContDiffAt.comp s ?_ hLine
  rcases hx.1.eq_or_lt with hz | hp
  · rw [← hz,sub_zero]
    have hab : a ≤ b := sub_nonneg.mp (hx.1.trans hx.2)
    simpa only [stationWaveTime_zero] using (hW.axis b ⟨hab,le_rfl⟩ 0 le_rfl).1
  · exact (hW.regular (b-X s,X s) (by dsimp; linarith only [hx.2]) (by simp) hp).of_le
      (by norm_num)

/-- The base data of the retarded minus advanced difference. -/
structure StationWaveBase (a b : ℝ) (V Y U : ℝ × ℝ → ℝ) (k : ℝ → ℝ) : Prop where
  field : StationWaveField b a 0 V U (fun _ => k)
  data : ∀ x ∈ Ioc 0 (b-a), U (a,x) = -Y (a,x) ∧
    stationWaveTime U 1 (a,x) = -stationWaveTime Y 1 (a,x)

theorem StationWaveCone.force (h : StationWaveCone a b B X u v) (hab : a < b)
    (hχ : StationWaveWindow a l b χ) (m : ModeIndex)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hAxis : ∀ s, (s,(0:ℝ)) ∉ tsupport f) :
    ∃ (Y U : ℝ × ℝ → ℝ) (k : ℝ → ℝ),
      StationWaveAdvancedField a b (stationWavePotential id u v m) Y (stationWaveLoad χ f) ∧
      StationWaveBase a b (stationWavePotential id u v m) Y U k ∧
      StationWaveEdge B (k ∘ X) := by
  obtain ⟨Ω,ho,hΩ,hu,hv⟩ := h.patch
  obtain ⟨Y,hY⟩ := hχ.advanced hab ho hΩ hu hv m hf hAxis
  obtain ⟨hd,hc,hs⟩ := hχ.load hf hAxis
  obtain ⟨U,k,hU,hData,hReg,h₀,h₁⟩ := stationWaveCausal hab ho hΩ hu hv
    (hd.of_le (by simp)) hc (fun p hp => ⟨(hs p hp).1,(hs p hp).2.2⟩) hY
  exact ⟨Y,U,k,hY,⟨hU,hData⟩,fun s hs => (hReg _ (h.maps hs)).comp s (h.smooth s hs),
    by rw [Function.comp_apply,h.tip,h₀],by rw [Function.comp_apply,h.rim,h₁]⟩

/-- Pairing with one homogeneous solution contributes one minus sign. -/
theorem StationWaveBase.mixed (h : StationWaveCone a b B X u v) (hab : a < b)
    {U : ℝ × ℝ → ℝ} (hY : StationWaveBase a b (stationWavePotential id u v m) Y U k)
    {q : ℝ → ℝ} (hW : StationWaveField b a 0 (stationWavePotential id u v m) W (fun _ => q))
    {G : ℝ → ℝ} (hG : ∀ s ∈ Icc 0 B, q (X s) = G s) :
    -stationWaveAdvancedForm a b Y W =
      ∫ s in (0:ℝ)..B, (k ∘ X) s * deriv G s - deriv (k ∘ X) s * G s := by
  rw [← stationWaveFullAffine hab h.length h.coord (fun s hs => (h.smooth s hs).differentiableAt_one)
    h.tip h.rim hY.field hW (F := k ∘ X) (fun _ _ => rfl) hG]
  unfold stationWaveAdvancedForm
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_ae
  refine Eventually.of_forall fun x hx => ?_
  rw [uIoc_of_le (sub_nonneg.mpr hab.le)] at hx
  rw [(hY.data x hx).1,(hY.data x hx).2]
  ring

/-- Pairing two such solutions contributes two minus signs. -/
theorem StationWaveBase.pair (h : StationWaveCone a b B X u v) (hab : a < b)
    {U R : ℝ × ℝ → ℝ} {q : ℝ → ℝ}
    (hY : StationWaveBase a b (stationWavePotential id u v m) Y U k)
    (hZ : StationWaveBase a b (stationWavePotential id u v m) Z R q) :
    (∫ s in (0:ℝ)..B, (k ∘ X) s * deriv (q ∘ X) s - deriv (k ∘ X) s * (q ∘ X) s) =
      stationWaveAdvancedForm a b Y Z := by
  rw [← hY.mixed h hab hZ.field (G := q ∘ X) (fun _ _ => rfl)]
  unfold stationWaveAdvancedForm
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_ae
  refine Eventually.of_forall fun x hx => ?_
  rw [uIoc_of_le (sub_nonneg.mpr hab.le)] at hx
  rw [(hZ.data x hx).1,(hZ.data x hx).2]
  ring

end QG.Scalar.Measurements.Stations
