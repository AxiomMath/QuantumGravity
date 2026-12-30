import QG.Scalar.Measurements.Stations.Waves.StationWaveSignalPair
import QG.Scalar.Measurements.Stations.Waves.StationWaveCover
import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeColumn
import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeRep
import QG.Scalar.Measurements.Stations.Waves.StationWaveClosedTime
import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeAdjoint
import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeCut

/-! Real-linear operators representing the physical time columns on the radial interval. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null Fields
open QG.Scalar.Geometry (amplitudePoint amplitudeSpace)
open QG.Boson (amplitude_valid)
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap : ℝ} {p θ : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint} {B : SeedBox e hχ b τ p}

theorem StationOpticalPair.timeOperators (A : StationOpticalPair B (2*b) ε cap O Q)
    (hθ : θ ∈ closedBall p B.r) {C C₁ : ℝ}
    (V : Inverse modes (B.D θ) true C) (V₁ : Inverse modes (A.large.D θ) true C₁)
    (hV : StationWaveReading V (stationProbeFace (B.D θ)))
    (hV₁ : StationWaveReading V₁ (stationProbeFace (A.large.D θ)))
    {l : ℝ} (hl : 0 < l) (hd : l < b) {J : Set ℝ} {ψ : ℝ → ℝ}
    (hψ : StationTimeCutoff J l ψ)
    {u v : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ}
    (hWave : StationWaveWard (2*b) (-b) u v W)
    (hWard : StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun s => Q (θ,s)) u v W) :
    ∃ Z : ModeIndex × ℤ → amplitudeSpace →L[ℝ] Lp ℂ 2 (volume : Measure ℝ),
      ∀ i : ModeIndex × ℤ, i.1.type = .odd → ∀ w : Label,
        ⇑(Z i (amplitudePoint (amplitude_valid c.quantum w))) =ᵐ[volume]
          (Ioc (0:ℝ) b).indicator (stationWaveTimeColumn l ψ (W w i.1) i.2) := by
  obtain ⟨hψSmooth,hψCompact,hψSupport,hψBound,_⟩ := hψ
  have hb : 0 < b := hl.trans hd
  have hd' : l < 2*b := by linarith only [hb,hd]
  obtain ⟨ρ,hρ,hρOne⟩ := stationWaveWindow (b := l+b) (d := 2*b)
    (by linarith only [hd]) hψCompact hψSupport
  let χ₀ : QuotientPoint → ℝ := fun z => ρ z * ψ z.1
  have hSupport : tsupport χ₀ ⊆ tsupport ρ := tsupport_mul_subset_left
  have hWindow : StationWaveWindow 0 l (2*b) χ₀ := by
    refine ⟨hρ.smooth.mul (hψSmooth.comp contDiff_fst),
      hρ.compact.mono (Function.support_mul_subset_left _ _),
      ?_,fun z hz => hρ.support z (hSupport hz)⟩
    intro z
    change |ρ z * ψ z.1| ≤ 1
    rw [abs_mul]
    calc
      |ρ z| * |ψ z.1| ≤ 1 * 1 :=
        mul_le_mul (hρ.bound z) (hψBound z.1) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul _
  have hCutoff (s : ℝ) (hs : s ∈ Icc (0:ℝ) l) (r : ℝ) (hr : r ∈ Ioc (0:ℝ) b) :
      χ₀ (s,r) = ψ s := by
    change ρ (s,r) * ψ s = ψ s
    by_cases ht : s ∈ tsupport ψ
    · rw [(hρOne (s,r) ht hr.1.le (add_le_add hs.2 hr.2)).eq_of_nhds,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport ht,mul_zero]
  let I : Band := ⟨b/2,b/4,by constructor <;> linarith only [hb]⟩
  obtain ⟨P,_,hPath⟩ := hWave.probes (g := 0) (by linarith only [hb] : b ≤ 2*b)
    (neg_nonpos.mpr hb.le) hd' hWindow id I (by simp [tsupport_zero])
  obtain ⟨K,hTests,_⟩ := flight_optical_columns A hθ V V₁ hV hV₁ hl hd' hWindow hWard P hPath
    Geometry.tangentId
  choose E hE using fun i : ModeIndex × ℤ => StationWaveProbes.timeAdjoint hTests i
  obtain ⟨T,_,hT⟩ := stationWaveTimeCut b
  refine ⟨fun i => T.comp (E i),?_⟩
  intro i hi w
  change ⇑(T (E i (amplitudePoint (amplitude_valid c.quantum w)))) =ᵐ[volume] _
  rw [hE i w]
  refine (hT _).trans ?_
  have hRep := stationWaveTimeRep hl hd hψSmooth.continuous (hWave.closedTime hl hd w hi).1
    hCutoff (P.path w) i (P.continuous w i.1) (hPath w i.1 hi)
  filter_upwards [hRep] with r hr
  by_cases hMem : r ∈ Ioc (0:ℝ) b
  · simpa only [indicator_of_mem hMem] using hr hMem
  · simp only [indicator_of_notMem hMem]

end QG.Scalar.Measurements.Stations
