import QG.Scalar.Measurements.Stations.Waves.StationWaveConstruct
import QG.Scalar.Measurements.Stations.Waves.StationWaveStrong

/-! One physical field and its full radial time paths for every mode of the same list. -/

open Set Filter MeasureTheory QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The field on the cone and its strong time jets on the common switch
strip. In the whole-line Lebesgue space the representative is zero on
the negative half-line and uses the prescribed zero exterior for x>0. -/
structure StationWaveEvolution (b t r : ℝ) (d : ℕ) (V Y : ℝ × ℝ → ℝ)
    (F : ℕ → ℝ → ℝ) (U : ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ)) : Prop where
  field : StationWaveField b t (d+1) V Y F
  regular : ∀ s ∈ Ioo t (b-r), ∀ x : ℝ, 0 ≤ x → ∀ i ≤ d,
    ContDiffAt ℝ 1 (stationWaveTime (stationWaveInside b Y) i) (s,x)
  continuous : ∀ j ≤ d+1, ContinuousOn (U j) (Ioo t (b-r))
  representative : ∀ j ≤ d+1, ∀ s ∈ Ioo t (b-r),
    ⇑(U j s) =ᵐ[volume] fun x => if 0 < x then stationWaveTime (stationWaveInside b Y) j (s,x) else 0
  derivative : ∀ j < d+1, ∀ s ∈ Ioo t (b-r), HasDerivAt (U j) (U (j+1) s) s

/-- The list can be the full or mixed synthesis. A common upper radius
r gives a common strip for the entire family, including omitted modes. -/
theorem StationTraceJets.evolve {I : Band} {X : ℝ → ℝ} {C : StationCellCore}
    {p : StationCellPoint} {d N : ℕ} {H : ℝ} {A : Fin (d+1+1) → ℕ → ℝ}
    {mass : ModeIndex → ℝ} {Y : Profile} {F : ℕ → Profile}
    (h : StationTraceJets I X C p (d+1) N H A mass Y F)
    {b l t r : ℝ} (hb : p.1.2.2.1 = b) (hl : l < t) (ht : t < b)
    (he : 0 < X I.A) (hr : 0 ≤ r) (hX : X I.B ≤ r) (hrb : r ≤ b-l)
    {Ω : Set (ℝ × ℝ)} (ho : IsOpen Ω)
    (hΩ : ∀ z : ℝ × ℝ, l ≤ z.1 → z.1+z.2 ≤ b → 0 ≤ z.2 → z ∈ Ω)
    {u v : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω)
    (hc : ∀ x ∈ Ioo (X I.A) (X I.B), ∀ᶠ s in 𝓝 (b-x),
      v (s,x) = C.part false ((p.1.2,x),s) ∧
      (1+x^2*u (s,x))/x^2 = C.part true ((p.1.2,x),s)) :
    ∃ (Z : ModeIndex → ℝ × ℝ → ℝ) (U : ModeIndex → ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ)),
      ∀ m : ModeIndex,
      StationWaveEvolution b t r d (stationWavePotential id u v m) (Z m) (fun i => F i m) (U m) := by
  choose Z hZ using fun m => (h.face m).field hb hl ht he (hX.trans hrb) ho hΩ hu hv hc
  have hOff (m : ModeIndex) (i) (hi : i ≤ d+1) (x : ℝ) (hx : r < x) : F i m x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm =>
      hx.not_ge ((((h.face m).regular i hi).2 hm).2.le.trans hX)
  have hStrong := fun m => (hZ m).strong hr (hOff m)
  choose U hU using fun m => (hStrong m).2
  exact ⟨Z,U,fun m => ⟨hZ m,(hStrong m).1,fun j hj => (hU m j hj).1,
    fun j hj => (hU m j hj).2.1,fun j hj => (hU m j hj.le).2.2 hj⟩⟩

end QG.Scalar.Measurements.Stations
