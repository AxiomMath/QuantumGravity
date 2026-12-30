import QG.Scalar.Measurements.Stations.Pulses.StationPhysicalJets
import QG.Scalar.Measurements.Stations.Waves.StationWaveRealize
import QG.Scalar.Measurements.Stations.Waves.StationWaveSource
import QG.Scalar.Measurements.Stations.Waves.StationWaveSwitchSupport

/-! The fixed physical switch on both lists at every program. -/

noncomputable section

open Set Filter Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations QG.Canonical.StationRows
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- A smooth coefficient chart over the cone with a strip about zero.
Only the two time germs on the open cell layer use the analytic core. -/
structure StationWaveChart (Z : StationCellCore) (p : StationCellPoint)
    (I : Band) (X : ℝ → ℝ) (b a t r B : ℝ) (u v : ℝ × ℝ → ℝ) : Prop where
  times : a < t ∧ t < 0 ∧ 0 ≤ r ∧ r < b
  layer : B⁻¹ ≤ X I.A ∧ X I.B ≤ r
  patch : ∃ Ω : Set (ℝ × ℝ), IsOpen Ω ∧
    (∀ z : ℝ × ℝ, a ≤ z.1 → z.1+z.2 ≤ b → 0 ≤ z.2 → z ∈ Ω) ∧
    ContDiffOn ℝ ∞ u Ω ∧ ContDiffOn ℝ ∞ v Ω
  control : StationWaveControl b t B 9 u v
  matchFace : ∀ x ∈ Ioo (X I.A) (X I.B), ∀ᶠ s in 𝓝 (b-x),
    v (s,x) = Z.part false ((p.1.2,x),s) ∧
    (1+x^2*u (s,x))/x^2 = Z.part true ((p.1.2,x),s)

/-- Realization of one synthesis by the same physical fields on the
cone, through the exterior extension and in the time source norm. -/
def StationSwitched (I : Band) (X : ℝ → ℝ) (b t r : ℝ) (u v : ℝ × ℝ → ℝ)
    (g : ℝ → ℝ) (N : ℕ) (C Q : ℝ) (Y : Profile) : Prop :=
  ∃ (F : ℕ → Profile) (J : ModeIndex → ℝ × ℝ → ℝ)
    (U : ModeIndex → ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ)),
    (∀ m, ∀ s ∈ Icc I.A I.B, F 0 m (X s) = Y m s) ∧
    (∀ m, ∀ j ≤ 9, tsupport (F j m) ⊆ Ioo (X I.A) (X I.B)) ∧
    (∀ m, m.type ≠ .odd → ∀ j ≤ 9, F j m = 0) ∧
    (∀ m, StationWavePaths b t r 9 u v m (J m) (fun i => F i m) (U m)) ∧
    ∀ j ≤ 9, let f := fun m : ModeIndex =>
      (∫ s : ℝ, ‖iteratedDeriv j (stationWaveSwitch g (U m)) s‖^2) / (1+(m.degree:ℝ))
      Summable f ∧ (∑' m, f m) ≤ C * (N:ℝ)^(2*j) * Q

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ C y : ℝ} {u : Param} {I : Band}
  {Z : StationCellCore} {U : Set StationCellPoint} {F₀ : StationCellBasis 55}

/-- Common source constant before the scale, mark and either synthesis.
The small angular aperture can be chosen after the five cutoffs. -/
theorem SeedBox.station_switched (B : SeedBox e hχ b τ u) (hτ : 0 < τ)
    (V : ∀ θ ∈ closedBall u B.r, Canonical.Null.Inverse Barriers.modes (B.D θ) true C)
    (hI : StationCellPatch b y B.r I)
    (T : StationCellChoice (stationCellMatrix 9 Z.wave F₀) U c.G b u y B.r)
    (hZ : Z.Analytic U) {w : ℝ} (hw : 0 < w) :
    let P := B.prior hτ V I hI.top
    let f := fun (θ : P.box) cell s => T.placed F₀ s (stationCellCoord b θ.val cell)
    ∀ {p : ℕ} (A : ∀ i, StationAngularCutoff (P.disks i) p),
      ∃ L ≥ (1:ℝ), ∀ {a v d D δ K : ℝ}, 0 < a → 0 < v → 0 < d → 0 < D →
        2*d^2 < v^2 → L*a^2 < D^2 → 0 ≤ δ → 0 ≤ K →
        ∀ {R : ℝ} {g : ℝ → ℝ}, 1 ≤ R → ContDiff ℝ ∞ g → HasCompactSupport g →
        ∀ W : ℕ → ℝ, ∃ C₁ > (0:ℝ),
        ∀ {l L w₀ Δ ε : ℝ} {N : ℕ} {k : Scale N} (M : StationAngularMenu A l L w₀ Δ K W ε k),
          l+L ≤ a → w₀+Δ ≤ a → v ≤ w₀ → (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
          ∀ {m E : ℝ} (S : StationPhysicalArray P f m w E M.menu) (θ : P.box),
            let X := Z.conformal c.G b θ.val
            let p₀ := stationCellParam c.G b (θ.val,0,0)
            ∀ {t₀ t r : ℝ} {u₀ v₀ : ℝ × ℝ → ℝ},
              StationWaveChart Z p₀ I X b t₀ t r R u₀ v₀ → tsupport g ⊆ Ioo t (b-r) →
              (∀ z : S.slots.layout.Ports → Bool → ℝ,
                StationSwitched I X b t r u₀ v₀ g N C₁ (∑ i, ∑ s, (z i s)^2)
                  (∑ i, ∑ s, z i s • S.slots.rowSample θ i s)) ∧
              (∀ z : k.Ports → Bool → ℝ,
                StationSwitched I X b t r u₀ v₀ g N C₁ (∑ i, ∑ s, (z i s)^2)
                  (∑ i, ∑ s, z i s • S.slots.sample θ i s)) := by
  intro P f p A
  obtain ⟨H,hH,G,_,hJets⟩ := B.station_jets hτ V hI T hZ hw
  obtain ⟨L,hL,hSource⟩ := stationWaveSource A
  refine ⟨L,hL,?_⟩
  intro a v d D δ K ha hv hd hD hlo hhi hδ hK R g hR hg hc W
  obtain ⟨C₁,hC₁,hBound⟩ := hSource ha hv hd hD hlo hhi hδ hK G hH.le hR
    (n := 9) le_rfl hg hc W
  refine ⟨C₁,hC₁,?_⟩
  intro l L' w₀ Δ ε N k M hl hw₀ hvw hk m E S θ X p₀ t₀ t r u₀ v₀ hChart hs
  obtain ⟨ht₀,ht,hr,hrb⟩ := hChart.times
  obtain ⟨hX,hx⟩ := hChart.layer
  obtain ⟨Ω,ho,hΩ,hu,hv⟩ := hChart.patch
  have hRaw (z : S.slots.layout.Ports → Bool → ℝ) :
      StationSwitched I X b t r u₀ v₀ g N C₁ (∑ i, ∑ s, (z i s)^2)
        (∑ i, ∑ s, z i s • S.slots.rowSample θ i s) := by
    obtain ⟨F,hF⟩ := (hJets M.grid.scale M.menu S θ).1 z
    obtain ⟨J,U,hJ⟩ := hF.evolve (b := b) (d := 8) rfl ht₀ (ht.trans_le (hr.trans hrb.le))
      ((inv_pos.mpr (zero_lt_one.trans_le hR)).trans_le hX) hr hx
      (by linarith only [ht₀,ht,hrb]) ho hΩ hu hv hChart.matchFace
    obtain ⟨U',_,hU⟩ := hF.paths hR hX hr hx hChart.control hJ
    exact ⟨F,J,U',fun n => (hF.face n).trace,fun n j hj => ((hF.face n).regular j hj).2,
      fun n hn j hj => hF.odd n hn ⟨j,Nat.lt_succ_of_le hj⟩,hU,
      hBound M P.apart hl hw₀ hvw hk hF hX hChart.control hr hs J U' hU⟩
  refine ⟨hRaw,fun z => ?_⟩
  rw [stationSlots_mix]
  simpa only [stationArrayMixCoefficients_sq] using hRaw (stationArrayMixCoefficients S.slots.layout z)

end QG.Scalar.Measurements.Stations
