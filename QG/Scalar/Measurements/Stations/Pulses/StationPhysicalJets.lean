import QG.Scalar.Measurements.Stations.Cells.StationTraceJets
import QG.Scalar.Measurements.Stations.Pulses.StationPhysicalArray

/-! Jet lifts of the actual raw and selected affine profiles. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1150000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {b : ℝ} {N : ℕ} {k : Scale N}

theorem stationSlots_mix {H : Harmonics} {P : Prior e χ b H} (S : Slots P k) (θ : P.box)
    (a : k.Ports → Bool → ℝ) :
    (∑ i, ∑ s, a i s • S.sample θ i s) =
      ∑ i, ∑ s, stationArrayMixCoefficients S.layout a i s • S.rowSample θ i s := by
  rw [← stationArrayMix_sum S.layout (S.rowSample θ) a]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  rw [stationArrayMixMatrix_selected,S.mixed]

variable {hχ : Completion χ} {τ C y : ℝ} {u : Param} {I : Band}
  {n d : ℕ} {Z : StationCellCore} {U : Set StationCellPoint} {F₀ : StationCellBasis n}

/-- A single radial bound works before choosing a scale, a menu, a
program or any synthesis. Selected coefficients have the same squared
norm by stationArrayMixCoefficients_sq. -/
theorem SeedBox.station_jets (B : SeedBox e hχ b τ u) (hτ : 0 < τ)
    (V : ∀ θ ∈ closedBall u B.r, Canonical.Null.Inverse Barriers.modes (B.D θ) true C)
    (hI : StationCellPatch b y B.r I)
    (T : StationCellChoice (stationCellMatrix d Z.wave F₀) U c.G b u y B.r)
    (hZ : Z.Analytic U) {w : ℝ} (hw : 0 < w) :
    let P := B.prior hτ V I hI.top
    let f := fun (θ : P.box) cell s => T.placed F₀ s (stationCellCoord b θ.val cell)
    ∃ H > (0:ℝ), ∃ A : Fin (d+1) → ℕ → ℝ, (∀ j l, 0 < A j l) ∧
      ∀ {N : ℕ}, 0 < N → ∀ {k : Scale N} {m E : ℝ} (M : StationOddMenu k P.disks)
        (R : StationPhysicalArray P f m w E M) (θ : P.box),
        let X := Z.conformal c.G b θ.val
        let p := stationCellParam c.G b (θ.val,0,0)
        let L := R.slots.layout
        (∀ z : L.Ports → Bool → ℝ, ∃ F : ℕ → Profile,
          StationTraceJets I X Z p d N H A (M.modeMass L z)
            (∑ i, ∑ s, z i s • R.slots.rowSample θ i s) F) ∧
        (∀ z : k.Ports → Bool → ℝ, ∃ F : ℕ → Profile,
          StationTraceJets I X Z p d N H A (M.modeMass L (stationArrayMixCoefficients L z))
            (∑ i, ∑ s, z i s • R.slots.sample θ i s) F) := by
  intro P f
  obtain ⟨H,hH,A,hA,hJet⟩ := T.radial_jets hZ hI hw
  refine ⟨H,hH,A,hA,?_⟩
  intro N hn k m E M R θ X p L
  have hRaw (z : L.Ports → Bool → ℝ) : ∃ F : ℕ → Profile,
      StationTraceJets I X Z p d N H A (M.modeMass L z)
        (∑ i, ∑ s, z i s • R.slots.rowSample θ i s) F := by
    choose G hG ht he hi using fun j : ModeIndex =>
      hJet hn θ.val θ.property R.cell R.inside R.midpoint R.ordered R.width
        (M.radialCoeff L z j) j.degree (Nat.cast_nonneg j.degree)
    refine ⟨fun i j => G j i,fun j => ⟨hG j,?_,he j⟩,hi⟩
    intro s hs
    rw [R.raw θ]
    exact (ht j s hs).trans
      (congrFun (M.placed_components L z T F₀ θ.val R.cell j).symm s)
  refine ⟨hRaw,fun z => ?_⟩
  rw [stationSlots_mix]
  exact hRaw (stationArrayMixCoefficients L z)

/-- Every absent species has all its transverse jets zero, in
particular the low harmonics. -/
theorem StationTraceJets.odd {O : Fin 5 → Disk} {M : StationOddMenu k O} {L : Layout k}
    {v : L.Ports → Bool → ℝ} {p : StationCellPoint} {H : ℝ} {A : Fin (d+1) → ℕ → ℝ}
    {X : ℝ → ℝ} {Y : Profile} {F : ℕ → Profile}
    (h : StationTraceJets I X Z p d N H A (M.modeMass L v) Y F)
    (m : ModeIndex) (hm : m.type ≠ .odd) (j : Fin (d+1)) : F j.val m = 0 := by
  apply h.zero _ j
  simp [StationOddMenu.modeMass,StationOddMenu.radialCoeff,StationOddMenu.column,
    stationOddColumn,hm]

end QG.Scalar.Measurements.Stations
