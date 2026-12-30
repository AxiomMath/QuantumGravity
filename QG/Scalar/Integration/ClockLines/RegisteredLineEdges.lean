import QG.Scalar.Integration.ClockLines.RegisteredLinePaidLaunch
import QG.Scalar.Integration.ClockLines.RegisteredLineUniversalCaps
import QG.Scalar.Integration.ClockLines.RegisteredLineHeadroom

/-! The energy, count and removal windows are fixed on the paid
schedule before choosing a solution of the fitted equations. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Witness Fields QG.Scalar.Geometry
open Canonical.BH (FittedPath native)
open Canonical.ClockMargins (referencePath)
open NativeFractionFit (launchCentres)
open PhysicalEnergyWindow
open NativeCoherentPlane (dirPrice)
open private plane from QG.Scalar.Geometry.CalibrationNative.NativeCoherentPlane
open private normAmp_add_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.AmplitudeEvolution

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
  {extra : StageSchedule A → ScheduleInputs}
  {D : RegisteredClockStarts a A extra} {N : ℕ}

theorem LineLaunch.ordinary (L : LineLaunch D N) (P : FittedPath (D.schedule N) a)
    (hP : P.symbols.energy = nativeCollarFittedEnergy L.V.stage L.F) :
    let s := D.schedule N
    ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath a i t)) + 1 := by
  intro s i
  filter_upwards [L.mismatch P hP i, P.follows i, eventually_ge_atTop (1 : ℝ)] with R h hf hR t ht
  let y := toAmp units (P.z i R t)
  let z := toAmp units (referencePath a i t)
  have hz : Amplitude z := ((a.ref i).evolution.lift _).2.2.1
  have err : normAmp (y - z) ≤ 1 := by
    have he := (h t ht).1
    rw [toAmp_sub_eq] at he
    exact he.trans (inv_le_one_of_one_le₀ hR)
  have bound := normAmp_add_le hz (amplitude_sub (hf t ht).2.1 hz)
  have eq : z + (y - z) = y := by rw [add_comm, sub_add_cancel]
  rw [eq] at bound
  exact bound.trans (add_le_add le_rfl err)

/-- A single occupation budget for the label collar and the three
physical plateaux. The two spare units apply also to the physical
mean of the displaced vector. -/
structure LineEdges (L : LineLaunch D N) (c : Constants) where
  b : ℝ
  M : ℕ → ℝ
  K : ℕ → ℝ
  mean : ℕ → ℝ
  narrow : Plateau
  wide : Plateau
  counts : Plateau
  lower : 0 < b
  nonneg : ∀ j, 0 ≤ M j
  countNonneg : ∀ j, 0 ≤ K j
  energy : subpower atTop r (fun j => M j + 1) 0
  count : subpower atTop r (fun j => K j + 1) 0
  meanNonneg : ∀ j, 0 ≤ mean j
  meanSlow : subpower atTop r (fun j => mean j + 2) 0
  grow : Tendsto narrow.edge atTop atTop ∧ Tendsto wide.edge atTop atTop ∧
    Tendsto counts.edge atTop atTop
  edges : ∀ j, M j + 2 ≤ narrow.edge j ∧ mean j + 2 ≤ narrow.edge j ∧
    wide.edge j = 2 * narrow.edge j ∧ K j + 2 ≤ counts.edge j
  caps : let s := D.schedule N
    ∀ P : FittedPath s a, P.symbols.energy = nativeCollarFittedEnergy L.V.stage L.F →
      ∀ᶠ R : ℝ in atTop, ∀ y ∈ launchCentres P R,
        Amplitude y ∧ Amplitude (toAmp units y) ∧ b ≤ e₀ y ∧
          ∀ j ≥ s.floor, (active R j ∨ s.χ j (R * e₀ y) ≠ 0) →
            R / r j * e₀ y ≤ M j ∧ (R / r j)^2 * normAmp (toAmp units y)^2 ≤ K j
  room : let s := D.schedule N
    let x := (elementaryInputs c).witness
    ∀ P : FittedPath s a, P.symbols.energy = nativeCollarFittedEnergy L.V.stage L.F →
      (∀ᶠ R : ℝ in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
        let f := r j • dilate (length c (r j)) (native R j y)
        Amplitude f ∧ additiveCentreMean (activeWeight c s j) f ≤ mean j ∧
          R / r j * e₀ y ≤ narrow.edge j - 2 ∧ Amplitude (toAmp units y) ∧
          (R / r j)^2 * normAmp (toAmp units y)^2 ≤ counts.edge j - 2) ∧
      ∀ {g : Guard.Cut x s J} (W : Canonical.BH.Windows g), W.energy = narrow →
        ∀ᶠ R : ℝ in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
          ∀ {n : ℕ} {d : Fin n → Amp}, (∀ i, Amplitude (d i)) →
          ∀ z : Fin n → ℂ, dirPrice d * ‖z‖ ≤ 1/4 →
          let f := r j • dilate (length c (r j)) (native R j y)
          let E := W.activeEnergy j
          let u := x.F.D (plane f d z) x.F.o
          let T := W.energy.window E j 1
          (∀ cap ∈ ({narrow.edge j, wide.edge j - 2 * activeWeightBound s j,
            2 * wide.edge j - activeWeightBound s j} : Set ℝ),
            ‖E.P (Ioi cap) u‖ ≤ Real.exp (-(r j) / 2)) ∧
          ‖u - T u‖ ≤ Real.exp (-(r j) / 2) ∧
          ∀ K : Op x.H, ‖ev u (T * K * T) - ev u K‖ ≤ 2 * ‖K‖ * Real.exp (-(r j) / 2)

/-- The order-ten row accommodates every fitted path with the installed
energy. Only the tail at which the estimates apply depends on the path. -/
theorem LineLaunch.windows (L : LineLaunch D N) (c : Constants) : Nonempty (LineEdges L c) := by
  obtain ⟨b, M, K, hb, hM, hK, slowM, slowK, caps⟩ := lineUniversal_caps (D.reference N 10)
  obtain ⟨E, narrow, wide, counts, hE, slowE, hn, hw, hc, edges, room⟩ :=
    exists_lineUniversalRoom c D N M K hM hK slowM slowK
  refine ⟨⟨b, M, K, E, narrow, wide, counts, hb, hM, hK, slowM, slowK, hE, slowE,
    ⟨hn, hw, hc⟩, edges, fun P hP => caps P (L.ordinary P hP), ?_⟩⟩
  intro s _ P hP
  apply room P
  have late := eventually_active_stage_of_eventually
    ((eventually_ge_atTop s.floor).mono fun _ hj _ _ => hj)
  filter_upwards [caps P (L.ordinary P hP), late] with R h live y hy
  obtain ⟨_, ha, _, atRow⟩ := h y hy
  exact ⟨ha, fun j hj => atRow j (live j hj) (Or.inl hj)⟩

end QG.Scalar.Integration.RegisteredClockBlocks
