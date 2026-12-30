import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalEnergy
import QG.Scalar.Dynamics.Radiation.Profiles.BroadCubic

/-! The compressed raw Newton series and cancellation of agreeing tails. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand)
open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

/-- On a band-three finite-count input the raw row is its exact
dated-shell series at energy ceiling `2*d`. -/
theorem broad_raw_series (Y : NewtonRows Z visible Ec δ a) :
    ∀ᶠ d : ℝ in atTop, ∀ (t b : Bool) (j n : ℕ) (v : completedHilbert.E),
      finiteCount (base c) n v → (base c).F.energy.P (newtonColourBand d 3) v = v →
      HasSum (fun i => if newtonRawKeep Z.window.d b j i then
        (let M := if t then Y.mask j i else 1
         (M * Z.window.datedShell completedSectors (Y.U (2*d)) i * M) v) else 0)
        (Y.A t b n j v) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), newton_global_energy Z.window] with d hd hCompress
  intro t b j n v hv hEnergy
  let B (i : ℕ) : Op completedHilbert := if t then Y.mask j i else 1
  let keep := newtonRawKeep Z.window.d b j
  have hData : NewtonColourAt Z.window Y.U B keep (fun m => Y.A t b m j) ∧
      ∀ i, NewtonColourMask c (B i) := by
    cases t
    · exact ⟨Y.unmasked b j, fun _ => NewtonColourMask.one c⟩
    · exact ⟨Y.masked b j, Y.masks j⟩
  let P : Op completedHilbert := (base c).F.energy.P (Iic (2*d))
  let cut : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  have hCut : cut v = v := hv
  have hClip : (P * Y.A t b n j * P) v = Y.A t b n j v :=
    (hCompress hData.2 hData.1 n v hv hEnergy).2.2
  have hWindow := hData.1.window (2*d) (mul_nonneg (by norm_num) hd) n
  unfold NewtonColourWindowSum at hWindow
  have hApplied := (ContinuousLinearMap.apply ℂ completedHilbert.E v).hasSum hWindow
  change HasSum _ ((P * Y.A t b n j * P) v) at hApplied
  rw [hClip] at hApplied
  refine hApplied.congr_fun fun i => ?_
  let S := Z.window.datedShell completedSectors (Y.U (2*d)) i
  change (if keep i then (B i * S * B i) v else 0) =
    (if keep i then B i * S * B i * cut else 0) v
  by_cases hi : keep i
  · simp only [ite_eq_left hi, mul_apply_eq_comp, hCut]
  · simp only [ite_eq_right hi, zero_apply]

/-- When both raw rows retain the same terms above a radius and their
masks agree there on the input column, their difference is a finite sum. -/
theorem broad_raw_prefix (Y : NewtonRows Z visible Ec δ a) :
    ∀ᶠ d : ℝ in atTop, ∀ (t b : Bool) (j k n : ℕ) (v : completedHilbert.E),
      finiteCount (base c) n v → (base c).F.energy.P (newtonColourBand d 3) v = v →
      ∀ s : ℝ, r j^(2/3 : ℝ) ≤ s → r k^(2/3 : ℝ) ≤ s →
      (t = true → ∀ i, s < r (Z.window.d+i) →
        let S := Z.window.datedShell completedSectors (Y.U (2*d)) i
        (Y.mask j i * S * Y.mask j i) v = (Y.mask k i * S * Y.mask k i) v) →
      ∃ I J : Finset ℕ, (∀ i ∈ I, r (Z.window.d+i) ≤ s) ∧
        (∀ i ∈ J, r (Z.window.d+i) ≤ s) ∧
        Y.A t b n j v - Y.A t b n k v =
          broadNewtonSum Y (2*d) j t I v - broadNewtonSum Y (2*d) k t J v := by
  filter_upwards [broad_raw_series Y] with d hSeries
  intro t b j k n v hv hEnergy s hj hk hAgree
  let keep (ℓ i : ℕ) := newtonRawKeep Z.window.d b ℓ i
  let T (ℓ i : ℕ) : completedHilbert.E :=
    let M := if t then Y.mask ℓ i else 1
    (M * Z.window.datedShell completedSectors (Y.U (2*d)) i * M) v
  let f (ℓ i : ℕ) := if keep ℓ i then T ℓ i else 0
  obtain ⟨m, hm⟩ := eventually_atTop.mp (radialDyad_tendsto.eventually_gt_atTop s)
  let F := (Finset.range m).filter (fun i => r (Z.window.d+i) ≤ s)
  have hF (i : ℕ) : i ∈ F ↔ r (Z.window.d+i) ≤ s := by
    change i ∈ (Finset.range m).filter _ ↔ _
    rw [Finset.mem_filter, Finset.mem_range]
    exact and_iff_right_of_imp fun hi =>
      lt_of_not_ge fun hmi => hi.not_gt (hm (Z.window.d+i) (by omega))
  have hZero (i : ℕ) (hi : i ∉ F) : f j i - f k i = 0 := by
    have hRadius : s < r (Z.window.d+i) := lt_of_not_ge fun hs => hi ((hF i).mpr hs)
    have hKeep : keep j i ↔ keep k i :=
      ⟨fun h => ⟨h.1, hk.trans hRadius.le⟩, fun h => ⟨h.1, hj.trans hRadius.le⟩⟩
    have hTerm : T j i = T k i := by
      cases t
      · rfl
      · exact hAgree rfl i hRadius
    simp only [f, hKeep, hTerm, sub_self]
  have hSum (ℓ : ℕ) : HasSum (f ℓ) (Y.A t b n ℓ v) := hSeries t b ℓ n v hv hEnergy
  have hFinite : Y.A t b n j v - Y.A t b n k v = ∑ i ∈ F, (f j i - f k i) :=
    ((hSum j).sub (hSum k)).unique (hasSum_sum_of_ne_finset_zero hZero)
  let I (ℓ : ℕ) := F.filter (keep ℓ)
  have hRadius (ℓ i : ℕ) (hi : i ∈ I ℓ) : r (Z.window.d+i) ≤ s :=
    (hF i).mp (Finset.mem_filter.mp hi).1
  have hPrefix (ℓ : ℕ) : ∑ i ∈ F, f ℓ i = broadNewtonSum Y (2*d) ℓ t (I ℓ) v := by
    simp only [broadNewtonSum, sum_apply, I, Finset.sum_filter, f, T]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : keep ℓ i
    · simp only [ite_eq_left hi]
    · simp only [ite_eq_right hi, zero_apply]
  exact ⟨I j, I k, hRadius j, hRadius k, by
    rw [hFinite, Finset.sum_sub_distrib, hPrefix j, hPrefix k]⟩

end QG.Scalar.Dynamics.Radiation
