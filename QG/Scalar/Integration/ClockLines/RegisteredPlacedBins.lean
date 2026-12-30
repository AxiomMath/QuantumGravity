import QG.Scalar.Integration.Placement.RegisteredClockBlocks
import QG.Scalar.Integration.Placement.RegisteredShiftGrowth
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

/-! Volume I · Clock bins. A whole binned high block has physical energy between one
quarter and four times the dyad. Taking both tails only after this comparison gives the
placed band of every original moving head. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel
open ScalarModel.BH Recognition Witness Boson QG.Approximation
open Canonical.ClockEntry (Bins)
open QG.Scalar.Binding.MovingShiftGraph (HeadBand kineticBand)
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}
    (d : Canonical.BH.HighClock x f J)

/-- The active instance of the bin identity, on every clock slot.
Only the lower cutoff relative to the chosen first dyad is needed. -/
def ActiveBins (G : Bins) : Prop :=
  (G.first : ℝ) ≤ r d.s.floor / 3 ∧
    ∀ j ≥ d.s.floor, ∀ k u, d.put j ((d.block j).P (G.interval k) u) =
      x.F.energy.P ((fun e => e / c.mass) ⁻¹' G.interval k) (d.put j u)

theorem active_energy {G : Bins} (h : ActiveBins d G)
    (hfloor : 12 ≤ r d.s.floor) {j : ℕ} (hj : d.s.floor ≤ j) (u : (d.H j).E) :
    x.F.energy.P (kineticBand c (1/4) 4 (r j)) (d.put j u) = d.put j u := by
  obtain ⟨Q, hQ⟩ := d.clock j hj
  obtain ⟨_, _, _, _, hblock⟩ := hQ
  have hr : r d.s.floor ≤ r j := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
  have hm : 0 < c.mass := mass_pos
  let B := d.block j
  let S := Icc (r j / 3) (3 * r j)
  have hS : B.P S = 1 := hblock
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hBin_meas (k : ℕ) : MeasurableSet (G.interval k) := measurableSet_Ico
  have hBand_meas : MeasurableSet (kineticBand c (1/4) 4 (r j)) := measurableSet_Icc
  have hlow : B.P (Ici (G.first : ℝ)) u = u :=
    CutGrowth.widen hS_meas measurableSet_Ici
      (fun _ he => (h.1.trans (div_le_div_of_nonneg_right hr (by norm_num))).trans he.1)
      (show B.P S u = u by rw [hS, one_apply_eq_self])
  have hs := B.add G.interval hBin_meas G.apart u
  rw [show (⋃ k, G.interval k) = Ici (G.first : ℝ) from G.exhaust, hlow] at hs
  refine CutGrowth.fixed_sum (hs.mapL (d.put j).toContinuousLinearMap) ?_
  intro k
  change x.F.energy.P _ (d.put j (B.P (G.interval k) u)) = d.put j (B.P (G.interval k) u)
  by_cases hhit : (G.interval k ∩ S).Nonempty
  · obtain ⟨z, hzk, hzs⟩ := hhit
    let I := (fun e => e / c.mass) ⁻¹' G.interval k
    have hI : MeasurableSet I := (hBin_meas k).preimage (measurable_id.div_const _)
    have he : x.F.energy.P I * x.F.energy.P I = x.F.energy.P I := by
      rw [← x.F.energy.inter I I hI hI, inter_self]
    rw [show d.put j (B.P (G.interval k) u) = x.F.energy.P I (d.put j u) from h.2 j hj k u]
    refine CutGrowth.widen hI hBand_meas ?_ (DFunLike.congr_fun he _)
    intro e he
    obtain ⟨hl, _, hu, _⟩ := G.width k
    have h₁ : r j / 4 ≤ e / c.mass := by
      linarith only [he.1, hzk.2, hzs.1, hl, hu, hfloor.trans hr]
    have h₂ : e / c.mass ≤ 4 * r j := by
      linarith only [he.2, hzk.1, hzs.2, hl, hu, hfloor.trans hr]
    exact ⟨by linarith only [(le_div_iff₀ hm).mp h₁],
      by linarith only [(div_le_iff₀ hm).mp h₂]⟩
  · have hz : B.P (G.interval k) u = 0 := by
      calc
        _ = (B.P (G.interval k) * B.P S) u := by rw [hS, mul_one]
        _ = B.P ∅ u := by
          rw [← B.inter _ _ (hBin_meas k) hS_meas,
            Set.not_nonempty_iff_eq_empty.mp hhit]
        _ = 0 := (lawZero B MeasurableSet.empty u).mp measure_empty
    rw [hz, map_zero, map_zero]

variable {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (D : Canonical.BH.HighClock (finalCut F p o) (registeredFactors F p o) J)

local notation "X₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

/-- The actual projection is defined before installation using the
elementary carrier. The bin test is on the original high clock. -/
def placedBand {G : Bins} (h : ActiveBins D G) (hfloor : 12 ≤ r D.s.floor)
    {Q : ℕ → Op completedHilbert} (hQ : Q = (ofClock F p o D).Q F.placement.map) :
    HeadBand X₀ (fun j v => F.placement.map (Q j v)) r where
  lower := 1/4
  upper := 4
  lower_pos := by norm_num
  lower_le_upper := by norm_num
  fixes j v := by
    rw [hQ]
    let Z := ofClock F p o D
    let U : Unitary completedHilbert completedHilbert := F.placement.map
    let E : Op completedHilbert := (X₀).F.energy.P (kineticBand c (1/4) 4 (r j))
    apply Z.on_Q U (p := fun w => E (U w) = U w) (by rw [map_zero, map_zero]) _ v
    intro hj u
    let y : completedHilbert.E := D.put j (Z.cut j u)
    change E (U (U.symm y)) = U (U.symm y)
    rw [U.apply_symm_apply]
    exact active_energy D h hfloor hj _

end QG.Scalar.Integration.RegisteredClockBlocks
