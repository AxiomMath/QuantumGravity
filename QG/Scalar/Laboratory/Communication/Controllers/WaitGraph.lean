import QG.Scalar.Laboratory.Communication.Controllers.WaitIncrement
import QG.Scalar.Laboratory.Communication.Controllers.UnitTails
import QG.Scalar.Laboratory.Communication.Controllers.UniformDial
import QG.Scalar.Scattering.Delay.DelayGraphLimits
import QG.Scalar.Laboratory.Dials.LabLowWaitComparison

/-! All-order prices at the original scale. A signed wait only adds a
band-limited increment. There is no restriction on the incoming energy. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson Recognition Spectral
open private bandSymbol_bound power_graph_of_projection from QG.Scalar.Scattering.Delay.DelayGraphLimits

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} {x : Realized c} {S : Sectors x.H}
  {w : Field x} {ι : Type} {A : OscFrame w ι} {j m N : ℕ} {ε D : ℝ}

private theorem joint_band_of_cuts (hF : x.F = S.fock c.hbar)
    {v : x.H.E} (hD : x.F.energy.P (Iic D) v = v) (hN : finiteCount x N v) :
    (S.jointEnergy c.hbar 1).P (Icc 0 (D + N)) v = v := by
  have hE := (QG.Scalar.Laboratory.labEnergyCutoff_iff_wave x D v).mp hD
  have hCount := (Scattering.finiteCount_iff N v).mp hN
  rw [hF] at hE hCount
  apply S.ext
  intro n
  have hCount' : ∀ᵐ k ∂volume, N < n → S.wave n v k = 0 := by
    by_cases hn : N < n
    · exact (hCount n hn).mono fun _ hk _ => hk
    · exact ae_of_all _ fun _ h => (hn h).elim
  filter_upwards [(shellEnergy c.hbar 1).spectral_event S (Icc 0 (D + N))
    measurableSet_Icc n v, hE n, hCount'] with k h hE' hN'
  refine h.trans ?_
  by_cases hz : S.wave n v k = 0
  · simp [hz]
  have le : (freeTotal c.hbar k).1 ≤ D := le_of_not_gt fun h => hz (hE' h)
  have hpos : 0 ≤ (freeTotal c.hbar k).1 := by
    rw [freeTotal_time]
    exact Finset.sum_nonneg fun i _ => mul_nonneg c.quantum.le (norm_nonneg _)
  by_cases hn : n ≤ N
  · rw [ite_eq_left]
    simp only [shellEnergy_value, mul_one, mem_Icc]
    exact ⟨add_nonneg hpos (Nat.cast_nonneg _), add_le_add le (Nat.cast_le.mpr hn)⟩
  · exact False.elim (hz (hN' (lt_of_not_ge hn)))

private theorem unit_band_price (hF : x.F = S.fock c.hbar) (hd : 0 ≤ D)
    {L : ℝ} (hL : 0 < L) {v : x.H.E}
    (hD : x.F.energy.P (Iic (D / L)) v = v) (hN : finiteCount x N v) (m : ℕ) :
    (S.jointEnergy c.hbar 1).graphBound m ((S.scaling L).symm v)
      ((1 + (D + N)) ^ m * ‖v‖) := by
  let u := (S.scaling L).symm v
  have hu : S.scaling L u = v := LinearIsometryEquiv.apply_symm_apply _ _
  have hD' : x.F.energy.P (Iic D) u = u := by
    apply (S.scaling L).injective
    rw [← ScaledStockCap.energyCutoff_scaling S hF hL, hu, hD]
  have hN' : finiteCount x N u := by
    have ht : x.F.number.P (Iic (N : ℝ)) (S.scaling L u) =
        S.scaling L (x.F.number.P (Iic (N : ℝ)) u) := by
      rw [hF]
      exact QG.Scalar.Integration.fock_number_scaling _ hL measurableSet_Iic u
    apply (S.scaling L).injective
    rw [← ht, hu]
    exact hN
  let E := S.jointEnergy c.hbar 1
  have hP := joint_band_of_cuts hF hD' hN'
  have hB (e : ℝ) (he : e ∈ Icc 0 (D + N)) :
      ‖(((1 + e)^(m : ℝ) : ℝ) : ℂ)‖ ≤ (1 + (D + N)) ^ m := by
    simpa only [max_eq_left (Nat.cast_nonneg m : (0 : ℝ) ≤ m), Real.rpow_natCast]
      using bandSymbol_bound (p := m) he
  obtain ⟨W, hW, h⟩ := power_graph_of_projection E measurableSet_Icc (by positivity) hB
  refine ⟨W u, ?_, (W.le_opNorm u).trans ?_⟩
  · have hg := h u
    rw [hP] at hg
    exact hg
  · dsimp only [u]
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right hW (norm_nonneg _)

theorem lowWait_unitGraph (U : Canonical.Timing.StockBand A j ε)
    (hF : x.F = S.fock c.hbar) (hd : 0 ≤ D)
    (hD : ∀ v, x.F.energy.P (Iic (D / physicalS j)) (U.d v) = U.d v)
    (hN : ∀ v, finiteCount x N (U.d v))
    (X : Forty) (a : ℝ) {v : x.H.E} {g : ℝ}
    (hg : (S.jointEnergy c.hbar 1).graphBound m ((S.scaling (physicalS j)).symm v) g) :
    (S.jointEnergy c.hbar 1).graphBound m
      ((S.scaling (physicalS j)).symm (Canonical.Timing.lowWait U X a v))
        ((1 + 2 * (1 + (D + N)) ^ m) * g) := by
  have hL : 0 < physicalS j := by unfold physicalS; positivity
  obtain ⟨hD', hN'⟩ := lowWait_increment_cuts U hD hN X a v
  obtain ⟨u, hu, hCap⟩ := unit_band_price hF hd hL hD' hN' m
  obtain ⟨z, hz, hPrice⟩ := hg
  have hNorm := (powerExpansive (S.joint_nonnegative c.quantum zero_le_one)
    (Nat.cast_nonneg m) hz).trans hPrice
  rw [LinearIsometryEquiv.norm_map] at hNorm
  let T := (S.jointEnergy c.hbar 1).power m
  let V := (S.scaling (physicalS j)).symm
  let w := Canonical.Timing.lowWait U X a v
  have hGraph : Graph T (V (w - v) + V v) (u + z) :=
    graphMem.mpr (T.graph.add_mem (graphMem.mp hu) (graphMem.mp hz))
  rw [← map_add, sub_add_cancel] at hGraph
  refine ⟨u + z, hGraph, (norm_add_le u z).trans ((add_le_add hCap hPrice).trans ?_)⟩
  have hSub := norm_sub_le (Canonical.Timing.lowWait U X a v) v
  rw [QG.Scalar.Laboratory.labLowWait_norm] at hSub
  calc
    _ ≤ (1 + (D + N)) ^ m * (g + g) + g := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (hSub.trans (add_le_add hNorm hNorm)) (by positivity)) _
    _ = _ := by ring

end QG.Scalar.Measurements.Laboratory
