import QG.Scalar.Integration.SlowRows.RegisteredSlowPrice
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedCompression

/-! The physical symmetry projection preserves every sharp annular price. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Recognition
open Canonical.RadialDelay (legEnergy)
open Canonical.CellRegion (legEnergy_measurable)
open private radialDyad_pos radialDyad_one_le from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private theorem slow_price_symmetry_compression (c : Constants) (lo hi : ℝ) (k : ℕ)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (T : Op completedHilbert) :
    let N := slowAnnularCount c lo hi k
    N.P A * (wickVertexDyadic_physicalSymmetry completedSectors T * N.P B) =
      wickVertexDyadic_physicalSymmetry completedSectors (N.P A * (T * N.P B)) := by
  let V := legEnergy c ⁻¹' Icc (lo / (r k * Real.sqrt (Real.log (r k)))) (hi / r k)
  let hV : MeasurableSet V := legEnergy_measurable c measurableSet_Icc
  let O := relativeEntry_countBandNumber V hV
  have hRadial (J : Set ℝ) (n : ℕ) (u v : Shell n) (h : ∀ i, ‖u i‖ = ‖v i‖) :
      O.value n u ∈ J ↔ O.value n v ∈ J := by
    simp only [O, relativeEntry_countBandNumber, V, mem_preimage, legEnergy, h]
  exact wickVertexDyadic_physicalSymmetry_compression completedSectors O O hA hB
    (hRadial A) (hRadial B) T

private theorem slow_price_symmetry_right (c : Constants) (lo hi : ℝ) (k : ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) (T : Op completedHilbert) :
    let N := slowAnnularCount c lo hi k
    wickVertexDyadic_physicalSymmetry completedSectors T * N.P B =
      wickVertexDyadic_physicalSymmetry completedSectors (T * N.P B) := by
  have h := slow_price_symmetry_compression c lo hi k (A := univ) MeasurableSet.univ hB T
  dsimp only at h
  rw [(slowAnnularCount c lo hi k).unit, one_mul, one_mul] at h
  exact h

private theorem slow_price_count_fixed (N : Spectrum completedHilbert) (m : ℕ)
    (v : completedHilbert.E) : N.P {(m : ℝ)} (N.P {(m : ℝ)} v) = N.P {(m : ℝ)} v := by
  rw [← mul_apply_eq_comp, ← N.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _),
    inter_self]

/-- Haar, parity and mate averaging preserves the cap, count shift and
price constant of the input shell. -/
theorem SlowPrice.symmetry {c : Constants} {lo hi C : ℝ} {k p : ℕ}
    {K : Op completedHilbert} (hK : SlowPrice k (slowAnnularCount c lo hi k) K C p)
    (hC : 0 ≤ C) :
    SlowPrice k (slowAnnularCount c lo hi k) (wickVertexDyadic_physicalSymmetry completedSectors K) C p := by
  let N := slowAnnularCount c lo hi k
  refine ⟨?_, ?_, ?_⟩
  · rw [slow_price_symmetry_right c lo hi k measurableSet_Iic K, hK.cap]
  · intro m v hv
    let A := Icc ((m : ℝ) - 3) (m + 3)
    let B : Set ℝ := {(m : ℝ)}
    have hBlock : N.P A * (K * N.P B) = K * N.P B :=
      ContinuousLinearMap.ext fun u => hK.shift m (N.P B u) (slow_price_count_fixed N m u)
    have hSym := slow_price_symmetry_compression c lo hi k (A := A) (B := B)
      measurableSet_Icc (measurableSet_singleton _) K
    change N.P A * (wickVertexDyadic_physicalSymmetry completedSectors K * N.P B) =
      wickVertexDyadic_physicalSymmetry completedSectors (N.P A * (K * N.P B)) at hSym
    rw [hBlock, ← slow_price_symmetry_right c lo hi k (measurableSet_singleton (m : ℝ)) K] at hSym
    have hApp := DFunLike.congr_fun hSym v
    change N.P A (wickVertexDyadic_physicalSymmetry completedSectors K (N.P B v)) =
      wickVertexDyadic_physicalSymmetry completedSectors K (N.P B v) at hApp
    rw [show N.P B v = v from hv] at hApp
    exact hApp
  · intro m hm v hv
    let Q := N.P {(m : ℝ)}
    let b := C * (1 + Real.log (r k)) ^ p *
      ((r k)⁻¹ * ((m : ℝ) ^ (3/2 : ℝ) + r k ^ (1/512 : ℝ) * m))
    have hr := radialDyad_pos k
    have hlog := Real.log_nonneg (radialDyad_one_le k)
    have hb : 0 ≤ b := by unfold b; positivity
    have hNorm : ‖K * Q‖ ≤ b := by
      apply ContinuousLinearMap.opNorm_le_bound _ hb
      intro u
      exact (hK.price m hm (Q u) (slow_price_count_fixed N m u)).trans
        (mul_le_mul_of_nonneg_left ((fromSpectral N).contract (measurableSet_singleton _) u) hb)
    calc
      _ = ‖(wickVertexDyadic_physicalSymmetry completedSectors K * Q) v‖ := by
        rw [mul_apply_eq_comp, show Q v = v from hv]
      _ ≤ ‖wickVertexDyadic_physicalSymmetry completedSectors K * Q‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖wickVertexDyadic_physicalSymmetry completedSectors (K * Q)‖ * ‖v‖ := by
        rw [show wickVertexDyadic_physicalSymmetry completedSectors K * Q =
          wickVertexDyadic_physicalSymmetry completedSectors (K * Q) from
          slow_price_symmetry_right c lo hi k (measurableSet_singleton (m : ℝ)) K]
      _ ≤ b * ‖v‖ := mul_le_mul_of_nonneg_right
        ((wickVertexDyadic_symmetryProjection_norm completedSectors _ _ _ (K * Q)).trans hNorm)
        (norm_nonneg v)

end QG.Scalar.Integration.RegisteredSplitting
