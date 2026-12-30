import QG.Scalar.Integration.SlowRows.RegisteredSlowPartition
import QG.Scalar.Integration.SlowRows.RegisteredSlowShift
import QG.Scalar.Integration.SlowRows.RegisteredSlowWeight
import QG.Scalar.Integration.Placement.RegisteredOccupiedRegion

/-! Pass from the order-zero annular estimate of `sp:I:qu:occupied` to a summable bound on
every total count. The finite overlap costs seven independently of the maximum block and of
all spectator legs. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Canonical.RadialDelay (legEnergy)
open Canonical.CellRegion (legEnergy_measurable)
open Scattering.RadialRegistration (base)
open private radialDyad_pos radialDyad_one_le from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- The count cut in the enlarged annulus at the shell radius. -/
def slowAnnularCount (c : Constants) (lo hi : ℝ) (k : ℕ) : Spectrum completedHilbert :=
  let V := legEnergy c ⁻¹' Icc (lo / (r k * Real.sqrt (Real.log (r k)))) (hi / r k)
  (relativeEntry_countBandNumber V (legEnergy_measurable c measurableSet_Icc)).spectral
    completedSectors

/-- The cap, count shifts and individual annular prices of the single
averaged kernel. At zero annular occupation the right side is zero. -/
structure SlowPrice (k : ℕ) (N : Spectrum completedHilbert)
    (K : Op completedHilbert) (C : ℝ) (p : ℕ) : Prop where
  cap : K * N.P (Iic (r k ^ 2 * Real.exp (-2 * Real.sqrt (Real.log (r k))))) = K
  shift : ∀ m : ℕ, ∀ v, N.P {(m : ℝ)} v = v →
    N.P (Icc ((m : ℝ) - 3) (m + 3)) (K v) = K v
  price : ∀ m : ℕ, (m : ℝ) ≤ r k ^ 2 * Real.exp (-2 * Real.sqrt (Real.log (r k))) →
    ∀ v, N.P {(m : ℝ)} v = v →
      ‖K v‖ ≤ C * (1 + Real.log (r k)) ^ p *
        ((r k)⁻¹ * ((m : ℝ) ^ (3/2 : ℝ) + r k ^ (1/512 : ℝ) * m)) * ‖v‖

theorem slowWeight_nonneg (p k : ℕ) : 0 ≤ slowWeight p k := by
  have h := Real.log_nonneg (radialDyad_one_le k)
  have hr := radialDyad_pos k
  unfold slowWeight
  positivity

/-- After the cap the bound is uniform in the tested annular counts. -/
private theorem SlowPrice.slice {k p n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {N : Spectrum completedHilbert} {K : Op completedHilbert} (h : SlowPrice k N K C p)
    {m : ℕ} (hm : m ≤ n) {v : completedHilbert.E} (hv : N.P {(m : ℝ)} v = v) :
    ‖K v‖ ≤ C * slowWeight p k * n * ‖v‖ := by
  let cap := r k ^ 2 * Real.exp (-2 * Real.sqrt (Real.log (r k)))
  have hw := slowWeight_nonneg p k
  by_cases hCap : (m : ℝ) ≤ cap
  · have ha := slowWeight_count_bound k (by positivity) hCap
    have hlog := Real.log_nonneg (radialDyad_one_le k)
    refine (h.price m hCap v hv).trans ?_
    calc
      _ ≤ C * (1 + Real.log (r k)) ^ p *
          ((Real.exp (-Real.sqrt (Real.log (r k))) + r k ^ (-1 + 1/512 : ℝ)) * m) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) (norm_nonneg _)
      _ = C * slowWeight p k * m * ‖v‖ := by simp only [slowWeight, mul_assoc]
      _ ≤ _ := by gcongr
  · have hEmpty : Iic cap ∩ {(m : ℝ)} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨hx, rfl⟩
      exact hCap hx
    have hZero : N.P (Iic cap) v = 0 := by
      rw [← hv, ← mul_apply_eq_comp, ← N.inter _ _ measurableSet_Iic (measurableSet_singleton _),
        hEmpty]
      exact (lawZero N MeasurableSet.empty v).mp measure_empty
    have hz : K v = 0 := by
      rw [← h.cap, mul_apply_eq_comp, hZero, map_zero]
    rw [hz, norm_zero]
    positivity

/-- All spectator occupations are included in the tested total count. -/
theorem SlowPrice.bound {c : Constants} {lo hi C : ℝ} {k p n : ℕ}
    {K : Op completedHilbert} (hC : 0 ≤ C)
    (h : SlowPrice k (slowAnnularCount c lo hi k) K C p)
    {x : completedHilbert.E} (hx : finiteCount (base c) n x) :
    ‖K x‖ ≤ 7 * (C * slowWeight p k * n) * ‖x‖ := by
  let N := slowAnnularCount c lo hi k
  have ht (m : ℕ) : N.P {(m : ℝ)} (N.P {(m : ℝ)} x) = N.P {(m : ℝ)} x := by
    rw [← mul_apply_eq_comp, ← N.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _),
      inter_self]
  have hw := slowWeight_nonneg p k
  apply slow_shift_bound N K _ (by positivity)
  · exact fun m hm => h.slice hC hm (ht m)
  · exact fun m _ => h.shift m _ (ht m)
  · exact slow_annular_partition (legEnergy_measurable c
      (measurableSet_Icc (a := lo / (r k * Real.sqrt (Real.log (r k)))) (b := hi / r k))) hx

end QG.Scalar.Integration.RegisteredSplitting
