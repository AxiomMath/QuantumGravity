import QG.Scalar.Fields.Newton.Profiles.NewtonColourMask
import QG.Scalar.Scattering.PairComparison.PairCompression

/-! The count-independent price of excluding a carrier on an energy window. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

/-- If the removed part of the energy window lies in count (k), the
change from the two-sided carrier cutoff has a bound independent of the
input count. -/
theorem newton_colour_carrier_price (c : Constants) (D : ℝ) (P : Op completedHilbert)
    (hP : NewtonColourMask c P) (k : ℕ) (A : ℕ → Op completedHilbert)
    (hSym : ∀ n m (u v : completedHilbert.E), finiteCount (base c) n u → finiteCount (base c) m v →
      ⟪A n u, v⟫_ℂ = ⟪u, A m v⟫_ℂ)
    (hStep : ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      finiteCount (base c) (n + 1) (A n v) ∧ ‖A n v‖ ≤ 1 * ((n : ℝ) + 1) * ‖v‖) :
    let Q : Op completedHilbert := (base c).F.energy.P (Iic D)
    (∀ v : completedHilbert.E, finiteCount (base c) k ((1 - P : Op completedHilbert) (Q v))) →
    ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      ‖(P * (Q * A n * Q) * P - Q * A n * Q) v‖ ≤ (4 * ((k : ℝ) + 1)) * ‖v‖ := by
  intro Q hLow n v hv
  let R : Op completedHilbert := 1 - P
  let z := (P * (Q * A n * Q) * P - Q * A n * Q) v
  let b := 2 * ((k : ℝ) + 1)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hQContract (u : completedHilbert.E) : ‖Q u‖ ≤ ‖u‖ :=
    (fromSpectral (base c).F.energy).toEvents.contract measurableSet_Iic u
  have hPQContract (u : completedHilbert.E) : ‖P (Q u)‖ ≤ ‖u‖ :=
    (hP.contract (Q u)).trans (hQContract u)
  have hRQContract (u : completedHilbert.E) : ‖R (Q u)‖ ≤ 2 * ‖u‖ := by
    change ‖Q u - P (Q u)‖ ≤ 2 * ‖u‖
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hQContract u) (hPQContract u))
  have hSub {m : ℕ} {u w : completedHilbert.E}
      (hu : finiteCount (base c) m u) (hw : finiteCount (base c) m w) :
      finiteCount (base c) m (u - w) := by
    let N : Op completedHilbert := (base c).F.number.P (Iic (m : ℝ))
    have hu' : N u = u := hu
    have hw' : N w = w := hw
    change N (u - w) = u - w
    rw [map_sub, hu', hw']
  have hQCount {m : ℕ} {u : completedHilbert.E} (hu : finiteCount (base c) m u) :
      finiteCount (base c) m (Q u) := by
    let N : Op completedHilbert := (base c).F.number.P (Iic (m : ℝ))
    have h : Commute N Q := number_energy_commute (base c) m D
    change N (Q u) = Q u
    exact (congrArg (fun L : Op completedHilbert => L u) h.eq).trans (congrArg Q hu)
  have hQV := hQCount hv
  have hPQV := hP.count hQV
  have hRQV : finiteCount (base c) n (R (Q v)) := hSub hQV hPQV
  have hZCount : finiteCount (base c) (n + 1) z := by
    change finiteCount (base c) (n + 1)
      (P (Q (A n (Q (P v)))) - Q (A n (Q v)))
    exact hSub (hP.count (hQCount (hStep n _ (hQCount (hP.count hv))).1))
      (hQCount (hStep n _ hQV).1)
  have hA (u : completedHilbert.E) : ‖A k (R (Q u))‖ ≤ b * ‖u‖ := by
    calc
      _ ≤ 1 * ((k : ℝ) + 1) * ‖R (Q u)‖ := (hStep k _ (hLow u)).2
      _ ≤ 1 * ((k : ℝ) + 1) * (2 * ‖u‖) :=
        mul_le_mul_of_nonneg_left (hRQContract u) (by positivity)
      _ = _ := by dsimp only [b]; ring
  have hQAdj : Q.adjoint = Q := ((base c).F.energy.symm _ measurableSet_Iic).adjoint_eq
  have hMoveQ (u w : completedHilbert.E) : ⟪u, Q w⟫_ℂ = ⟪Q u, w⟫_ℂ := by
    simpa only [hQAdj] using (Q.adjoint_inner_left w u).symm
  have hMoveP (u w : completedHilbert.E) : ⟪u, P w⟫_ℂ = ⟪P u, w⟫_ℂ := by
    simpa only [hP.self.adjoint_eq] using (P.adjoint_inner_left w u).symm
  have hComm (u : completedHilbert.E) : Q (P u) = P (Q u) :=
    congrArg (fun L : Op completedHilbert => L u) (hP.energy (measurableSet_Iic (a := D))).eq.symm
  have hSplit (u : completedHilbert.E) : ⟪u, z⟫_ℂ =
      -(⟪R (Q u), A n (P (Q v))⟫_ℂ + ⟪Q u, A n (R (Q v))⟫_ℂ) := by
    change ⟪u, P (Q (A n (Q (P v)))) - Q (A n (Q v))⟫_ℂ = _
    rw [inner_sub_right, hMoveP, hMoveQ, hMoveQ, hComm u, hComm v]
    simp only [R, sub_apply, one_apply_eq_self, map_sub, inner_sub_left, inner_sub_right]
    abel
  have hTest (m : ℕ) (u : completedHilbert.E) (hu : finiteCount (base c) m u) :
      ‖⟪u, z⟫_ℂ‖ ≤ (4 * ((k : ℝ) + 1)) * ‖v‖ * ‖u‖ := by
    have hQU := hQCount hu
    have hFirst : ‖⟪R (Q u), A n (P (Q v))⟫_ℂ‖ ≤ b * ‖u‖ * ‖v‖ := by
      rw [← hSym k n (R (Q u)) (P (Q v)) (hLow u) hPQV]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hA u) (hPQContract v) (norm_nonneg _) (mul_nonneg hb (norm_nonneg _)))
    have hSecond : ‖⟪Q u, A n (R (Q v))⟫_ℂ‖ ≤ ‖u‖ * (b * ‖v‖) := by
      rw [← hSym m n (Q u) (R (Q v)) hQU hRQV, hSym m k (Q u) (R (Q v)) hQU (hLow v)]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hQContract u) (hA v) (norm_nonneg _) (norm_nonneg _))
    rw [hSplit, norm_neg]
    calc
      _ ≤ ‖⟪R (Q u), A n (P (Q v))⟫_ℂ‖ + ‖⟪Q u, A n (R (Q v))⟫_ℂ‖ := norm_add_le _ _
      _ ≤ b * ‖u‖ * ‖v‖ + ‖u‖ * (b * ‖v‖) := add_le_add hFirst hSecond
      _ = _ := by dsimp only [b]; ring
  change ‖z‖ ≤ _
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    positivity
  · have h := hTest (n + 1) z hZCount
    rw [inner_self_eq_norm_sq_to_K] at h
    have hSq : ‖z‖ ^ 2 ≤ (4 * ((k : ℝ) + 1)) * ‖v‖ * ‖z‖ := by simpa using h
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using hSq)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))

end QG.Scalar.Fields
