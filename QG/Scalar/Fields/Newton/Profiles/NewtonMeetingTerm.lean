import QG.Scalar.Fields.Newton.Profiles.NewtonColourFamily
import QG.Scalar.Fields.Newton.Profiles.NewtonMeetingMask
import QG.Scalar.Fields.Newton.Profiles.NewtonMeetingShell
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourProjection
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayOmitted
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayVacuum

/-! The individual masked Newton summands agree on meeting dyads. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting
open Scattering.RadialRegistration (base)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The two cutoffs for meeting dyads give the same masked shell on the
square-gap vacuum. The output stays in the vacuum, raises the finite
count by at most one, and lies in the fourth energy band. -/
theorem newton_meeting_term {c : Constants} {N q j₀ : ℕ} {ε Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} (Z : Choice c cube q ε j₀ W)
    {U : ℝ → ℕ → Op completedHilbert} {B : ℕ → ℕ → Op completedHilbert}
    (hU : NewtonColourWindows cube (ramp c) (profile c) Z.window U)
    (masks : ∀ j i, NewtonColourMask c (B j i))
    (profiles : NewtonColourProfiles Z.window W Ec δ a B) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ d : ℝ in atTop, ∀ j j' : ℕ,
      (d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d) →
      (d/8 ≤ c.mass * r j' ∧ c.mass * r j' ≤ 8*d) →
      ∀ (b : Bool) {k : ℕ}, k % 2 = (if b then 1 else 0) →
        c.length * (6/(2:ℝ)^(k*k)) ≤ (Real.sqrt (8*d/c.mass))⁻¹ →
        (r j)^(2/3:ℝ) ≤ (2:ℝ)^(k*k) → (r j')^(2/3:ℝ) ≤ (2:ℝ)^(k*k) →
      ∀ {n : ℕ} {v : completedHilbert.E}, (n:ℝ)+1 ≤ K*d^2 → finiteCount (base c) n v →
        (base c).F.energy.P (QG.Scalar.Laboratory.newtonColourBand d 3) v = v → QG.Scalar.Laboratory.newtonLocalVacuum k v = v →
      ∀ D ≥ (0 : ℝ), ∀ i,
        let T := Z.window.datedShell completedSectors (U D) i
        let y := fun j => if newtonRawKeep Z.window.d b j i then B j i (T (B j i v)) else 0
        y j = y j' ∧ finiteCount (base c) (n+1) (y j) ∧
          (base c).F.energy.P (QG.Scalar.Laboratory.newtonColourBand d 4) (y j) = y j ∧
          QG.Scalar.Laboratory.newtonLocalVacuum k (y j) = y j := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), profiles.meeting_eq hK,
    newton_meeting_shell Z hU] with d hd meeting shell
  intro j j' hj hj' b k hk hCap hjBound hj'Bound n v hCount hv hBand hVac D hD i T y
  let E : Spectrum completedHilbert := (base c).F.energy
  have maskVac (l : ℕ) {u : completedHilbert.E} (hu : QG.Scalar.Laboratory.newtonLocalVacuum k u = u) :
      QG.Scalar.Laboratory.newtonLocalVacuum k (B l i u) = B l i u := by
    apply (QG.Scalar.Laboratory.newton_ray_vacuum_iff k _).mpr
    intro m
    filter_upwards [profiles l i m u, (QG.Scalar.Laboratory.newton_ray_vacuum_iff k u).mp hu m]
      with p hMask hSoft hNonzero
    apply hSoft
    intro hz
    exact hNonzero (by rw [hMask, hz, smul_zero])
  have maskBand (l : ℕ) {u : completedHilbert.E} {a : ℝ}
      (hu : E.P (QG.Scalar.Laboratory.newtonColourBand d a) u = u) :
      E.P (QG.Scalar.Laboratory.newtonColourBand d a) (B l i u) = B l i u := by
    have hMeas : MeasurableSet (QG.Scalar.Laboratory.newtonColourBand d a) := measurableSet_Icc
    exact (DFunLike.congr_fun ((masks l i).energy hMeas).eq.symm u).trans (congrArg (B l i) hu)
  have soft {u : completedHilbert.E} (hu : QG.Scalar.Laboratory.newtonLocalVacuum k u = u) :
      ∀ m, ∀ᵐ p ∂volume, completedSectors.wave m u p ≠ 0 →
        ∀ a, frequency c (p a) ≤ (Real.sqrt (8*d/c.mass))⁻¹ := by
    intro m
    filter_upwards [(QG.Scalar.Laboratory.newton_ray_vacuum_iff k u).mp hu m] with p hp hNonzero a
    exact (mul_le_mul_of_nonneg_left (hp hNonzero a) (Real.sqrt_nonneg _)).trans hCap
  have widen {u : completedHilbert.E} {a : ℝ} (ha : a ≤ 10)
      (hu : E.P (QG.Scalar.Laboratory.newtonColourBand d a) u = u) : E.P (QG.Scalar.Laboratory.newtonColourBand d 10) u = u :=
    (congrArg (E.P (QG.Scalar.Laboratory.newtonColourBand d 10)) hu.symm).trans
      ((outer_projection_of_subset E measurableSet_Icc measurableSet_Icc
        (QG.Scalar.Laboratory.newton_colour_mono hd ha) u).trans hu)
  have transfer (l : ℕ) (hl : newtonRawKeep Z.window.d b l i) :
      finiteCount (base c) (n+1) (T (B l i v)) ∧
      E.P (QG.Scalar.Laboratory.newtonColourBand d 4) (T (B l i v)) = T (B l i v) ∧
      QG.Scalar.Laboratory.newtonLocalVacuum k (T (B l i v)) = T (B l i v) := by
    have hParity : Nat.sqrt (Z.window.d + i) % 2 = k % 2 := by
      rw [hk]
      cases b <;> exact hl.1
    exact shell D hD n i k hParity (B l i v) ((masks l i).count hv)
      (maskBand l hBand) (maskVac l hVac)
  refine ⟨?_, ?_⟩
  · by_cases both : newtonRawKeep Z.window.d b j i ∧ newtonRawKeep Z.window.d b j' i
    · have hInput := meeting j j' hj hj' ((le_add_of_nonneg_right zero_le_one).trans hCount)
        hv (widen (by norm_num : (3 : ℝ) ≤ 10) hBand) (soft hVac) i
      obtain ⟨hu, hEnergy, hVacuum⟩ := transfer j both.1
      have hNext : ((n+1 : ℕ) : ℝ) ≤ K*d^2 := by
        simpa only [Nat.cast_add, Nat.cast_one] using hCount
      have hOutput := meeting j j' hj hj' hNext hu
        (widen (by norm_num : (4 : ℝ) ≤ 10) hEnergy) (soft hVacuum) i
      simp only [y, ite_eq_left both.1, ite_eq_left both.2]
      rw [← hInput]
      exact hOutput
    · by_cases parity : Nat.sqrt (Z.window.d + i) % 2 = b.toNat
      · have hEarlier : (2 : ℝ) ^ (Z.window.d + i) < (2 : ℝ) ^ (k*k) := by
          by_contra! h
          exact both ⟨⟨parity, hjBound.trans h⟩, ⟨parity, hj'Bound.trans h⟩⟩
        let colour : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by decide)⟩
        have hParity : Nat.sqrt (Z.window.d + i) % 2 = colour.val := by
          change Nat.sqrt (Z.window.d + i) % 2 = k % 2
          rw [hk]
          cases b <;> exact parity
        have hZero (l : ℕ) : T (B l i v) = 0 :=
          QG.Scalar.Laboratory.newton_ray_omitted Z colour k i rfl hParity hEarlier le_rfl D (U D i)
            (hU D hD i) (maskVac l hVac)
        simp only [y, hZero, map_zero, ite_self]
      · simp only [y, newtonRawKeep, parity, false_and, ite_false]
  · by_cases hKeep : newtonRawKeep Z.window.d b j i
    · obtain ⟨hu, hEnergy, hVacuum⟩ := transfer j hKeep
      simp only [y, ite_eq_left hKeep]
      exact ⟨(masks j i).count hu, maskBand j hEnergy, maskVac j hVacuum⟩
    · simp only [y, ite_eq_right hKeep]
      exact ⟨map_zero _, map_zero _, map_zero _⟩

end QG.Scalar.Fields
