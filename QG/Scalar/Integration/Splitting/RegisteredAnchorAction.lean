import QG.Scalar.Integration.Splitting.RegisteredAnchorCount
import QG.Scalar.Integration.Splitting.RegisteredAnchorShell
import QG.Scalar.Integration.Splitting.RegisteredGroupCalculus
import QG.Scalar.Integration.Splitting.RegisteredGroupAverage
import QG.Scalar.Integration.LocalTests.RegisteredNearbyGroup
import QG.Scalar.Integration.Placement.RegisteredOccupiedMotion

/-! The occupied anchor with both full-list nearby tests, the odd
spectral clip and the original energy average. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields OccupiedSandwich Scattering Recognition RegisteredNearby
open Canonical.RadialDelay (Windows Bump)
open Scattering.RadialRegistration (base)
open private realEnergy_selfAdjoint from QG.Scalar.Fields.Occupation.OccupiedAnchorSandwich
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

private theorem anchor_gate {H : Hilbert} (E : Spectrum H)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) {I : Set ℝ} (hI : MeasurableSet I)
    (hs : ∀ e, f e ≠ 0 → e ∈ I) :
    E.P I * E.bounded f = E.bounded f ∧ E.bounded f * E.P I = E.bounded f := by
  have he : ind I * f = f := by
    funext e
    by_cases h : f e = 0
    · simp [h]
    · simp [ind, hs e h]
  constructor
  · apply ContinuousLinearMap.ext
    intro u
    rw [mul_apply_eq_comp, ← boundedInd _ hI, boundedMul E (indBB hI) hf, he]
  · apply ContinuousLinearMap.ext
    intro u
    rw [mul_apply_eq_comp, ← boundedInd _ hI, boundedMul E hf (indBB hI), mul_comm f, he]

/-- The physical narrow gate on the occupied carrier already imposes
the finite count interval used in the two signed shell tests. -/
theorem anchor_clipped_group (c : Constants) (W : Windows) (Ec : ℝ)
    (cut : ShearCut) (j : ℕ) (out : Bool) :
    let P := occupiedProjection c W Ec
    let X : Op completedHilbert := (base c).F.energy.bounded
      (fun e => (anchorChi c (anchorClass j) (j/3) e : ℂ))
    let K := occupiedAnchorCubic c cut j
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
      (cfc (anchorClip (r j)) (P * X * K * X * P)) := by
  intro P X K
  let i := anchorClass j
  let d := (22/10 : ℝ) * (c.mass * anchorDyad i (j/3))
  have hd : 0 ≤ d := mul_nonneg (by norm_num) (mul_nonneg (mass_pos c).le
    (by unfold anchorDyad; positivity))
  let L := ⌈(d / c.mass)^3⌉₊
  let C : Op completedHilbert := (base c).F.number.P (Ioc 4 (L : ℝ))
  let E : Op completedHilbert := (base c).F.energy.P (Iic d)
  have hx := anchorChi_borel c i (j/3)
  have hEX : E * X = X := by
    refine (anchor_gate (base c).F.energy hx (measurableSet_Iic (a := d)) ?_).1
    intro e he
    have hπ : anchorPi c i (j/3) e ≠ 0 :=
      (anchorPi_one_of_chi_ne_zero c i (j/3) (Complex.ofReal_ne_zero.mp he)).symm ▸ one_ne_zero
    exact (anchorPi_support c i (j/3) (subset_tsupport _ hπ)).2.le
  have hPX : C * (P * X) = P * X := by
    have h := anchor_count c W Ec hd
    change C * (P * E) = P * E at h
    rw [← hEX, ← mul_assoc P E X, ← mul_assoc C (P * E) X, h, mul_assoc P E X, hEX]
  have hC : star C = C := (base c).F.number.symm _ measurableSet_Ioc
  have hP : star P = P := (occupiedProjection_project c W Ec).1
  have hX : star X = X :=
    realEnergy_selfAdjoint (base c).F.energy hx (fun _ => Complex.conj_ofReal _)
  have hXP : X * P * C = X * P := by
    simpa only [star_mul, hC, hP, hX] using congrArg star hPX
  have hSelf : IsSelfAdjoint (P * X * K * X * P) := by
    have hK : star K = K := occupiedAnchorCubic_self c cut j
    simp only [IsSelfAdjoint, star_mul, hP, hX, hK, mul_assoc]
  have hp := occupiedProjection_group c W Ec out
  have hn := energy_bounded_group c hx out
  have h := ((hp.mul hn).mul (anchor_cubic_group c out L cut j)).mul (hn.mul hp)
  have he : P * X * K * X * P = P * X * (C * K * C) * (X * P) := by
    calc
      _ = P * X * K * (X * P) := mul_assoc _ _ _
      _ = P * X * C * K * (C * (X * P)) := by
        have hComm : Commute P X := occupiedCarrier_bounded_commute (x := base c) W Ec hx
        have hr : P * X * C = P * X := by rw [hComm.eq, hXP]
        have hl : C * (X * P) = X * P := by rw [← hComm.eq, hPX]
        rw [hr, hl]
      _ = _ := by simp only [mul_assoc]
  have act : FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
      (P * X * K * X * P) := by
    rw [he]
    exact h
  exact groupFamilies_cfc (x := base c) (out := out) (T := P * X * K * X * P)
    hSelf act (anchorClip (r j)) (by unfold anchorClip; fun_prop)

/-- The original averaged anchor acts on the split families at
either time end. Only the nonzero physical distance is needed. -/
theorem occupiedAnchorRow_group (c : Constants) (W : Windows) (Ec : ℝ) (g : Bump)
    (D : ℕ → ℝ) (cut : ShearCut) (j : ℕ) (hD : D j ≠ 0) (out : Bool) :
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
      (occupiedAnchorRow c W Ec g D cut j) := by
  let i := anchorClass j
  let I := anchorWindow c i (j/3)
  let d := (22/10 : ℝ) * (c.mass * anchorDyad i (j/3))
  have hI : MeasurableSet I := measurableSet_Ioo
  have hd (e : ℝ) (he : e ∈ I) : |e| ≤ d := by
    have h0 : 0 ≤ e := le_trans (mul_nonneg (by norm_num) (mul_nonneg (mass_pos c).le
      (show 0 ≤ anchorDyad i (j/3) by unfold anchorDyad; positivity))) he.1.le
    rw [abs_of_nonneg h0]
    exact he.2.le
  let Q : Op completedHilbert := (base c).F.energy.P I
  let P := occupiedProjection c W Ec
  let M : Op completedHilbert := (base c).F.energy.bounded (fun e => (anchorPi c i (j/3) e : ℂ))
  let Z : Op completedHilbert := nearbyFull (base c) g (D j)
  let B := M * P * Z * P * M
  let X : Op completedHilbert := (base c).F.energy.bounded (fun e => (anchorChi c i (j/3) e : ℂ))
  let H := cfc (anchorClip (r j)) (P * X * occupiedAnchorCubic c cut j * X * P)
  have hπ := anchorPi_borel c i (j/3)
  have hM : Q * M = M ∧ M * Q = M :=
    anchor_gate (base c).F.energy hπ hI fun _ h =>
      anchorPi_support c i (j/3) (subset_tsupport _ (Complex.ofReal_ne_zero.mp h))
  have hQB : Q * B = B := by simp only [B, ← mul_assoc, hM.1]
  have hBQ : B * Q = B := by rw [show B = M * P * Z * P * M from rfl, mul_assoc _ M Q, hM.2]
  have hWindow : Q * (B * H * B) * Q = B * H * B := by
    rw [← mul_assoc Q (B * H) B, ← mul_assoc Q B H, hQB, mul_assoc _ B Q, hBQ]
  have hp := occupiedProjection_group c W Ec out
  have hm := energy_bounded_group c hπ out
  have hb := (((hm.mul hp).mul (nearbyFull_group (base c) g hD out)).mul hp).mul hm
  exact groupEnergyAverage c out hI hd (c.mass * r j ^ (-(1/2 : ℝ))) (B * H * B)
    wickVertexPlateauWindow_integrable hWindow
    ((hb.mul (anchor_clipped_group c W Ec cut j out)).mul hb)

end QG.Scalar.Integration.RegisteredSplitting
