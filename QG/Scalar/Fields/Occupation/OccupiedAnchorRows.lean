import QG.Scalar.Fields.Occupation.OccupiedAnchorConstruction
import QG.Scalar.Integration.Splitting.RegisteredAnchorInstallation
import QG.Scalar.Integration.LocalTests.RegisteredNearbyFull

/-! The whole-list anchor on the registered occupied projection.
The shell cut is on the physical count through the widened window.
The position test itself runs over the entire list. -/

noncomputable section

open Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel ScalarModel.BH Boson Removal Scattering Canonical.RadialDelay
open OuterLowCountInstalled QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredNearby
open Scattering.RadialRegistration (base)
open private anchorShellSum_selfAdjoint from QG.Scalar.Fields.Occupation.OccupiedPhysicalInputs

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants}

def anchorClass (j : ℕ) : Fin 3 := ⟨j % 3, Nat.mod_lt _ (by decide)⟩

theorem anchorClass_radius (j : ℕ) : anchorDyad (anchorClass j) (j/3) = r j := by
  unfold anchorDyad anchorClass r
  rw [Nat.div_add_mod]

def occupiedAnchorCubic (c : Constants) (cut : ShearCut) (j : ℕ) : Op completedHilbert :=
  ∑ k ∈ anchorShellIndices (r j), occupiedAnchorShell (base c) cut (anchorClass j) (j/3) k

theorem occupiedAnchorCubic_self (c : Constants) (cut : ShearCut) (j : ℕ) :
    IsSelfAdjoint (occupiedAnchorCubic c cut j) := by
  refine anchorShellSum_selfAdjoint (x := base c) (r j)
    (occupiedAnchorShell (base c) cut (anchorClass j) (j/3)) fun k => ?_
  exact CubicShellInput.row_selfAdjoint (base c).F _ k (annularCanonicalCubicShellInput c cut k)
    occupiedCubicDefectBump (canonicalCubicMixedRow_selfAdjoint (base c).F c cut k _)

/-- The original odd clamp and real even average in `sp:I:qu:occupied`. Both the window and
its Fourier width are in the physical energy variable. -/
def occupiedAnchorRow (c : Constants) (W : Windows) (Ec : ℝ) (g : Bump) (D : ℕ → ℝ)
    (cut : ShearCut) (j : ℕ) : Op completedHilbert :=
  anchorGenerator (x := base c) W Ec (c.mass * r j ^ (-(1/2 : ℝ)))
    (fun e => (anchorChi c (anchorClass j) (j/3) e : ℂ))
    (fun e => (anchorPi c (anchorClass j) (j/3) e : ℂ))
    (nearbyFull (base c) g (D j)) (occupiedAnchorCubic c cut j) (anchorClip (r j))
    wickVertexPlateauWindow_integrable

variable (c : Constants) (W : Windows) (Ec : ℝ) (g : Bump) (D : ℕ → ℝ)
  (cut : ShearCut) (j : ℕ)

theorem occupiedAnchorRow_self : IsSelfAdjoint (occupiedAnchorRow c W Ec g D cut j) :=
  anchorGenerator_selfAdjoint (x := base c) W Ec (c.mass * r j ^ (-(1/2 : ℝ))) _ _
    (anchorChi_borel c (anchorClass j) (j/3)) (anchorPi_borel c (anchorClass j) (j/3))
    (fun _ => Complex.conj_ofReal _) (fun _ => Complex.conj_ofReal _) _ _
    (nearbyFull_self (base c) g (D j)) (occupiedAnchorCubic_self c cut j) (anchorClip (r j))
    wickVertexPlateauWindow_integrable wickVertexPlateauWindow_real

theorem occupiedAnchorRow_window :
    let Q : Op completedHilbert := (base c).F.energy.P
      (Ioo (9/20 * (c.mass * r j)) (11/5 * (c.mass * r j)))
    Q * occupiedAnchorRow c W Ec g D cut j * Q = occupiedAnchorRow c W Ec g D cut j := by
  have hWindow : anchorWindow c (anchorClass j) (j/3) =
      Ioo (9/20 * (c.mass * r j)) (11/5 * (c.mass * r j)) := by
    rw [anchorWindow, anchorClass_radius]
    norm_num
  apply anchorGenerator_window W Ec _ _ _ (anchorPi_borel c _ _) measurableSet_Ioo
  intro e he
  have h : anchorPi c (anchorClass j) (j/3) e = 0 := by
    by_contra hne
    apply he
    rw [← hWindow]
    exact anchorPi_support c _ _ (subset_tsupport _ hne)
  rw [h, Complex.ofReal_zero]

theorem occupiedAnchorRow_carrier :
    let P := occupiedProjection c W Ec
    P * occupiedAnchorRow c W Ec g D cut j * P = occupiedAnchorRow c W Ec g D cut j := by
  intro P
  let H := occupiedAnchorRow c W Ec g D cut j
  obtain ⟨hP, hPP⟩ := occupiedProjection_project c W Ec
  have hRight : H * P = H := by
    apply ContinuousLinearMap.ext
    intro v
    change H (P v) = H v
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply anchorGenerator_off W Ec _ _ _ (anchorPi_borel c _ _)
    change P (P v - v) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hPP v)
  have hLeft : P * H = H := by
    have h := congrArg star hRight
    have hSelf : IsSelfAdjoint H := occupiedAnchorRow_self c W Ec g D cut j
    rwa [star_mul, hSelf.star_eq, show star P = P from hP] at h
  rw [show P * occupiedAnchorRow c W Ec g D cut j = H from hLeft, hRight]

end QG.Scalar.Fields.OccupiedSandwich
