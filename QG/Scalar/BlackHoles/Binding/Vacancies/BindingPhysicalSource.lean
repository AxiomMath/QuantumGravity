import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBall
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingParityInsert

/-! Actual first rows and refined bins as sources for the physical vacancy copies. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH Set MeasureTheory ContinuousLinearMap
open QG.Canonical.BindingRanges

namespace QG.Scalar.Binding.BindingPhysicalSource

variable {c : Constants} {b : Radius} {p : Body.Calibration b} {x : Realized c} {j : ℕ}
  (G : FixedCompression.Inputs p x j)

/-- The four physical symmetries required of the moving reserve when the fixed
source is formed as its canonical complement. -/
structure MovingSymmetries where
  momentum : MomentumMap G.moving
  sign : Commute G.moving (unitaryOp x.θ.boundary.symmetry.sign)
  mate : Function.Commute G.moving x.θ.boundary.symmetry.mate
  rotation : ∀ A : Lorentz, A.L (1, 0) = (1, 0) →
    Commute G.moving (unitaryOp (x.F.boost A))

variable (S : MovingSymmetries G)

theorem range_mapsTo {Q : Op x.H} {A : x.H.E → x.H.E}
    (h : Function.Commute Q A) : MapsTo A (Q.range : Set x.H.E) Q.range := by
  rintro _ ⟨v, rfl⟩
  exact ⟨A v, h v⟩

theorem commute_apply {P Q : Op x.H} (h : Commute P Q) : Function.Commute P Q :=
  fun v => DFunLike.congr_fun h.eq v

include S

theorem first_momentum (m : ℕ) {U : Set Space3} (hU : MeasurableSet U) :
    Commute (G.fixedRow m) (RowMomentum.cut x U) :=
  RowMomentum.fixedRow_commutes p x G S.momentum m hU

theorem first_sign (m : ℕ) : Commute (G.fixedRow m) (unitaryOp x.θ.boundary.symmetry.sign) :=
  RowSign.fixedRow_commutes p x G S.sign m

theorem first_mate (m : ℕ) : Function.Commute (G.fixedRow m) x.θ.boundary.symmetry.mate :=
  RowMate.fixedRow_commutes p x (GlobalTableSpectrum.floor j) m G.moving S.mate

theorem first_rotation (m : ℕ) (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    Commute (G.fixedRow m) (unitaryOp (x.F.boost A)) :=
  BindingFixedRotation.fixedRow_commutes A hA G (S.rotation A hA) m

theorem bin_momentum (a : BindingHeadBins.Index) {U : Set Space3} (hU : MeasurableSet U) :
    Commute (BindingHeadBins.projection G a) (RowMomentum.cut x U) :=
  (RowMomentum.compressed_cut_commutes p x G S.momentum hU measurableSet_Ico).mul_left
    (first_momentum G S a.1 hU)

theorem bin_sign (a : BindingHeadBins.Index) :
    Commute (BindingHeadBins.projection G a) (unitaryOp x.θ.boundary.symmetry.sign) :=
  RowSign.component_sign p x G S.sign a

theorem bin_mate (a : BindingHeadBins.Index) :
    Function.Commute (BindingHeadBins.projection G a) x.θ.boundary.symmetry.mate :=
  BindingHeadBins.component_mate G S.mate a

theorem bin_rotation (a : BindingHeadBins.Index) (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    Commute (BindingHeadBins.projection G a) (unitaryOp (x.F.boost A)) :=
  BindingFixedRotation.bin_commutes A hA G (S.rotation A hA) a

omit S

/-- A source on an arbitrary open recoil ball, carrying all its Cartesian
multiplicities and the actual Fock symmetries. -/
structure SourceAtRadius (radius : ℝ) where
  space : Submodule ℂ x.H.E
  positiveNumber : space ≤ BindingFixedSource.source x
  recoil : ∀ v : space, RowMomentum.cut x (Metric.ball 0 radius) v.val = v.val
  momentum : ∀ U : Set Space3, MeasurableSet U →
    MapsTo (RowMomentum.cut x U) (space : Set x.H.E) space
  sign : MapsTo x.θ.boundary.symmetry.sign (space : Set x.H.E) space
  mate : MapsTo x.θ.boundary.symmetry.mate (space : Set x.H.E) space
  rotation : ∀ A : Lorentz, A.L (1, 0) = (1, 0) →
    MapsTo (x.F.boost A) (space : Set x.H.E) space

/-- The recoil radius attached to a first or assigned binding row. -/
abbrev Source (m : ℕ) := SourceAtRadius (x := x) (BindingHeadGeometry.radius m)

def first (m : ℕ) (hm : 1024 ≤ m) : Source (x := x) m where
  space := (G.fixedRow m).range
  positiveNumber := by
    rintro _ ⟨v, rfl⟩
    exact BindingFixedSource.fixedRow_mem G m v
  recoil := by
    rintro ⟨_, v, rfl⟩
    exact DFunLike.congr_fun (BindingHeadGeometry.fixedRow_ball G hm) v
  momentum _ hU := range_mapsTo (commute_apply (first_momentum G S m hU))
  sign := range_mapsTo (commute_apply (first_sign G S m))
  mate := range_mapsTo (first_mate G S m)
  rotation A hA := range_mapsTo (commute_apply (first_rotation G S m A hA))

def assigned (a : BindingHeadBins.Index) (hm : 1024 ≤ a.1) : Source (x := x) a.1 where
  space := BindingHeadBins.component G a
  positiveNumber := fun v hv => BindingFixedSource.component_mem G a ⟨v, hv⟩
  recoil := by
    rintro ⟨_, v, rfl⟩
    exact DFunLike.congr_fun (BindingHeadGeometry.component_ball G hm) v
  momentum _ hU := range_mapsTo (commute_apply (bin_momentum G S a hU))
  sign := range_mapsTo (commute_apply (bin_sign G S a))
  mate := range_mapsTo (bin_mate G S a)
  rotation A hA := range_mapsTo (commute_apply (bin_rotation G S a A hA))

namespace SourceAtRadius

variable {radius : ℝ} (P : SourceAtRadius (x := x) radius)

/-- Restrict the source further to one of the two scalar parities. -/
def parity (even : Bool) : SourceAtRadius (x := x) radius where
  space := BindingParityInsert.piece x.θ.boundary.symmetry P.space even
  positiveNumber := (BindingParityInsert.piece_le _ _ even).trans P.positiveNumber
  recoil v := P.recoil ⟨v.val, BindingParityInsert.piece_le _ _ even v.property⟩
  momentum U hU := by
    intro v hv
    obtain ⟨hP, hS⟩ := (BindingParityInsert.mem_piece _ _ _).mp hv
    refine (BindingParityInsert.mem_piece _ _ _).mpr ⟨P.momentum U hU hP, ?_⟩
    have hc := commute_apply (RowSign.momentum_sign x hU) v
    change RowMomentum.cut x U (x.θ.boundary.symmetry.sign v) =
      x.θ.boundary.symmetry.sign (RowMomentum.cut x U v) at hc
    rw [← hc, hS, map_smul]
  sign := by
    intro v hv
    obtain ⟨hP, hS⟩ := (BindingParityInsert.mem_piece _ _ _).mp hv
    exact (BindingParityInsert.mem_piece _ _ _).mpr ⟨P.sign hP, by nth_rewrite 1 [hS]; rw [map_smul]⟩
  mate := by
    intro v hv
    obtain ⟨hP, hS⟩ := (BindingParityInsert.mem_piece _ _ _).mp hv
    refine (BindingParityInsert.mem_piece _ _ _).mpr ⟨P.mate hP, ?_⟩
    rw [← RowSign.mate_sign x v]
    let M := RowMate.mateOp x.θ.boundary.symmetry
    change M (x.θ.boundary.symmetry.sign v) = RowSign.eigenvalue even • M v
    rw [hS, map_smulₛₗ]
    cases even <;> norm_num [RowSign.eigenvalue]
  rotation A hA := by
    intro v hv
    obtain ⟨hP, hS⟩ := (BindingParityInsert.mem_piece _ _ _).mp hv
    refine (BindingParityInsert.mem_piece _ _ _).mpr ⟨P.rotation A hA hP, ?_⟩
    have hc := commute_apply (RowSign.rotation_sign x A hA) v
    change x.F.boost A (x.θ.boundary.symmetry.sign v) =
      x.θ.boundary.symmetry.sign (x.F.boost A v) at hc
    rw [← hc, hS, map_smul]

end SourceAtRadius

/-- The scalar parity restriction for a first or assigned binding row. -/
abbrev Source.parity {m : ℕ} (P : Source (x := x) m) (even : Bool) : Source (x := x) m :=
  SourceAtRadius.parity P even

end QG.Scalar.Binding.BindingPhysicalSource
