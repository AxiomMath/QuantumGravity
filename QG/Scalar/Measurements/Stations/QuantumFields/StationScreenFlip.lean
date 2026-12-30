import QG.Scalar.Measurements.Stations.QuantumFields.StationScreenSplit
import QG.Scalar.Measurements.Stations.QuantumFields.StationFactorFlip

/-! Exact exchange of a finite symplectic factor. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement
open QG.Scalar.Geometry.NativeCoherentAnalytic (sectors)
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private screenWeyl_neg screenWeyl_mem_generated from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {H R : Hilbert} {hbar : ℝ}

/-- Both copies of the indicated observable are exchanged. -/
def StationExchanges (J : Split H H R) (W : Unitary R R) (T : Op H) : Prop :=
  unitaryOp W * J.left.pull T = J.right.pull T * unitaryOp W ∧
    unitaryOp W * J.right.pull T = J.left.pull T * unitaryOp W

/-- Both copies of the indicated observable are fixed. -/
def StationFixes (J : Split H H R) (W : Unitary R R) (T : Op H) : Prop :=
  Commute (unitaryOp W) (J.left.pull T) ∧ Commute (unitaryOp W) (J.right.pull T)

/-- Exchange the two copies of a symplectic plane while fixing every
operator that commutes with the letters of that plane. -/
theorem stationScreenFlip (F : Fock H hbar) (J : Split H H R)
    (P : Submodule ℝ dialScreen) [Module.Finite ℝ P]
    (hnd : ∀ u ∈ P, (∀ v ∈ P, (⟪u,v⟫_ℂ).im = 0) → u = 0) :
    ∃ W : Unitary R R,
      (∀ u ∈ P, StationExchanges J W (unitaryOp (screenWeyl F u))) ∧
      (∀ T : Op H, (∀ u ∈ P, Commute T (unitaryOp (screenWeyl F u))) → StationFixes J W T) := by
  obtain ⟨A,B,K,hK⟩ := stationScreenSplit F P hnd
  obtain ⟨W,hSwap,hFix⟩ := stationFactorFlip J K (sectors F).vac (sectors F).vac_norm
  rw [hK] at hSwap hFix
  refine ⟨W, fun u hu => hSwap _ (screenWeyl_mem_generated F P ⟨u,hu⟩), fun T hT => ?_⟩
  apply hFix
  intro S hS
  apply Commute.symm
  apply hS
  rintro _ (⟨u,rfl⟩ | ⟨_,⟨u,rfl⟩,rfl⟩)
  · exact hT _ u.property
  · change Commute T (unitaryOp (screenWeyl F u)).adjoint
    rw [show (unitaryOp (screenWeyl F u)).adjoint = unitaryOp (screenWeyl F u).symm from
      (screenWeyl F u).adjoint_eq_symm, screenWeyl_neg]
    exact hT _ (P.neg_mem u.property)

private theorem flip_intertwine {U V : Unitary R R} {A B C : Op R}
    (h : unitaryOp U * A = C * unitaryOp U) (k : unitaryOp V * B = C * unitaryOp V) :
    unitaryOp (U.trans V.symm) * A = B * unitaryOp (U.trans V.symm) := by
  apply ContinuousLinearMap.ext
  intro x
  apply V.injective
  change V (V.symm (U (A x))) = V (B (V.symm (U x)))
  have h₁ : U (A x) = C (U x) := DFunLike.congr_fun h x
  have h₂ (y : R.E) : V (B y) = C (V y) := DFunLike.congr_fun k y
  rw [V.apply_symm_apply, h₁, h₂, V.apply_symm_apply]

theorem StationFixes.compare {J : Split H H R} {U V : Unitary R R} {T : Op H}
    (h : StationFixes J U T) (k : StationFixes J V T) :
    StationFixes J (U.trans V.symm) T :=
  ⟨flip_intertwine h.1.eq k.1.eq, flip_intertwine h.2.eq k.2.eq⟩

theorem StationExchanges.compare {J : Split H H R} {U V : Unitary R R} {T : Op H}
    (h : StationExchanges J U T) (k : StationFixes J V T) :
    StationExchanges J (U.trans V.symm) T :=
  ⟨flip_intertwine h.1 k.2.eq, flip_intertwine h.2 k.1.eq⟩

theorem StationFixes.compare_exchange {J : Split H H R} {U V : Unitary R R} {T : Op H}
    (h : StationFixes J U T) (k : StationExchanges J V T) :
    StationExchanges J (U.trans V.symm) T :=
  ⟨flip_intertwine h.1.eq k.2, flip_intertwine h.2.eq k.1⟩

end QG.Scalar.Measurements.Stations
