import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAmplitude
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWave

/-! The master read on a Bondi variation without a choice of gauge
displacement. This allows local comparisons before moving the Green pair. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Classical Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterReduced_radial_congr
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b s : ℝ} {χ : Test} {θ : Param} {positive : Bool}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {O : Set QuotientPoint} {Y : ModeIndex → QuotientPoint → ℝ}

def SeedMasterAmplitude.project (D : Canonical.Null.Diamond e b z) (H : Harmonics)
    (j : ModeIndex) (W : Source) : SeedMasterAmplitude :=
  ⟨seedMasterReadShear D H j W.1, seedMasterReadScalar D H j W.2,
    seedMasterReadShift D H j W.1, seedMasterReadLapse D H j W.1,
    seedMasterReadClock D H j W.1⟩

def seedMasterBondiWave (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (positive : Bool)
    (H : Harmonics) (W : Source) (j : ModeIndex) (p : QuotientPoint) : ℝ :=
  let D := P.realize hχ hz
  if j.type = .odd then seedMasterOddField D H j W.1 p
  else
    let v := SeedMasterAmplitude.project D H j W
    v.evenColumn P positive j p (if j.type = .polar then 0 else 1) / Real.sqrt c.hbar

theorem seedMasterBondiWave_move {h : Source} (V : SeedMasterMove P hχ hz h)
    (positive : Bool) (H : Harmonics) :
    let D := P.realize hχ hz
    V.wave positive H = seedMasterBondiWave P hχ hz positive H
      (movePoints D.g D.field h V.ξ) := by
  intro D
  funext j p
  by_cases ho : j.type = .odd
  · simp [SeedMasterMove.wave,seedMasterBondiWave,ho,D]
  have hl (h : j.degree < 2) : j.type ≠ .polar := by
    intro hp
    exact h.not_ge (j.high (by simp [hp]))
  simp only [SeedMasterMove.wave,seedMasterBondiWave,ho,ite_false,SeedMasterAmplitude.evenColumn]
  by_cases h : positive = false ∧ j.degree < 2
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_right (hl h.2)]
    rfl
  rw [ite_eq_right h,ite_eq_right h]
  by_cases h₀ : j.degree = 0
  · rw [ite_eq_left h₀,ite_eq_left h₀,ite_eq_right (hl (by omega))]
    rfl
  rw [ite_eq_right h₀,ite_eq_right h₀]
  rfl

private theorem seedMasterEvenColumn_congr {u v : SeedMasterAmplitude} {j : ModeIndex}
    {p : QuotientPoint} (hψ : u.scalar p = v.scalar p)
    (hℓ : u.lapse p = v.lapse p) (hw : u.clock p = v.clock p)
    (hU : 0 < j.degree → u.shift =ᶠ[𝓝 p] v.shift)
    (hs : 2 ≤ j.degree → u.shear p = v.shear p) :
    u.evenColumn P positive j p = v.evenColumn P positive j p := by
  unfold SeedMasterAmplitude.evenColumn
  split
  · rw [hψ]
  split
  · simp only [seedMasterMonopoleMomentum,hψ,hℓ,hw]
  next h =>
    have hg := hU (Nat.pos_of_ne_zero h)
    have hX : seedMasterReducedH c (angular j) u.shear u.scalar p =
        seedMasterReducedH c (angular j) v.shear v.scalar p := by
      unfold seedMasterReducedH
      rw [hψ]
      by_cases hd : 2 ≤ j.degree
      · rw [hs hd]
      have ht : j.degree = 1 := by omega
      norm_num [polarA,angular,ht]
    simp only [seedMasterTransform,seedMasterOrbit,seedMasterReducedMomentum,seedMasterReducedQ,
      hX,seedMasterReduced_radial_congr hg,hg.eq_of_nhds,hℓ,hw]

private theorem seedMasterEvenColumn_zero (P : SeedDiamondRawInputs e z τ b)
    (positive : Bool) (j : ModeIndex) (p : QuotientPoint) :
    SeedMasterAmplitude.evenColumn ⟨0,0,0,0,0⟩ P positive j p = 0 := by
  have hzero : (![0,0] : Duo) = 0 := by funext i; fin_cases i <;> rfl
  unfold SeedMasterAmplitude.evenColumn
  split
  · simp [hzero]
  split
  · simp [seedMasterMonopoleMomentum,hzero]
  · simp [seedMasterTransform,seedMasterOrbit,seedMasterReducedMomentum,seedMasterReducedQ,
      radialSliceDeriv,seedMasterReducedH,hzero]

end QG.Scalar.Measurements.Stations
