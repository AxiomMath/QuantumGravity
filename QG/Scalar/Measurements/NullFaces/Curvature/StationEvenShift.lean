import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBondiWave
import QG.Scalar.Measurements.NullFaces.Curvature.StationShiftConnection
import QG.Scalar.Measurements.NullFaces.Curvature.StationShiftFields

/-! Translation of the even Bondi master read on the given chart germs. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarX seedHighPolarY seedHighPolarW seedHighPolarM seedHighPolarB
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedMasterReducedP₀ from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedConstraints

set_option autoImplicit false

theorem stationEvenShift {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b t : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (E : SeedDiamondRawInputs e z τ t)
    (hχ : Completion χ) (hz : Seed c χ θ z)
    {a : QuotientPoint} {s : ℝ}
    (hq : P.q =ᶠ[𝓝 a] fun p => E.q (p.1+s,p.2))
    (hk : P.fields.k =ᶠ[𝓝 a] fun p => E.fields.k (p.1+s,p.2))
    (hv : P.fields.V =ᶠ[𝓝 a] fun p => E.fields.V (p.1+s,p.2))
    (hφ : P.fields.φ =ᶠ[𝓝 a] fun p => E.fields.φ (p.1+s,p.2))
    (H : Harmonics) (W : Source) (j : ModeIndex) (hj : j.type ≠ .odd) :
    seedMasterBondiWave P hχ hz true H W j a =
      seedMasterBondiWave E hχ hz true H W j (a.1+s,a.2) := by
  let D := P.realize hχ hz
  let R := E.realize hχ hz
  let T (p : QuotientPoint) : QuotientPoint := (p.1+s,p.2)
  have hGeom : ∀ᶠ p in 𝓝 a,
      (∀ n, radialMap D.q p n = radialMap R.q (T p) n) ∧
      (∀ n v u, polarFrame D.q p n v u = polarFrame R.q (T p) n v u) :=
    stationShiftGeometry hq
  let u := SeedMasterAmplitude.project D H j W
  let v := SeedMasterAmplitude.project R H j W
  have hReads : ∀ᶠ p in 𝓝 a, u.shear p = v.shear (T p) ∧ u.scalar p = v.scalar (T p) ∧
      u.shift p = v.shift (T p) ∧ u.lapse p = v.lapse (T p) ∧ u.clock p = v.clock (T p) := by
    filter_upwards [hGeom, hk, hv] with p hGeom hk' hv'
    obtain ⟨hRad, hFrame⟩ := hGeom
    have hkD : D.k p = R.k (T p) := hk'
    have hvD : D.V p = R.V (T p) := hv'
    have hRadius : (T p).2 = p.2 := rfl
    simp only [u, v, SeedMasterAmplitude.project, seedMasterReadShear, seedSphereBlock,
      Canonical.Null.tangentBlock, seedMasterReadScalar, seedSphereScalar, seedMasterReadShift,
      seedSphereShiftRead, seedSphereShift, Canonical.Null.tangentMix, seedMasterReadLapse,
      seedMasterReadClock, seedRicciClock, seedRicciLapse, hRad, hFrame, hkD, hvD,
      hRadius, and_self]
  obtain ⟨hShear, hScalar, _, hLapse, hClock⟩ := hReads.self_of_nhds
  have hShift : u.shift =ᶠ[𝓝 a] fun p => v.shift (T p) :=
    hReads.mono fun _ hp => hp.2.2.1
  have hShiftRadial : radialSliceDeriv u.shift a = radialSliceDeriv v.shift (T a) :=
    (stationShiftSlices hShift).1
  have hφSlices := stationShiftSlices hφ
  change radialSliceDeriv P.fields.φ a = radialSliceDeriv E.fields.φ (T a) ∧
    angularSliceDeriv P.fields.φ a = angularSliceDeriv E.fields.φ (T a) at hφSlices
  obtain ⟨hφr, hφu⟩ := hφSlices
  have hkAt : P.fields.k a = E.fields.k (T a) := hk.eq_of_nhds
  have hvAt : P.fields.V a = E.fields.V (T a) := hv.eq_of_nhds
  have hRadius : (T a).2 = a.2 := rfl
  have hg : monopoleG P a = monopoleG E (T a) := by
    simp only [monopoleG, hφu, hRadius]
  have hCol : u.evenColumn P true j a = v.evenColumn E true j (T a) := by
    have hPositive : ¬(true = false ∧ j.degree < 2) := by simp
    by_cases hZero : j.degree = 0
    · simp only [SeedMasterAmplitude.evenColumn, ite_eq_right hPositive, ite_eq_left hZero,
        seedMasterMonopoleMomentum, hg, hvAt, hφr, hScalar, hLapse, hClock, hRadius]
    · let d := angular j
      have hShape : seedMasterReducedH c d u.shear u.scalar a =
          seedMasterReducedH c d v.shear v.scalar (T a) := by
        simp only [seedMasterReducedH, hShear, hScalar, hRadius]
      have hMomentum : seedMasterReducedMomentum P d u.shear u.scalar u.shift u.lapse u.clock a =
          seedMasterReducedMomentum E d v.shear v.scalar v.shift v.lapse v.clock (T a) := by
        simp only [seedMasterReducedMomentum, hShape, seedMasterReducedQ, hShiftRadial,
          hkAt, seedMasterReducedP₀, hg, hvAt, hφr, hLapse, hClock, hShift.eq_of_nhds, hRadius]
      have hMatrix : seedHighPolarM P d a = seedHighPolarM E d (T a) := by
        simp only [seedHighPolarM, seedHighPolarX, seedHighPolarY, seedHighPolarW,
          hg, hφr, hkAt, hvAt, hRadius]
      have hColumns : seedHighPolarB P d a = seedHighPolarB E d (T a) := by
        simp only [seedHighPolarB, seedHighPolarX, seedHighPolarY, hg, hφr, hRadius]
      rw [SeedMasterAmplitude.evenColumn, SeedMasterAmplitude.evenColumn,
        ite_eq_right hPositive, ite_eq_right hPositive, ite_eq_right hZero, ite_eq_right hZero]
      change seedMasterTransform P d (seedMasterReducedH c d u.shear u.scalar)
        (seedMasterReducedMomentum P d u.shear u.scalar u.shift u.lapse u.clock) a =
          seedMasterTransform E d (seedMasterReducedH c d v.shear v.scalar)
            (seedMasterReducedMomentum E d v.shear v.scalar v.shift v.lapse v.clock) (T a)
      simp only [seedMasterTransform, seedMasterOrbit, hShape, hColumns, hMatrix, hMomentum]
  simpa only [seedMasterBondiWave, ite_eq_right hj] using
    congrArg (fun X : Duo => X (if j.type = .polar then 0 else 1) / Real.sqrt c.hbar) hCol

end QG.Scalar.Measurements.Stations
