import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAmplitudeSingle
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore

/-! A finite family of reconstructed coefficients with one annulus outside
which the fields vanish as germs along the tilted graph. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private smoothList_finite from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b s : ℝ} {χ : Test} {θ : Param} {positive : Bool}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {O : Set QuotientPoint} {Y : ModeIndex → QuotientPoint → ℝ}

/-- A scalar index labels the physical pair, including the case where
only the polar tensor member has nonzero data. -/
def seedMasterAmplitudeIndex (j : ModeIndex) : ModeIndex :=
  if j.type = .polar then seedMasterMate j else j

structure SeedMasterAmplitudeFamily (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (positive : Bool) (s : ℝ)
    (Y : ModeIndex → QuotientPoint → ℝ) where
  modes : Finset ModeIndex
  amplitude : ModeIndex → SeedMasterAmplitude
  indices : ∀ j ∈ modes, j.type ≠ .polar
  covers : ∀ j, Y j ≠ 0 → seedMasterAmplitudeIndex j ∈ modes
  realizes : ∀ j ∈ modes, (amplitude j).Realizes P hχ hz positive s Y j
  annulus : Set ℝ
  compact : IsCompact annulus
  interior : annulus ⊆ Ioo 0 P.rim
  empty : ∀ r ∈ Ioo 0 P.rim, r ∉ annulus → ∀ j ∈ modes,
    (amplitude j).Vanishes (s*(P.rim-r),r)

private theorem amplitude_of_index (A : SeedMasterAnnularChart P hχ hz positive s O)
    (M : SeedMasterAnnularModes P positive s O Y)
    (j : ModeIndex) (hj : j.type ≠ .polar) :
    ∃ v : SeedMasterAmplitude, v.Realizes P hχ hz positive s Y j := by
  by_cases ho : j.type = .odd
  · exact SeedMasterAmplitude.odd A M ho
  have ht : j.type = .scalar := by
    cases he : j.type with
    | scalar => rfl
    | odd => exact (ho he).elim
    | polar => exact (hj he).elim
  by_cases hh : 2 ≤ j.degree
  · exact SeedMasterAmplitude.polar A M ht (by omega) (fun _ => hh)
  cases positive
  · exact SeedMasterAmplitude.flat A M ht (lt_of_not_ge hh)
  · by_cases hd : j.degree = 0
    · exact SeedMasterAmplitude.monopole A M ht hd
    · exact SeedMasterAmplitude.polar A M ht (Nat.pos_of_ne_zero hd) (by simp)

/-- The coefficients, equations, and marked units all use the same finite
angular family. Compact radial support is required only for the annular
data. The reconstruction is local in a neighborhood of each graph sphere. -/
theorem seedMaster_amplitudeFamily (A : SeedMasterAnnularChart P hχ hz positive s O)
    (M : SeedMasterAnnularModes P positive s O Y)
    {f : ModeIndex → ℝ → ℝ} (hFin : (Function.support f).Finite)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hS : ∀ j, tsupport (f j) ⊆ Ioo 0 P.rim)
    (hZero : ∀ r, (∀ j, f j =ᶠ[𝓝 r] 0) → ∀ j, Y j =ᶠ[𝓝 (s*(P.rim-r),r)] 0) :
    Nonempty (SeedMasterAmplitudeFamily P hχ hz positive s Y) := by
  classical
  have hOut (j : ModeIndex) (hj : j ∉ hFin.toFinset) : f j = 0 :=
    Function.notMem_support.mp (by simpa only [Finite.mem_toFinset] using hj)
  obtain ⟨K,hK,hSub,hSupp⟩ := (smoothList_finite hFin.toFinset hOut hf hS).1
  let I := (M.finite.image seedMasterAmplitudeIndex).toFinset
  have hI (j : ModeIndex) (hj : j ∈ I) : j.type ≠ .polar := by
    obtain ⟨k,_,rfl⟩ := (M.finite.image seedMasterAmplitudeIndex).mem_toFinset.mp hj
    by_cases hk : k.type = .polar
    · simp [seedMasterAmplitudeIndex,hk]
    · simp [seedMasterAmplitudeIndex,hk]
  let _ : Nonempty SeedMasterAmplitude := ⟨⟨0,0,0,0,0⟩⟩
  choose! v hv using fun j hj => amplitude_of_index A M j (hI j hj)
  refine ⟨⟨I,v,hI,fun j hj => (M.finite.image seedMasterAmplitudeIndex).mem_toFinset.mpr
    ⟨j,hj,rfl⟩,hv,K,hK,hSub,?_⟩⟩
  intro r hr hOutside j hj
  have hZ := hZero r (fun i => notMem_tsupport_iff_eventuallyEq.mp
    (fun h => hOutside (hSupp i h)))
  exact (hv j hj r hr).2 (hZ j) (hZ (seedMasterMate j))

end QG.Scalar.Measurements.Stations
