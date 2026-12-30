import QG.Scalar.Measurements.Stations.Waves.StationWaveAffine
import QG.Scalar.Measurements.Stations.Waves.StationWaveGreen
import QG.Scalar.Measurements.Stations.Waves.StationWaveModeSum
import QG.Scalar.Measurements.Stations.Waves.StationWaveIdentify
import QG.Scalar.Measurements.Stations.Waves.StationWaveOffTime
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickSpan

/-! The single-mode odd Ward readings identify the whole switched source. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private stationWickIncident_zero from QG.Scalar.Measurements.Stations.QuantumFields.StationWickSpan

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {b t r a l C : ℝ} {D : Canonical.Null.Diamond e b z}
  {H : Harmonics} {I : Band} {X g : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}

/-- A physical probe, in dimensionless units. Its radial path includes the
time and radial cutoffs of the monochromatic tests. Only its restriction
to the active cone must agree with the unrestricted solution. -/
structure StationWaveProbes (I : Band) (X : ℝ → ℝ) (b t a l : ℝ)
    (u v : ℝ × ℝ → ℝ) (g : ℝ → ℝ) where
  path : Label → ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ)
  trace : Label → Profile
  continuous : ∀ w m, Continuous (path w m)
  odd : ∀ w m, m.type ≠ .odd → path w m = 0
  master : ∀ w m, m.type = .odd →
    ∃ (Z : ℝ × ℝ → ℝ) (k : ℝ → ℝ) (U : ℝ → Lp ℝ 2 (volume : Measure ℝ)),
      StationWaveField b t 0 (stationWavePotential id u v m) Z (fun _ => k) ∧
      (∀ s ∈ Icc I.A I.B, k (X s) = trace w m s) ∧
      ContinuousOn U (Icc a l) ∧ (∀ s ∈ Icc a l, HasDerivAt (path w m) (U s) s) ∧
      ∀ s ∈ tsupport g, ∀ᵐ q ∂(volume : Measure ℝ), 0 < q → s+q < b →
        path w m s q = Z (s,q) ∧ U s q = stationWaveTime Z 1 (s,q)

/-- The affine test uses a single arbitrary smooth compact odd profile
against one unrestricted Ward variation. -/
def StationOddReading (V : Canonical.Null.Inverse H D true C) (I : Band)
    (G : Label → Profile) : Prop :=
  ∀ (w : Label) (m : ModeIndex), m.type = .odd →
    ∀ F : ℝ → ℝ, ContDiff ℝ ∞ F → tsupport F ⊆ I.range →
      (∫ s in I.A..I.B, F s * deriv (G w m) s - deriv F s * G w m s) =
        2 * (pairAmp (amplitude c.hbar w) (V.f (fun j => if j = m then F else 0))).im

/-- A single complex time character and its conjugate test a real probe
in the common symplectic frame. -/
def StationWaveProbes.tests (P : StationWaveProbes I X b t a l u v g)
    (c : Constants) (T : Tangent) (ha : a < l) (K : StationWaveColumns) : Prop :=
  ∀ (w : Label) (i : ModeIndex × ℤ) (y : Lp ℂ 2 (volume : Measure ℝ)),
    (⟪stationWaveTest c T w,K i y⟫_ℂ).im +
      (⟪stationWaveTest c T w,K (i.1,-i.2) (stationWaveConj y)⟫_ℂ).im =
    (⟪stationWaveCoeff ha (P.path w) i,y⟫_ℂ).re

/-- The physical switch has the same pairing as the incident inverse,
including all harmonics of an untruncated real synthesis. -/
theorem StationWaveProbes.read (P : StationWaveProbes I X b t a l u v g)
    (V : Canonical.Null.Inverse H D true C) (hRead : StationOddReading V I P.trace)
    (ha : a < l) (ht : Icc a l ⊆ Ioo t (b-r)) (hr : 0 ≤ r)
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Ioo a l) (hOne : (∫ s in a..l, g s) = 1)
    (hX : StrictMonoOn X (Icc I.A I.B)) (hd : ∀ s ∈ Icc I.A I.B, DifferentiableAt ℝ X s)
    (hA : 0 < X I.A) (hB : X I.B ≤ r)
    {Y : Profile} (hY : completed D.B Y)
    (hReg : ∀ m, ContDiff ℝ ∞ (Y m) ∧ tsupport (Y m) ⊆ I.range)
    (hOdd : ∀ m, m.type ≠ .odd → Y m = 0)
    {F : ℕ → Profile} {J : ModeIndex → ℝ × ℝ → ℝ}
    {U : ModeIndex → ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hTrace : ∀ m, ∀ s ∈ Icc I.A I.B, F 0 m (X s) = Y m s)
    (hFace : ∀ m, tsupport (F 0 m) ⊆ Ioo (X I.A) (X I.B))
    (hU : ∀ m, StationWavePaths b t r 9 u v m (J m) (fun i => F i m) (U m))
    (w : Label) :
    HasSum (fun m => ∫ s in a..l, ⟪P.path w m s,stationWaveSwitch g (U m) s⟫_ℝ)
      (2 * (pairAmp (amplitude c.hbar w) (V.f Y)).im) := by
  apply (stationWaveModeSum V hY w).congr_fun
  intro m
  by_cases hm : m.type = .odd
  · obtain ⟨Z,k,W,hZ,hk,hW,hP,hRep⟩ := P.master w m hm
    have hLayer : tsupport (F 0 m) ⊆ Ioo 0 r := (hFace m).trans (Ioo_subset_Ioo hA.le hB)
    have htr : r < b-t := by
      obtain ⟨ht₁,ht₂⟩ := ht (left_mem_Icc.mpr ha.le)
      linarith only [ht₁,ht₂]
    exact ((hU m).green ha hr ht hg hs hOne hLayer hZ
      (P.continuous w m).continuousOn hW hP hRep).trans
        ((stationWaveAffine hX hd hA hB htr (hU m).field hZ (hFace m) (hTrace m) hk).trans
          (hRead w m hm (Y m) (hReg m).1 (hReg m).2))
  · have hZero : (fun j => if j = m then Y m else 0) = (0 : Profile) := by
      funext j
      simp [hOdd m hm]
    rw [hZero,realFrame_pair_congr EventuallyEq.rfl (stationWickIncident_zero V)]
    simp [P.odd w m hm,pairAmp]

end QG.Scalar.Measurements.Stations
