import QG.Scalar.Measurements.Stations.Rays.StationCutAnnular
import QG.Scalar.Fields.Reconstruction.ReadingBasis
import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Fields.Flight.Screen.FlightFrameInverse
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Represent a bounded annular reading by a vector in the energy space. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Geometry
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private annularSpace annular_add annular_const_smul from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private frame_point_add frame_point_smul from QG.Scalar.Fields.Flight.Corrections.FlightFrameCorrection
open private extend_form dual_vector from QG.Scalar.Fields.Operators.LabelDual

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

@[reducible] local instance : InnerProductSpace ℝ amplitudeSpace :=
  InnerProductSpace.rclikeToReal ℂ amplitudeSpace

private def cutEnergyLinear (c : Constants) : Amp →ₗ[ℂ] Amp where
  toFun := toEnergy c
  map_add' f g := by
    funext k
    exact smul_add _ _ _
  map_smul' a f := by
    funext k
    exact smul_comm (Real.sqrt (c.hbar * ‖k‖)) a (f k)

theorem stationCutRiesz (c : Constants) (F : amplitudeSpace →ₗ[ℝ] ℝ) {M : ℝ}
    (hM : 0 ≤ M)
    (h : ∀ (f : Amp) (hf : Annular f),
      |F (amplitudePoint (stationAnnularEnergy c (stationAnnularEnergy c hf)).1)| ≤ M * normAmp f) :
    ∃ z : amplitudeSpace, ‖z‖ ≤ M ∧ ∀ (f : Amp) (hf : Annular f),
      F (amplitudePoint (stationAnnularEnergy c hf).1) = (pairAmp f (toAmp c (frameRep z.val))).im := by
  classical
  let V := annularSpace.comap (amplitudeSpace.subtype.restrictScalars ℝ)
  let P (f : Amp) (hf : Annular f) : V := ⟨amplitudePoint hf.1, ⟨f, hf, rfl⟩⟩
  have hP (v : V) : ∃ (f : Amp) (hf : Annular f), P f hf = v := by
    obtain ⟨f, hf, he⟩ := v.property
    exact ⟨f, hf, Subtype.ext (Subtype.ext he)⟩
  have hRepresent := hP
  choose rep hRep hRepP using hRepresent
  let T (v : V) : amplitudeSpace :=
    amplitudePoint (stationAnnularEnergy c (stationAnnularEnergy c (hRep v))).1
  have hT (f : Amp) (hf : Annular f) :
      T (P f hf) = amplitudePoint (stationAnnularEnergy c (stationAnnularEnergy c hf)).1 := by
    let v := P f hf
    have he : ampLp (rep v) = ampLp f :=
      congrArg (fun w : V => w.val.val) (hRepP v)
    have hr := frameRep_ampLp (hRep v).1
    rw [he] at hr
    have heq := hr.symm.trans (frameRep_ampLp hf.1)
    apply Subtype.ext
    refine ampLp_congr (stationAnnularEnergy c (stationAnnularEnergy c (hRep v))).1
      (stationAnnularEnergy c (stationAnnularEnergy c hf)).1 ?_
    filter_upwards [heq] with k hk
    change toEnergy c (toEnergy c (rep v)) k = toEnergy c (toEnergy c f) k
    simp only [toEnergy, weightedAmp, hk]
  let B : V →ₗ[ℝ] amplitudeSpace :=
    { toFun := T
      map_add' := by
        intro v w
        obtain ⟨f, hf, rfl⟩ := hP v
        obtain ⟨g, hg, rfl⟩ := hP w
        have he : P (f + g) (annular_add hf hg) = P f hf + P g hg :=
          Subtype.ext (frame_point_add hf.1 hg.1)
        change T (P f hf + P g hg) = T (P f hf) + T (P g hg)
        rw [← he, hT (f + g) (annular_add hf hg), hT f hf, hT g hg]
        apply Subtype.ext
        change ampLp ((cutEnergyLinear c) ((cutEnergyLinear c) (f + g))) = _
        rw [map_add, map_add]
        exact ampLp_add (stationAnnularEnergy c (stationAnnularEnergy c hf)).1
          (stationAnnularEnergy c (stationAnnularEnergy c hg)).1
      map_smul' := by
        intro r v
        obtain ⟨f, hf, rfl⟩ := hP v
        have he : P ((r : ℂ) • f) (annular_const_smul r hf) = r • P f hf :=
          Subtype.ext (frame_point_smul (r : ℂ) hf.1)
        change T (r • P f hf) = r • T (P f hf)
        rw [← he, hT ((r : ℂ) • f) (annular_const_smul r hf), hT f hf]
        apply Subtype.ext
        change ampLp ((cutEnergyLinear c) ((cutEnergyLinear c) ((r : ℂ) • f))) = _
        rw [map_smul, map_smul]
        exact ampLp_smul (r : ℂ) (stationAnnularEnergy c (stationAnnularEnergy c hf)).1 }
  let L : V →ₗ[ℝ] ℝ := F.comp B
  have hL (v : V) : ‖L v‖ ≤ M * ‖v‖ := by
    obtain ⟨f, hf, rfl⟩ := hP v
    change ‖F (T (P f hf))‖ ≤ M * ‖ampLp f‖
    rw [hT f hf, Real.norm_eq_abs, ampLp_norm hf.1]
    exact h f hf
  obtain ⟨G, hNorm, hG⟩ := extend_form V.subtype L hM (fun v => hL v)
  obtain ⟨u, hu, hDual⟩ := dual_vector G
  let z : amplitudeSpace := Complex.I • u
  have hZ : ‖z‖ ≤ M := by
    rw [show ‖z‖ = ‖u‖ by simp [z, norm_smul], hu]
    exact hNorm
  refine ⟨z, hZ, ?_⟩
  intro f hf
  let v := amplitudePoint (stationAnnularAmp c hf).1
  have hEval : G v = F (amplitudePoint (stationAnnularEnergy c hf).1) := by
    have he := hG (P (toAmp c f) (stationAnnularAmp c hf))
    change G v = F (T (P (toAmp c f) (stationAnnularAmp c hf))) at he
    rw [hT (toAmp c f) (stationAnnularAmp c hf)] at he
    refine he.trans (congrArg F (Subtype.ext ?_))
    change ampLp (toEnergy c (toEnergy c (toAmp c f))) = ampLp (toEnergy c f)
    rw [stationCutUndo c hf]
  obtain ⟨hz, hPoint⟩ := Fields.flight_frame_rep z
  rw [stationCutPairSwap, ← amplitudePoint_inner (stationAnnularAmp c hf).1 hz, hPoint, ← hEval]
  calc
    G v = ⟪u, v⟫_ℝ := (hDual v).symm
    _ = (⟪v, z⟫_ℂ).im := by
      change (⟪u, v⟫_ℂ).re = (⟪v, Complex.I • u⟫_ℂ).im
      rw [inner_smul_right (𝕜 := ℂ) v u Complex.I, Complex.I_mul_im]
      exact (congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) u v)).symm.trans
        (Complex.conj_re _)

end QG.Scalar.Measurements.Stations
