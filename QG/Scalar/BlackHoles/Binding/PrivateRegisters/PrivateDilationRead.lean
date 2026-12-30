import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingClosedTensorRead
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilationOrbit

/-! Simultaneous dilation of Fock momentum and the scale of the fixed-degree position read. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson
open scoped Classical

namespace QG.Scalar.Binding.PrivateDilationRead

open QG.Scalar.Microscopic (visitSectors)
open PressureFillingOccupationLocalization (read chart test exterior)
open PressureFillingClosedTensorRead (physicalAmp_surjective_ae)
open PressureFillingDilation (momentumDilation)
open PressureFillingDilationOrbit (dilation_physicalAmp)
open PressureFillingOneParticle (screened physicalAmp physicalAmp_valid)
open PressureFillingWeylHilbert (ComponentSpace)
open private sectorRep from QG.Boson.Completion
open private ambient_eq ambientWave_rep sectorRep_smul
  from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private positionAmp orderedWave chart_word momentumSector
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
open private orderedWave_rep from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingClosedTensorRead
open private momentumDilation_eq_scaling_inv from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation

private theorem read_exponential {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    {f : Amp} (hf : Amplitude f) (u : screened) (hu : physicalAmp a u =ᵐ[volume] f) (n : ℕ) :
    read x ha n (x.F.expVec f) = (Real.sqrt n.factorial : ℂ)⁻¹ •
      orderedWave (fun _ : Fin n => positionAmp (u : ComponentSpace Component))
        (fun _ i => Lp.memLp ((u : ComponentSpace Component) i)) := by
  let A := momentumSector (visitSectors x) n
  let v := x.F.expVec f
  let p := orderedWave (fun _ : Fin n => physicalAmp a u)
    (fun _ => (physicalAmp_valid ha u).1)
  let z := (Real.sqrt n.factorial : ℂ)⁻¹
  have hLeg (j : Fin n) : (fun k : Shell n => physicalAmp a u (k j)) =ᵐ[volume] fun k => f (k j) :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) j).ae hu
  have hRep : sectorRep (A v) =ᵐ[volume] x.F.wave n v :=
    ambientWave_rep (x.F.wave n v) (x.F.valid n v).1
  have hProd : sectorRep p =ᵐ[volume] productSector (fun _ : Fin n => physicalAmp a u) :=
    orderedWave_rep (fun _ => physicalAmp a u) (fun _ => (physicalAmp_valid ha u).1)
  have hPacked : A v = z • p := by
    apply ambient_eq
    filter_upwards [hRep.trans (x.F.exponential f hf n), sectorRep_smul z p, hProd,
      ae_all_iff.mpr hLeg] with k h₁ h₂ h₃ h₄
    rw [h₁, exponential_factor, h₂]
    change z • productSector (fun _ : Fin n => f) k = z • sectorRep p k
    rw [h₃]
    apply congrArg (z • ·)
    funext σ
    exact Finset.prod_congr rfl fun j _ => (congrFun (h₄ j) (σ j)).symm
  change chart ha n (A v) = _
  rw [hPacked, map_smul]
  exact congrArg (z • ·) (chart_word ha (fun _ => u))

/-- Increasing all momenta by `s` and shortening the chart by `s`
leave the original fixed-degree position read equal on every vector. -/
theorem read_dilation {c : Constants} (x : Realized c) {a s : ℝ} (ha : 0 < a)
    (hs : 0 < s) (n : ℕ) (v : x.H.E) :
    read x (div_pos ha hs) n (momentumDilation x s v) = read x ha n v := by
  have h : (read x (div_pos ha hs) n).comp
      (momentumDilation x s).toLinearIsometry.toContinuousLinearMap = read x ha n := by
    apply ContinuousLinearMap.ext_on x.F.total
    rintro _ ⟨f, hf, rfl⟩
    change read x (div_pos ha hs) n (momentumDilation x s (x.F.expVec f)) =
      read x ha n (x.F.expVec f)
    obtain ⟨u, hu⟩ := physicalAmp_surjective_ae ha hf
    have hDilated : physicalAmp (a / s) u =ᵐ[volume] dilate s⁻¹ f := by
      rw [← dilation_physicalAmp ha hs]
      filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
        (inv_ne_zero hs.ne')).ae hu] with k hk
      change physicalAmp a u (s⁻¹ • k) = f (s⁻¹ • k) at hk
      funext σ
      simp only [dilate, hk]
    rw [momentumDilation_eq_scaling_inv x hs, x.F.scalingLaw s⁻¹ (inv_pos.mpr hs) f hf,
      read_exponential x (div_pos ha hs) (dilate_valid (inv_pos.mpr hs) hf) u hDilated n,
      read_exponential x ha hf u hu n]
  exact DFunLike.congr_fun h v

/-- The exterior test at the same chart radius is exactly preserved
under the matched physical dilation. -/
theorem test_dilation {c : Constants} (x : Realized c) {a s : ℝ} (ha : 0 < a)
    (hs : 0 < s) (r : ℝ) (n : ℕ) (v : x.H.E) :
    test x (div_pos ha hs) r n (momentumDilation x s v) = test x ha r n v :=
  congrArg (exterior r n) (read_dilation x ha hs n v)


end QG.Scalar.Binding.PrivateDilationRead
