import QG.Scalar.Fields.Flight.Time.FlightFrameTimeTrack
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeMoment

/-! Polynomial time-test rates bound the Fourier moments of the optical field. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

attribute [local instance] flightFrameTopology frameTangentTopology

open scoped InnerProductSpace SchwartzMap
open Canonical.Null Records

local notation "Place" => Param × ℝ × Space3

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center}
  {Q : Param × QuotientPoint → QuotientPoint}

theorem flight_frame_time_moment_rate {T : ℝ} (hT : 0 < T)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : tsupport ψ ⊆ Ioo 0 T)
    {Ξ : Type} (q : Ξ → Place) (s : Ξ → ℝ) (k : Ξ → ℤ) (w u : Ξ → Label)
    (hs : ∀ x, 2 ≤ s x) (j : ℕ) :
    let K := flightFrameTimePlaces (closedBall center B.r) b
    (∀ i : Axis, FlightFrameTimeRate K q s T j (fun x t =>
      let O := Q ((q x).1,t,(q x).2.1)
      let Z := fun f => (flightFrameTimeField e (B.z (q x).1) (f x) O i (q x).2.2 : ℂ)
      (((1+|(k x:ℝ)| : ℝ):ℂ)⁻¹) * ((fourier (k x) (t : AddCircle T) : ℂ) *
        (Z w + Complex.I * Z u)))) →
    ∃ C ≥ (0:ℝ), ∀ x, ∀ i : Axis,
      ‖flightFrameTimeMoment e (B.z (q x).1) (fun p => Q ((q x).1,p))
        T ψ (k x) (w x) (u x) (q x).2.1 i (q x).2.2‖ ≤ (1+|(k x:ℝ)|) * (C*((s x)⁻¹)^j) := by
  intro K hRate
  let test (p : Place × ℝ) : ℂ := (ψ p.2 : ℂ)
  have hTest : ContDiff ℝ ∞ test := Complex.ofRealCLM.contDiff.comp (hψ.comp contDiff_snd)
  have hSupport (p : Place) (_ : p ∈ K) : tsupport (fun t => test (p,t)) ⊆ Ioo 0 T :=
    (tsupport_comp_subset (g := Complex.ofReal) rfl ψ).trans hsupp
  choose C hC bound using fun i =>
    (hRate i).2 test (fun p _ => hTest.contDiffAt (x := p)) hSupport
  let D : ℝ := ∑ i : Axis, C i
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => hC i
  refine ⟨D, hD, ?_⟩
  intro x i
  let scale : ℝ := 1 + |(k x : ℝ)|
  have hScale : 0 < scale := by dsimp [scale]; positivity
  let field (f : Ξ → Label) (t : ℝ) : ℂ :=
    (flightFrameTimeField e (B.z (q x).1) (f x)
      (Q ((q x).1,t,(q x).2.1)) i (q x).2.2 : ℂ)
  let mix (t : ℝ) := flightFrameTimeMix T ψ (k x)
    (flightFrameTimeRay e (B.z (q x).1) (fun p => Q ((q x).1,p)) (w x) (q x).2.1)
    (flightFrameTimeRay e (B.z (q x).1) (fun p => Q ((q x).1,p)) (u x) (q x).2.1)
    t i (q x).2.2
  have hBound := bound i x
  change ‖∫ t in (0:ℝ)..T,
    (ψ t : ℂ) * ((scale : ℂ)⁻¹ * ((fourier (k x) (t : AddCircle T) : ℂ) *
      (field w t + Complex.I * field u t)))‖ ≤ C i * ((s x)⁻¹)^j at hBound
  have hFactor (t : ℝ) :
      (ψ t : ℂ) * ((scale : ℂ)⁻¹ * ((fourier (k x) (t : AddCircle T) : ℂ) *
        (field w t + Complex.I * field u t))) = (scale : ℂ)⁻¹ * mix t := by
    dsimp only [mix, flightFrameTimeMix, flightFrameTimeRay, field]
    ring
  simp only [hFactor] at hBound
  rw [intervalIntegral.integral_of_le hT.le, integral_const_mul, ← intervalIntegral.integral_of_le hT.le,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hScale.le, inv_mul_le_iff₀ hScale] at hBound
  have hAxis : C i ≤ D := Finset.single_le_sum (fun a _ => hC a) (Finset.mem_univ i)
  have hInvPow : 0 ≤ ((s x)⁻¹)^j :=
    pow_nonneg (inv_nonneg.mpr (zero_le_two.trans (hs x))) _
  exact hBound.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAxis hInvPow) hScale.le)

end QG.Scalar.Fields
