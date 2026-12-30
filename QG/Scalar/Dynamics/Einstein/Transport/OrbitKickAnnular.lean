import QG.Scalar.Geometry.Flow.EinsteinTransport
import QG.Scalar.Dynamics.Einstein.Transport.OrbitKickPolar
import QG.Scalar.Dynamics.Einstein.Transport.OrbitPositiveDirections

/-! The fixed entrance and exit kicks on an annular Einstein variation. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry (AmpCore TangentBound boundedReal_congr solveEinsteinFlow)
open QG.Scalar.Geometry.DifferenceProof (mapValid normCongr)
open QG.Scalar.Laboratory (newtonStrongCentre)
open private physical_eq from QG.Scalar.Geometry.Flow.EinsteinTransport
open private amplitude_dist tangent_direct_dist from QG.Scalar.Dynamics.Einstein.Rotations.RotationDirections

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- Forward transport of the polarized comparison column at moving dates
gives the annular test with the actual entrance and exit kick tangents. -/
theorem orbit_kick_annular {c : Constants} (A : Shear c) {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n) {W : ℕ → Tangent}
    (hW : ∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (W n))
    {u : Amp} {s : ℕ → ℝ} {t : ℝ} (hs : Tendsto s atTop (𝓝 t))
    (hu : AmpCore c u)
    (hy₀ : AmpCore c ((solveEinsteinFlow c).flow u 0))
    (hyt : AmpCore c ((solveEinsteinFlow c).flow u t))
    (hyEq : (solveEinsteinFlow c).flow u 0 =ᵐ[volume] u)
    (hPath : ∀ g, Annular g →
      let F := solveEinsteinFlow c
      let y := F.flow u
      let v := F.tangent u (toEnergy c g)
      let C := newtonStrongCentre c
      let z (q : ℝ) := C (y q + v q) - C (y q) - C (v q) + v q
      AmpCore c (v 0) ∧ AmpCore c (v t) ∧ v 0 =ᵐ[volume] toEnergy c g ∧
        ContinuousAt (fun q => ampLp (toAmp c (z q))) t ∧
        (∀ᶠ n in atTop, Amplitude (toAmp c (z (s n)))) ∧
        Tendsto (fun n => normAmp ((W n).direct (toAmp c (z 0)) - toAmp c (z (s n))))
          atTop (𝓝 0)) :
    OrbitAnnular A hl W u ((solveEinsteinFlow c).flow u t) t := by
  intro g hg
  let F := solveEinsteinFlow c
  let y := F.flow u
  let v := F.tangent u (toEnergy c g)
  let C := newtonStrongCentre c
  let z (q : ℝ) := C (y q + v q) - C (y q) - C (v q) + v q
  let a (q : ℝ) := toAmp c (z q)
  let p (n : ℕ) := (kickTangent A (hl n) (toAmp c u)).direct g
  let r (n : ℕ) := (kickTangent A (hl n) (toAmp c (y t))).direct (toAmp c (v t))
  obtain ⟨hv₀, hvt, hvEq, hContinuous, hMoving, hForward⟩ := hPath g hg
  obtain ⟨ha₀, hEntry⟩ := orbit_kick_polar A hL hl hy₀ hv₀
  obtain ⟨hat, hExit⟩ := orbit_kick_polar A hL hl hyt hvt
  have hgEq : toAmp c (v 0) =ᵐ[volume] g :=
    (physical_eq c hvEq).trans (toAmp_toEnergy c g)
  have hpEq (n : ℕ) :
      p n =ᵐ[volume] (kickTangent A (hl n) (toAmp c (y 0))).direct (toAmp c (v 0)) := by
    let D := kickTangent A (hl n) (toAmp c (y 0))
    have hForm := (scale_kick_congr A (hl n) hy₀.2 hu.2 (physical_eq c hyEq)).2
    simp only [scaleKickForm, dite_eq_left (hl n)] at hForm
    have hCentre : D.direct g = p n := by
      dsimp only [D, p]
      rw [(kickTangent_apply A (hl n) _ hg.1).1, (kickTangent_apply A (hl n) _ hg.1).1, hForm]
    rw [← hCentre]
    exact boundedReal_congr D.continuous.1 hg.1 hv₀.2 hgEq.symm
  have hIn : Tendsto (fun n => normAmp (p n - a 0)) atTop (𝓝 0) :=
    hEntry.congr fun n => normCongr ((hpEq n).symm.sub EventuallyEq.rfl)
  have hDate : Tendsto (fun n => dist (ampLp (a (s n))) (ampLp (a t))) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (hContinuous.tendsto.comp hs)
  obtain ⟨K, hK⟩ := hW
  have hUpper : Tendsto (fun n => K * normAmp (p n - a 0) +
      normAmp ((W n).direct (a 0) - a (s n)) +
      dist (ampLp (a (s n))) (ampLp (a t)) + normAmp (r n - a t)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (((hIn.const_mul K).add hForward).add hDate).add hExit
  change Tendsto (fun n => normAmp ((W n).direct (p n) - r n)) atTop (𝓝 0)
  refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) ?_ hUpper
  filter_upwards [hK, hMoving] with n hn hAs
  have hp : Amplitude (p n) := mapValid (kickTangent A (hl n) (toAmp c u)).continuous.1 hg.1
  have hr : Amplitude (r n) := mapValid (kickTangent A (hl n) (toAmp c (y t))).continuous.1 hvt.2
  have hWp := mapValid (W n).continuous.1 hp
  have hWa := mapValid (W n).continuous.1 ha₀
  have hBound := tangent_direct_dist hn hp ha₀
  rw [amplitude_dist hp ha₀] at hBound
  have hTriangle := dist_triangle4 (ampLp ((W n).direct (p n)))
    (ampLp ((W n).direct (a 0))) (ampLp (a (s n))) (ampLp (a t))
  have hCompare := (dist_triangle (ampLp ((W n).direct (p n))) (ampLp (a t)) (ampLp (r n))).trans
    (add_le_add hTriangle le_rfl)
  rw [amplitude_dist hWp hr, amplitude_dist hWa hAs,
    dist_comm (ampLp (a t)) (ampLp (r n)), amplitude_dist hr hat] at hCompare
  exact hCompare.trans (add_le_add (add_le_add (add_le_add hBound le_rfl) le_rfl) le_rfl)

end QG.Scalar.Dynamics.Einstein
