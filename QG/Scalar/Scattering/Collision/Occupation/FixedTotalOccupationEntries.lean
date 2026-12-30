import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCommon
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorTransport
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationPairing

/-! The transported kernel entries on one screened Bose Hilbert sum. -/

noncomputable section
open MeasureTheory Measure Set Filter
open scoped ComplexConjugate ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private toPhysicalOccupation from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationIsometry
open private OccupationTransport.ambient OccupationTransport.wave OccupationTransport.coe_ambient
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationIsometry

/-- The physical representative pulled back to the unit-rest shape.
The factor is the inverse square root of the sector Jacobian. -/
theorem ae_fixedTotalOccupationWave_shellEquiv (n : ℕ) (P : Four) (hP : P ∈ futureCone)
    (u : fixedTotalOccupation n (1,0) unitOccupationTotal_future) :
    ∀ᵐ q ∂occupationFibreMeasure n (1,0),
      fixedTotalOccupationWave (fixedTotalOccupationUnitary n P hP u)
        (fixedTotalShellEquiv n P hP q) =
          (((invariantMass P ^ n)⁻¹ : ℝ) : ℂ) •
            transport (pairBoost P hP).L q (fixedTotalOccupationWave u q) := by
  let e := fixedTotalShellEquiv n P hP
  let D := toPhysicalOccupation n P hP
  let v := fixedTotalOccupationUnitary n P hP u
  have hq : QuasiMeasurePreserving e (occupationFibreMeasure n (1,0)) (occupationFibreMeasure n P) :=
    quasiMeasurePreserving_fixedTotalShellEquiv n P hP
  have hv : v.val = OccupationTransport.ambient D u := rfl
  filter_upwards [hq.ae (fixedTotalOccupationWave_ae v), hq.ae (OccupationTransport.coe_ambient D u),
    fixedTotalOccupationWave_ae u] with q h₁ h₂ h₃
  rw [h₁, hv, h₂, h₃]
  change (((invariantMass P ^ n)⁻¹ : ℝ) : ℂ) •
      transport (pairBoost P hP).L (e.symm (e q)) (u.val (e.symm (e q))).ofLp = _
  rw [MeasurableEquiv.symm_apply_apply]

/-- Transport each argument of a Wick matrix element to the common fibre.
This uses the physical wave representatives and the same spectator for the
two shell arguments. -/
theorem fixedTotalLifted_shellEquiv (M : BlockLaw) (P : Four) (hP : P ∈ futureCone)
    (a b n : ℕ) (u v : FixedTotalOccupationSum (1,0) unitOccupationTotal_future)
    (hM : ∀ i j, Measurable (fun z : Shell (2+a) × Shell (2+b) => M (2+a) (2+b) z.1 z.2 i j)) :
    let U := fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u)
    let V := fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)
    fixedTotalLifted M P a b n U V =
      ((invariantMass P ^ (2*(a+b+n)) : ℝ) : ℂ) *
        (Real.sqrt ((2+(a+n)).factorial * (2+(b+n)).factorial : ℝ) /
          (n.factorial * Real.sqrt ((2+a).factorial * (2+b).factorial : ℝ)) : ℝ) *
        ∑ i : Spins (2+a), ∑ j : Spins (2+b),
          ∫ z : SpectatorShells a b n,
            fixedTotalEntry M a b n U V i j (fixedTotalShellEquiv (a+n) P hP z.1,
              fixedTotalShellEquiv (b+n) P hP z.2) ∂fixedTotalSpectatorMeasure a b n (1,0) := by
  intro U V
  unfold fixedTotalLifted
  have hEntry (i : Spins (2+a)) (j : Spins (2+b)) :
      Measurable (fixedTotalEntry M a b n U V i j) := by
    unfold fixedTotalEntry
    apply Finset.measurable_sum
    intro k _
    have hU : Measurable (fun z : SpectatorShells a b n => U (a+n) z.1 (appendSpins a n i k)) :=
      (measurable_fixedTotalOccupationWave
      ((fixedTotalOccupationSumUnitary P hP u) (a+n)) (appendSpins a n i k)).comp measurable_fst
    have hV : Measurable (fun z : SpectatorShells a b n => V (b+n) z.2 (appendSpins b n j k)) :=
      (measurable_fixedTotalOccupationWave
      ((fixedTotalOccupationSumUnitary P hP v) (b+n)) (appendSpins b n j k)).comp measurable_snd
    exact ((Complex.continuous_conj.measurable.comp hV).mul ((hM i j).comp
      (((measurable_spectatorActiveShell a n).comp measurable_fst).prodMk
        ((measurable_spectatorActiveShell b n).comp measurable_snd)))).mul hU
  simp only [integral_fixedTotalSpectatorMeasure_shellEquiv a b n P hP (hEntry _ _),
    Complex.real_smul, ← Finset.mul_sum]
  ring

/-- A wave on unit-rest momenta with physical spin coordinates, normalized
by the inverse square root of the physical sector measure. -/
def fixedTotalRestWave (P : Four) (hP : P ∈ futureCone)
    (u : FixedTotalOccupationSum (1,0) unitOccupationTotal_future) (n : ℕ) : Sector (2+n) :=
  fun q => (((invariantMass P ^ n)⁻¹ : ℝ) : ℂ) •
    transport (pairBoost P hP).L q (fixedTotalOccupationSumWave u n q)

/-- The common-space kernel keeps the physical active momenta and takes
all incoming, outgoing and spectator spins in physical spin coordinates. -/
def fixedTotalRestEntry (M : BlockLaw) (P : Four) (hP : P ∈ futureCone) (a b n : ℕ)
    (u v : FixedTotalOccupationSum (1,0) unitOccupationTotal_future)
    (i : Spins (2+a)) (j : Spins (2+b)) (q : SpectatorShells a b n) : ℂ :=
  ∑ k : Spins n,
    conj (fixedTotalRestWave P hP v (b+n) q.2 (appendSpins b n j k)) *
      M (2+a) (2+b) (spectatorActiveShell a n (fixedTotalShellEquiv (a+n) P hP q.1))
        (spectatorActiveShell b n (fixedTotalShellEquiv (b+n) P hP q.2)) i j *
      fixedTotalRestWave P hP u (a+n) q.1 (appendSpins a n i k)

/-- After carrying the physical fibre to the common space, its Wick matrix
element is the rest-shape kernel integral with its exact Jacobian. -/
theorem fixedTotalLifted_eq_restEntry (M : BlockLaw) (P : Four) (hP : P ∈ futureCone)
    (a b n : ℕ) (u v : FixedTotalOccupationSum (1,0) unitOccupationTotal_future)
    (hM : ∀ i j, Measurable (fun z : Shell (2+a) × Shell (2+b) => M (2+a) (2+b) z.1 z.2 i j)) :
    let U := fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u)
    let V := fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP v)
    fixedTotalLifted M P a b n U V =
      ((invariantMass P ^ (2*(a+b+n)) : ℝ) : ℂ) *
        (Real.sqrt ((2+(a+n)).factorial * (2+(b+n)).factorial : ℝ) /
          (n.factorial * Real.sqrt ((2+a).factorial * (2+b).factorial : ℝ)) : ℝ) *
        ∑ i : Spins (2+a), ∑ j : Spins (2+b),
          ∫ q : SpectatorShells a b n, fixedTotalRestEntry M P hP a b n u v i j q
            ∂fixedTotalSpectatorMeasure a b n (1,0) := by
  intro U V
  rw [fixedTotalLifted_shellEquiv M P hP a b n u v hM]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  have hu := (fixedTotalSpectatorMeasure_fst_quasi a b n (1,0)).ae
    (ae_fixedTotalOccupationWave_shellEquiv (a+n) P hP (u (a+n)))
  have hv := (fixedTotalSpectatorMeasure_snd_quasi a b n (1,0)).ae
    (ae_fixedTotalOccupationWave_shellEquiv (b+n) P hP (v (b+n)))
  filter_upwards [hu, hv] with q hU hV
  change U (a+n) (fixedTotalShellEquiv (a+n) P hP q.1) = fixedTotalRestWave P hP u (a+n) q.1 at hU
  change V (b+n) (fixedTotalShellEquiv (b+n) P hP q.2) = fixedTotalRestWave P hP v (b+n) q.2 at hV
  dsimp only [U, V] at hU hV
  simp only [fixedTotalEntry, fixedTotalRestEntry, hU, hV]

end QG.Scalar.Scattering
