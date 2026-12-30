import QG.Scalar.Fields.Transfers.MovingOrderedWaitDiagonal
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellSum

/-! Joint energy and occupation restriction in the collision row only. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral QG.Scalar.Scattering
open private Sectors.energy_bounded_wave from QG.Boson.JointFlight
open private distinguishedGraphInverseSymbol distinguishedGraphInverseSymbol_borel
  from QG.Scalar.Fields.Transfers.MovingDistinguishedGraph

variable {H : Hilbert}

/-- Count each original leg whose measured energy is at the hard edge
or above. Closed membership is used at the lower edge. -/
def movingOrderedWait_hardWeight (h r : ℝ) : Space3 → ℝ :=
  {k | r ^ (-(1/3) : ℝ) ≤ h*‖k‖}.indicator (fun _ => 1)

theorem movingOrderedWait_hardWeight_measurable (h r : ℝ) :
    Measurable (movingOrderedWait_hardWeight h r) := by
  apply measurable_const.indicator
  exact measurableSet_le measurable_const (measurable_norm.const_mul h)

/-- Joint reading on every Cartesian sector of the completed Fock space.
The three coordinates are free energy, total occupation and hard occupation. -/
def movingOrderedWait_hardMeasurements (h r : ℝ) : ShellObservable (ℝ × (ℝ × ℝ)) where
  value n k := ((freeTotal h k).1, (n : ℝ), ∑ i, movingOrderedWait_hardWeight h r (k i))
  measurable n := (measurable_fst.comp ((ShellObservable.charge h).measurable n)).prodMk
    (measurable_const.prodMk (Finset.measurable_sum _ fun i _ =>
      (movingOrderedWait_hardWeight_measurable h r).comp (measurable_pi_apply i)))
  perm n σ k := by
    apply Prod.ext
    · exact congrArg (fun z : Four => z.1) ((ShellObservable.charge h).perm n σ k)
    · exact Prod.ext rfl (Equiv.sum_comp σ fun i => movingOrderedWait_hardWeight h r (k i))

/-- The collision cutoff is the exact joint event, at the original
wave numbers, with the free-energy shell at scale 2^j. -/
def movingOrderedWait_hardRegion (a : ℝ) (j stage : ℕ) : Set (ℝ × (ℝ × ℝ)) :=
  trialShell a j ×ˢ (Iic (((2 : ℝ)^j)^3) ×ˢ Icc 1 (stage : ℝ))

theorem movingOrderedWait_hardRegion_measurable (a : ℝ) (j stage : ℕ) :
    MeasurableSet (movingOrderedWait_hardRegion a j stage) :=
  measurableSet_Icc.prod (measurableSet_Iic.prod measurableSet_Icc)

/-- The original-carrier projection in both copies of the collision word. -/
def movingOrderedWait_hardProjection (S : Sectors H) (h a : ℝ) (j stage : ℕ) : Op H :=
  ((movingOrderedWait_hardMeasurements h ((2 : ℝ)^j)).spectral S).P
    (movingOrderedWait_hardRegion a j stage)

theorem movingOrderedWait_hardProjection_projection (S : Sectors H) (h a : ℝ) (j stage : ℕ) :
    IsStarProjection (movingOrderedWait_hardProjection S h a j stage) := by
  let A := (movingOrderedWait_hardMeasurements h ((2 : ℝ)^j)).spectral S
  let D := movingOrderedWait_hardRegion a j stage
  let hD := movingOrderedWait_hardRegion_measurable a j stage
  change IsStarProjection (A.P D)
  exact ⟨by change A.P D * A.P D = A.P D; rw [← A.inter D D hD hD,inter_self],A.symm D hD⟩

theorem movingOrderedWait_hardProjection_norm (S : Sectors H) (h a : ℝ) (j stage : ℕ) :
    ‖movingOrderedWait_hardProjection S h a j stage‖ ≤ 1 := by
  let A := (movingOrderedWait_hardMeasurements h ((2 : ℝ)^j)).spectral S
  let D := movingOrderedWait_hardRegion a j stage
  let hD := movingOrderedWait_hardRegion_measurable a j stage
  change ‖A.P D‖ ≤ 1
  rw [← boundedInd A hD]
  refine boundedNorm A (indBB hD) zero_le_one fun x => ?_
  change ‖ind D x‖ ≤ (1 : ℝ)
  by_cases hx : x ∈ D <;> simp [ind,hx]

theorem movingOrderedWait_hardProjection_wave (S : Sectors H) (h a : ℝ) (j stage n : ℕ)
    (v : H.E) :
    ∀ᵐ k ∂volume, S.wave n (movingOrderedWait_hardProjection S h a j stage v) k =
      ind (movingOrderedWait_hardRegion a j stage)
        ((freeTotal h k).1, (n : ℝ), ∑ i, movingOrderedWait_hardWeight h ((2 : ℝ)^j) (k i)) •
        S.wave n v k := by
  unfold movingOrderedWait_hardProjection
  rw [← boundedInd _ (movingOrderedWait_hardRegion_measurable a j stage)]
  exact (movingOrderedWait_hardMeasurements h ((2 : ℝ)^j)).spectral_bounded S
    (indBB (movingOrderedWait_hardRegion_measurable a j stage)) n v

/-- Measured energy weights commute with the collision restriction
before factoring, at every occupation on the original carrier. -/
theorem movingOrderedWait_hardProjection_commutes (S : Sectors H) (h a : ℝ) (j stage : ℕ)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute (movingOrderedWait_hardProjection S h a j stage) ((S.fock h).energy.bounded f) := by
  ext v : 1
  let R := movingOrderedWait_hardProjection S h a j stage
  let F := (S.fock h).energy.bounded f
  change R (F v) = F (R v)
  apply S.ext
  intro n
  filter_upwards [movingOrderedWait_hardProjection_wave S h a j stage n (F v),
    movingOrderedWait_hardProjection_wave S h a j stage n v,
    Sectors.energy_bounded_wave S (h := h) hf n (R v),
    Sectors.energy_bounded_wave S (h := h) hf n v] with k hRF hR hFR hF
  rw [hRF,hF,hFR,hR,smul_smul,smul_smul,mul_comm]

theorem movingOrderedWait_hardProjection_commutes_graph (S : Sectors H) (h a : ℝ)
    (j stage m : ℕ) :
    Commute (movingOrderedWait_hardProjection S h a j stage) (graphInverse (S.fock h).energy m) :=
  movingOrderedWait_hardProjection_commutes S h a j stage (distinguishedGraphInverseSymbol_borel m)

theorem movingOrderedWait_hardProjection_support (S : Sectors H) (h a : ℝ) (j stage : ℕ) :
    let R := movingOrderedWait_hardProjection S h a j stage
    let P := (S.fock h).energy.P (trialShell a j)
    P*R = R ∧ R*P = R := by
  intro R P
  have hJ : MeasurableSet (trialShell a j) := measurableSet_Icc
  have hComm : Commute R P := by
    change Commute R ((S.fock h).energy.P (trialShell a j))
    rw [← boundedInd _ hJ]
    exact movingOrderedWait_hardProjection_commutes S h a j stage (indBB hJ)
  have hLeft : P*R = R := by
    ext v : 1
    change P (R v) = R v
    apply S.ext
    intro n
    have hP : ∀ᵐ k ∂volume, S.wave n (P (R v)) k =
        ind (trialShell a j) (freeTotal h k).1 • S.wave n (R v) k := by
      dsimp only [P]
      rw [← boundedInd _ hJ]
      exact Sectors.energy_bounded_wave S (h := h) (indBB hJ) n (R v)
    filter_upwards [hP,movingOrderedWait_hardProjection_wave S h a j stage n v] with k h₁ h₂
    rw [h₁,h₂]
    classical
    let x := ((freeTotal h k).1, (n : ℝ), ∑ i, movingOrderedWait_hardWeight h ((2 : ℝ)^j) (k i))
    change ind (trialShell a j) x.1 •
      (ind (movingOrderedWait_hardRegion a j stage) x • S.wave n v k) = _
    by_cases hx : x ∈ movingOrderedWait_hardRegion a j stage
    · have hShell : x.1 ∈ trialShell a j := hx.1
      rw [show ind (trialShell a j) x.1 = 1 by simp [ind,hShell],one_smul]
    · change _ = ind (movingOrderedWait_hardRegion a j stage) x • S.wave n v k
      simp [ind,hx]
  exact ⟨hLeft,hComm.eq.trans hLeft⟩

end QG.Scalar.Fields
