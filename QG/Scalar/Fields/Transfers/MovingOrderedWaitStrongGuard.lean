import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionProjection

/-! The measured strong guard on the two ordinary ordered branches. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Scattering Canonical.CellRegion
open Canonical.RadialDelay
open private dyadRegion_measurable softLambda softGamma softAngle softAverage softAverageWeight
  softAverageWeight_measurable trialSoftSymbol trialSoftSymbol_bound trialSoftSymbol_borel
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private theta_measurable weightedEnergy_measurable vectorV_measurable
  from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveCarrier
open private window_perm carrier_perm weightedEnergy_perm vectorV_perm
  from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private delayEnergy_perm from QG.Scalar.Scattering.Delay.DelayPieceProjection
open private trialSoftRegion_energy from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSoftShell
open private Sectors.energy_bounded_wave from QG.Boson.JointFlight

variable {c : Constants} {M : UpperMesh}

/-- The guard tests the two additional derivatives of all soft legs in
the common annular enlargement, with the prescribed plateau endpoints. -/
def movingOrderedWait_strongProfile (t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t-25)/39)

theorem movingOrderedWait_strongProfile_low {t : ℝ} (ht : t ≤ 25) :
    movingOrderedWait_strongProfile t = 1 := by
  rw [movingOrderedWait_strongProfile, Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]

theorem movingOrderedWait_strongProfile_high {t : ℝ} (ht : 64 ≤ t) :
    movingOrderedWait_strongProfile t = 0 := by
  rw [movingOrderedWait_strongProfile, Real.smoothTransition.one_of_one_le (by linarith),sub_self]

private theorem strongProfile_range (t : ℝ) :
    movingOrderedWait_strongProfile t ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

private theorem strongProfile_measurable : Measurable movingOrderedWait_strongProfile :=
  measurable_const.sub ((Real.smoothTransition.contDiff (n := 0)).continuous.measurable.comp
    ((measurable_id.sub_const (25 : ℝ)).div_const 39))

/-- The full original strong multiplier before the separate
upper-subtracted mass gate. The outside predicate retains both window
exclusions and the lower occupation test. -/
def movingOrderedWait_strongWeight (d : Design c M) (F : Profiles) (a start : ℝ)
    (i : ℕ) (zeta : ℝ → ℝ) {n : ℕ} (k : Shell n) : ℝ :=
  let r := scale i
  let j := d.windows.stage r
  if dyadRegion c d.windows F a start i k then
    movingOrderedWait_strongProfile
        (weightedEnergy c r (fun z => (1+z^2)^2 * zeta z^2) k / a) *
      softLambda a (U c F j r k) * softGamma (D c F j r k / F.epsilon j) *
      Real.sin (softAngle (softAverage c F j a r k))
  else 0

private theorem strongWeight_measurable (d : Design c M) (F : Profiles) (a start : ℝ)
    (i : ℕ) {zeta : ℝ → ℝ} (hzeta : Measurable zeta) (n : ℕ) :
    Measurable (movingOrderedWait_strongWeight d F a start i zeta : Shell n → ℝ) := by
  let r := scale i
  let j := d.windows.stage r
  have hU : Measurable (U c F j r : Shell n → ℝ) :=
    weightedEnergy_measurable c r (((F.lambdaSmooth j 0).continuous.measurable).pow_const 2) n
  have hV : Measurable (V c F j r : Shell n → ℝ) :=
    weightedEnergy_measurable c r ((theta_measurable F j).pow_const 2) n
  have hD : Measurable (D c F j r : Shell n → ℝ) :=
    (hV.pow_const 2).sub ((vectorV_measurable c F j n r).norm.pow_const 2)
  have hA : Measurable (softAverage c F j a r : Shell n → ℝ) := by
    unfold softAverage
    apply (weightedEnergy_measurable c r
      (((theta_measurable F j).pow_const 2).mul (softAverageWeight_measurable j)) n).div
    exact hV.add ((((Real.smoothTransition.contDiff (n := 0)).continuous.measurable.comp
      (((hV.const_mul 16).div_const a).sub_const 1)).const_sub 1).const_mul (a/16))
  have hL : Measurable (softLambda a ∘ U c F j r : Shell n → ℝ) :=
    (Real.smoothTransition.contDiff (n := 0)).continuous.measurable.comp
      (((hU.const_mul 8).div_const a).sub_const 1)
  have hG : Measurable (fun k : Shell n => softGamma (D c F j r k / F.epsilon j)) :=
    (Real.smoothTransition.contDiff (n := 0)).continuous.measurable.comp
      (((hD.div_const _).div_const 2).sub_const 1)
  have hθ : Measurable (softAngle ∘ softAverage c F j a r : Shell n → ℝ) :=
    ((Real.smoothTransition.contDiff (n := 0)).continuous.measurable.comp
      ((hA.const_mul 2).sub_const (1/2))).const_mul (Real.pi/2)
  have hh : Measurable (fun z : ℝ => (1+z^2)^2 * zeta z^2) :=
    ((measurable_const.add (measurable_id.pow_const 2)).pow_const 2).mul (hzeta.pow_const 2)
  have hS := strongProfile_measurable.comp ((weightedEnergy_measurable c r hh n).div_const a)
  exact (hS.mul hL |>.mul hG |>.mul (Real.measurable_sin.comp hθ)).ite
    (dyadRegion_measurable d F a start i n) measurable_const

private theorem strongWeight_perm (d : Design c M) (F : Profiles) (a start : ℝ)
    (i : ℕ) (zeta : ℝ → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    movingOrderedWait_strongWeight d F a start i zeta (k ∘ σ) =
      movingOrderedWait_strongWeight d F a start i zeta k := by
  simp only [movingOrderedWait_strongWeight,dyadRegion,window_perm,carrier_perm,delayEnergy_perm,
    U,D,V,softAverage,weightedEnergy_perm,vectorV_perm]
  split_ifs <;> simp_all

private theorem strongWeight_bound (d : Design c M) (F : Profiles) (a start : ℝ)
    (i : ℕ) (zeta : ℝ → ℝ) {n : ℕ} (k : Shell n) :
    |movingOrderedWait_strongWeight d F a start i zeta k| ≤ 1 := by
  unfold movingOrderedWait_strongWeight
  split_ifs
  · have h (t : ℝ) : |Real.smoothTransition t| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact Real.smoothTransition.le_one t
    have hh (t : ℝ) : |movingOrderedWait_strongProfile t| ≤ 1 := by
      rw [abs_of_nonneg (strongProfile_range t).1]
      exact (strongProfile_range t).2
    simp only [abs_mul]
    calc
      _ ≤ ((1:ℝ)*1*1)*1 := by
        gcongr
        · exact hh _
        · exact h _
        · exact h _
        · exact Real.abs_sin_le_one _
      _ = _ := by norm_num
  · simp

private def strongObservable (d : Design c M) (F : Profiles) (a start : ℝ)
    (i : ℕ) (zeta : ℝ → ℝ) (hzeta : Measurable zeta) : ShellObservable ℝ :=
  ⟨fun _ => movingOrderedWait_strongWeight d F a start i zeta,
    strongWeight_measurable d F a start i hzeta,fun _ => strongWeight_perm d F a start i zeta⟩

/-- This bounded diagonal reading can be used on either ordered branch
without imposing the hard collision count on the soft field. -/
def movingOrderedWait_strongGuard (S : Sectors H) (d : Design c M) (F : Profiles)
    (a start : ℝ) (i : ℕ) (zeta : ℝ → ℝ) (hzeta : Measurable zeta) : Op H :=
  ((strongObservable d F a start i zeta hzeta).spectral S).bounded (trialSoftSymbol 1)

theorem movingOrderedWait_strongGuard_wave (S : Sectors H) (d : Design c M) (F : Profiles)
    (a start : ℝ) (i : ℕ) (zeta : ℝ → ℝ) (hzeta : Measurable zeta) (n : ℕ) (v : H.E) :
    S.wave n (movingOrderedWait_strongGuard S d F a start i zeta hzeta v) =ᵐ[volume]
      fun k => (movingOrderedWait_strongWeight d F a start i zeta k : ℂ) • S.wave n v k := by
  filter_upwards [(strongObservable d F a start i zeta hzeta).spectral_bounded S
    (trialSoftSymbol_borel zero_le_one) n v] with k hk
  rw [movingOrderedWait_strongGuard,hk]
  have h := abs_le.mp (strongWeight_bound d F a start i zeta k)
  simp only [strongObservable,trialSoftSymbol,min_eq_left h.2,max_eq_right h.1]

theorem movingOrderedWait_strongGuard_norm (S : Sectors H) (d : Design c M) (F : Profiles)
    (a start : ℝ) (i : ℕ) (zeta : ℝ → ℝ) (hzeta : Measurable zeta) :
    ‖movingOrderedWait_strongGuard S d F a start i zeta hzeta‖ ≤ 1 :=
  boundedNorm _ (trialSoftSymbol_borel zero_le_one) zero_le_one (trialSoftSymbol_bound zero_le_one)

theorem movingOrderedWait_strongGuard_selfAdjoint (S : Sectors H) (d : Design c M) (F : Profiles)
    (a start : ℝ) (i : ℕ) (zeta : ℝ → ℝ) (hzeta : Measurable zeta) :
    IsSelfAdjoint (movingOrderedWait_strongGuard S d F a start i zeta hzeta) := by
  change (movingOrderedWait_strongGuard S d F a start i zeta hzeta).adjoint = _
  rw [movingOrderedWait_strongGuard,boundedAdj _ (trialSoftSymbol_borel zero_le_one)]
  congr 1
  funext t
  exact Complex.conj_ofReal _

/-- The full guard commutes with every bounded Borel multiplier of
free energy, including the signed free group and the graph inverse. -/
theorem movingOrderedWait_strongGuard_commutes (S : Sectors H) (d : Design c M) (F : Profiles)
    (a start : ℝ) (i : ℕ) (zeta : ℝ → ℝ) (hzeta : Measurable zeta)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute (movingOrderedWait_strongGuard S d F a start i zeta hzeta)
      ((S.fock c.hbar).energy.bounded f) := by
  let R := movingOrderedWait_strongGuard S d F a start i zeta hzeta
  let U := (S.fock c.hbar).energy.bounded f
  apply ContinuousLinearMap.ext
  intro v
  change R (U v) = U (R v)
  apply S.ext
  intro n
  filter_upwards [movingOrderedWait_strongGuard_wave S d F a start i zeta hzeta n (U v),
    movingOrderedWait_strongGuard_wave S d F a start i zeta hzeta n v,
    Sectors.energy_bounded_wave S hf n (R v), Sectors.energy_bounded_wave S hf n v]
      with k hRU hR hUR hU
  rw [hRU,hUR,hR,hU,smul_comm]

/-- The support of the whole guard is the original physical shell,
with the dimensionless cutoff converted using the same Planck mass. -/
theorem movingOrderedWait_strongGuard_energy_support (S : Sectors H) (d : Design c M)
    (F : Profiles) (a start : ℝ) (i : ℕ) (zeta : ℝ → ℝ) (hzeta : Measurable zeta) :
    let R := movingOrderedWait_strongGuard S d F a start i zeta hzeta
    let P := (S.fock c.hbar).energy.P (trialShell (c.mass*a) i)
    P*R = R ∧ R*P = R := by
  intro R P
  let B := trialShell (c.mass*a) i
  have hB : MeasurableSet B := measurableSet_Icc
  have hP : P = (S.fock c.hbar).energy.bounded (ind B) := (boundedInd _ hB).symm
  have hComm : Commute R P := hP ▸
    movingOrderedWait_strongGuard_commutes S d F a start i zeta hzeta (indBB hB)
  have hLeft : P*R = R := by
    apply ContinuousLinearMap.ext
    intro v
    change P (R v) = R v
    rw [hP]
    apply S.ext
    intro n
    filter_upwards [Sectors.energy_bounded_wave S (indBB hB) n (R v),
      movingOrderedWait_strongGuard_wave S d F a start i zeta hzeta n v] with k he hR
    rw [he,hR]
    by_cases hk : dyadRegion c d.windows F a start i k
    · have hE : (freeTotal c.hbar k).1 ∈ B := trialSoftRegion_energy hk
      simp [ind,hE]
    · simp [movingOrderedWait_strongWeight,hk]
  exact ⟨hLeft,hComm.eq.trans hLeft⟩

end QG.Scalar.Fields
