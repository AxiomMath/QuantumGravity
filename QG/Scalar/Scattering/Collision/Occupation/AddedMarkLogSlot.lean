import QG.Scalar.Scattering.Collision.Occupation.MarkedLogSlotBound
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryLogJet
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedCoeff
import QG.Scalar.Scattering.Radial.RadialHardDilation

/-! Logarithmic variation of the physical added mark at fixed conserving shell shapes. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private rest_smul_total from QG.Scalar.Scattering.Radial.RadialHardDilation
open private boostTo_smul from QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
open private nullVec_smul_nonneg from QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates
open private total_restMomenta from QG.Scalar.Scattering.Collision.Occupation.MarkedBoostedBound
open private measurable_parameter_deriv from QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeMeasurable
open private shellAt_rest_dilation fixedTotalSpinCoeff_rest
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryLogJet

/-- Unit rest momenta of active legs, expressed in their common pair frame. -/
def markedUnitMomenta {r : ℕ} (P : Four) (q : Shell r) : Shell r :=
  fun l => (invariantMass P)⁻¹ • (rest P (nullVec (q l))).2

private theorem total_markedUnitMomenta {r : ℕ} {P : Four} (hP : P ∈ futureCone)
    (q : Shell r) (hq : total q = P) : total (markedUnitMomenta P q) = (1, 0) := by
  have hm := invariantMass_pos_of_future P hP
  change total ((invariantMass P)⁻¹ • (fun l => (rest P (nullVec (q l))).2)) = _
  rw [total_smul _ (inv_nonneg.mpr hm.le), total_restMomenta P hP q hq]
  simp [Prod.smul_mk, hm.ne']

private theorem scaleMark_future {P : Four} (hP : P ∈ futureCone) {s : ℝ} (hs : 0 < s) :
    s • P ∈ futureCone := by
  change ‖P.2‖ < P.1 at hP
  change ‖s • P.2‖ < s * P.1
  rw [norm_smul, Real.norm_of_nonneg hs.le]
  exact mul_lt_mul_of_pos_left hP hs

private theorem rest_mark_smul {P : Four} (hP : P ∈ futureCone) {s : ℝ} (hs : 0 < s)
    (q : Space3) : (rest (s • P) (nullVec (s • q))).2 = s • (rest P (nullVec q)).2 := by
  rw [rest_smul_total hs hP, nullVec_smul_nonneg hs.le]
  change (boostTo (P.1, -P.2) (s • nullVec q)).2 = _
  rw [boostTo_smul]
  rfl

theorem markedWindow_smul_eq_radial (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (hp : total p ∈ futureCone)
    {s : ℝ} (hs : 0 < s) :
    markedWindow A c (s • p) (s • q) a =
      markedRadialWindow A c (markedUnitMomenta (total p) p)
        (markedUnitMomenta (total p) q) a (s * invariantMass (total p)) := by
  let P := total p
  let m := invariantMass P
  have hm := invariantMass_pos_of_future P hp
  have ht : total (s • p) = s • P := total_smul s hs.le p
  have hW := markedWindow_eq_rest A c (s • p) (s • q) a
    (invariantMass_pos_of_future _ (ht.symm ▸ scaleMark_future hp hs))
  refine hW.trans ?_
  have he {r : ℕ} (v : Shell r) :
      (fun l => (rest (total (s • p)) (nullVec ((s • v) l))).2) =
        (s * m) • markedUnitMomenta P v := by
    funext l
    rw [ht, Pi.smul_apply, rest_mark_smul hp hs]
    simp only [Pi.smul_apply, markedUnitMomenta, smul_smul]
    rw [mul_assoc, mul_inv_cancel₀ hm.ne', mul_one]
  rw [he p, he q]
  exact markedWindow_rest_dilate A c _ _ a (total_markedUnitMomenta hp p rfl)
    (mul_pos hs hm)

private def addedMarkSpinTree (c : Constants) (p : Shell 2) (q : Shell 3)
    (a : Fin 3) (i : Spins 2) (j : Spins 3) : ℂ :=
  match j a with
  | .inl _ => if allScalar i ∧ (∀ b ≠ a, j b = sc) then 0 else
      treeEntry c p q i j / Real.sqrt 12
  | .inr _ => 0

private theorem smul_addedMarkSlot_eq (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3)
    {s : ℝ} (hs : 0 < s) :
    s • addedMarkSlot A c (s • p) (s • q) a i j =
      (s^3 * markedWindow A c (s • p) (s • q) a) • addedMarkSpinTree c p q a i j := by
  unfold addedMarkSlot addedMarkSpinTree
  cases hj : j a with
  | inr u => simp
  | inl u =>
    split_ifs
    · simp
    · simp only [treeEntry_dilate c s hs, Complex.real_smul, Complex.ofReal_mul,
        Complex.ofReal_pow]
      ring

/-- The actual mass-normalized added slot is smooth along every conserving
timelike active pair shape, including the shapes on the cutoff boundary. -/
theorem contDiff_addedMarkLogSlot (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3)
    (hp : total p ∈ futureCone) (k : ℕ) :
    ContDiff ℝ k (fun h : ℝ => Real.exp h •
      addedMarkSlot A c (Real.exp h • p) (Real.exp h • q) a i j) := by
  simp_rw [smul_addedMarkSlot_eq A c p q a i j (Real.exp_pos _),
    markedWindow_smul_eq_radial A c p q a hp (Real.exp_pos _)]
  rw [contDiff_iff_contDiffAt]
  intro h
  have he : ContDiffAt ℝ k (fun u : ℝ => Real.exp u) h := by fun_prop
  have hm : ContDiffAt ℝ k (fun u : ℝ => Real.exp u * invariantMass (total p)) h :=
    he.mul contDiffAt_const
  have hw := contDiffAt_markedRadialWindow A c
    (markedUnitMomenta (total p) p) (markedUnitMomenta (total p) q) a k
    (mul_pos (Real.exp_pos h) (invariantMass_pos_of_future _ hp))
  have hw' : ContDiffAt ℝ k (fun u : ℝ =>
      markedRadialWindow A c (markedUnitMomenta (total p) p) (markedUnitMomenta (total p) q) a
        (Real.exp u * invariantMass (total p))) h := by
    change ContDiffAt ℝ k
      (markedRadialWindow A c (markedUnitMomenta (total p) p) (markedUnitMomenta (total p) q) a ∘
        fun u : ℝ => Real.exp u * invariantMass (total p)) h
    exact hw.comp h hm
  exact ((he.pow 3).mul hw').smul (contDiffAt_const (c := addedMarkSpinTree c p q a i j))

/-- Relative logarithmic jets are functions on the physical active shells.
Outside the timelike active support the Wick form uses the zero extension. -/
def addedMarkRelativeLogSlot (A : CollisionData) (c : Constants) (k : ℕ)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3) : ℂ :=
  if total p ∈ futureCone then
    iteratedDeriv k (fun h : ℝ => Real.exp h •
      addedMarkSlot A c (Real.exp h • p) (Real.exp h • q) a i j) 0
  else 0

set_option maxHeartbeats 800000 in
theorem measurable_addedMarkRelativeLogSlot (A : CollisionData) (c : Constants) (k : ℕ)
    (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    Measurable (fun z : Shell 2 × Shell 3 => addedMarkRelativeLogSlot A c k z.1 z.2 a i j) := by
  let F (h : ℝ) (z : Shell 2 × Shell 3) :=
    if total z.1 ∈ futureCone then Real.exp h •
      addedMarkSlot A c (Real.exp h • z.1) (Real.exp h • z.2) a i j else 0
  have hM : Measurable (fun w : ℝ × (Shell 2 × Shell 3) => F w.1 w.2) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · have ht : Measurable (total : Shell 2 → Four) := by unfold total nullVec; fun_prop
      have hc : MeasurableSet futureCone :=
        measurableSet_lt continuous_snd.norm.measurable measurable_fst
      exact ((ht.comp measurable_fst).comp measurable_snd) hc
    · let X := ℝ × (Shell 2 × Shell 3)
      have he : Measurable (fun w : X => Real.exp w.1) :=
        Real.continuous_exp.measurable.comp measurable_fst
      have hp : Measurable (fun w : X => w.2.1) := measurable_fst.comp measurable_snd
      have hq : Measurable (fun w : X => w.2.2) := measurable_snd.comp measurable_snd
      have hpe : Measurable (fun w : X => Real.exp w.1 • w.2.1) := he.smul hp
      have hqe : Measurable (fun w : X => Real.exp w.1 • w.2.2) := he.smul hq
      let K (z : Shell 2 × Shell 3) := addedMarkSlot A c z.1 z.2 a i j
      let g (w : X) : Shell 2 × Shell 3 := (Real.exp w.1 • w.2.1, Real.exp w.1 • w.2.2)
      have hg : Measurable g := hpe.prodMk hqe
      have hKm : Measurable K := measurable_addedMarkSlot A c a i j
      have hK : Measurable (K ∘ g) := hKm.comp hg
      change Measurable (fun w : X => Real.exp w.1 • (K ∘ g) w)
      exact he.smul hK
  have hS (z) (n : ℕ) : ContDiff ℝ n (fun h => F h z) := by
    by_cases hz : total z.1 ∈ futureCone
    · simpa only [F, ite_eq_left hz] using contDiff_addedMarkLogSlot A c z.1 z.2 a i j hz n
    · simp [F, hz, contDiff_const]
  have hJ (n : ℕ) :
      Measurable (fun w : ℝ × (Shell 2 × Shell 3) => iteratedDeriv n (fun h => F h w.2) w.1) := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using hM
    | succ n hn =>
      simp only [iteratedDeriv_succ]
      exact measurable_parameter_deriv (fun h z => iteratedDeriv n (fun u => F u z) h)
        hn (fun z => (hS z (n+1)).differentiable_iteratedDeriv' n)
  have he (z : Shell 2 × Shell 3) :
      iteratedDeriv k (fun h => F h z) 0 = addedMarkRelativeLogSlot A c k z.1 z.2 a i j := by
    by_cases hz : total z.1 ∈ futureCone
    · simp only [F, addedMarkRelativeLogSlot, ite_eq_left hz]
    · simp only [F, addedMarkRelativeLogSlot, ite_eq_right hz, iteratedDeriv_fun_const_zero]
  have hzero : Measurable (fun z : Shell 2 × Shell 3 => ((0 : ℝ), z)) :=
    measurable_const.prodMk measurable_id
  simp_rw [← he]
  change Measurable ((fun w : ℝ × (Shell 2 × Shell 3) =>
      iteratedDeriv k (fun h => F h w.2) w.1) ∘
    (fun z : Shell 2 × Shell 3 => ((0 : ℝ), z)))
  exact (hJ k).comp hzero

end QG.Scalar.Scattering
