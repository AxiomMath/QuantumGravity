import QG.Scalar.Scattering.Collision.Occupation.PhysicalBareExitDerivatives
import QG.Scalar.Scattering.Collision.Occupation.MarkedLogSquare

/-! The differentiated added-mark column before the normalized output map. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private restLogTotal from QG.Scalar.Scattering.Collision.Occupation.PhysicalBareExitDerivatives
open private unitPair unit_total_future from QG.Scalar.Scattering.Collision.Occupation.MarkedLogSquare
open private opposite_eq_smul_unit from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornKernel
open private shellAt_rest_dilation from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryLogJet
open private scaleMark_future from QG.Scalar.Scattering.Collision.Occupation.AddedMarkLogSlot
open private measurable_parameter_deriv from QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeMeasurable

private def markedExitEntry (A : CollisionData) (c : Constants) (x : ℝ)
    (z : AngularIndex × MarkedRestIndex) : ℂ :=
  invariantMass (restLogTotal c x) • markedRestKernel A c (restLogTotal c x) z.1 z.2

private theorem unitPair_val_eq (u : Angle) : (unitPair u).val = opposite 1 u.val :=
  boostedRestPair_at_rest one_pos u

private theorem markedExitEntry_eq (A : CollisionData) (c : Constants) (x : ℝ)
    (z : AngularIndex × MarkedRestIndex) :
    markedExitEntry A c x z = ∑ a : Fin 3,
      let m := Real.exp (logMassOfLogCollision c x)
      m • addedMarkSlot A c (m • (unitPair z.1.1).val)
        (m • z.2.1.val) a ![sc, Sum.inl z.1.2] z.2.2 := by
  unfold markedExitEntry restLogTotal
  rw [markedRestKernel, restShellAt, shellAt_rest_dilation _ (Real.exp_pos _),
    boostedRestPair_at_rest (Real.exp_pos _), opposite_eq_smul_unit,
    ← unitPair_val_eq, invariantMass_rest _ (Real.exp_nonneg _),
    marked_true_sub_false_eq_sum_addedMarkSlot, Finset.smul_sum]

private theorem contDiff_markedExitEntry (A : CollisionData) (c : Constants) (k : ℕ)
    (z : AngularIndex × MarkedRestIndex) : ContDiff ℝ k (fun x => markedExitEntry A c x z) := by
  simp_rw [markedExitEntry_eq, Fin.sum_univ_three]
  have h (a : Fin 3) : ContDiff ℝ k (fun x =>
      let m := Real.exp (logMassOfLogCollision c x)
      m • addedMarkSlot A c (m • (unitPair z.1.1).val)
        (m • z.2.1.val) a ![sc, Sum.inl z.1.2] z.2.2) := by
    have hF := contDiff_addedMarkLogSlot A c (unitPair z.1.1).val z.2.1.val a
      ![sc, Sum.inl z.1.2] z.2.2
      (show total (unitPair z.1.1).val ∈ futureCone by rw [restShapes_total]; exact unit_total_future) k
    exact hF.comp ((contDiff_id.div_const 2).sub contDiff_const)
  exact ((h 0).add (h 1)).add (h 2)

/-- The differential order (k) preserves the scalar-first mark and the
square-root phase factor of the actual three-particle exit. -/
def markedExitLogJet (A : CollisionData) (c : Constants) (k : ℕ) (x : ℝ)
    (z : AngularIndex × MarkedRestIndex) : ℂ :=
  iteratedDeriv k (fun y => markedExitEntry A c y z) x

theorem hasDerivAt_markedExitLogJet (A : CollisionData) (c : Constants) (k : ℕ) (x : ℝ)
    (z : AngularIndex × MarkedRestIndex) :
    HasDerivAt (fun y => markedExitLogJet A c k y z) (markedExitLogJet A c (k+1) x z) x := by
  simp only [markedExitLogJet, iteratedDeriv_succ]
  exact ((contDiff_markedExitEntry A c (k+1) z).differentiable_iteratedDeriv' k x).hasDerivAt

theorem measurable_markedExitLogJet (A : CollisionData) (c : Constants) (k : ℕ) :
    Measurable (fun zx : ℝ × (AngularIndex × MarkedRestIndex) =>
      markedExitLogJet A c k zx.1 zx.2) := by
  induction k with
  | zero =>
    have hT : Measurable (restLogTotal c) := by unfold restLogTotal logMassOfLogCollision; fun_prop
    have hM : Measurable (fun P : Four => invariantMass P) := by unfold invariantMass minkowski; fun_prop
    have hK := (measurable_markedRestKernel A c).comp ((hT.comp measurable_fst).prodMk measurable_snd)
    have hS := (hM.comp (hT.comp measurable_fst)).smul hK
    change Measurable (fun z : ℝ × (AngularIndex × MarkedRestIndex) => markedExitEntry A c z.1 z.2) at hS
    simpa only [markedExitLogJet, iteratedDeriv_zero] using hS
  | succ k ih =>
    simp only [markedExitLogJet, iteratedDeriv_succ]
    exact measurable_parameter_deriv (fun h z => markedExitLogJet A c k h z) ih
      (fun z => (contDiff_markedExitEntry A c (k+1) z).differentiable_iteratedDeriv' k)

private theorem mul_relativeSlot_eq (A : CollisionData) (c : Constants)
    {m : ℝ} (hm : 0 < m) (p : RestShapes 0) (q : RestShapes 1)
    (a : Fin 3) (i : Spins 2) (j : Spins 3) (k : ℕ) :
    m • addedMarkRelativeLogSlot A c k (m • p.val) (m • q.val) a i j =
      iteratedDeriv k (fun h : ℝ => (m * Real.exp h) •
        addedMarkSlot A c ((m * Real.exp h) • p.val) ((m * Real.exp h) • q.val) a i j) 0 := by
  have hp : total (m • p.val) ∈ futureCone := by
    rw [total_smul _ hm.le, restShapes_total]
    exact scaleMark_future unit_total_future hm
  rw [addedMarkRelativeLogSlot, ite_eq_left hp]
  rw [← iteratedDeriv_const_smul (contDiff_addedMarkLogSlot A c (m • p.val) (m • q.val) a i j hp k).contDiffAt]
  apply congrArg (fun F => iteratedDeriv k F 0)
  funext h
  simp only [Pi.smul_apply, smul_smul, mul_comm (Real.exp h) m]

/-- Each slot is differentiated in the exact normalization used in the
sharp rest-phase coarea estimate. -/
theorem markedExitLogJet_eq_slots (A : CollisionData) (c : Constants) (k : ℕ) (x : ℝ)
    (z : AngularIndex × MarkedRestIndex) :
    let m := Real.exp (logMassOfLogCollision c x)
    markedExitLogJet A c k x z = ∑ a : Fin 3, (1/2 : ℝ)^k •
      iteratedDeriv k (fun h : ℝ => (m * Real.exp h) •
        addedMarkSlot A c ((m * Real.exp h) • (unitPair z.1.1).val)
          ((m * Real.exp h) • z.2.1.val) a ![sc, Sum.inl z.1.2] z.2.2) 0 := by
  intro m
  have he := iteratedDeriv_markedPhysicalRestEntry_logCollision A c k x z.1 z.2
  change markedExitLogJet A c k x z = _ at he
  rw [he, ← unitPair_val_eq]
  exact Finset.sum_congr rfl fun a _ => by
    rw [← smul_smul, mul_relativeSlot_eq A c (Real.exp_pos _) _ _ a _ _ k]

/-- A positive lower mass on a log interval converts the slot envelope
to a local uniform bound. The bound below also retains the explicit
low-mass dependence of the pointwise envelope. -/
theorem exists_markedExitLogJet_pointwise (A : CollisionData) (c : Constants)
    (k : ℕ) (hA : A.Rs ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, ∀ x : ℝ,
      let m := Real.exp (logMassOfLogCollision c x)
      let z := c.vertex * m
      z < 1 → ∀ v, ‖markedExitLogJet A c k x v‖ ≤
        3 * (C * m^3 * (1 + Real.log (1/z))^b / z^6) := by
  obtain ⟨C,hC,b,hslot⟩ := exists_bound_iteratedDeriv_markedRestSlot A c k hA
  refine ⟨C,hC,b,?_⟩
  intro x m z hz v
  have hm : 0 < m := Real.exp_pos _
  have hz0 : 0 < z := mul_pos (vertex_pos c) hm
  have hL : 0 ≤ 1 + Real.log (1/z) :=
    add_nonneg zero_le_one (Real.log_nonneg ((le_div_iff₀ hz0).mpr (by simpa using hz.le)))
  let B := C * m^3 * (1 + Real.log (1/z))^b
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rw [markedExitLogJet_eq_slots]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin 3, B / z^6 := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
      have h := hslot (unitPair v.1.1) v.2.1 a ![sc, Sum.inl v.1.2] v.2.2 m hm hz
      dsimp only at h
      refine h.trans ?_
      split_ifs with hs
      · exact div_le_div_of_nonneg_left hB (pow_pos hz0 _) hs.1
      · exact div_nonneg hB (pow_nonneg hz0.le _)
    _ = _ := by simp [B, nsmul_eq_mul]

end QG.Scalar.Scattering
