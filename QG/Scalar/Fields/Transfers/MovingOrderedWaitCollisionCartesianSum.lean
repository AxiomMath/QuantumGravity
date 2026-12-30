import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionComplementInput
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionCountSum
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularSeries

/-! Assembly of sharp Cartesian rows after normalization of the hard and
active-soft occupations. The two cutoffs count different lists. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering

abbrev CollisionCartesianL2 (V : Set Space3) (h r : ℝ) (p b d : ℕ) :=
  Lp (EuclideanSpace ℂ (Spins p × Spins (b+d))) 2
    (movingOrderedWait_collisionCartesianMeasure V h r p b d)

abbrev CollisionCartesianRows (V : Set Space3) (h r : ℝ) (o i b a l : ℕ) :=
  ∀ s d : ℕ, CollisionCartesianL2 V h r (s+i) (l+a) d →L[ℂ]
    CollisionCartesianL2 V h r (s+o) (l+b) d

variable {H : Hilbert} {h₀ : ℝ} (F : Fock H h₀) {V : Set Space3}
  (hV : MeasurableSet V) {h r : ℝ} (hSoft : V ⊆ movingOrderedWait_softBand h r)

private theorem collisionCartesianInput_norm_le_proj (p b d : ℕ) (v : H.E) :
    ‖movingOrderedWait_collisionCartesianInput F hV h r hSoft p b d v‖ ≤
      ‖trialAnnularProjection F hV p (b+d) v‖ := by
  rw [movingOrderedWait_collisionCartesianInput_norm]
  refine (norm_Lp_toLp_restrict_le _ _).trans_eq ?_
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [trialAnnularFockLabelledInput_norm_sq, trialAnnularProjection_norm_sq]

private theorem collisionCartesianInput_norm_le_one (p b d : ℕ) :
    ‖movingOrderedWait_collisionCartesianInput F hV h r hSoft p b d‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, movingOrderedWait_collisionCartesianInput_norm]
  exact (norm_Lp_toLp_restrict_le _ _).trans
    ((trialAnnularFockLabelledInput F hV p (b+d)).le_of_opNorm_le
      (trialAnnularFockLabelledInput_norm_le F hV p (b+d)) v |>.trans_eq (one_mul _))

private theorem collisionCartesianInput_annular (p b d : ℕ) (v : H.E) :
    movingOrderedWait_collisionCartesianInput F hV h r hSoft p b d
      (trialAnnularProjection F hV p (b+d) v) =
    movingOrderedWait_collisionCartesianInput F hV h r hSoft p b d v := by
  simp only [movingOrderedWait_collisionCartesianInput, movingOrderedWait_collisionComplementInput,
    ContinuousLinearMap.comp_apply, smul_apply, trialAnnularProjection, mul_apply_eq_comp,
    trialAnnularFockLabelledInput_number, trialAnnularFockLabelledInput_activeCount]

private theorem collisionCartesianInput_adjoint_annular (p b d : ℕ)
    (u : CollisionCartesianL2 V h r p b d) :
    trialAnnularProjection F hV p (b+d)
      ((movingOrderedWait_collisionCartesianInput F hV h r hSoft p b d).adjoint u) =
    (movingOrderedWait_collisionCartesianInput F hV h r hSoft p b d).adjoint u := by
  let T := movingOrderedWait_collisionCartesianInput F hV h r hSoft p b d
  let P := trialAnnularProjection F hV p (b+d)
  have hT : T.comp P = T := ContinuousLinearMap.ext (collisionCartesianInput_annular F hV hSoft p b d)
  have hP : P.adjoint = P := (trialAnnularProjection_selfAdjoint F hV p (b+d)).adjoint_eq
  have he := congrArg ContinuousLinearMap.adjoint hT
  rw [ContinuousLinearMap.adjoint_comp, hP] at he
  exact DFunLike.congr_fun he u

variable (o i b a l : ℕ) {B : ℝ}

/-- Both Cartesian endpoints include their exact hard binomial
normalization. The sole remaining coefficient is the divided soft
ladder on the participating annulus. -/
def movingOrderedWait_collisionCartesianSlice (T : CollisionCartesianRows V h r o i b a l)
    (z : ℕ × ℕ) : Op H :=
  if (z.1 : ℝ) ≤ B*r^2 then
    (trialDividedLadderFactor r o i z.1 : ℂ) •
      (movingOrderedWait_collisionCartesianInput F hV h r hSoft (z.1+o) (l+b) z.2).adjoint.comp
        ((T z.1 z.2).comp
          (movingOrderedWait_collisionCartesianInput F hV h r hSoft (z.1+i) (l+a) z.2))
  else 0

set_option maxHeartbeats 850000 in
private theorem collisionCartesianSlice_out (T : CollisionCartesianRows V h r o i b a l)
    (z : ℕ × ℕ) (v : H.E) :
    trialAnnularProjection F hV (z.1+o) (z.2+(l+b))
      (movingOrderedWait_collisionCartesianSlice F hV hSoft o i b a l (B := B) T z v) =
      movingOrderedWait_collisionCartesianSlice F hV hSoft o i b a l (B := B) T z v := by
  unfold movingOrderedWait_collisionCartesianSlice
  split_ifs
  · let L := movingOrderedWait_collisionCartesianInput F hV h r hSoft (z.1+o) (l+b) z.2
    let u := T z.1 z.2
      (movingOrderedWait_collisionCartesianInput F hV h r hSoft (z.1+i) (l+a) z.2 v)
    let α : ℂ := trialDividedLadderFactor r o i z.1
    let P := trialAnnularProjection F hV (z.1+o) (z.2+(l+b))
    change P (α • L.adjoint u) = α • L.adjoint u
    have hEq := congrArg (fun n => trialAnnularProjection F hV (z.1+o) n (L.adjoint u))
      (Nat.add_comm z.2 (l+b))
    have hP : P (L.adjoint u) = L.adjoint u :=
      hEq.trans (collisionCartesianInput_adjoint_annular F hV hSoft (z.1+o) (l+b) z.2 u)
    exact (P.map_smul α (L.adjoint u)).trans (congrArg (α • ·) hP)
  · simp only [zero_apply, map_zero]

variable {C : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B) (hC : 0 ≤ C)
variable (T : CollisionCartesianRows V h r o i b a l) (hT : ∀ s d, ‖T s d‖ ≤ C)

include hr hB hC hT in
private theorem collisionCartesianSlice_bound (z : ℕ × ℕ) (v : H.E) :
    ‖movingOrderedWait_collisionCartesianSlice F hV hSoft o i b a l (B := B) T z v‖^2 ≤
      (trialAnnularRowPrice B o i C)^2 *
        ‖trialAnnularProjection F hV (z.1+i) (z.2+(l+a)) v‖^2 := by
  unfold movingOrderedWait_collisionCartesianSlice
  split_ifs with hz
  · let u := movingOrderedWait_collisionCartesianInput F hV h r hSoft (z.1+i) (l+a) z.2 v
    let L := (movingOrderedWait_collisionCartesianInput F hV h r hSoft (z.1+o) (l+b) z.2).adjoint
    let P := trialAnnularProjection F hV (z.1+i) (z.2+(l+a))
    have hL : ‖L‖ ≤ 1 := by
      dsimp only [L]
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact collisionCartesianInput_norm_le_one F hV hSoft _ _ _
    have hu : ‖u‖ ≤ ‖P v‖ := by
      dsimp only [u,P]
      rw [add_comm z.2 (l+a)]
      exact collisionCartesianInput_norm_le_proj F hV hSoft _ _ _ _
    have hTu : ‖L (T z.1 z.2 u)‖ ≤ C * ‖P v‖ :=
      (L.le_of_opNorm_le hL _).trans ((one_mul _).trans_le
        (((T z.1 z.2).le_of_opNorm_le (hT z.1 z.2) u).trans (mul_le_mul_of_nonneg_left hu hC)))
    have hK : 0 ≤ (B+(o : ℝ)+(i : ℝ))^(o+i) := by positivity
    change ‖(trialDividedLadderFactor r o i z.1 : ℂ) • L (T z.1 z.2 u)‖^2 ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    calc
      _ ≤ ((B+(o : ℝ)+(i : ℝ))^(o+i)) * (C * ‖P v‖)^2 :=
        mul_le_mul (trialDividedLadderFactor_sq_le hr hB o i z.1 hz)
          ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr hTu)
          (sq_nonneg _) hK
      _ = _ := by
        simp only [trialAnnularRowPrice, mul_pow, Real.sq_sqrt hK]
        ring
  · simp only [zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

/-- Sum the separated row over every unchanged soft occupation with
one common price. The slot indices count the active soft spectators
and the inactive soft spectators independently. -/
def movingOrderedWait_collisionCartesianSum : Op H :=
  movingOrderedWait_collisionCountSum F hV o i (l+b) (l+a)
    (movingOrderedWait_collisionCartesianSlice F hV hSoft o i b a l (B := B) T)
    (collisionCartesianSlice_out F hV hSoft o i b a l T)
    (collisionCartesianSlice_bound F hV hSoft o i b a l hr hB hC T hT)
    (by unfold trialAnnularRowPrice; positivity)

theorem movingOrderedWait_collisionCartesianSum_norm :
    ‖movingOrderedWait_collisionCartesianSum F hV hSoft o i b a l hr hB hC T hT‖ ≤
      trialAnnularRowPrice B o i C :=
  movingOrderedWait_collisionCountSum_norm F hV o i (l+b) (l+a) _ _ _ _

theorem movingOrderedWait_collisionCartesianSum_hasSum (v : H.E) :
    HasSum (fun z => movingOrderedWait_collisionCartesianSlice F hV hSoft o i b a l (B := B) T z v)
      (movingOrderedWait_collisionCartesianSum F hV hSoft o i b a l hr hB hC T hT v) :=
  movingOrderedWait_collisionCountSum_hasSum F hV o i (l+b) (l+a) _ _ _ _ v


private theorem collisionCartesianSlice_adjoint (z : ℕ × ℕ)
    (T' : CollisionCartesianRows V h r i o a b l) (hAdj : ∀ s d, (T s d).adjoint = T' s d) :
    (movingOrderedWait_collisionCartesianSlice F hV hSoft o i b a l (B := B) T z).adjoint =
      movingOrderedWait_collisionCartesianSlice F hV hSoft i o a b l (B := B) T' z := by
  by_cases hz : (z.1 : ℝ) ≤ B*r^2
  · simp only [movingOrderedWait_collisionCartesianSlice, ite_eq_left hz, map_smulₛₗ,
      Complex.conj_ofReal, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      hAdj, ContinuousLinearMap.comp_assoc]
    congr 1
    simp only [trialDividedLadderFactor, Nat.add_comm o i, mul_comm (↑(z.1+i).factorial : ℝ)]
  · simp only [movingOrderedWait_collisionCartesianSlice, ite_eq_right hz, map_zero]

theorem movingOrderedWait_collisionCartesianSum_adjoint
    (T' : CollisionCartesianRows V h r i o a b l)
    {C' : ℝ} (hC' : 0 ≤ C') (hT' : ∀ s d, ‖T' s d‖ ≤ C')
    (hAdj : ∀ s d, (T s d).adjoint = T' s d) :
    (movingOrderedWait_collisionCartesianSum F hV hSoft o i b a l hr hB hC T hT).adjoint =
      movingOrderedWait_collisionCartesianSum F hV hSoft i o a b l hr hB hC' T' hT' :=
  movingOrderedWait_collisionCountSum_adjoint F hV o i (l+b) (l+a) _ _ _ _ _ _ _ _
    (fun z => collisionCartesianSlice_adjoint F hV hSoft o i b a l T z T' hAdj)

/-- A strong limit on every exact Cartesian row is sufficient for the
strong limit of the production sum over both soft occupations. -/
theorem movingOrderedWait_collisionCartesianSum_tendsto {α : Type*} {L : Filter α}
    (U : α → CollisionCartesianRows V h r o i b a l) (hU : ∀ t s d, ‖U t s d‖ ≤ C)
    (v : H.E)
    (hLim : ∀ s d (u : CollisionCartesianL2 V h r (s+i) (l+a) d),
      Tendsto (fun t => U t s d u) L (𝓝 0)) :
    Tendsto (fun t => movingOrderedWait_collisionCartesianSum F hV hSoft o i b a l hr hB hC
      (U t) (hU t) v) L (𝓝 0) := by
  apply movingOrderedWait_collisionCountSum_tendsto F hV o i (l+b) (l+a)
    (by unfold trialAnnularRowPrice; positivity)
    (fun t => movingOrderedWait_collisionCartesianSlice F hV hSoft o i b a l (B := B) (U t))
    (fun t => collisionCartesianSlice_out F hV hSoft o i b a l (U t))
    (fun t => collisionCartesianSlice_bound F hV hSoft o i b a l hr hB hC (U t) (hU t)) v
  intro z
  by_cases hz : (z.1 : ℝ) ≤ B*r^2
  · let I := (movingOrderedWait_collisionCartesianInput F hV h r hSoft (z.1+o) (l+b) z.2).adjoint
    let u := movingOrderedWait_collisionCartesianInput F hV h r hSoft (z.1+i) (l+a) z.2 v
    have he := (I.continuous.tendsto 0).comp (hLim z.1 z.2 u)
    rw [map_zero] at he
    simpa only [movingOrderedWait_collisionCartesianSlice, ite_eq_left hz,
      smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply, smul_zero] using
      he.const_smul (trialDividedLadderFactor r o i z.1 : ℂ)
  · simp only [movingOrderedWait_collisionCartesianSlice, ite_eq_right hz, zero_apply]
    exact tendsto_const_nhds


end QG.Scalar.Fields
