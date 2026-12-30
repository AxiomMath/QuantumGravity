import QG.Scalar.Scattering.SoftLimits.Packets.SoftRecoil
import QG.Scalar.Scattering.Shifts.HardShiftTransport
import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreDilation
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! The direction entering the energy change depends smoothly on the
hard total and the outgoing rest axis, uniformly in the soft direction. -/

noncomputable section
open Set Metric
open scoped ContDiff InnerProductSpace Topology NNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private contDiffAt_timelike_boost contDiffAt_rest_leg contDiffAt_unit_direction
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftRecoil
open private unitDirection_pos_smul from QG.Scalar.Scattering.Collision.Occupation.MarkedRestRadial
open private smul_mem_futureCone_iff from QG.Scalar.Scattering.Collision.Occupation.OccupationFibreDilation

private def softAxis (i : Fin 2) (x : Four × Space3) : Space3 :=
  unitDirection (boostTo x.1 (restLeg x.1 x.2 i)).2

private theorem softAxis_rest (i : Fin 2) (P : Four) (hP : P ∈ futureCone) (n : Angle) :
    softAxis i (P,n.val) = unitDirection (boostedRestPair P n i) := by
  change unitDirection (boostTo P (restLeg P n.val i)).2 = _
  rw [hardShiftRestLeg_eq_nullVec _ hP]
  rfl

private theorem softAxis_lipschitz (i : Fin 2) {K : Set Four} (hK : IsCompact K)
    (hP : K ⊆ futureCone) :
    ∃ C : ℝ≥0, LipschitzOnWith C (softAxis i) (K ×ˢ sphere (0:Space3) 1) := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hK.prod (isCompact_sphere _ _)) ?_
  rintro ⟨P,n⟩ ⟨hp,hn⟩
  have hT : P ∈ futureCone := hP hp
  have hTotal : ContDiffAt ℝ ∞ (Prod.fst : Four × Space3 → Four) (P,n) :=
    contDiff_fst.contDiffAt
  have hLeg := contDiffAt_rest_leg hTotal contDiff_snd.contDiffAt hT i
  have hb := contDiffAt_timelike_boost hTotal hLeg hT
  have hne : (boostTo P (restLeg P n i)).2 ≠ 0 := by
    let u : Angle := ⟨n,hn⟩
    rw [show restLeg P n i = _ from hardShiftRestLeg_eq_nullVec _ hT u i]
    exact (massShell_boostedRestPair P hT u).1 i
  have hdiff : ContDiffAt ℝ ∞ (softAxis i) (P,n) :=
    contDiffAt_unit_direction (contDiff_snd.contDiffAt.comp _ hb) hne
  obtain ⟨C,T,hT,hLip⟩ := (hdiff.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  exact ⟨C,T,mem_nhdsWithin_of_mem_nhds hT,hLip⟩

private theorem softAngle_chart {P : Four} (hP : P ∈ futureCone) {q : Space3}
    (hcomp : P - nullVec q ∈ futureCone) (n : Angle) (i : Fin 2) {a : ℝ} (ha : 0 < a) :
    emissionAngle (hardShiftTriple P q n) i =
      1 - ⟪softAxis i (a⁻¹ • P,n.val),unitDirection q⟫_ℝ := by
  have hY := (smul_mem_futureCone_iff (inv_pos.mpr ha) _).mpr hP
  rw [softAxis_rest _ _ hY,boostedRestPair_smul (inv_pos.mpr ha) _ hP,
    Pi.smul_apply,unitDirection_pos_smul _ (inv_pos.mpr ha)]
  rw [emissionAngle,nominal,hardShiftTriple_total hP hcomp,hardShiftTriple_direction hP hcomp,
    hardShiftRestLeg_eq_nullVec _ hP,show hardShiftTriple P q n 2 = q from Fin.snoc_last _ _]
  rfl

/-- A uniform angular Lipschitz price on the hard chart. Only the
energy and direction vary in the sampling column. -/
theorem hardShift_soft_angle (i : Fin 2) {K : Set Four} (hK : IsCompact K)
    (hcone : K ⊆ futureCone) :
    ∃ C ≥ (0:ℝ), ∃ δ > (0:ℝ), ∀ {a e t : ℝ}, 0 < a → ∀ (v q : Space3) (n n₀ : Angle),
      a⁻¹ • ((e,v) : Four) ∈ K → |t-e| / a + ‖q‖ / a ≤ δ →
      |emissionAngle (hardShiftTriple (e,v) q n) i -
        emissionAngle (hardShiftTriple (t,v) q n₀) i| ≤
        C * max (|t-e| / a) ‖n.val - n₀.val‖ := by
  obtain ⟨δ,hδ,hK'⟩ := hK.exists_cthickening_subset_open isOpen_futureCone hcone
  obtain ⟨C,hC⟩ := softAxis_lipschitz i hK.cthickening hK'
  refine ⟨C,C.coe_nonneg,δ,hδ,?_⟩
  intro a e t ha v q n n₀ hV hs
  let X : Four := (e,v)
  let Y : Four := (t,v)
  let f (z : Four) := a⁻¹ • z
  have hd : dist (f Y) (f X) = |t-e|/a := by
    rw [dist_eq_norm,show f Y - f X = a⁻¹ • (Y-X) from (smul_sub _ _ _).symm,
      norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,← div_eq_inv_mul]
    simp [X,Y,Prod.norm_def]
  have hq (P : Four) : dist (f (P - nullVec q)) (f P) = ‖q‖/a := by
    unfold f
    rw [dist_eq_norm,smul_sub,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr ha).le,← div_eq_inv_mul]
    simp [nullVec,Prod.norm_def]
  have hx : f X ∈ cthickening δ K := self_subset_cthickening _ hV
  have hy : f Y ∈ cthickening δ K :=
    mem_cthickening_of_dist_le _ _ _ _ hV (hd.trans_le
      ((le_add_of_nonneg_right (by positivity)).trans hs))
  have hsub (P : Four) (h : dist (f P) (f X) ≤ |t-e| / a) :
      P - nullVec q ∈ futureCone := by
    apply (smul_mem_futureCone_iff (inv_pos.mpr ha) _).mp
    apply hK'
    refine mem_cthickening_of_dist_le _ (f X) _ _ hV ?_
    exact (dist_triangle _ (f P) _).trans ((add_le_add (hq P).le h).trans
      ((add_comm _ _).trans_le hs))
  have hp := (smul_mem_futureCone_iff (inv_pos.mpr ha) _).mp (hK' hx)
  have ht := (smul_mem_futureCone_iff (inv_pos.mpr ha) _).mp (hK' hy)
  rw [softAngle_chart hp (hsub X (by rw [dist_self]; positivity)) n i ha,
    softAngle_chart ht (hsub Y hd.le) n₀ i ha,sub_sub_sub_cancel_left,
    abs_sub_comm,← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (norm_unitDirection_le_one q)).trans ?_)
  rw [← dist_eq_norm]
  have h := hC.dist_le_mul (f X,n.val) ⟨hx,n.property⟩ (f Y,n₀.val) ⟨hy,n₀.property⟩
  rw [Prod.dist_eq,dist_comm (f X),hd,dist_eq_norm n.val n₀.val] at h
  exact h

end QG.Scalar.Scattering
