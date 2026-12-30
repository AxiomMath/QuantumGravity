import QG.Scalar.Measurements.NullFaces.Charts.FaceWardLiteralWave
import QG.Scalar.Measurements.NullFaces.Charts.FlatDiamond

/-! Spacetime zero germs of the signed compact Ward wave at the vacuum rim. -/

noncomputable section

open Filter Set
open scoped Topology
open MeasureTheory

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Fields QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private flatDiamond_vacuum vacuum_reaches_displacement from QG.Scalar.Measurements.NullFaces.Charts.FlatDiamond

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {b : ℝ}
  {D : Diamond e b (0 : Label)}

private theorem vacuumWard_locus_bound {J : Source} (hJ : completeIn D J) :
    ∃ s < b, ∀ q ∈ locus J, ‖q.2‖ + |q.1| ≤ s := by
  have hK : IsCompact (locus J) := hJ.1.1.1.union hJ.1.2.1
  by_cases h : (locus J).Nonempty
  · obtain ⟨q,hq,hmax⟩ := hK.exists_isMaxOn h (continuous_snd.norm.add continuous_fst.abs).continuousOn
    have hDom := hJ.2 hq
    rw [flatDiamond_domain] at hDom
    exact ⟨_,hDom,fun _ h => hmax h⟩
  · exact ⟨b - 1,by linarith,fun q hq => (h ⟨q,hq⟩).elim⟩

/-- On the vacuum diamond, central slices belong to every stationary
graph ball because the public evolution is zero in the weighted class. -/
theorem faceWard_vacuumStationaryBall (B : StationaryEnergy c) {t : ℝ} (ht : t ∈ D.slab) :
    inBall B.radius (e.flow (energyData c (0 : Label)) t) := by
  obtain ⟨d,hd,hy,hsize,htime⟩ := diamond_regular_date ht
  have hRestart : QG.Canonical.restart e [((0 : Label),0)] 0 = 0 := by
    simp [QG.Canonical.restart,QG.Canonical.follow]
  rw [hRestart] at hy hsize
  have hFlow : e.flow 0 t =ᵐ[volume] 0 :=
    ((e.evolution 0 d hy hsize hd).2.1 _ (zero_development e EventuallyEq.rfl _) _ htime).symm
  have hZero : inBall B.radius (0 : Amp) := ⟨x_zero 2,by rw [xNorm_zero]; exact B.positive⟩
  simpa only [energyData_zero] using (QG.Canonical.RegularSlices.inBall_congr hFlow).mpr hZero

/-- On the canonical zero-label diamond, the compact source and both
one-sided causal images stay away from one spacetime neighbourhood of
the full physical rim sphere. The original signed Green difference
therefore has both zero germs in every rim direction. -/
theorem faceWard_vacuumGreenDifference_rim {J R A : Source} (hJ : completeIn D J)
    (hR : Green c D.g D.field D.slab J R true) (hA : Green c D.g D.field D.slab J A false) :
    ∃ U : Set Four, IsOpen U ∧ rimSphere b ⊆ U ∧
      (∀ p ∈ U, (A - R).1 p = 0 ∧ (A - R).2 p = 0) ∧
      ∀ n : Angle, ZeroPerturbationGerm (A - R) (0,b • n.val) := by
  obtain ⟨s,hs,hK⟩ := vacuumWard_locus_bound hJ
  let U : Set Four := Prod.fst ⁻¹' D.slab ∩ {p | s < ‖p.2‖ - |p.1|}
  have hU : IsOpen U := (D.regular.1.preimage continuous_fst).inter
    (isOpen_lt continuous_const (continuous_snd.norm.sub continuous_fst.abs))
  have hRim : rimSphere b ⊆ U := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    change t = 0 at ht
    change ‖y‖ = b at hy
    subst t
    exact ⟨D.regular.2.1 ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩,by simpa [hy] using hs⟩
  have hExclude (p : Four) (hp : p ∈ U) (q : Four) (hq : q ∈ locus J) :
      ¬ Reaches D.g D.slab q p ∧ ¬ Reaches D.g D.slab p q := by
    have hTriangle := norm_add_le q.2 (p.2 - q.2)
    rw [add_sub_cancel] at hTriangle
    have hS : s < ‖p.2‖ - |p.1| := hp.2
    rw [flatDiamond_vacuum D]
    constructor
    · intro h
      linarith only [vacuum_reaches_displacement h,hTriangle,hS,hK q hq,
        le_abs_self p.1,neg_le_abs q.1]
    · intro h
      have hd := vacuum_reaches_displacement h
      rw [norm_sub_rev] at hd
      linarith only [hd,hTriangle,hS,hK q hq,neg_le_abs p.1,le_abs_self q.1]
  have hZero (p : Four) (hp : p ∈ U) : (A - R).1 p = 0 ∧ (A - R).2 p = 0 := by
    have ha : (A.1 p,A.2 p) = 0 := by
      by_contra! h
      obtain ⟨q,hq,hReach⟩ := (hA.2 p hp.1).2.2 h
      exact (hExclude p hp q hq).2 hReach
    have hr : (R.1 p,R.2 p) = 0 := by
      by_contra! h
      obtain ⟨q,hq,hReach⟩ := (hR.2 p hp.1).2.2 h
      exact (hExclude p hp q hq).1 hReach
    exact ⟨sub_eq_zero.mpr ((congrArg Prod.fst ha).trans (congrArg Prod.fst hr).symm),
      sub_eq_zero.mpr ((congrArg Prod.snd ha).trans (congrArg Prod.snd hr).symm)⟩
  refine ⟨U,hU,hRim,hZero,fun n => ?_⟩
  have hn : ‖n.val‖ = 1 := by simp
  have hb := D.regular.2.2.2.2.1
  have hIn : (0,b • n.val) ∈ rimSphere b :=
    ⟨rfl,by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hb,hn]⟩
  have hN := hU.mem_nhds (hRim hIn)
  exact ⟨mem_of_superset hN fun p hp => (hZero p hp).1,mem_of_superset hN fun p hp => (hZero p hp).2⟩

end QG.Scalar.Laboratory
