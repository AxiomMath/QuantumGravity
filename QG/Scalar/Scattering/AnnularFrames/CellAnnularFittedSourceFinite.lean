import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceProjection
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Finite rank of the original physical source span in each spatial fibre. -/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace QG.Scalar.Binding
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay Canonical.UpperClock
open BindingSourceBundle (InternalFibre MomentumBundle OccupationFibre)
open BindingSourceFubini (indicatorL2 indicatorL2_ae)
open private withoutVacuum withoutVacuum_wave from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalActiveFrame
open private charge_count_commutes trialBundleLift_adjoint from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialBundleCuts
open private trialBundleLift_local trialPositiveRestrict_commutes
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreResolution
open private jointEvent_empty from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents
open private trialSpatialChart_quasi trialNormalization from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
open private isSelfAdjoint_of_idempotent_norm_le_one from QG.Scalar.Fields.Occupation.TripleForm

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ} (R : Fit d V)
    (massFloor high : ℝ) (j : ℕ) {l : ℕ} (v : Fin l → x.H.E)

private theorem vacuum_mul_countCut (x : Realized c) (M : UpperMesh) (j : ℕ) :
    x.F.number.P {(0 : ℝ)} * countCut x M j = 0 := by
  change x.F.number.P {(0 : ℝ)} * x.F.number.P (Set.Icc 4 ((1 + M.edge (j+1)) ^ 12)) = 0
  have hd : ({(0 : ℝ)} : Set ℝ) ∩ Set.Icc 4 ((1 + M.edge (j+1)) ^ 12) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro t ⟨ht, hb⟩
    rw [Set.mem_singleton_iff.mp ht] at hb
    exact (by norm_num : ¬ (4 : ℝ) ≤ 0) hb.1
  rw [← x.F.number.inter _ _ (measurableSet_singleton _) measurableSet_Icc, hd, jointEvent_empty]

private theorem fittedSourceCellProjection_vacuum :
    fittedSourceCellProjection R massFloor high j v * x.F.number.P {(0 : ℝ)} = 0 ∧
    x.F.number.P {(0 : ℝ)} * fittedSourceCellProjection R massFloor high j v = 0 := by
  let Q := fittedSourceCellProjection R massFloor high j v
  let N := x.F.number.P {(0 : ℝ)}
  have hc : countCut x M j * Q = Q := (fittedSourceCellProjection_fixed R massFloor high j v).2.2.2.2.2
  have hNQ : N * Q = 0 := by
    rw [← hc, ← mul_assoc, vacuum_mul_countCut x M j, zero_mul]
  have hQN := congrArg star hNQ
  rw [star_mul, (fittedSourceCellProjection_isProjection R massFloor high j v).1.star_eq,
    (x.F.number.symm _ (measurableSet_singleton _)).star_eq, star_zero] at hQN
  exact ⟨hQN, hNQ⟩

private theorem fittedSourceCellProjection_vacuumCommute :
    Commute (fittedSourceCellProjection R massFloor high j v) (x.F.number.P {(0 : ℝ)}) :=
  let h := fittedSourceCellProjection_vacuum R massFloor high j v
  h.1.trans h.2.symm

private def fittedSourceCellTrial : trialPositive x →L[ℂ] trialPositive x :=
  trialPositiveRestrict x (fittedSourceCellProjection R massFloor high j v)
    (fittedSourceCellProjection_vacuumCommute R massFloor high j v)

private def toPhysicalMomentum (x : Realized c) : x.H.E →L[ℂ] MomentumBundle :=
  (trialPositiveBundle x).toContinuousLinearMap.comp
    ((1 - x.F.number.P {(0 : ℝ)}).codRestrict (trialPositive x)
      fun a => (withoutVacuum a).property)

private theorem toPhysicalMomentum_positive (a : trialPositive x) :
    toPhysicalMomentum x a.val = trialPositiveBundle x a := by
  apply congrArg (trialPositiveBundle x)
  apply Subtype.ext
  have h : x.F.number.P {(0 : ℝ)} a.val = 0 := a.property
  change a.val - x.F.number.P {(0 : ℝ)} a.val = a.val
  rw [h, sub_zero]

private theorem toPhysicalMomentum_spatial (a : x.H.E) (B : Set Space3) (hB : MeasurableSet B) :
    toPhysicalMomentum x (x.F.charge.P (Prod.snd ⁻¹' B) a) =
      indicatorL2 hB (toPhysicalMomentum x a) := by
  let D := x.F.charge.P (Prod.snd ⁻¹' B)
  let N := x.F.number.P {(0 : ℝ)}
  let p := withoutVacuum a
  have hDN := charge_count_commutes x (measurable_snd hB) (measurableSet_singleton (0 : ℝ))
  have h : withoutVacuum (D a) = trialMomentumCut x B hB p := by
    apply Subtype.ext
    change D a - N (D a) = D (a - N a)
    rw [map_sub, show N (D a) = D (N a) from DFunLike.congr_fun hDN.eq.symm a]
  change trialPositiveBundle x (withoutVacuum (D a)) = indicatorL2 hB (trialPositiveBundle x p)
  rw [h, trialPositiveBundle_momentumCut]

private def pointListSpan (g : Fin l → MomentumBundle) (P : Space3) : Submodule ℂ InternalFibre :=
  Submodule.span ℂ (Set.range fun a => g a P)

private instance pointListSpan_finite (g : Fin l → MomentumBundle) (P : Space3) :
    FiniteDimensional ℂ (pointListSpan g P) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

private def pointListSections (g : Fin l → MomentumBundle) : Submodule ℂ MomentumBundle where
  carrier := {u | ∀ᵐ P ∂volume, u P ∈ pointListSpan g P}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (E := InternalFibre) (p := 2) (μ := (volume : Measure Space3))]
      with P hP
    rw [hP, Pi.zero_apply]
    exact (pointListSpan g P).zero_mem
  add_mem' := by
    intro u z hu hz
    filter_upwards [hu, hz, Lp.coeFn_add u z] with P hp hq hsum
    rw [hsum, Pi.add_apply]
    exact (pointListSpan g P).add_mem hp hq
  smul_mem' := by
    intro a u hu
    filter_upwards [hu, Lp.coeFn_smul a u] with P hp hsmul
    rw [hsmul, Pi.smul_apply]
    exact (pointListSpan g P).smul_mem a hp

private theorem pointListSections_closed (g : Fin l → MomentumBundle) :
    IsClosed (pointListSections g : Set MomentumBundle) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u z hu hlim
  obtain ⟨f, _, hf⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  change ∀ᵐ P ∂volume, z P ∈ pointListSpan g P
  have hUF : ∀ᵐ P ∂volume, ∀ n : ℕ, u (f n) P ∈ pointListSpan g P := by
    exact ae_all_iff.mpr fun n => hu (f n)
  filter_upwards [hUF, hf] with P hP hlimP
  exact (pointListSpan g P).closed_of_finiteDimensional.mem_of_tendsto hlimP
    (Eventually.of_forall hP)

private theorem toPhysicalMomentum_in_pointList (u : x.H.E)
    (hu : u ∈ fittedSourceCellSpace R massFloor high j v) :
    ∀ᵐ P ∂volume, toPhysicalMomentum x u P ∈
      pointListSpan (fun a => toPhysicalMomentum x (fittedSourceCut R massFloor high j (v a))) P := by
  let K := fittedSourceCut R massFloor high j
  let J := toPhysicalMomentum x
  let g := fun a => J (K (v a))
  have h : fittedSourceCellSpace R massFloor high j v ≤ (pointListSections g).comap J.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, B, hB, rfl⟩
      change ∀ᵐ P ∂volume, J (x.F.charge.P (Prod.snd ⁻¹' B) (K (v a))) P ∈ pointListSpan g P
      rw [toPhysicalMomentum_spatial (K (v a)) B hB]
      filter_upwards [indicatorL2_ae hB (g a)] with P hP
      rw [hP]
      by_cases h : P ∈ B
      · rw [indicator_of_mem h]
        exact Submodule.subset_span (mem_range_self a)
      · rw [indicator_of_notMem h]
        exact (pointListSpan g P).zero_mem
    · exact (pointListSections_closed g).preimage J.continuous
  exact h hu

private theorem fittedSourceCut_bundle_one_zero (a : x.H.E) :
    ∀ᵐ P ∂volume, toPhysicalMomentum x (fittedSourceCut R massFloor high j a) P 0 = 0 := by
  let K := fittedSourceCut R massFloor high j
  let p := withoutVacuum (K a)
  have hw : x.F.wave 1 (K a) =ᵐ[volume] 0 := by
    have h := fittedSourceCut_wave R massFloor high j 1 a
    filter_upwards [h] with k hk
    exact hk.trans (ite_eq_right fun h => (by norm_num : ¬ (4 : ℝ) ≤ (1 : ℕ)) h.2.2.2.2.1)
  have hwa : ∀ᵐ P : Space3 ∂volume, ∀ᵐ q : Shell 0 ∂volume, fibreWave x (K a) P 0 q = 0 :=
    Measure.ae_ae_of_ae_prod ((trialSpatialChart_quasi c 0).ae (p := fun k => x.F.wave 1 (K a) k = 0) hw)
  filter_upwards [hwa, withoutVacuum_wave (K a) 0,
    ae_all_iff.mpr (trialPositiveBundle_ae x p 0)] with P hwa hwp hb
  change trialPositiveBundle x p P 0 = 0
  apply lp.ext
  funext s
  change trialPositiveBundle x p P 0 s = 0
  apply Lp.ext
  filter_upwards [hwp, hwa, hb s, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (Shell 0)))]
    with q h₁ h₂ h₃ h₄
  change trialPositiveBundle x p P 0 s q = _
  change trialPositiveBundle x p P 0 s q = (trialNormalization c : ℂ) * fibreWave x p.val P 0 q s at h₃
  have he : fibreWave x p.val P 0 q = 0 := h₁.trans h₂
  simp only [h₃, he, Pi.zero_apply, mul_zero, h₄]

/-- A finite spatially localized source list gives an orthogonal field
of pointwise finite rank. Its action uses the original Cartesian
positive-occupation bundle over Lebesgue physical spatial momentum. -/
theorem fittedSourceCellProjection_finite :
    ∃ A : Space3 → InternalFibre →L[ℂ] InternalFibre,
      (∀ w, StronglyMeasurable (fun P => A P w)) ∧
      (∀ u : MomentumBundle, trialBundleLift x (fittedSourceCellTrial R massFloor high j v) u
        =ᵐ[volume] fun P => A P (u P)) ∧
      (∀ᵐ P ∂volume, IsStarProjection (A P) ∧ FiniteDimensional ℂ (A P).toLinearMap.range ∧
        freeCellInternalCut c M j P * A P = A P ∧
          ∀ w ∈ (A P).toLinearMap.range, w 0 = 0) := by
  let : SeparableSpace InternalFibre := BindingSourceBasis.internalSeparable
  let : MeasurableSpace InternalFibre := borel InternalFibre
  let : BorelSpace InternalFibre := ⟨rfl⟩
  let T := fittedSourceCellTrial R massFloor high j v
  let Q := fittedSourceCellProjection R massFloor high j v
  let B := trialBundleLift x T
  have hT (D : Set Space3) (hD : MeasurableSet D) : Commute T (trialMomentumCut x D hD) := by
    apply trialPositiveRestrict_commutes
    exact fittedSourceCellProjection_commutes_spatial R massFloor high j v D hD
  have hQ := fittedSourceCellProjection_isProjection R massFloor high j v
  have hTi : T * T = T := by
    apply ContinuousLinearMap.ext
    intro u
    exact Subtype.ext (DFunLike.congr_fun hQ.2 u.val)
  have hTs : IsSelfAdjoint T := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u w
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hQ.1) u.val w.val
  have hBi : B * B = B := by
    change trialBundleLift x T * trialBundleLift x T = trialBundleLift x T
    rw [← trialBundleLift_mul, hTi]
  have hBs : IsSelfAdjoint B := by
    change (trialBundleLift x T).adjoint = trialBundleLift x T
    rw [trialBundleLift_adjoint, hTs.adjoint_eq]
  obtain ⟨A, hNorm, hMeas, hAction⟩ := exists_momentum_disintegration B (trialBundleLift_local x T hT)
  have hAi : ∀ᵐ P ∂volume, A P * A P = A P := by
    apply ae_eq_of_momentumBundle_action
    intro u
    have hu := DFunLike.congr_fun hBi u
    change B (B u) = B u at hu
    filter_upwards [hAction (B u), hAction u] with P h₁ h₂
    change A P (A P (u P)) = A P (u P)
    rw [← h₂, ← h₁, hu]
  let g := fun a => toPhysicalMomentum x (fittedSourceCut R massFloor high j (v a))
  let S := pointListSpan g
  have hS : ∀ᵐ P ∂volume, (S P).starProjection * A P = A P := by
    apply ae_eq_of_momentumBundle_action
    intro u
    let w := T ((trialPositiveBundle x).toContinuousLinearMap.adjoint u)
    have hw : B u = trialPositiveBundle x w := rfl
    have hm : w.val ∈ fittedSourceCellSpace R massFloor high j v :=
      (fittedSourceCellSpace R massFloor high j v).starProjection_apply_mem _
    have hmem := toPhysicalMomentum_in_pointList R massFloor high j v w.val hm
    rw [toPhysicalMomentum_positive w, ← hw] at hmem
    filter_upwards [hmem, hAction u] with P hp hact
    change (S P).starProjection (A P (u P)) = A P (u P)
    rw [← hact]
    exact (S P).starProjection_eq_self_iff.mpr hp
  have hC : ∀ᵐ P ∂volume, freeCellInternalCut c M j P * A P = A P := by
    apply ae_eq_of_momentumBundle_action
    intro u
    let w := T ((trialPositiveBundle x).toContinuousLinearMap.adjoint u)
    have hw : B u = trialPositiveBundle x w := rfl
    have hc : trialFreeCell x M j w = w := by
      apply Subtype.ext
      exact DFunLike.congr_fun (fittedSourceCellProjection_fixed R massFloor high j v).2.2.2.2.1 _
    have hca := trialPositiveBundle_freeCell x M j w
    rw [hc, ← hw] at hca
    filter_upwards [hca, hAction u] with P hm ha
    change freeCellInternalCut c M j P (A P (u P)) = A P (u P)
    rw [← ha]
    exact hm.symm
  have hzero : ∀ᵐ P ∂volume, ∀ a, g a P 0 = 0 :=
    ae_all_iff.mpr fun a => fittedSourceCut_bundle_one_zero R massFloor high j (v a)
  refine ⟨A, fun w => (hMeas w).stronglyMeasurable, hAction, ?_⟩
  have hBn := IsStarProjection.norm_le B ⟨hBi, hBs⟩
  filter_upwards [hAi, hS, hC, hzero] with P hI hspan hmask hz
  have hr : (A P).toLinearMap.range ≤ S P := by
    rintro _ ⟨w,rfl⟩
    exact (S P).starProjection_eq_self_iff.mp (DFunLike.congr_fun hspan w)
  refine ⟨⟨hI, isSelfAdjoint_of_idempotent_norm_le_one hI ((hNorm P).trans hBn)⟩,
    Submodule.finiteDimensional_of_le hr, hmask, ?_⟩
  have hSn : S P ≤ (lp.evalCLM ℂ OccupationFibre 2 0).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact hz a
  exact fun w hw => hSn (hr hw)

end QG.Scalar.Scattering.AnnularFrame
