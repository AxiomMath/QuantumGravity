import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialBundleCuts
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialJointSpectrum
import QG.Scalar.Scattering.PhaseSpace.MomentumDisintegration
import QG.Scalar.Scattering.PhaseSpace.MomentumFibreUniqueness
import QG.Scalar.Fields.Occupation.TripleForm

/-! Fine decisions of the installed joint resolution in the physical Cartesian bundle. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding TopologicalSpace
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre MomentumBundle)
open BindingSourceFubini (indicatorL2 indicatorL2_ae)
open private isSelfAdjoint_of_idempotent_norm_le_one from QG.Scalar.Fields.Occupation.TripleForm
open private charge_count_commutes trialBundleLift_adjoint from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialBundleCuts

variable {c : Constants} (x : Realized c)

private def momentumIndicator {B : Set Space3} (hB : MeasurableSet B) :
    MomentumBundle →L[ℂ] MomentumBundle :=
  LinearMap.mkContinuous
    { toFun := indicatorL2 hB
      map_add' := fun v w => by
        apply Lp.ext
        filter_upwards [indicatorL2_ae hB (v+w), indicatorL2_ae hB v, indicatorL2_ae hB w,
          Lp.coeFn_add v w, Lp.coeFn_add (indicatorL2 hB v) (indicatorL2 hB w)]
          with P h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₅]
        simp only [Pi.add_apply]
        rw [h₂, h₃]
        by_cases hp : P ∈ B
        · rw [indicator_of_mem hp, indicator_of_mem hp, indicator_of_mem hp, h₄, Pi.add_apply]
        · simp only [indicator_of_notMem hp, add_zero]
      map_smul' := fun z v => by
        apply Lp.ext
        filter_upwards [indicatorL2_ae hB (z • v), indicatorL2_ae hB v,
          Lp.coeFn_smul z v, Lp.coeFn_smul z (indicatorL2 hB v)] with P h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply]
        rw [h₁, h₄, Pi.smul_apply, h₂]
        by_cases hp : P ∈ B
        · rw [indicator_of_mem hp, indicator_of_mem hp, h₃, Pi.smul_apply]
        · simp only [indicator_of_notMem hp, smul_zero] }
    1 (by
      intro u
      change ‖indicatorL2 hB u‖ ≤ 1 * ‖u‖
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [indicatorL2_ae hB u] with P hP
      rw [hP]
      by_cases hp : P ∈ B <;> simp [hp])

private theorem momentumIndicator_selfAdjoint {B : Set Space3} (hB : MeasurableSet B) :
    IsSelfAdjoint (momentumIndicator hB) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪indicatorL2 hB u, v⟫_ℂ = ⟪u, indicatorL2 hB v⟫_ℂ
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [indicatorL2_ae hB u, indicatorL2_ae hB v] with P hu hv
  rw [hu, hv]
  by_cases hp : P ∈ B <;> simp [hp]

private theorem trialMomentumCut_selfAdjoint (B : Set Space3) (hB : MeasurableSet B) :
    IsSelfAdjoint (trialMomentumCut x B hB) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (x.F.charge.symm _ (measurable_snd hB))) u.val v.val

private theorem trialBundleLift_local (T : trialPositive x →L[ℂ] trialPositive x)
    (hT : ∀ (B : Set Space3) (hB : MeasurableSet B), Commute T (trialMomentumCut x B hB)) :
    ∀ (B : Set Space3) (hB : MeasurableSet B) (u : MomentumBundle),
      trialBundleLift x T (indicatorL2 hB u) = indicatorL2 hB (trialBundleLift x T u) := by
  intro B hB u
  let J := (trialPositiveBundle x).toContinuousLinearMap
  let C := trialMomentumCut x B hB
  let I := momentumIndicator hB
  have hJ : I ∘L J = J ∘L C := by
    apply ContinuousLinearMap.ext
    intro v
    exact (trialPositiveBundle_momentumCut x B hB v).symm
  have hJ' : J.adjoint ∘L I = C ∘L J.adjoint := by
    have he := congrArg ContinuousLinearMap.adjoint hJ
    have hI : I.adjoint = I := (momentumIndicator_selfAdjoint hB).adjoint_eq
    have hC : C.adjoint = C := (trialMomentumCut_selfAdjoint x B hB).adjoint_eq
    simpa only [ContinuousLinearMap.adjoint_comp, hI, hC] using he
  change J (T (J.adjoint (I u))) = I (J (T (J.adjoint u)))
  rw [show J.adjoint (I u) = C (J.adjoint u) from DFunLike.congr_fun hJ' u,
    show T (C (J.adjoint u)) = C (T (J.adjoint u)) from DFunLike.congr_fun (hT B hB).eq _,
    show I (J (T (J.adjoint u))) = J (C (T (J.adjoint u))) from DFunLike.congr_fun hJ _]

variable {W : RadialDelay.Windows} {a : ℝ} {m : ℕ}

private theorem active_kills_vacuum (A : CellRegion.Data x W a m) :
    A.active * x.F.number.P {(0 : ℝ)} = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change A.active (x.F.number.P {(0 : ℝ)} v) = 0
  apply wave_extensionality x.F
  intro n
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hzero : x.F.wave n 0 =ᵐ[volume] 0 := by
    simpa only [zero_smul, S] using S.wave_smul n 0 (0 : x.H.E)
  filter_upwards [A.wave n (x.F.number.P {(0 : ℝ)} v),
    x.F.count {(0 : ℝ)} (measurableSet_singleton _) n v, hzero]
    with k h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  by_cases hn : n = 0
  · subst n
    have he : k ∉ CellRegion.activeSet c W A.profiles a A.carrierStart m 0 := by
      rintro ⟨i,hi,h⟩
      have hcount : 5 ≤ 0 := h.2.2.1
      omega
    simp [he]
  · have hh : (n : ℝ) ∉ ({0} : Set ℝ) := by
      intro he
      apply hn
      exact_mod_cast (show (n : ℝ) = 0 from he)
    simp only [hh, ite_false, ite_self, Pi.zero_apply]

private theorem trialEvent_commutes_vacuum (A : CellRegion.Data x W a m)
    (J : Spectral x.H Four)
    (hOutside : ∀ D, MeasurableSet D →
      J.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    {D : Set Four} (hD : MeasurableSet D) : Commute (J.P D) (x.F.number.P {(0 : ℝ)}) := by
  let N := x.F.number.P {(0 : ℝ)}
  have hQN : (1 - A.active) * N = N := by
    rw [sub_mul, one_mul, active_kills_vacuum x A, sub_zero]
  have h := congrArg (· * N) (hOutside D hD)
  simp only [mul_assoc, hQN] at h
  have hAdj := congrArg star h
  have hN : star N = N := (x.F.number.symm _ (measurableSet_singleton (0 : ℝ))).star_eq
  have hAdj' : N * J.P D = N * x.F.charge.P D := by
    simpa only [star_mul, hN, (J.symm _ hD).star_eq, (x.F.charge.symm _ hD).star_eq] using hAdj
  exact h.trans ((charge_count_commutes x hD (measurableSet_singleton (0 : ℝ))).eq.trans hAdj'.symm)

private theorem trialPositiveRestrict_commutes {T U : Op x.H}
    (hT : Commute T (x.F.number.P {(0 : ℝ)})) (hU : Commute U (x.F.number.P {(0 : ℝ)}))
    (hTU : Commute T U) : Commute (trialPositiveRestrict x T hT) (trialPositiveRestrict x U hU) := by
  apply ContinuousLinearMap.ext
  intro v
  exact Subtype.ext (DFunLike.congr_fun hTU.eq v.val)

/-- Each event of the installed joint spectrum disintegrates in the same
physical Cartesian momentum bundle. The field acts by zero off the positive
physical Fock range, inherited from the global lift. -/
theorem exists_installedTrialEventFibre (A : CellRegion.Data x W a m)
    (J : Spectral x.H Four)
    (hOutside : ∀ D, MeasurableSet D →
      J.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (hSpatial : ∀ B : Set Space3, MeasurableSet B →
      J.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B))
    {D : Set Four} (hD : MeasurableSet D) :
    ∃ L : Space3 → InternalFibre →L[ℂ] InternalFibre,
      (∀ v, StronglyMeasurable (fun P => L P v)) ∧
      (∀ᵐ P ∂volume, IsStarProjection (L P)) ∧
      ∀ u : MomentumBundle, trialBundleLift x
        (trialPositiveRestrict x (J.P D) (trialEvent_commutes_vacuum x A J hOutside hD)) u
        =ᵐ[volume] fun P => L P (u P) := by
  let : SeparableSpace InternalFibre := BindingSourceBasis.internalSeparable
  let : MeasurableSpace InternalFibre := borel InternalFibre
  let : BorelSpace InternalFibre := ⟨rfl⟩
  let T := trialPositiveRestrict x (J.P D) (trialEvent_commutes_vacuum x A J hOutside hD)
  have hT (B : Set Space3) (hB : MeasurableSet B) : Commute T (trialMomentumCut x B hB) := by
    apply trialPositiveRestrict_commutes
    rw [← hSpatial B hB]
    exact projectionsCommute J hD (measurable_snd hB)
  let P := trialBundleLift x T
  have hTIdem : T * T = T := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    have he := (J.inter D D hD hD).symm
    rw [inter_self] at he
    exact DFunLike.congr_fun he v.val
  have hTSymm : IsSelfAdjoint T := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (J.symm D hD)) u.val v.val
  have hPIdem : P * P = P := by
    show trialBundleLift x T * trialBundleLift x T = trialBundleLift x T
    rw [← trialBundleLift_mul, hTIdem]
  have hPSymm : IsSelfAdjoint P := by
    change P.adjoint = P
    exact (trialBundleLift_adjoint x T).trans (congrArg (trialBundleLift x) hTSymm.adjoint_eq)
  have hPN : ‖P‖ ≤ 1 := IsStarProjection.norm_le _ ⟨hPIdem, hPSymm⟩
  obtain ⟨L, hNorm, hMeas, hAction⟩ := exists_momentum_disintegration P (trialBundleLift_local x T hT)
  have hIdem : ∀ᵐ p : Space3 ∂volume, L p * L p = L p := by
    apply ae_eq_of_momentumBundle_action
    intro u
    have hu := DFunLike.congr_fun hPIdem u
    change P (P u) = P u at hu
    filter_upwards [hAction u, hAction (P u)] with p h₁ h₂
    change L p (L p (u p)) = L p (u p)
    rw [← h₁, ← h₂, hu]
  refine ⟨L, fun v => (hMeas v).stronglyMeasurable, ?_, hAction⟩
  filter_upwards [hIdem] with p hp
  exact ⟨hp, isSelfAdjoint_of_idempotent_norm_le_one hp ((hNorm p).trans hPN)⟩

end QG.Scalar.Scattering
