import QG.Scalar.Geometry.Radial.Evolution.RadialSolveOverlap
import QG.Scalar.Geometry.MassVariation.MassRayScalarStrongBall
import QG.Scalar.Geometry.Normalization.VacuumMultiplierRigidity
import QG.Scalar.Geometry.MassVariation.UniformFrozenPrimal
import QG.Scalar.Geometry.CalibrationNative.NativeCoefficientPlacedCover
import QG.Scalar.Geometry.CalibrationNative.NativePositiveDilation
import QG.Scalar.Geometry.CalibrationNative.NativeCompactDateEntrance
import QG.Scalar.Fields.Energy.Traces.RegularEnergyTranslationSeparation
import QG.Scalar.Geometry.MassVariation.MixedCompactGraph

/-! Primal and multiplier uniqueness inputs for exact radial entrance intersections. -/

noncomputable section
open Filter Set Metric MeasureTheory InnerProductSpace
open scoped Topology ENNReal InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol
  QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (units constraintsNorm jetAux)
open QG.Canonical.BH.RegularFlow (coordinates)
open NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos continuation_selected_radialSolve_of_inverse_overlap)
open private regularEnergy_translate_sub from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsTranslation
open private regularEnergy_translate_has_no_period
  regularEnergy_strongAuxiliaryShift_continuous regularEnergy_strongAuxiliaryShift_zero
  regularEnergy_nativeAuxiliaryIncrement_add regularEnergy_nativeAuxiliaryIncrement_sub from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedGraphOverlap
open private shiftAuxFields_zero from QG.Scalar.Geometry.MassVariation.MassRayTranslatedEntranceResidual
open private smoothEnergy_congr normAmp_congr from QG.Scalar.Geometry.Flow.FlowSelection
open private dilatedEnergy_inv dilatedAux_inv memLp_dilation from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private longitudinal_sub from QG.Scalar.Geometry.Radial.Evolution.RadialEquivariance
open private auxFields_two_combination from QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalSecant
open private compactAuxSubmodule includeCompactWeak dense_includeCompactWeak
  from QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse
open private ordered_spatialDerivative_le_constraintsNorm scalarJets_coordinate_any
  from QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery
open private piLp_norm_le_sum from QG.Scalar.Geometry.Dirichlet.AuxInputRecovery
open private aux_eq_of_slots from QG.Scalar.Geometry.MassVariation.MassRayScalarStrongBall

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

@[reducible] private local instance normalizationNormed : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] private local instance normalizationInner : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

/-- For one scalar radial datum, the positive conformal fields and the
decaying longitudinal potentials of two regular solves agree everywhere. -/
theorem regularEnergyPrepared_radial_primal_eq {q : Amp}
    {a b : Aux} {ψ φ : ℝ → ℝ} (ha : regularSolve q a ψ) (hb : regularSolve q b φ)
    (hScalar : ScalarOnly (toEnergy units q)) (hRadial : radialScalar q) :
    a.1 = b.1 := by
  have hTrace := (regularSolve_radial_observables_eq ha hb hScalar hRadial).1
  have hConf : a.1.1 = b.1.1 := by
    funext x
    rw [(ha.2.2.1 x).2.1, (hb.2.2.1 x).2.1]
    change ψ ‖x‖ ^ 4 - 1 = φ ‖x‖ ^ 4 - 1
    rw [hTrace (norm_nonneg x)]
  have hMom (x : Space3) : radialLongitudinal a.1.2 x = radialLongitudinal b.1.2 x := by
    have h := regularSolve_weightedMomentum_eq_everywhere ha hb hScalar hRadial x
    rw [← hTrace (norm_nonneg x), scalar_momentum_longitudinal units hScalar,
      scalar_momentum_longitudinal units hScalar] at h
    exact (smul_right_injective _ (pow_ne_zero 4 (ha.2.2.1 x).1.ne')) h
  have hSlot (c : Aux) (i : Axis) : c.1.2 i ∈ auxFields c := auxiliarySlot_mem c (false, some i)
  have hSa (i : Axis) := ha.2.1.regular _ (hSlot a i)
  have hSb (i : Axis) := hb.2.1.regular _ (hSlot b i)
  have hDa (i : Axis) := ((hSa i).1 1).differentiable one_ne_zero
  have hDb (i : Axis) := ((hSb i).1 1).differentiable one_ne_zero
  have hV : a.1.2 - b.1.2 = 0 := by
    apply physical_longitudinal_potential_eq_zero
    · intro i n
      exact ((hSa i).1 n).sub ((hSb i).1 n)
    · intro i
      change Tendsto (fun x => a.1.2 i x - b.1.2 i x) (Bornology.cobounded Space3) (𝓝 0)
      simpa only [sub_zero] using (hSa i).2.1.sub (hSb i).2.1
    · intro i
      exact (ha.2.1.dirichlet _ (hSlot a i)).sub (hb.2.1.dirichlet _ (hSlot b i))
    · intro i k
      have hDiff : partialD ((a.1.2 - b.1.2) i) k =
          partialD (a.1.2 i) k - partialD (b.1.2 i) k := by
        funext x
        simp only [Pi.sub_apply, partialD, fderiv_sub (hDa i x) (hDb i x), _root_.sub_apply]
      rw [hDiff]
      exact ((hSa i).2.2 k).sub ((hSb i).2.2 k)
    · intro x
      rw [longitudinal_sub hDa hDb, Pi.sub_apply, hMom x, sub_self]
  exact Prod.ext hConf (sub_eq_zero.mp hV)

/-- At a continuation centre, the original weak inverse fixes the entire
decaying lapse and shift once a competing weak stationary solve has the
same primal fields. No smallness of the multiplier difference is required. -/
theorem regularEnergyPrepared_centre_eq_of_primal_eq
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {b : Aux}
    (hPrimal : b.1 = (A.a t).1)
    (hSmooth : ∀ f ∈ auxFields b, ContDiff ℝ 2 f)
    (hWeak : ∀ v : TestAux, compactAux v → weakVariation units (A.y t) b (testAux v) = 0)
    (u : AuxiliarySlot → ScalarCompletion 6)
    (hRep : ∀ q x, dirichletValue 4 (u q) x = auxiliarySlot (b - A.a t) q x) :
    b = A.a t := by
  let a := A.a t
  let d := b - a
  have hy := (A.lift t).2.1
  have hStat := (A.lift t).2.2.2.2.2.1
  have ha (f : Function3) (hf : f ∈ auxFields a) := (hStat.regular f hf).1 2
  have hd (f : Function3) (hf : f ∈ auxFields d) : ContDiff ℝ 2 f := by
    have he : d = (1 : ℝ) • b + (-1 : ℝ) • a := by simp [d, sub_eq_add_neg]
    rw [he] at hf
    exact auxFields_two_combination hSmooth ha 1 (-1) f hf
  have hslot (k : Option Axis) : auxiliarySlot d (false,k) = 0 := by
    have h : d.1 = 0 := sub_eq_zero.mpr hPrimal
    cases k with
    | none => exact congrArg Prod.fst h
    | some i => exact congrFun (congrArg Prod.snd h) i
  have hm (x : Space3) : IsMultiplierJet (auxiliaryJetAt d x) := by
    intro k
    refine ⟨?_, fun i => ?_⟩
    · change auxiliarySlot d (false,k) x = 0
      rw [hslot]
      rfl
    · change partialD (auxiliarySlot d (false,k)) i x = 0
      rw [hslot, partialD_zero]
      rfl
  obtain ⟨_,_,B,hB⟩ := A.stationary {t} isCompact_singleton 6
  obtain ⟨T,hT,_⟩ := continuationCentreHessian_inverse A t (hB t (by simp)).2.2.1
  let K := continuationCentreHessianCoefficients A t
  have hK := continuationCentreHessianCoefficients_ae A t
  have hZero : weakHessianOperator K (strongAuxiliaryForget u) = 0 := by
    apply ext_inner_right ℝ
    intro v
    refine dense_includeCompactWeak.induction_on v
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
    intro v
    change ⟪weakHessianOperator K (strongAuxiliaryForget u), includeWeakAux v.val⟫_ℝ =
      ⟪0, includeWeakAux v.val⟫_ℝ
    rw [← weakVariation_sub_eq_weakHessian_multiplier (Energy.regularPoint_of_stationary hStat hy)
      hy ha hd hm K hK u hRep v.val v.property,
      show a+d = b by dsimp only [d]; abel,
      hWeak v.val v.property, stationary_compact_weak_zero hStat hy v.val v.property,
      sub_zero, inner_zero_left]
  have hU : strongAuxiliaryForget u = 0 := by
    apply T.injective
    change T.toContinuousLinearMap (strongAuxiliaryForget u) = T 0
    rw [hT, T.map_zero]
    exact hZero
  have hD : d = 0 := by
    apply auxiliary_eq_of_weakAuxiliaryOfStrong_eq hRep (v := fun _ => 0)
      (by rintro ⟨(_ | _), (_ | _)⟩ x <;> simp [auxiliarySlot])
    change strongAuxiliaryForget u = weakAuxiliaryOfStrong (fun _ => 0)
    rw [hU]
    rfl
  exact sub_eq_zero.mp hD

/-- A numerical bound on the spatial derivative norm of a smooth,
Dirichlet-decaying auxiliary difference pays the strong-ball admission. -/
theorem regularEnergyPrepared_auxiliaryAdmission_of_constraintsNorm {d : Aux}
    (hSmooth : ∀ f ∈ auxFields d, ∀ n : ℕ, ContDiff ℝ n f)
    (hDirichlet : ∀ f ∈ auxFields d, MemLp f 6 volume)
    {C ρ : ℝ} (hC : 0 ≤ C)
    (hBound : constraintsNorm 6 d ≤ ENNReal.ofReal C)
    (hBudget : (Fintype.card (Orders 6) : ℝ) * (Fintype.card (Axis × Axis) : ℝ) * C ≤ ρ) :
    ∃ v : AuxiliarySlot → ScalarCompletion 6, ‖v‖ ≤ ρ ∧ nativeAuxiliaryIncrement v = d := by
  have hDer (q : AuxiliarySlot) (l : List Axis) (hl : 0 < l.length) (hl' : l.length ≤ 4+3) :
      MemLp (spatialDerivative (auxiliarySlot d q) l) 2 volume ∧
        lpNorm (spatialDerivative (auxiliarySlot d q) l) 2 volume ≤ C := by
    have h := (ordered_spatialDerivative_le_constraintsNorm (auxiliarySlot_mem d q) l hl hl').trans hBound
    exact ⟨h.trans_lt ENNReal.ofReal_lt_top, by
      simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal hC] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h⟩
  choose v hV hRep using fun q => exists_dirichletValue_of_spatial_jets 4 (auxiliarySlot d q)
    (hSmooth _ (auxiliarySlot_mem d q)) (hDirichlet _ (auxiliarySlot_mem d q)) hC (hDer q)
  refine ⟨v, (pi_norm_le_iff_of_nonneg (by positivity)).mpr hV |>.trans hBudget, ?_⟩
  apply aux_eq_of_slots
  intro q x
  rw [nativeAuxiliaryIncrement_slot]
  exact hRep q x

private theorem regularEnergy_dilatedEnergy_congr {L : ℝ} (hL : 0 < L) {u v : Amp}
    (h : u =ᵐ[volume] v) : dilatedEnergy L u =ᵐ[volume] dilatedEnergy L v := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae h]
    with k hk
  funext i
  exact congrArg ((L : ℂ)^2 * ·) (congrFun hk i)

private theorem regularEnergy_scaledCentre_regularSolve
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {L : ℝ} (hL : 0 < L)
    {q : Amp} (hRad : radialScalar q) (hSc : ScalarOnly (toEnergy units q))
    (hS : SmoothEnergy (toEnergy units q))
    (hEq : dilatedEnergy L⁻¹ (toEnergy units q) =ᵐ[volume] A.y t) :
    ∃ ψ, regularSolve q (dilatedAux L (A.a t)) ψ := by
  let Y := dilatedEnergy L⁻¹ (toEnergy units q)
  have hY : SmoothEnergy Y := fun m => (dilatedEnergy_X_of_pos (inv_pos.mpr hL) (hS m)).1
  have hZero : xNorm 6 (Y - A.y t) = 0 := by
    exact (xNorm_eq_of_ae 6 (hEq.sub (EventuallyEq.rfl (f := A.y t)))).trans
      (by rw [sub_self, xNorm_zero])
  obtain ⟨I, _, _, hI, _, _, _, d, hd, _, _, _, ⟨B, hBranch⟩, hBase, hCongr, _⟩ :=
    A.moves {t} isCompact_singleton
  have hHere : t ∈ I := hI (mem_singleton t)
  obtain ⟨ε, hε, hSolve⟩ := continuation_selected_radialSolve_of_inverse_overlap A t hd (hBranch t hHere)
  have hCentre : A.solve t Y = A.a t :=
    (hCongr t hHere Y (A.y t) ⟨hY, by rw [hZero]; exact hd⟩
      ⟨(A.lift t).2.1, by rw [sub_self, xNorm_zero]; exact hd⟩ hEq).trans (hBase t hHere)
  have hSolve' := hSolve hL hRad hSc hS hY (by rw [hZero]; exact hε)
  change regularSolve q (dilatedAux L (A.solve t Y))
    (radialFourthRoot (dilatedAux L (A.solve t Y))) at hSolve'
  rw [hCentre] at hSolve'
  exact ⟨_, hSolve'⟩

private theorem regularEnergy_scaled_dirichletValue {y : Amp} {a : Aux}
    (ha : Energy.Stationary units y 0 a)
    (hJets : ∀ q (l : List Axis), 0 < l.length → l.length ≤ 7 →
      MemLp (spatialDerivative (auxiliarySlot a q) l) 2 volume)
    {L : ℝ} (hL : 0 < L) :
    ∃ V : AuxiliarySlot → ScalarCompletion 6, ∀ q x,
      dirichletValue 4 (V q) x = auxiliarySlot (dilatedAux L a) q x := by
  have hStat := stationary_dilated hL ha
  have H (q : AuxiliarySlot) : ∃ v : ScalarCompletion 6, ∀ x,
      dirichletValue 4 v x = auxiliarySlot (dilatedAux L a) q x := by
    let f := auxiliarySlot (dilatedAux L a) q
    let C := ∑ a : Orders 7, lpNorm (spatialDerivative f (List.ofFn a.2)) 2 volume
    have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
    have hMem := auxiliarySlot_mem (dilatedAux L a) q
    have hf : f = fun x => auxiliarySlot a q (L⁻¹ • x) := by
      rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl
    have hbound (l : List Axis) (hl : 0 < l.length) (hlen : l.length ≤ 7) :
        MemLp (spatialDerivative f l) 2 volume ∧ lpNorm (spatialDerivative f l) 2 volume ≤ C := by
      refine ⟨?_, ?_⟩
      · rw [hf, spatial_dilate]
        exact (memLp_dilation (hJets q l hl hlen)
          (inv_pos.mpr hL).ne').const_mul _
      · let a : Orders 7 := ⟨⟨l.length, by omega⟩, l.get⟩
        have he : List.ofFn a.2 = l := List.ofFn_get l
        rw [← he]
        exact Finset.single_le_sum (f := fun b : Orders 7 =>
          lpNorm (spatialDerivative f (List.ofFn b.2)) 2 volume)
          (fun _ _ => lpNorm_nonneg) (Finset.mem_univ a)
    obtain ⟨v, _, hv⟩ := exists_dirichletValue_of_spatial_jets 4 f
      (hStat.regular _ hMem).1 (hStat.dirichlet _ hMem) hC hbound
    exact ⟨v, hv⟩
  choose V hV using H
  exact ⟨V,hV⟩

private theorem regularEnergy_centre_radial_representative
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) :
    ∃ q : Amp, scalar q = q ∧ radialScalar q ∧ toEnergy units q =ᵐ[volume] A.y t := by
  obtain ⟨q, _, hScalar, hRad, _, hq⟩ := continuation_scalar_fourier_representative A t
  have hq₁ : toEnergy units q =ᵐ[volume] A.y t := by
    have hAe := energy_amp_ae (A.y t)
    filter_upwards [hq, hAe, (A.lift t).1] with k hk ha hTT
    funext i
    cases i with
    | inl a =>
      have hq0 : q k (Sum.inl a) = 0 := (congrFun (congrFun hScalar k) (Sum.inl a)).symm
      simp only [toEnergy, weightedAmp, Pi.smul_apply, hq0, smul_zero]
      exact (hTT a.1 a.2).symm
    | inr a =>
      cases a
      change Real.sqrt (units.hbar * ‖k‖) • q k sc = A.y t k sc
      rw [hk]
      exact congrFun ha sc
  exact ⟨q, hScalar, hRad, hq₁⟩

/-- When two centred radial free fields agree after a positive dilation,
their whole normalized stationary auxiliaries agree after that dilation.
The energy datum is compared almost everywhere in Fourier Lebesgue
measure. The physical auxiliary representatives then agree pointwise. -/
theorem regularEnergyPrepared_scaled_radial_centres_eq
    {P Q : ScalarModel.BH.Shape} {δ ε J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} {h : ScalarModel.BH.Geometry Q ε}
    (A : Canonical.BH.Continuation g J) (B : Canonical.BH.Continuation h J) (t s : ℝ)
    {L : ℝ} (hL : 0 < L) (hEq : dilatedEnergy L (B.y s) =ᵐ[volume] A.y t) :
    dilatedAux L (B.a s) = A.a t := by
  obtain ⟨q, _, hRad, hq₁⟩ := regularEnergy_centre_radial_representative A t
  have hSmooth := (smoothEnergy_congr hq₁).mpr (A.lift t).2.1
  have hSc : ScalarOnly (toEnergy units q) := by
    filter_upwards [hq₁, (A.lift t).1] with k hk hs
    rwa [hk]
  have hOne : dilatedEnergy (1 : ℝ)⁻¹ (toEnergy units q) = toEnergy units q := by
    funext k i
    simp [dilatedEnergy]
  have hBack : dilatedEnergy L⁻¹ (toEnergy units q) =ᵐ[volume] B.y s := by
    have h := dilatedEnergy_inv (inv_pos.mpr hL) (B.y s)
    rw [inv_inv] at h
    exact (regularEnergy_dilatedEnergy_congr (inv_pos.mpr hL) (hq₁.trans hEq.symm)).trans
      (EventuallyEq.of_eq h)
  obtain ⟨ψ, hA⟩ := regularEnergy_scaledCentre_regularSolve A t zero_lt_one
    hRad hSc hSmooth (by rw [hOne]; exact hq₁)
  obtain ⟨φ, hB⟩ := regularEnergy_scaledCentre_regularSolve B s hL hRad hSc hSmooth hBack
  have hA₀ : dilatedAux 1 (A.a t) = A.a t := by simp [dilatedAux]
  rw [hA₀] at hA
  obtain ⟨U, hU⟩ := continuation_centre_auxiliary_dirichletValue A t
  obtain ⟨V, hV⟩ := regularEnergy_scaled_dirichletValue (B.lift s).2.2.2.2.2.1
    (fun q l hl _ => continuation_centre_auxiliary_spatialDerivative_memLp_two B s q l hl) hL
  let b := dilatedAux L (B.a s)
  have hStat := stationary_congr hq₁ hB.2.1
  refine regularEnergyPrepared_centre_eq_of_primal_eq A t
    (regularEnergyPrepared_radial_primal_eq hB hA hSc hRad)
    (fun f hf => (hStat.regular f hf).1 2)
    (stationary_compact_weak_zero hStat (A.lift t).2.1) (V-U) ?_
  intro q x
  have hSlot : auxiliarySlot (b - A.a t) q =
      auxiliarySlot b q - auxiliarySlot (A.a t) q := by
    rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl
  rw [Pi.sub_apply, map_sub, BoundedContinuousFunction.sub_apply, hU, hV, hSlot]
  rfl

/-- On a compact parameter set of chart pairs, exact agreement of the
normalized auxiliaries whenever the free centres agree promotes to a
uniform comparison, given continuity of the two discrepancies. -/
theorem regularEnergyPrepared_centre_budget_of_compact
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {freeDistance auxDistance : X → ℝ}
    (hFree : Continuous freeDistance) (hAux : Continuous auxDistance)
    (hNonneg : ∀ x ∈ K, 0 ≤ freeDistance x)
    (hMatch : ∀ x ∈ K, freeDistance x = 0 → auxDistance x = 0)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ δ > (0 : ℝ), ∀ x ∈ K, freeDistance x < δ → auxDistance x < σ := by
  let B := K ∩ {x | σ ≤ auxDistance x}
  have hB : IsCompact B := hK.inter_right (isClosed_le continuous_const hAux)
  by_cases h : B.Nonempty
  · obtain ⟨x, hx, hxMin⟩ := hB.exists_isMinOn h hFree.continuousOn
    have hxPos : 0 < freeDistance x := by
      refine lt_of_le_of_ne (hNonneg x hx.1) (fun he => ?_)
      have hz := hMatch x hx.1 he.symm
      exact hσ.not_ge (hz ▸ hx.2)
    refine ⟨freeDistance x, hxPos, fun y hy hNear => lt_of_not_ge (fun hBad => ?_)⟩
    exact hNear.not_ge (hxMin ⟨hy, hBad⟩)
  · exact ⟨1, zero_lt_one, fun x hx _ =>
      lt_of_not_ge (fun hBad => h ⟨x, hx, hBad⟩)⟩

private theorem regularEnergy_centre_energy_even
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) :
    ∀ᵐ k ∂volume, A.y t (-k) = A.y t k := by
  obtain ⟨q, hScalar, hRad, hq⟩ := regularEnergy_centre_radial_representative A t
  have hEven (k : Space3) : q (-k) = q k := by
    funext i
    cases i with
    | inl a =>
      have hz (u : Space3) : q u (Sum.inl a) = 0 :=
        (congrFun (congrFun hScalar u) (Sum.inl a)).symm
      rw [hz, hz]
    | inr a =>
      cases a
      exact hRad (-k) k (norm_neg k)
  filter_upwards [hq, (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hq]
    with k hk hk'
  change toEnergy units q (-k) = A.y t (-k) at hk'
  rw [← hk, ← hk']
  simp only [toEnergy, weightedAmp, norm_neg, hEven]

/-- A translated, dilated nonzero radial centre can coincide with a
centred radial datum only if the relative translation vanishes. In that
case the full stationary auxiliaries agree in the same frame. -/
theorem regularEnergyPrepared_placed_radial_centres_eq
    {P Q : ScalarModel.BH.Shape} {δ ε J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} {h : ScalarModel.BH.Geometry Q ε}
    (A : Canonical.BH.Continuation g J) (B : Canonical.BH.Continuation h J) (t s : ℝ)
    {L : ℝ} (hL : 0 < L) (x : Space3)
    (hNonzero : 0 < normAmp (dilatedEnergy L (B.y s)))
    (hEq : DS.translate (-x) (dilatedEnergy L (B.y s)) =ᵐ[volume] A.y t) :
    x = 0 ∧ shiftAuxFields x (dilatedAux L (B.a s)) = A.a t := by
  let w := dilatedEnergy L (B.y s)
  have hEven : ∀ᵐ k ∂volume, w (-k) = w k := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae
      (regularEnergy_centre_energy_even B s)] with k hk
    change B.y s (-(L • k)) = B.y s (L • k) at hk
    funext i
    rw [show w (-k) i = (L : ℂ)^2 * B.y s (L • -k) i by rfl, smul_neg, hk]
    rfl
  have hZero : DS.translate 0 w = w := by
    funext k i
    simp [DS.translate, cis]
  have hOpp : DS.translate x w =ᵐ[volume] A.y t := by
    filter_upwards [(Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hEq,
      hEven, regularEnergy_centre_energy_even A t] with k hk he ht
    change DS.translate (-x) w (-k) = A.y t (-k) at hk
    simpa only [DS.translate, inner_neg_neg, he, ht] using hk
  have hPer : DS.translate (x+x) w =ᵐ[volume] w := by
    have h := hOpp.trans hEq.symm
    have h' : DS.translate x (DS.translate x w) =ᵐ[volume] DS.translate x (DS.translate (-x) w) :=
      h.mono fun k hk => congrArg (fun z => cis (-inner ℝ k x) • z) hk
    simpa only [QG.Canonical.BH.FractionSymbol.translate_add, add_neg_cancel, hZero] using h'
  have hx : x = 0 := by
    by_contra hn
    have hw : Amplitude w := by
      have h := (dilatedEnergy_X_of_pos hL ((B.lift s).2.1 0)).1
      have h0 : xWeight 0 w = w := by
        funext k i
        simp [xWeight, weightedAmp]
      rwa [show X 0 w = Amplitude (xWeight 0 w) from rfl, h0] at h
    have hn' : x+x ≠ 0 := by
      rw [← two_smul ℝ]
      exact smul_ne_zero (by norm_num) hn
    have hp := regularEnergy_translate_has_no_period hw hNonzero hn'
    have he := normAmp_congr (hPer.sub (EventuallyEq.rfl (f := w)))
    rw [sub_self, normAmp_zero] at he
    exact hp.ne' he
  refine ⟨hx, ?_⟩
  subst x
  rw [shiftAuxFields_zero]
  apply regularEnergyPrepared_scaled_radial_centres_eq A B t s hL
  change DS.translate (-(0 : Space3)) w =ᵐ[volume] A.y t at hEq
  simpa only [neg_zero, hZero] using hEq

/-- An arbitrary positively dilated radial centre inside the unshifted
free aperture has a strong auxiliary increment at the receiving entrance.
The constant is common over the receiving compact date set. It also works
for a competing centre taken from another continuation or another date. -/
theorem regularEnergyPrepared_near_scaled_radial_centres
    {P Q : ScalarModel.BH.Shape} {δ ε J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} {h : ScalarModel.BH.Geometry Q ε}
    (A : Canonical.BH.Continuation g J) (B : Canonical.BH.Continuation h J)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ e : K → ℝ, (∀ t, 0 < e t) ∧ ∃ C ≥ (0 : ℝ), ∀ (t : K) (s : ℝ) {L : ℝ}, 0 < L →
      let d := xNorm 6 (dilatedEnergy L (B.y s) - A.y t)
      d < e t →
      ∃ v : AuxiliarySlot → ScalarCompletion 6, ‖v‖ ≤ C * d ∧
        nativeAuxiliaryIncrement v = dilatedAux L (B.a s) - A.a t := by
  obtain ⟨I, _, _, hI, _, _, _, d₀, hd₀, _, _, _, ⟨D, hBranch⟩, _⟩ := A.moves K hK
  choose d₁ hd₁ hRad using fun t : K =>
    continuation_selected_radialSolve_of_inverse_overlap A t hd₀ (hBranch t (hI t.2))
  obtain ⟨d₂, hd₂, C, hSelect⟩ := continuation_selected_mixed_compact A hK 1
  let e (t : K) := min d₀ (min (d₁ t) d₂)
  refine ⟨e, (fun t => lt_min hd₀ (lt_min (hd₁ t) hd₂)), C, C.coe_nonneg, ?_⟩
  intro t s L hL d hNear
  obtain ⟨q, _, hqRad, hq⟩ := regularEnergy_centre_radial_representative B s
  have hqSmooth := (smoothEnergy_congr hq).mpr (B.lift s).2.1
  have hqScalar : ScalarOnly (toEnergy units q) := by
    filter_upwards [hq, (B.lift s).1] with k hk hs
    rwa [hk]
  let Y := dilatedEnergy L (toEnergy units q)
  have hSmoothY : SmoothEnergy Y := fun m => (dilatedEnergy_X_of_pos hL (hqSmooth m)).1
  have hDist : xNorm 6 (Y - A.y t) = d :=
    xNorm_eq_of_ae 6 ((regularEnergy_dilatedEnergy_congr hL hq).sub EventuallyEq.rfl)
  have hNear₀ : xNorm 6 (Y - A.y t) < d₀ := hDist.trans_lt (hNear.trans_le (min_le_left _ _))
  have hNear₁ : xNorm 6 (Y - A.y t) < d₁ t :=
    hDist.trans_lt (hNear.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hNear₂ : xNorm 6 (Y - A.y t) < d₂ :=
    hDist.trans_lt (hNear.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hOne : dilatedEnergy (1 : ℝ)⁻¹ (toEnergy units q) = toEnergy units q := by
    funext k i
    simp [dilatedEnergy]
  obtain ⟨ψ, hB⟩ := regularEnergy_scaledCentre_regularSolve B s zero_lt_one
    hqRad hqScalar hqSmooth (by rw [hOne]; exact hq)
  rw [show dilatedAux 1 (B.a s) = B.a s by simp [dilatedAux]] at hB
  have hA := hRad t (inv_pos.mpr hL) hqRad hqScalar hqSmooth
    (by simpa only [inv_inv] using hSmoothY) (by simpa only [inv_inv] using hNear₁)
  let a := A.solve t Y
  let b := dilatedAux L⁻¹ a
  change regularSolve q (dilatedAux L⁻¹ (A.solve t (dilatedEnergy L⁻¹⁻¹ (toEnergy units q))))
    (radialFourthRoot (dilatedAux L⁻¹ (A.solve t (dilatedEnergy L⁻¹⁻¹ (toEnergy units q))))) at hA
  rw [inv_inv] at hA
  have hdBranch := (hBranch t (hI t.2)).2 Y hSmoothY hNear₀
  have hBudget := hdBranch.2.2 (0 : Amp) x_zero (by rw [xNorm_zero]; exact zero_le_one) 0
  have hAuxBound : constraintsNorm 6 a ≤ ENNReal.ofReal (D 0) := by
    simpa only [a, jetAux, iteratedDeriv_zero, smul_zero, add_zero] using hBudget.2
  have hJets (q : AuxiliarySlot) (l : List Axis) (hl : 0 < l.length) (hl' : l.length ≤ 7) :
      MemLp (spatialDerivative (auxiliarySlot a q) l) 2 volume :=
    ((ordered_spatialDerivative_le_constraintsNorm (auxiliarySlot_mem a q) l hl hl').trans
      hAuxBound).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨V, hV⟩ := regularEnergy_scaled_dirichletValue hdBranch.1 hJets (inv_pos.mpr hL)
  obtain ⟨U, hU⟩ := continuation_centre_auxiliary_dirichletValue B s
  have hb : b = B.a s := by
    have hStat := stationary_congr hq hA.2.1
    refine regularEnergyPrepared_centre_eq_of_primal_eq B s
      (regularEnergyPrepared_radial_primal_eq hA hB hqScalar hqRad)
      (fun f hf => (hStat.regular f hf).1 2)
      (stationary_compact_weak_zero hStat (B.lift s).2.1) (V-U) ?_
    intro k x
    have hSlot : auxiliarySlot (b - B.a s) k =
        auxiliarySlot b k - auxiliarySlot (B.a s) k := by
      rcases k with ⟨(_ | _), (_ | _)⟩ <;> rfl
    rw [Pi.sub_apply, map_sub, BoundedContinuousFunction.sub_apply, hU, hV, hSlot]
    rfl
  have ha : a = dilatedAux L (B.a s) := by
    rw [← hb]
    exact (dilatedAux_inv hL a).symm
  obtain ⟨Z, _, _, _, _, hGraph⟩ := hSelect t
  obtain ⟨hRep, _, hVnorm⟩ := hGraph Y hSmoothY hNear₂
  let p := coordinates 6 Y - coordinates 6 (A.y t)
  refine ⟨Z p, hVnorm.trans_eq (congrArg ((C : ℝ) * ·) hDist), ?_⟩
  change A.a t + nativeAuxiliaryIncrement (Z p) = a at hRep
  rw [← ha, ← hRep, add_sub_cancel_left]

private theorem regularEnergy_xNorm_frequency_neg (m : ℕ) (v : Amp) :
    xNorm m (fun k => v (-k)) = xNorm m v := by
  let e := MeasurableEquiv.neg Space3
  have h : MeasurePreserving e volume volume := Measure.measurePreserving_neg volume
  have hWeight : xWeight m (fun k => v (-k)) = fun k => xWeight m v (e k) := by
    funext k i
    simp [xWeight, weightedAmp, ScalarModel.bracket, e]
  rw [xNorm, hWeight]
  change normAmp (fun k => xWeight m v (e k)) = normAmp (xWeight m v)
  unfold normAmp
  congr 2
  exact h.integral_comp e.measurableEmbedding
    (fun k => ∑ i : Component, star (xWeight m v k i) * xWeight m v k i)

private theorem regularEnergy_even_translate_period_le {v w : Amp} (hv : X 6 v) (hw : X 6 w)
    (hV : ∀ᵐ k ∂volume, v (-k) = v k) (hW : ∀ᵐ k ∂volume, w (-k) = w k) (x : Space3) :
    xNorm 6 (DS.translate (x+x) v - v) ≤ 2 * xNorm 6 (DS.translate (-x) w - v) := by
  have hMirror : (fun k => (DS.translate (-x) w - v) (-k)) =ᵐ[volume] DS.translate x w - v := by
    filter_upwards [hV,hW] with k hk hk'
    simp only [DS.translate, inner_neg_neg, Pi.sub_apply, hk, hk']
  have hOpp : xNorm 6 (DS.translate x w - v) = xNorm 6 (DS.translate (-x) w - v) :=
    (xNorm_eq_of_ae 6 hMirror).symm.trans (regularEnergy_xNorm_frequency_neg 6 _)
  have hZ (u : Amp) : DS.translate 0 u = u := by
    funext k i
    simp [DS.translate, cis]
  have hBack : xNorm 6 (DS.translate x v - w) = xNorm 6 (DS.translate (-x) w - v) := by
    rw [← xNorm_translate _ (-x), regularEnergy_translate_sub,
      QG.Canonical.BH.FractionSymbol.translate_add, neg_add_cancel, hZ,
      show v - DS.translate (-x) w = (-1 : ℝ) • (DS.translate (-x) w - v) by
        rw [neg_one_smul, neg_sub],
      xNorm_smul _ (x_sub (X_translate hw _) hv)]
    simp
  have hShift : DS.translate x (DS.translate x v - w) = DS.translate (x+x) v - DS.translate x w := by
    rw [regularEnergy_translate_sub, QG.Canonical.BH.FractionSymbol.translate_add]
  rw [show DS.translate (x+x) v - v =
      DS.translate x (DS.translate x v - w) + (DS.translate x w - v) by rw [hShift]; abel]
  refine (xNorm_add_le (X_translate (x_sub (X_translate hv x) hw) x)
    (x_sub (X_translate hw x) hv)).trans_eq ?_
  rw [xNorm_translate, hBack, hOpp, two_mul]

/-- Relative translations are uniformly localized
by the entrance aperture at a fixed nonzero radial receiving centre.
The comparison includes all dates and all positive scalings of the
competing continuation. -/
theorem regularEnergyPrepared_small_relative_translation
    {P Q : ScalarModel.BH.Shape} {δ ε J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} {h : ScalarModel.BH.Geometry Q ε}
    (A : Canonical.BH.Continuation g J) (B : Canonical.BH.Continuation h J) (t : ℝ)
    (hNonzero : 0 < xNorm 6 (A.y t)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > (0 : ℝ), ∀ (s : ℝ) {L : ℝ}, 0 < L → ∀ x : Space3,
      xNorm 6 (DS.translate (-x) (dilatedEnergy L (B.y s)) - A.y t) < r → ‖x‖ < ρ := by
  obtain ⟨r,hr,hNear⟩ := regularEnergyPrepared_translate_separated ((A.lift t).2.1 6) hNonzero
    (ρ := 2*ρ) (by positivity)
  refine ⟨r / 2,half_pos hr,?_⟩
  intro s L hL x h
  let w := dilatedEnergy L (B.y s)
  have hEven : ∀ᵐ k ∂volume, w (-k) = w k := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae
      (regularEnergy_centre_energy_even B s)] with k hk
    change B.y s (-(L • k)) = B.y s (L • k) at hk
    funext i
    rw [show w (-k) i = (L : ℂ)^2 * B.y s (L • -k) i by rfl, smul_neg, hk]
    rfl
  have hd := (regularEnergy_even_translate_period_le ((A.lift t).2.1 6)
    (dilatedEnergy_X_of_pos hL ((B.lift s).2.1 6)).1
    (regularEnergy_centre_energy_even A t) hEven x).trans_lt
    (mul_lt_mul_of_pos_left h (by norm_num))
  have hAbs := hNear (x+x) (hd.trans_eq (by ring))
  rw [← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num)] at hAbs
  linarith

/-- For a fixed nonzero receiving radial centre the full radial-centre
difference lies inside
any prescribed strong radius on a sufficiently small translated free
overlap. This holds for every date and positive scale of the competitor. -/
theorem regularEnergyPrepared_near_placed_radial_centres
    {P Q : ScalarModel.BH.Shape} {δ ε J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} {h : ScalarModel.BH.Geometry Q ε}
    (A : Canonical.BH.Continuation g J) (B : Canonical.BH.Continuation h J) (t : ℝ)
    (hNonzero : 0 < xNorm 6 (A.y t)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ r > (0 : ℝ), ∀ (s : ℝ) {L : ℝ}, 0 < L → ∀ x : Space3,
      xNorm 6 (DS.translate (-x) (dilatedEnergy L (B.y s)) - A.y t) < r →
      ∃ v : AuxiliarySlot → ScalarCompletion 6, ‖v‖ < σ ∧
        nativeAuxiliaryIncrement v = shiftAuxFields x (dilatedAux L (B.a s)) - A.a t := by
  let t₀ : ({t} : Set ℝ) := ⟨t, mem_singleton t⟩
  obtain ⟨e, he, C, hC, hScale⟩ := regularEnergyPrepared_near_scaled_radial_centres A B
    (K := {t}) isCompact_singleton
  let η := min (e t₀) (σ / 2 / (C+1))
  have hDen : 0 < C+1 := by linarith
  have hη : 0 < η := lt_min (he t₀) (div_pos (half_pos hσ) hDen)
  have hBudget : C * η < σ / 2 := by
    have h := (le_div_iff₀ hDen).mp (min_le_right (e t₀) (σ / 2 / (C+1)))
    change η * (C+1) ≤ σ / 2 at h
    nlinarith only [h, hη]
  obtain ⟨U,hU⟩ := continuation_centre_auxiliary_dirichletValue A t
  have hBase : nativeAuxiliaryIncrement U = A.a t := by
    apply aux_eq_of_slots
    intro q x
    rw [nativeAuxiliaryIncrement_slot]
    exact hU q x
  have hStrong : ∀ᶠ x : Space3 in 𝓝 0, ‖strongAuxiliaryShift x U - U‖ < σ / 2 := by
    have hC : Continuous (fun x : Space3 => ‖strongAuxiliaryShift x U - U‖) :=
      ((regularEnergy_strongAuxiliaryShift_continuous U).sub continuous_const).norm
    apply hC.continuousAt.eventually_lt_const
    simpa only [regularEnergy_strongAuxiliaryShift_zero, sub_self, norm_zero] using half_pos hσ
  have hFree : ∀ᶠ x : Space3 in 𝓝 0, xNorm 6 (DS.translate x (A.y t) - A.y t) < η / 2 := by
    have hy := (A.lift t).2.1 6
    have hCont : Continuous (fun x : Space3 => xNorm 6 (DS.translate x (A.y t) - A.y t)) := by
      have hEq (x : Space3) :
          phaseXTwo (coordinates 6 (DS.translate x (A.y t)) - coordinates 6 (A.y t)) =
            xNorm 6 (DS.translate x (A.y t) - A.y t) := by
        rw [← coordinates_sub (X_translate hy x) hy, phaseXTwo,
          ← xNorm_sq (x_sub (X_translate hy x) hy), Real.sqrt_sq (xNorm_nonneg _ _)]
      rw [← funext hEq]
      exact phaseXTwo_continuous.comp ((regularEnergyPrepared_coordinates_translate_continuous hy).sub
        continuous_const)
    have hZero : DS.translate 0 (A.y t) = A.y t := by
      funext k i
      simp [DS.translate, cis]
    apply hCont.continuousAt.eventually_lt_const
    change xNorm 6 (DS.translate 0 (A.y t) - A.y t) < η / 2
    simpa only [hZero, sub_self, xNorm_zero] using half_pos hη
  obtain ⟨ρ, hρ, hSmall⟩ := Metric.eventually_nhds_iff_ball.mp (hStrong.and hFree)
  obtain ⟨r₀, hr₀, hShift⟩ := regularEnergyPrepared_small_relative_translation A B t hNonzero hρ
  refine ⟨min r₀ (η/2), lt_min hr₀ (half_pos hη), ?_⟩
  intro s L hL x hNear
  have hRel := hShift s hL x (hNear.trans_le (min_le_left _ _))
  obtain ⟨hSmallStrong, hSmallFree⟩ := hSmall x (by rwa [Metric.mem_ball, dist_zero_right])
  let w := dilatedEnergy L (B.y s)
  have hW : X 6 w := (dilatedEnergy_X_of_pos hL ((B.lift s).2.1 6)).1
  have hA := (A.lift t).2.1 6
  have hTOne : DS.translate x (DS.translate (-x) w - A.y t) = w - DS.translate x (A.y t) := by
    have hz : DS.translate 0 w = w := by
      funext k i
      simp [DS.translate, cis]
    rw [regularEnergy_translate_sub, QG.Canonical.BH.FractionSymbol.translate_add, add_neg_cancel, hz]
  have hNear₁ : xNorm 6 (w - A.y t) < η := by
    have hTri := xNorm_add_le (x_sub hW (X_translate hA x)) (x_sub (X_translate hA x) hA)
    rw [sub_add_sub_cancel] at hTri
    rw [← hTOne, xNorm_translate] at hTri
    have hHalf := hNear.trans_le (min_le_right _ _)
    exact hTri.trans_lt (by linarith only [hHalf, hSmallFree])
  obtain ⟨v, hv, hRep⟩ := hScale t₀ s hL (hNear₁.trans_le (min_le_left _ _))
  let V := strongAuxiliaryShift x v + (strongAuxiliaryShift x U - U)
  refine ⟨V, ?_, ?_⟩
  · have h := norm_add_le (strongAuxiliaryShift x v) (strongAuxiliaryShift x U - U)
    rw [norm_strongAuxiliaryShift] at h
    have hv' := hv.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hNear₁.le hC) hBudget)
    exact h.trans_lt (by linarith only [hv', hSmallStrong])
  · dsimp only [V]
    rw [regularEnergy_nativeAuxiliaryIncrement_add, regularEnergy_nativeAuxiliaryIncrement_sub,
      nativeAuxiliaryIncrement_shift, nativeAuxiliaryIncrement_shift, hBase, hRep,
      show shiftAuxFields x (dilatedAux L (B.a s) - A.a t) =
        shiftAuxFields x (dilatedAux L (B.a s)) - shiftAuxFields x (A.a t) from rfl]
    abel


/-- The strong comparison radius is uniform on a compact set of nonzero
receiving dates. No restriction on the competing date is needed. -/
theorem regularEnergyPrepared_near_placed_radial_centres_on_compact
    {P Q : ScalarModel.BH.Shape} {δ ε J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} {h : ScalarModel.BH.Geometry Q ε}
    (A : Canonical.BH.Continuation g J) (B : Canonical.BH.Continuation h J)
    {K : Set ℝ} (hK : IsCompact K) (hNonzero : ∀ t : K, 0 < xNorm 6 (A.y t))
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ r > (0 : ℝ), ∀ (t : K) (s : ℝ) {L : ℝ}, 0 < L → ∀ x : Space3,
      xNorm 6 (DS.translate (-x) (dilatedEnergy L (B.y s)) - A.y t) < r →
      ∃ v : AuxiliarySlot → ScalarCompletion 6, ‖v‖ < σ ∧
        nativeAuxiliaryIncrement v = shiftAuxFields x (dilatedAux L (B.a s)) - A.a t := by
  by_cases hNe : K.Nonempty
  · choose e he hPlace using fun t : K =>
      regularEnergyPrepared_near_placed_radial_centres A B t (hNonzero t) (half_pos hσ)
    choose d hd hSelf using fun t : K =>
      regularEnergyPrepared_near_placed_radial_centres A A t (hNonzero t) (half_pos hσ)
    obtain ⟨r,hr,_,hCover⟩ := NativeCoefficientPlacedCover.continuation_compact_selected_charts
      A hK hNe (fun t => min (e t) (d t)) (fun t => lt_min (he t) (hd t))
    refine ⟨r,hr,?_⟩
    intro t s L hL x hNear
    obtain ⟨τ,_,hτ⟩ := hCover t
    have hW : SmoothEnergy (DS.translate (-x) (dilatedEnergy L (B.y s))) :=
      smoothEnergy_translate (fun m => (dilatedEnergy_X_of_pos hL ((B.lift s).2.1 m)).1) _
    obtain ⟨v,hv,hV⟩ := hPlace τ s hL x ((hτ _ hW hNear).trans_le (min_le_left _ _))
    have hBase : xNorm 6 (A.y t - A.y τ) < d τ := by
      apply (hτ _ (A.lift t).2.1 ?_).trans_le (min_le_right _ _)
      simpa only [sub_self, xNorm_zero] using hr
    have hBaseFree : DS.translate (-(0 : Space3)) (dilatedEnergy 1 (A.y t)) = A.y t := by
      funext k i
      simp [DS.translate, dilatedEnergy, cis]
    obtain ⟨w,hw,hW⟩ := hSelf τ t (L := 1) zero_lt_one 0
      (by rwa [hBaseFree])
    rw [shiftAuxFields_zero, show dilatedAux 1 (A.a t) = A.a t by simp [dilatedAux]] at hW
    refine ⟨v-w,(norm_sub_le v w).trans_lt (by linarith only [hv,hw]),?_⟩
    rw [regularEnergy_nativeAuxiliaryIncrement_sub, hV, hW]
    abel
  · refine ⟨1,zero_lt_one,fun t => ?_⟩
    exact (hNe ⟨t,t.property⟩).elim


private def regularEnergy_dilateTest {L : ℝ} (hL : 0 < L) : Test →L[ℝ] Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (Units.mk0 L⁻¹ (inv_ne_zero hL.ne') • ContinuousLinearEquiv.refl ℝ Space3)

private theorem regularEnergy_dilateTest_apply {L : ℝ} (hL : 0 < L) (f : Test) (x : Space3) :
    regularEnergy_dilateTest hL f x = f (L⁻¹ • x) := rfl

private theorem regularEnergy_lpNorm_inverse_scale {L : ℝ} (hL : 0 < L) {f : Function3}
    (hf : AEStronglyMeasurable f volume) :
    lpNorm (fun x => f (L⁻¹ • x)) 2 volume = Real.sqrt (L^3) * lpNorm f 2 volume := by
  have hMeas := hf.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) (inv_ne_zero hL.ne'))
  change AEStronglyMeasurable (fun x => f (L⁻¹ • x)) volume at hMeas
  apply (sq_eq_sq₀ lpNorm_nonneg (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg)).mp
  rw [lpNorm_two_sq hMeas, mul_pow, Real.sq_sqrt (by positivity), lpNorm_two_sq hf]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => (f x)^2) hL.le,
    smul_eq_mul, finrank_euclideanSpace, Fintype.card_fin]

private def regularEnergyAuxiliaryDilationCost (H : ℝ) : ℝ :=
  (Fintype.card (Orders 6) : ℝ) * (Fintype.card (Axis × Axis) : ℝ) * (H^7 * Real.sqrt (H^3))

private theorem regularEnergy_dilateTest_dirichlet_le {H L : ℝ} (hH : 1 ≤ H)
    (hL : 0 < L) (hTop : L ≤ H) (hInv : L⁻¹ ≤ H) (f : Test) :
    ‖includeScalar 6 (regularEnergy_dilateTest hL f)‖ ≤ regularEnergyAuxiliaryDilationCost H * ‖includeScalar 6 f‖ := by
  let U := scalarJets 6 (regularEnergy_dilateTest hL f)
  let V := scalarJets 6 f
  let S := H^7 * Real.sqrt (H^3)
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hCoord (a : Orders 6) (ij : Axis × Axis) : ‖U a ij‖ ≤ S * ‖V‖ := by
    rcases ij with ⟨i,j⟩
    by_cases hj : j = 0
    · subst j
      let l := i :: List.ofFn a.2
      have hl : l.length ≤ 7 := by
        dsimp only [l]
        simp only [List.length_cons, List.length_ofFn]
        exact a.1.isLt
      have hv : lpNorm (testDerivatives l f) 2 volume ≤ ‖V‖ := by
        have h := (PiLp.norm_apply_le (V a) (i,0)).trans (PiLp.norm_apply_le V a)
        change ‖scalarJets 6 f a (i,0)‖ ≤ ‖V‖ at h
        simpa only [scalarJets_coordinate_any, ite_true, SchwartzMap.norm_toLp, toReal_eLpNorm, l] using h
      have hWord : (⇑(testDerivatives l (regularEnergy_dilateTest hL f)) : Function3) =
          L⁻¹ ^ l.length • (fun x => testDerivatives l f (L⁻¹ • x)) := by
        rw [testDerivatives_apply, show (⇑(regularEnergy_dilateTest hL f) : Function3) =
          (fun x => f (L⁻¹ • x)) from funext (regularEnergy_dilateTest_apply hL f),
          spatial_dilate, testDerivatives_apply]
        rfl
      change ‖scalarJets 6 (regularEnergy_dilateTest hL f) a (i,0)‖ ≤ _
      rw [scalarJets_coordinate_any, ite_eq_left rfl, SchwartzMap.norm_toLp, toReal_eLpNorm]
      change lpNorm (⇑(testDerivatives l (regularEnergy_dilateTest hL f))) 2 volume ≤ _
      rw [hWord, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hL.le) _),
        regularEnergy_lpNorm_inverse_scale hL ((testDerivatives l f).memLp 2 volume).aestronglyMeasurable]
      rw [← mul_assoc]
      refine mul_le_mul ?_ hv lpNorm_nonneg (by positivity)
      apply mul_le_mul _ _ (Real.sqrt_nonneg _) (pow_nonneg hH₀ _)
      · exact (pow_le_pow_left₀ (inv_nonneg.mpr hL.le) hInv _).trans (pow_le_pow_right₀ hH hl)
      · exact Real.sqrt_le_sqrt (pow_le_pow_left₀ hL.le hTop _)
    · change ‖scalarJets 6 (regularEnergy_dilateTest hL f) a (i,j)‖ ≤ _
      rw [scalarJets_coordinate_any, ite_eq_right hj, norm_zero]
      dsimp only [S]
      positivity
  change ‖U‖ ≤ _ * ‖V‖
  calc
    ‖U‖ ≤ ∑ a : Orders 6, ‖U a‖ := piLp_norm_le_sum U
    _ ≤ ∑ _ : Orders 6, ∑ _ : Axis × Axis, S * ‖V‖ := by
      exact Finset.sum_le_sum fun a _ =>
        (piLp_norm_le_sum (U a)).trans (Finset.sum_le_sum fun ij _ => hCoord a ij)
    _ = _ := by simp [S, regularEnergyAuxiliaryDilationCost, mul_assoc]

/-- Physical dilation on the eight completed order-six fields has one
operator bound for scales and inverse scales bounded by the same `H`. -/
theorem regularEnergyPrepared_auxiliaryIncrement_dilate {H L : ℝ} (hH : 1 ≤ H)
    (hL : 0 < L) (hTop : L ≤ H) (hInv : L⁻¹ ≤ H) (u : AuxiliarySlot → ScalarCompletion 6) :
    ∃ v : AuxiliarySlot → ScalarCompletion 6, ‖v‖ ≤ regularEnergyAuxiliaryDilationCost H * ‖u‖ ∧
      nativeAuxiliaryIncrement v = dilatedAux L (nativeAuxiliaryIncrement u) := by
  let j := (includeScalar 6).toLinearMap
  let f := ((includeScalar 6).comp (regularEnergy_dilateTest hL)).toLinearMap
  let D := f.extendOfNorm j
  have hf (w : Test) : ‖f w‖ ≤ regularEnergyAuxiliaryDilationCost H * ‖j w‖ :=
    regularEnergy_dilateTest_dirichlet_le hH hL hTop hInv w
  have hD (w : ScalarCompletion 6) : ‖D w‖ ≤ regularEnergyAuxiliaryDilationCost H * ‖w‖ :=
    LinearMap.norm_extendOfNorm_apply_le (dense_scalar 6) _ hf w
  have hValue (w : ScalarCompletion 6) (x : Space3) :
      dirichletValue 4 (D w) x = dirichletValue 4 w (L⁻¹ • x) := by
    let ev (z : Space3) := BoundedContinuousFunction.evalCLM ℝ z ∘L dirichletValue 4
    change ev x (D w) = ev (L⁻¹ • x) w
    refine (dense_scalar 6).induction_on w
      (isClosed_eq ((ev x).continuous.comp D.continuous) (ev (L⁻¹ • x)).continuous) ?_
    intro w
    change dirichletValue 4 (D (j w)) x = dirichletValue 4 (includeScalar 6 w) (L⁻¹ • x)
    rw [show D (j w) = includeScalar 6 (regularEnergy_dilateTest hL w) from
      LinearMap.extendOfNorm_eq (dense_scalar 6) ⟨_,hf⟩ w, dirichletValue_test, dirichletValue_test]
    rfl
  let v (q : AuxiliarySlot) := D (u q)
  have hCost : 0 ≤ regularEnergyAuxiliaryDilationCost H := by
    have h0 := zero_le_one.trans hH
    unfold regularEnergyAuxiliaryDilationCost
    positivity
  refine ⟨v,(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun q =>
    (hD (u q)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u q) hCost),?_⟩
  apply aux_eq_of_slots
  intro q x
  rw [nativeAuxiliaryIncrement_slot, hValue]
  rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl

end QG.Scalar.Fields
