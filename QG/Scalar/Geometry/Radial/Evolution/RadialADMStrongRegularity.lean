import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedStrongStage
import QG.Scalar.Geometry.Radial.Evolution.RadialConformalMass

/-! The integral defining the native radial ADM mass is smooth in the
completed entrance coordinates. Its coefficients and quadratic rates
are the actual ones from the radial Hamiltonian constraint. -/

noncomputable section
open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff ENNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Approximation
open QG.Canonical.BH.RegularFlow (Phase coordinates)
open QG.Canonical.BH.FractionSymbol

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

open private phaseSixValueBoundedMap from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixValueJets
open private boundedFieldToLpTop from QG.Scalar.Geometry.MassVariation.MassRayStrongValueComposition
open private integrable_bounded_coefficient from QG.Scalar.Geometry.Dirichlet.FieldFinite

private abbrev SpatialL2 := Lp ℝ 2 (volume : Measure Space3)

private def weightedSquare (b : BoundedField) (u : SpatialL2) : ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume 2 2
    ((ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ 2 2 (b.memLp_top.toLp b) u) u

private theorem weightedSquare_contDiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ∞ω} {b : X → BoundedField} {u : X → SpatialL2}
    (hb : ContDiff ℝ n b) (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (fun z => weightedSquare (b z) (u z)) := by
  have h₁ := (boundedFieldToLpTop.contDiff.comp hb : ContDiff ℝ n _)
  have h₂ := (((ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ 2 2).contDiff.comp h₁).clm_apply hu
  exact (((ContinuousLinearMap.mul ℝ ℝ).lpPairing volume 2 2).contDiff.comp h₂).clm_apply hu

private theorem weightedSquare_integral (b : BoundedField) (u : SpatialL2) {f : Function3}
    (hf : ⇑u =ᵐ[volume] f) :
    weightedSquare b u = ∫ x, b x * f x ^ 2 := by
  rw [weightedSquare,ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (b.memLp_top.toLp b) u,
    b.memLp_top.coeFn_toLp, hf] with x h₁ h₂ h₃
  change (ContinuousLinearMap.mul ℝ ℝ)
    ((⇑((ContinuousLinearMap.mul ℝ ℝ).holder 2 (b.memLp_top.toLp b) u)) x) (u x) = _
  rw [h₁,h₂,h₃]
  simp only [ContinuousLinearMap.mul_apply',pow_two,mul_assoc]

private theorem weightedSquare_integrable (b : BoundedField) (u : SpatialL2) {f : Function3}
    (hf : ⇑u =ᵐ[volume] f) :
    Integrable (fun x => b x * f x ^ 2) := by
  have h := (Lp.memLp u).ae_eq hf
  simpa only [pow_two,← mul_assoc] using
    integrable_bounded_coefficient h h b.continuous b.norm_coe_le_norm

private theorem radialGradientIncrement_ae (u : AuxiliarySlot → ScalarCompletion 6) (j i : Axis) :
    ⇑(rateValue (gradientRate i (dirichletForget (by decide : 2 ≤ 6) (u (false,some j))))) =ᵐ[volume]
      partialD (auxiliarySlot (nativeAuxiliaryIncrement u) (false,some j)) i := by
  rw [nativeAuxiliaryIncrement_slot]
  exact gradientRate_ae i (dirichletForget (by decide) (u (false,some j)))

/-- Determinant powers supply exactly the two conformal coefficients
in the ordinary Lebesgue ADM integral. -/
private theorem radialDeterminant {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (hS : ScalarOnly (toEnergy units q)) (hs : regularSolve q a ψ) (x : Space3) :
    (baseDensityValues units (toEnergy units q) a x).metric.det = (ψ ‖x‖)^12 := by
  change ((Energy.data (toEnergy units q)).metric units (Energy.potentials a) x).det = _
  rw [Energy.metric_data, Energy.spatialMetric_conformal_of_scalarOnly hS
    (fun z => (hs.2.2.1 z).2.1)]
  change Matrix.det ((ψ ‖x‖)^4 • (1 : Mat3)) = _
  rw [Matrix.det_smul,Matrix.det_one,mul_one, ← pow_mul]
  norm_num

private theorem radialADM_constraint_expansion {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (hs : regularSolve q a ψ) (x : Space3) :
    let u := ψ ‖x‖
    let y := toEnergy units q
    let P := spatialMomentum units y a x
    (-grad2 (fun z : Space3 => ψ ‖z‖) x) =
      Real.pi * (∑ i, u * (partialD (position y sc) i x)^2) +
      Real.pi * (u ^ (-7 : ℤ) * velocity y sc x ^ 2) +
      32 * Real.pi^2 * (∑ i, ∑ j, u * (P i j)^2) := by
  intro u y P
  have hu : 0 < u := (hs.2.2.1 x).1
  have he : dot3 (u^4 • P) (u^4 • P) = u^8 * (∑ i, ∑ j, P i j ^ 2) := by
    simp only [dot3,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hp : u^8 * u ^ (-7 : ℤ) = u := by
    rw [← zpow_natCast u 8,← zpow_add₀ hu.ne']
    norm_num
  rw [(hs.2.2.1 x).2.2.2.2]
  change Real.pi * (∑ i, partialD (position y sc) i x ^ 2) * u +
    (Real.pi * velocity y sc x ^ 2 + 32 * Real.pi ^ 2 * dot3 (u^4 • P) (u^4 • P)) *
      u ^ (-7 : ℤ) = _
  rw [he, add_mul]
  simp only [← Finset.mul_sum]
  rw [show 32 * Real.pi^2 * (u^8 * (∑ i, ∑ j, P i j ^ 2)) * u ^ (-7 : ℤ) =
    32 * Real.pi^2 * (∑ i, ∑ j, P i j ^ 2) * (u^8 * u ^ (-7 : ℤ)) by ring]
  rw [hp]
  ring

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- A smooth extension of the radial ADM mass on the completed
order-six product, with exact equality at every physical regular radial
solve represented in the entrance ball. The mass uses the original
full-space Lebesgue integral. -/
theorem continuation_radialADM_smooth_extension (A : Canonical.BH.Continuation g J) (t : ℝ) (n : ℕ) :
    ∃ r > (0 : ℝ), ∃ M : StrongPhaseSixParameter → ℝ, ContDiff ℝ n M ∧
      ∀ z ∈ ball (0 : StrongPhaseSixParameter) r, ∀ (q : Amp) (ψ : ℝ → ℝ),
        coordinates 6 (A.y t)+z.1 = coordinates 6 (toEnergy units q) →
        ScalarOnly (toEnergy units q) →
        regularSolve q (phaseSixAuxiliary (A.a t) z) ψ → M z = mass ψ := by
  let y := A.y t
  let a := A.a t
  have hy := (A.lift t).2.1
  have hSta : Energy.Stationary units y 0 a := (A.lift t).2.2.2.2.2.1
  let hA := continuation_centre_value_spatialJetMemLp A t
  obtain ⟨B,m,hm,hmarg⟩ := continuation_centre_value_margin A t
  obtain ⟨r,hr,m₀,M₀,hm₀,hM₀,hdet⟩ := phaseSixCompletedValue_det_range hA hm hmarg
  have hDetSmooth (k : ℕ) : ContDiff ℝ k
      (fun w : ValueCoordinates => (DensityValues.ofCoords w).metric.det) := by
    simp only [Matrix.det_apply]
    refine ContDiff.sum fun σ _ => (contDiff_prod fun i _ => ?_).const_smul (Equiv.Perm.sign σ)
    change ContDiff ℝ k (fun w : ValueCoordinates => w.1 (σ i) i)
    fun_prop
  have hCoef (p : ℝ) : ∃ f : ValueCoordinates → ℝ, (∀ k : ℕ, ContDiff ℝ k f) ∧
      ∀ w, m₀ ≤ (DensityValues.ofCoords w).metric.det →
        (DensityValues.ofCoords w).metric.det ≤ M₀ → f w = (DensityValues.ofCoords w).metric.det ^ p := by
    apply valueCoefficient_smooth_extension hm₀ hM₀
    intro w hw k
    exact (Real.contDiffAt_rpow_const_of_ne hw.ne').comp w ((hDetSmooth k).contDiffAt)
  obtain ⟨f₁,hf₁,h₁⟩ := hCoef (12⁻¹ : ℝ)
  obtain ⟨f₂,hf₂,h₂⟩ := hCoef ((-7 : ℝ) * 12⁻¹)
  let V (z : StrongPhaseSixParameter) := phaseSixCompletedValue hA z
  let C₁ (z : StrongPhaseSixParameter) := boundedComposition f₁ (hf₁ 0).continuous (V z)
  let C₂ (z : StrongPhaseSixParameter) := boundedComposition f₂ (hf₂ 0).continuous (V z)
  have hV : ContDiff ℝ n V := by
    unfold V phaseSixCompletedValue
    have hm : ContDiff ℝ (n : ℕ∞ω)
        (⇑(phaseSixValueBoundedMap [] (by simp)) : StrongPhaseSixParameter → Space3 →ᵇ ValueCoordinates) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := StrongPhaseSixParameter)
        (F := Space3 →ᵇ ValueCoordinates) (n := (n : ℕ∞ω)) (phaseSixValueBoundedMap [] (by simp))
    exact contDiff_const.add hm
  have hC₁ : ContDiff ℝ n C₁ := (boundedComposition_contDiff hf₁ n).comp hV
  have hC₂ : ContDiff ℝ n C₂ := (boundedComposition_contDiff hf₂ n).comp hV
  let H (z : StrongPhaseSixParameter) := coordinates 6 y + z.1
  let Q (i : Axis) (z : StrongPhaseSixParameter) : SpatialL2 :=
    phaseSixPositionDerivativeLp [i] (by simp) (by simp) sc (H z)
  let U (z : StrongPhaseSixParameter) : SpatialL2 :=
    phaseSixVelocityDerivativeLp [] (by simp) sc (H z)
  have hH : ContDiff ℝ n H := contDiff_const.add contDiff_fst
  have hQ (i : Axis) : ContDiff ℝ n (Q i) :=
    (phaseSixPositionDerivativeLp [i] (by simp) (by simp) sc).contDiff.comp hH
  have hU : ContDiff ℝ n U := (phaseSixVelocityDerivativeLp [] (by simp) sc).contDiff.comp hH
  let aG (j i : Axis) := (hSta.regular _ (auxiliarySlot_mem a (false,some j))).2.2 i
  let G (j i : Axis) (z : StrongPhaseSixParameter) : SpatialL2 :=
    (aG j i).toLp _ + rateValue (gradientRate i (dirichletForget (by decide) (z.2 (false,some j))))
  have hG (j i : Axis) : ContDiff ℝ n (G j i) := by
    let D : StrongPhaseSixParameter →L[ℝ] SpatialL2 :=
      rateValue ∘L gradientRate i ∘L dirichletForget (by decide) ∘L
        ContinuousLinearMap.proj (false,some j) ∘L ContinuousLinearMap.snd ℝ Phase
        (AuxiliarySlot → ScalarCompletion 6)
    change ContDiff ℝ n (fun z => (aG j i).toLp _ + D z)
    exact contDiff_const.add (ContinuousLinearMap.contDiff (𝕜 := ℝ)
      (E := StrongPhaseSixParameter) (F := SpatialL2) (n := (n : ℕ∞ω)) D)
  let L (i j : Axis) (z : StrongPhaseSixParameter) : SpatialL2 :=
    G i j z + G j i z - (2 / 3 * kr i j : ℝ) • ∑ k, G k k z
  have hL (i j : Axis) : ContDiff ℝ n (L i j) :=
    ((hG i j).add (hG j i)).sub ((ContDiff.sum fun k _ => hG k k).const_smul _)
  let M (z : StrongPhaseSixParameter) :=
    (Real.pi * (∑ i, weightedSquare (C₁ z) (Q i z)) +
      Real.pi * weightedSquare (C₂ z) (U z) +
      32 * Real.pi^2 * (∑ i, ∑ j, weightedSquare (C₁ z) (L i j z))) / (2 * Real.pi)
  have hM : ContDiff ℝ n M := by
    let F₁ (z : StrongPhaseSixParameter) := ∑ i, weightedSquare (C₁ z) (Q i z)
    let F₂ (z : StrongPhaseSixParameter) := weightedSquare (C₂ z) (U z)
    let F₃ (z : StrongPhaseSixParameter) := ∑ i, ∑ j, weightedSquare (C₁ z) (L i j z)
    have h₁ : ContDiff ℝ n F₁ := ContDiff.sum fun i _ => weightedSquare_contDiff hC₁ (hQ i)
    have h₂ : ContDiff ℝ n F₂ := weightedSquare_contDiff hC₂ hU
    have h₃ : ContDiff ℝ n F₃ := ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      weightedSquare_contDiff hC₁ (hL i j)
    have hπ : ContDiff ℝ n (fun _ : StrongPhaseSixParameter => Real.pi) := contDiff_const
    have hπ₂ : ContDiff ℝ n (fun _ : StrongPhaseSixParameter => 32 * Real.pi ^ 2) := contDiff_const
    exact (((hπ.mul h₁).add (hπ.mul h₂)).add (hπ₂.mul h₃)).div_const _
  refine ⟨r,hr,M,hM,fun z hz q ψ hCoord hScalar hSol => ?_⟩
  let Y := toEnergy units q
  let b := phaseSixAuxiliary a z
  let R (x : Space3) := ψ ‖x‖
  let p (x : Space3) := velocity Y sc x
  let f (i : Axis) (x : Space3) := partialD (position Y sc) i x
  let P' (i j : Axis) (x : Space3) := spatialMomentum units Y b x i j
  have h₀ (x : Space3) : 0 < R x := (hSol.2.2.1 x).1
  have hD (x : Space3) : (DensityValues.ofCoords (V z x)).metric.det = R x ^ 12 := by
    have h := phaseSixCompletedValue_eq hy hSol.1 hA hCoord x
    rw [show V z x = _ from h]
    exact radialDeterminant hScalar hSol x
  have hC₁e (x : Space3) : C₁ z x = R x := by
    rw [show C₁ z x = f₁ (V z x) from boundedComposition_apply _ _ _ _,
      h₁ _ (hdet z hz x).1 (hdet z hz x).2,hD]
    exact Real.pow_rpow_inv_natCast (h₀ x).le (by decide : (12 : ℕ) ≠ 0)
  have hC₂e (x : Space3) : C₂ z x = R x ^ (-7 : ℤ) := by
    rw [show C₂ z x = f₂ (V z x) from boundedComposition_apply _ _ _ _,
      h₂ _ (hdet z hz x).1 (hdet z hz x).2,hD, ← Real.rpow_natCast,
      ← Real.rpow_mul (h₀ x).le]
    norm_num [Real.rpow_intCast]
  have hQe (i : Axis) : ⇑(Q i z) =ᵐ[volume] f i := by
    change ⇑(phaseSixPositionDerivativeLp [i] _ _ sc (H z)) =ᵐ[volume] _
    rw [show H z = coordinates 6 Y from hCoord]
    exact phaseSixPositionDerivativeLp_ae _ _ _ _ hSol.1
  have hUe : ⇑(U z) =ᵐ[volume] p := by
    change ⇑(phaseSixVelocityDerivativeLp [] _ sc (H z)) =ᵐ[volume] _
    rw [show H z = coordinates 6 Y from hCoord]
    exact phaseSixVelocityDerivativeLp_ae _ _ _ hSol.1
  have hGe (j i : Axis) : ⇑(G j i z) =ᵐ[volume] partialD (b.1.2 j) i := by
    have ha₁ := ((hSta.regular _ (auxiliarySlot_mem a (false,some j))).1 1).differentiable one_ne_zero
    have ha₂ := ((nativeAuxiliaryIncrement_dirichlet z.2 (false,some j)).1).differentiable (by decide)
    have he : b.1.2 j = a.1.2 j + auxiliarySlot (nativeAuxiliaryIncrement z.2) (false,some j) :=
      phaseSixAuxiliary_slot a z (false,some j)
    filter_upwards [Lp.coeFn_add ((aG j i).toLp _)
      (rateValue (gradientRate i (dirichletForget (by decide) (z.2 (false,some j))))),
      (aG j i).coeFn_toLp,radialGradientIncrement_ae z.2 j i] with x h₁ h₂ h₃
    rw [he]
    simp only [G,h₁,h₂,h₃,Pi.add_apply,partialD]
    change _ = (fderiv ℝ (auxiliarySlot a (false,some j) +
      auxiliarySlot (nativeAuxiliaryIncrement z.2) (false,some j)) x) _
    rw [fderiv_add (ha₁ x) (ha₂ x),add_apply]
  have hLe (i j : Axis) : ⇑(L i j z) =ᵐ[volume] P' i j := by
    have hSum : ⇑(∑ k, G k k z) =ᵐ[volume] (fun x => ∑ k, partialD (b.1.2 k) k x) := by
      have h := Lp.coeFn_finsetSum (μ := volume) Finset.univ (fun k => G k k z)
      filter_upwards [h,Filter.eventually_all.mpr (fun k => hGe k k)] with x h hx
      simp only [h,Finset.sum_apply,hx]
    rw [show P' i j = (fun x => radialLongitudinal b.1.2 x i j) from by
      exact funext fun x => congrFun (congrFun (congrFun
        (scalar_momentum_longitudinal units hScalar b) x) i) j]
    let c : ℝ := 2/3 * kr i j
    filter_upwards [Lp.coeFn_sub (G i j z + G j i z) (c • ∑ k, G k k z),
      Lp.coeFn_add (G i j z) (G j i z),Lp.coeFn_smul c (∑ k, G k k z),
      hGe i j,hGe j i,hSum] with x h₁ h₂ h₃ h₄ h₅ h₆
    simp only [L,h₁,h₂,h₃,h₄,h₅,h₆,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,radialLongitudinal,Matrix.of_apply,c]
  have hI₁ (i : Axis) : Integrable (fun x => R x * (f i x)^2) := by
    simpa only [hC₁e] using weightedSquare_integrable (C₁ z) (Q i z) (hQe i)
  have hI₂ : Integrable (fun x => R x ^ (-7 : ℤ) * (p x)^2) := by
    simpa only [hC₂e] using weightedSquare_integrable (C₂ z) (U z) hUe
  have hI₃ (i j : Axis) : Integrable (fun x => R x * (P' i j x)^2) := by
    simpa only [hC₁e] using weightedSquare_integrable (C₁ z) (L i j z) (hLe i j)
  have hI₁' := (integrable_finsetSum Finset.univ (fun i _ => hI₁ i)).const_mul Real.pi
  have hI₂' := hI₂.const_mul Real.pi
  have hI₃' := (integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum
    Finset.univ (fun j _ => hI₃ i j))).const_mul (32 * Real.pi ^ 2)
  have hInt : (∫ x, -grad2 R x) =
      Real.pi * (∑ i, weightedSquare (C₁ z) (Q i z)) +
      Real.pi * weightedSquare (C₂ z) (U z) +
      32 * Real.pi^2 * (∑ i, ∑ j, weightedSquare (C₁ z) (L i j z)) := by
    simp only [weightedSquare_integral _ _ (hQe _),weightedSquare_integral _ _ hUe,
      weightedSquare_integral _ _ (hLe _ _), hC₁e,hC₂e]
    conv_rhs =>
      simp only [← integral_finsetSum _ (fun j _ => hI₃ _ j),
        ← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI₃ i j)),
        ← integral_finsetSum _ (fun i _ => hI₁ i),← integral_const_mul]
    rw [← integral_add hI₁' hI₂']
    change _ = (∫ x, ((fun w => Real.pi * ∑ i, R w * f i w ^ 2) +
      (fun w => Real.pi * (R w ^ (-7 : ℤ) * p w ^ 2))) x) + _
    rw [← integral_add (hI₁'.add hI₂') hI₃']
    apply integral_congr_ae
    exact .of_forall fun x => radialADM_constraint_expansion hSol x
  rw [Canonical.BH.FractionSymbol.mass,← integral_neg]
  exact congrArg (fun v : ℝ => v / (2 * Real.pi)) hInt.symm

end QG.Scalar.Geometry.Dirichlet
