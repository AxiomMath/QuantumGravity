import QG.Scalar.Measurements.NullFaces.Flux.StationProbeCurl

/-! The original odd curl agrees with the Bondi master field on the punctured patch. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular movePoints)
open QG.Canonical.Null (Bondi)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedTrace_integral_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular
open private oddEnergy_integrand from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy
open private seedFluxOdd_mix seedFluxOdd_angle SeedDiamondRawInputs.signedGreen_oddMix_move
  from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxOddMix

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem stationProbe_mixedPartials {W : QuotientPoint → ℝ} {a : QuotientPoint}
    (hW : ContDiffAt ℝ 2 W a) :
    ∃ d : ℝ,
      HasDerivAt (fun r => fderiv ℝ W (a.1,r) (1,0)) d a.2 ∧
      HasDerivAt (fun u => fderiv ℝ W (u,a.2) (0,1)) d a.1 := by
  have hd := (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have h₀ := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (1,0) a)
  have h₁ := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (0,1) a)
  have hr := h₀.comp_hasDerivAt a.2 ((hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id' a.2))
  have hu := h₁.comp_hasDerivAt a.1 ((hasDerivAt_id' a.1).prodMk (hasDerivAt_const a.1 a.2))
  have hs := (hW.isSymmSndFDerivAt (by simp)).eq (0,1) (1,0)
  refine ⟨fderiv ℝ (fderiv ℝ W) a (0,1) (1,0), ?_, ?_⟩
  · simpa [Function.comp_def] using hr
  · simpa [Function.comp_def,hs] using hu

/-- The angular displacement contributes an exact differential to the odd curl. -/
theorem SeedDiamondRawInputs.stationProbeLeaf
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (j : ModeIndex), j.type = .odd →
        let v := movePoints D.g D.field (A-R) V.ξ
        EqOn (stationProbeCurl D H j (A-R).1) (seedMasterOddField D H j v.1) D.patch := by
  intro D J R A hR hA V H j hj v a ha
  let m := (A-R).1
  let X := P.polarLieCoordinate V.ξ
  let W := seedFluxOdd_angle H j X
  let S := seedMasterReadOddShift D H j v.1
  have hr : 0 < a.2 := (D.chart.2.2.2 a ha).2.1
  have hAng : angular j ≠ 0 := by
    have hj' : (2 : ℝ) ≤ j.degree := by exact_mod_cast j.high (by simp [hj])
    unfold angular
    have : 0 < (j.degree : ℝ) := by linarith
    positivity
  have hX := P.polarLieCoordinate_smooth_cut hχ hz ha 2
    (fun n => V.gauge.1 a ha n.val (mem_sphere_zero_iff_norm.mp n.property) 2)
  have hW : ContDiffAt ℝ 2 W a :=
    seedTrace_integral_smoothAt (E := oddEnergy_integrand H j (fun q i => (X q).2 i)) 2
      (fun n => ContDiffAt.sum fun i _ =>
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (a,n.val) (hX n).snd).mul
          (((seedOddCurl_contDiffAt H j i n.val).of_le (by decide : (2 : ℕ∞ω) ≤ 3)).comp
            (a,n.val) contDiffAt_snd))
  have hMaster : ContDiffAt ℝ 3 S a :=
    (P.signedGreen_seedMasterRegular hχ hz hR hA V.gauge ha H j).2.2.2.2.2.2
  have hS : DifferentiableAt ℝ (fun r => S (a.1,r)) a.2 := by
    have hSlice : DifferentiableAt ℝ (fun r : ℝ => (a.1,r)) a.2 :=
      (differentiableAt_const (c := a.1)).prodMk differentiableAt_id
    exact (hMaster.differentiableAt (by decide)).comp a.2 hSlice
  have hAt (p : QuotientPoint) (hp : p ∈ D.patch) (w : QuotientPoint)
      (hw : w = (1,0) ∨ w = (0,1)) :
      stationProbeMixed D H j m w p =
        stationProbeMixed D H j v.1 w p - fderiv ℝ W p w / angular j := by
    have hMove := SeedDiamondRawInputs.signedGreen_oddMix_move
      P hχ hz hR hA V.gauge H j hj p hp w hw
    change seedFluxOdd_mix D H j v.1 p w =
      seedFluxOdd_mix D H j m p w + p.2^2 * fderiv ℝ W p w at hMove
    change seedFluxOdd_mix D H j m p w / (p.2^2 * angular j) =
      seedFluxOdd_mix D H j v.1 p w / (p.2^2 * angular j) - fderiv ℝ W p w / angular j
    rw [hMove]
    field_simp [(D.chart.2.2.2 p hp).2.1.ne', hAng]
    ring
  have hClock (p : QuotientPoint) : stationProbeMixed D H j v.1 (1,0) p = -S p := by
    simp only [stationProbeMixed,S,seedMasterReadOddShift,seedSphereOddShiftRead,seedSphereShift,
      neg_mul,Finset.sum_neg_distrib,integral_neg,neg_div,neg_neg]
  have hRadial (p : QuotientPoint) (hp : p ∈ D.patch) :
      stationProbeMixed D H j v.1 (0,1) p = 0 := by
    have hZero : seedFluxOdd_mix D H j v.1 p (0,1) = 0 := by
      unfold seedFluxOdd_mix
      apply integral_eq_zero_of_ae
      exact .of_forall fun n => Finset.sum_eq_zero fun i _ => by
        rw [(V.bondi p hp _ (mem_sphere_zero_iff_norm.mp n.property)).2.1 i,zero_mul]
    change seedFluxOdd_mix D H j v.1 p (0,1) / (p.2^2 * angular j) = 0
    rw [hZero,zero_div]
  obtain ⟨d,hWr,hWu⟩ := stationProbe_mixedPartials hW
  have hkr : HasDerivAt (fun r => stationProbeMixed D H j m (1,0) (a.1,r))
      (-deriv (fun r => S (a.1,r)) a.2 - d / angular j) a.2 := by
    apply (hS.hasDerivAt.neg.fun_sub (hWr.div_const (angular j))).congr_of_eventuallyEq
    have hNear : ∀ᶠ r in 𝓝 a.2, (a.1,r) ∈ D.patch :=
      (continuous_const.prodMk continuous_id).continuousAt (D.chart.1.mem_nhds ha)
    filter_upwards [hNear] with r h
    rw [hAt _ h _ (.inl rfl), hClock, Pi.neg_apply]
  have hku : HasDerivAt (fun u => stationProbeMixed D H j m (0,1) (u,a.2))
      (-(d / angular j)) a.1 := by
    apply (hWu.div_const (angular j)).neg.congr_of_eventuallyEq
    have hNear : ∀ᶠ u in 𝓝 a.1, (u,a.2) ∈ D.patch :=
      (continuous_id.prodMk continuous_const).continuousAt (D.chart.1.mem_nhds ha)
    filter_upwards [hNear] with u h
    rw [hAt _ h _ (.inr rfl), hRadial _ h, zero_sub, Pi.neg_apply]
  change stationProbeCurl D H j m a = seedMasterOddField D H j v.1 a
  dsimp only [stationProbeCurl]
  rw [hkr.deriv, hku.deriv]
  change a.2^3 * Real.sqrt (angular j / (angular j - 2)) / Real.sqrt (c.gamma*c.hbar) *
      (-deriv (fun r => S (a.1,r)) a.2 - d / angular j - -(d / angular j)) / D.k a =
    -(Real.sqrt (angular j / (angular j - 2)) / Real.sqrt (c.gamma*c.hbar)) *
      (a.2^4 * deriv (fun r => S (a.1,r)) a.2 / D.k a) / a.2
  field_simp [hr.ne']
  ring

end QG.Scalar.Laboratory
