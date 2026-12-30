import QG.Scalar.Fields.Slices.ADMTimeBoundaryVariation

/-! Equality of mixed parameter rates and the surviving shift divergence
in the antisymmetric time boundary form. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel
open QG.Geometry.Hamiltonian (Direction pairing)
open QG.Scalar.Fields (hasDerivAt_d4_of_family)
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.ADM

private theorem parameterPair_rateX {F : ℝ × ℝ → ℝ} {s t : ℝ}
    (hF : DifferentiableAt ℝ F (s, t)) :
    HasDerivAt (fun u => F (u, t)) (fderiv ℝ F (s, t) (1, 0)) s :=
  hF.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))

private theorem parameterPair_rateY {F : ℝ × ℝ → ℝ} {s t : ℝ}
    (hF : DifferentiableAt ℝ F (s, t)) :
    HasDerivAt (fun u => F (s, u)) (fderiv ℝ F (s, t) (0, 1)) t :=
  hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))

/-- Mixed second derivatives of a smooth two-parameter family agree. -/
theorem hasDerivAt_boundaryMixedParameterRates {F : ℝ × ℝ → ℝ}
    (hF : ContDiffAt ℝ 2 F (0, 0)) :
    let M := fderiv ℝ (fderiv ℝ F) (0, 0) (0, 1) (1, 0)
    HasDerivAt (fun t => deriv (fun s => F (s, t)) 0) M 0 ∧
    HasDerivAt (fun s => deriv (fun t => F (s, t)) 0) M 0 := by
  dsimp only
  have hXY := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hDiff := hF.eventually (by simp)
  have heX : (fun t => deriv (fun s => F (s, t)) 0) =ᶠ[𝓝 0]
      fun t => fderiv ℝ F (0, t) (1, 0) := by
    have hT : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hT.eventually hDiff] with t ht
    exact (parameterPair_rateX (ht.differentiableAt two_ne_zero)).deriv
  have heY : (fun s => deriv (fun t => F (s, t)) 0) =ᶠ[𝓝 0]
      fun s => fderiv ℝ F (s, 0) (0, 1) := by
    have hT : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hT.eventually hDiff] with s hs
    exact (parameterPair_rateY (hs.differentiableAt two_ne_zero)).deriv
  have hd (v : ℝ × ℝ) : HasFDerivAt (fun z => fderiv ℝ F z v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ F) (0, 0))) (0, 0) :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (0, 0) hXY
  have hs := hF.isSymmSndFDerivAt (by norm_num) (0, 1) (1, 0)
  have hleft : HasDerivAt (fun t => fderiv ℝ F (0, t) (1, 0))
      (fderiv ℝ (fderiv ℝ F) (0, 0) (0, 1) (1, 0)) 0 :=
    (hd (1, 0)).comp_hasDerivAt (f := fun t : ℝ => ((0 : ℝ), t)) (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ)))
  refine ⟨hleft.congr_of_eventuallyEq heX, ?_⟩
  have hright : HasDerivAt (fun s => fderiv ℝ F (s, 0) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (0, 0) (1, 0) (0, 1)) 0 :=
    (hd (0, 1)).comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  rw [← hs] at hright
  exact hright.congr_of_eventuallyEq heY

/-- Commuting the parameter derivative of the weighted shift with the
spatial derivative. Here `R` denotes `√det h/N` and `W` the other parameter's
first shift variation. -/
theorem hasDerivAt_weightedShift_d4
    {R : ℝ → Function4} {W : ℝ → Axis → Function4} {δR : Function4}
    {δW : Axis → Function4} {p : Four}
    (hR : ContDiffAt ℝ 2 (fun z : ℝ × Four => R z.1 z.2) (0, p))
    (hW : ∀ i, ContDiffAt ℝ 2 (fun z : ℝ × Four => W z.1 i z.2) (0, p))
    (hδR : ∀ᶠ q in 𝓝 p, HasDerivAt (fun s => R s q) (δR q) 0)
    (hδW : ∀ i, ∀ᶠ q in 𝓝 p, HasDerivAt (fun s => W s i q) (δW i q) 0)
    (i : Axis) :
    HasDerivAt (fun s => d4 (fun q => R s q * W s i q) i.succ p)
      (d4 (fun q => δR q * W 0 i q + R 0 q * δW i q) i.succ p) 0 := by
  apply hasDerivAt_d4_of_family (F := fun z => R z.1 z.2 * W z.1 i z.2)
    (hR.mul (hW i))
  filter_upwards [hδR, hδW i] with q hq hq'
  exact hq.mul hq'

/-- After antisymmetrization, the mixed shift variation cancels inside the
spatial divergence. -/
theorem weightedShift_crossedDivergence (γ : ℝ)
    {R δRX δRY : Function4} {VX VY dV : Axis → Function4} {p : Four}
    (hR : DifferentiableAt ℝ R p) (hX : DifferentiableAt ℝ δRX p)
    (hY : DifferentiableAt ℝ δRY p) (hVX : ∀ i, DifferentiableAt ℝ (VX i) p)
    (hVY : ∀ i, DifferentiableAt ℝ (VY i) p)
    (hdV : ∀ i, DifferentiableAt ℝ (dV i) p) :
    (sliceDensityDivergence (fun i q => δRY q * VX i q + R q * dV i q) p -
      sliceDensityDivergence (fun i q => δRX q * VY i q + R q * dV i q) p) / γ =
      sliceDensityDivergence (fun i q => (δRY q * VX i q - δRX q * VY i q) / γ) p := by
  simp only [sliceDensityDivergence, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hDX : DifferentiableAt ℝ (fun q => δRY q * VX i q + R q * dV i q) p :=
    (hY.mul (hVX i)).add (hR.mul (hdV i))
  have hDY : DifferentiableAt ℝ (fun q => δRX q * VY i q + R q * dV i q) p :=
    (hX.mul (hVY i)).add (hR.mul (hdV i))
  have hdiff : DifferentiableAt ℝ
      (fun q => (δRY q * VX i q + R q * dV i q) -
        (δRX q * VY i q + R q * dV i q)) p := hDX.sub hDY
  have hd : d4 (fun q => (δRY q * VX i q + R q * dV i q) -
        (δRX q * VY i q + R q * dV i q)) i.succ p =
      d4 (fun q => δRY q * VX i q + R q * dV i q) i.succ p -
      d4 (fun q => δRX q * VY i q + R q * dV i q) i.succ p := by
    simp only [d4, fderiv_fun_sub hDX hDY, _root_.sub_apply]
  rw [← hd]
  have he : (fun q => ((δRY q * VX i q + R q * dV i q) -
      (δRX q * VY i q + R q * dV i q)) * γ⁻¹) =
      fun q => (δRY q * VX i q - δRX q * VY i q) / γ := by
    funext q
    simp only [div_eq_mul_inv]
    ring
  rw [← he]
  simp only [d4, fderiv_mul_const hdiff, _root_.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- The spatial integral of the crossed time variation is the canonical
pairing when the surviving vector density is compactly supported. -/
theorem integral_timeBoundary_antisym {t : ℝ}
    {ΘX ΘY : ℝ → Function3} {X Y : Space3 → Direction} {J : Axis → Function4}
    (hΘ : ∀ x, HasDerivAt (fun s => ΘX s x - ΘY s x)
      (pairing (X x) (Y x) + sliceDensityDivergence J (t, x)) 0)
    (hpair : Integrable (fun x => pairing (X x) (Y x)))
    (hJ : ∀ i, ContDiff ℝ 1 (J i))
    (hJc : ∀ i, HasCompactSupport (fun x => J i (t, x))) :
    (∫ x, deriv (fun s => ΘX s x - ΘY s x) 0) = ∫ x, pairing (X x) (Y x) := by
  have hJs (i : Axis) : ContDiff ℝ 1 (fun x => J i (t, x)) :=
    (hJ i).comp (contDiff_const.prodMk contDiff_id)
  refine integral_timeBoundaryDensity_of_compactDivergence hpair hJs hJc fun x => ?_
  rw [(hΘ x).deriv]
  simp only [sliceDensityDivergence, d4_space ((hJ _).differentiable one_ne_zero (t, x))]

end QG.Scalar.Geometry.ADM
