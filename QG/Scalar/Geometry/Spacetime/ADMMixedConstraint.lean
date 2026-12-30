import QG.Scalar.Geometry.Spacetime.ADMLegendre
import QG.Geometry.Hamiltonian.CurvatureBulk
import QG.Geometry.Hamiltonian.SumReduction

/-! Conversion of the Codazzi projection into the divergence of the canonical
momentum density. -/

noncomputable section
open Filter QG.ScalarModel QG.Geometry Matrix
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

def codazzi3 (h M : Metric3) (r : Space3) (j : Axis) : ℝ :=
  ∑ i, (entryD M i i j r - entryD M j i i r +
    ∑ b, (gamma3 h r i i b * M r b j - gamma3 h r i j b * M r b i))

private theorem codazzi3_sub_trace {h A : Metric3} {f : Function3} {r : Space3}
    (hA : MatSmooth 1 A) (hs : ∀ y, (h y).IsSymm) (hf : DifferentiableAt ℝ f r) (j : Axis) :
    codazzi3 h (fun y => A y - f y • (1 : Mat3)) r j =
      codazzi3 h A r j + 2 * partialD f j r := by
  have hD (k a b : Axis) :
      entryD (fun y => A y - f y • (1 : Mat3)) k a b r =
        entryD A k a b r - partialD f k r * (1 : Mat3) a b := by
    simp only [entryD, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, partialD,
      fderiv_fun_sub (hA.differentiable le_rfl a b r) (hf.mul_const _),
      fderiv_mul_const hf, _root_.sub_apply, _root_.smul_apply,
      smul_eq_mul, mul_comm ((1 : Mat3) a b)]
  simp only [codazzi3, hD, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hΓ (i b : Axis) : gamma3 h r i j b = gamma3 h r i b j := gamma_symm hs i j b r
  simp only [hΓ]
  fin_cases j <;> norm_num [Fin.sum_univ_three, Matrix.one_apply] <;> ring

private theorem partialD_metric_connection {h : Metric3} {r : Space3}
    (hh : ∀ r, (h r).IsSymm) (hp : IsUnit (h r).det) (k a b : Axis) :
    entryD h k a b r =
      (∑ s, h r a s * gamma3 h r s k b) + ∑ s, h r b s * gamma3 h r s k a := by
  have he (i j k : Axis) : entryD h k i j r = entryD h k j i r := by
    unfold entryD
    rw [show (fun y => h y i j) = (fun y => h y j i) from funext fun y => (hh y).apply j i]
  rw [lower_gamma hp, lower_gamma hp, he b a k, he b k a, he a k b]
  ring

theorem codazzi3_canonical {h P : Metric3} {r : Space3}
    (hh : MatSmooth 1 h) (hP : MatSmooth 1 P) (hs : ∀ y, (h y).IsSymm)
    (hPs : ∀ y, (P y).IsSymm)
    (hp : ∀ y, (h y).PosDef) (γ : ℝ) (j : Axis) :
    codazzi3 h (fun y => (h y)⁻¹ * canonicalSecondForm γ (h y) (P y)) r j =
      γ / Real.sqrt (h r).det *
        ∑ u, h r j u * ∑ i, (entryD P i u i r + ∑ l, gamma3 h r u i l * P r i l) := by
  let v := fun y => Real.sqrt (h y).det
  let c := fun y => γ / v y
  let U := fun y => P y * h y
  let A := fun y => c y • U y
  let f := fun y => c y * (dot3 (h y) (P y) / 2)
  have he : (fun y => (h y)⁻¹ * canonicalSecondForm γ (h y) (P y)) =
      fun y => A y - f y • (1 : Mat3) := by
    funext y
    rw [canonicalSecondForm_mixed γ (hp y), smul_sub, smul_smul]
  have hv (y : Space3) : v y ≠ 0 := (Real.sqrt_pos.mpr (hp y).det_pos).ne'
  have hsqrt : ContDiff ℝ 1 v := by
    have hdet : ContDiff ℝ 1 (fun y => (h y).det) := by
      have hprod (σ : Equiv.Perm Axis) (s : Finset Axis) :
          ContDiff ℝ 1 (fun y => ∏ i ∈ s, h y (σ i) i) := by
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.prod_empty] using (contDiff_const (c := (1 : ℝ)))
        | @insert i s hi ih =>
          rw [show (fun y => ∏ a ∈ insert i s, h y (σ a) a) =
            (fun y => h y (σ i) i * ∏ a ∈ s, h y (σ a) a) from
              funext fun y => Finset.prod_insert hi]
          exact (hh (σ i) i).mul ih
      simp only [Matrix.det_apply']
      exact ContDiff.sum fun σ _ => contDiff_const.mul (hprod σ Finset.univ)
    exact hdet.sqrt fun y => (hp y).det_pos.ne'
  have hc : ContDiff ℝ 1 c := contDiff_const.div hsqrt hv
  have hA : MatSmooth 1 A := fun a b => hc.mul ((hP.mul hh) a b)
  have hf : DifferentiableAt ℝ f r := by
    apply (hc.differentiable one_ne_zero r).mul
    have hdot : DifferentiableAt ℝ (fun y => dot3 (h y) (P y)) r :=
      DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
        (hh.differentiable le_rfl a b r).mul (hP.differentiable le_rfl a b r)
    simpa only [div_eq_mul_inv] using hdot.mul_const (2 : ℝ)⁻¹
  rw [he, codazzi3_sub_trace hA hs hf]
  have hcD (i : Axis) : partialD c i r = -(c r * ∑ b, gamma3 h r b i b) := by
    have hprod : (fun y => c y * v y) = fun _ => γ :=
      funext fun y => div_mul_cancel₀ _ (hv y)
    have hdiff := partialD_mul (hc.differentiable one_ne_zero r)
      (hsqrt.differentiable one_ne_zero r) i
    rw [hprod, show partialD (fun _ : Space3 => γ) i r = 0 by simp [partialD],
      show partialD v i r = _ from partialD_volume hh hs (fun y => (hp y).det_pos) i r] at hdiff
    apply (mul_right_inj' (hv r)).mp
    linear_combination -hdiff
  have htrace (y : Space3) : dot3 (h y) (P y) = (U y).trace := by
    rw [dot3_trace, (hs y).eq, Matrix.trace_mul_comm]
  have hfD : 2 * partialD f j r = ∑ i, entryD A j i i r := by
    have hfn : (fun y => (2 : ℝ) * f y) = fun y => ∑ i, A y i i := by
      funext y
      simp only [f, htrace, Matrix.trace, Matrix.diag_apply, A, Matrix.smul_apply,
        smul_eq_mul, ← Finset.mul_sum]
      ring
    have ht := partialD_mul (f := fun _ : Space3 => (2 : ℝ)) (differentiableAt_const 2) hf j
    rw [hfn, partialD_sum _ (fun a _ => hA.differentiable le_rfl a a r),
      show partialD (fun _ : Space3 => (2 : ℝ)) j r = 0 by simp [partialD], mul_zero, add_zero] at ht
    exact ht.symm
  have hAD (k a b : Axis) : entryD A k a b r =
      c r * (((matD P k r) * h r) a b + (P r * matD h k r) a b) +
        U r a b * partialD c k r := by
    change partialD (fun y => c y * U y a b) k r = _
    rw [partialD_mul (hc.differentiable one_ne_zero r) ((hP.mul hh).differentiable le_rfl a b r)]
    change c r * matD U k r a b + _ = _
    rw [matD_mul hP hh, Matrix.add_apply]
  rw [hfD]
  simp only [codazzi3, hAD]
  have hj (a b : Axis) : gamma3 h r a j b = gamma3 h r a b j :=
    gamma_symm hs a j b r
  change _ = c r * _
  simp only [hcD, A, U, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp only [matD, Matrix.of_apply]
  simp only [show ∀ k a b, partialD (fun y => h y a b) k r =
    (∑ s, h r a s * gamma3 h r s k b) + ∑ s, h r b s * gamma3 h r s k a from
      partialD_metric_connection hs (isUnit_iff_ne_zero.mpr (hp r).det_pos.ne')]
  have hPP (a b : Axis) : entryD P a b a r = partialD (fun y => P y a b) a r := by
    unfold entryD
    rw [show (fun y => P y b a) = (fun y => P y a b) from funext fun y => (hPs y).apply a b]
  have hph (a : Axis) : h r j a = h r a j := (hs r).apply a j
  simp only [hPP, hph, hj, Fin.sum_univ_three]
  simp only [gamma_symm hs 0 0 1 r, gamma_symm hs 0 0 2 r, gamma_symm hs 1 1 0 r,
    gamma_symm hs 1 1 2 r, gamma_symm hs 2 2 0 r, gamma_symm hs 2 2 1 r]
  ring


theorem RegularADM.ricciMixed_eq_of_germ {h : ScalarModel.Four → Mat3} {N φ : Function4}
    {V : Axis → Function4} {t : ℝ} {r : Space3} (H : RegularADM h N V (t,r))
    (c : Constants) (z : Fields) (p : Potentials)
    (hmetric : (fun y => h (t,y)) =ᶠ[𝓝 r] z.metric c p)
    (hh : MatSmooth 1 (z.metric c p)) (hP : MatSmooth 1 (z.momentum c p))
    (hPs : ∀ y, (z.momentum c p y).IsSymm) (hp : ∀ y, (z.metric c p y).PosDef)
    (hK : ∀ᶠ y in 𝓝 r, ∀ i j, secondForm h N V (t,y) i j =
      canonicalSecondForm c.gamma (h (t,y)) (z.momentum c p y) i j)
    (hφ : ∀ i : Axis, d4 φ i.succ (t,r) = partialD z.phi i r)
    (hφn : normalD V φ (t,r) = N (t,r) * (z.pi r / Real.sqrt (h (t,r)).det))
    (j : Axis) (hC : SpatialSimilarity.momentumResidual c z p r j = 0) :
    let Q := admFrame V (t,r)
    let g := admMetric h N V
    (Qᵀ * ScalarModel.ricci g (t,r) * Q) 0 j.succ =
      (c.gamma / 2) * (normalD V φ (t,r) * d4 φ j.succ (t,r)) := by
  dsimp only
  let M := fun y => (z.metric c p y)⁻¹ *
    canonicalSecondForm c.gamma (z.metric c p y) (z.momentum c p y)
  have hM (a b : Axis) : (fun y => mixedSecondForm h N V (t,y) a b) =ᶠ[𝓝 r]
      fun y => M y a b := by
    filter_upwards [hmetric,hK] with y he hKy
    simp only [mixedSecondForm, mixedLapseCurvature, mulVec, dotProduct, Finset.sum_div,
      mul_div_assoc, M, Matrix.mul_apply, ← he, ← hKy, secondForm]
  have hD (a b i : Axis) :
      d4 (fun q => mixedSecondForm h N V q a b) i.succ (t,r) =
        entryD M i a b r := by
    rw [d4_space ((H.mixedSecondForm_smooth a b).differentiableAt one_ne_zero)]
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis i)) (hM a b).fderiv_eq
  have hGamma (a b d : Axis) :
      sliceConnection h (t,r) a b d = gamma3 (z.metric c p) r a b d := by
    exact (H.sliceConnection_restrict a b d).eq_of_nhds.trans
      (gamma3_eventuallyEq hmetric a b d).eq_of_nhds
  have hMix :
      ((admFrame V (t,r))ᵀ * ScalarModel.ricci (admMetric h N V) (t,r) * admFrame V (t,r)) 0 j.succ =
        N (t,r) * codazzi3 (z.metric c p) M r j := by
    rw [H.ricci_codazzi]
    simp only [codazzi3, hD, hGamma, (hM _ _).eq_of_nhds]
  rw [hMix, codazzi3_canonical hh hP (fun y => isHermitian_iff_isSymm.mp (hp y).1) hPs hp,
    hφn, hφ j, hmetric.eq_of_nhds]
  let B := ∑ u, z.metric c p r j u *
    ∑ i, (entryD (z.momentum c p) i u i r +
      ∑ l, gamma3 (z.metric c p) r u i l * z.momentum c p r i l)
  let v := Real.sqrt (z.metric c p r).det
  have hC' : (-2 : ℝ) * B + z.pi r * partialD z.phi j r = 0 := hC
  have hB : B = z.pi r * partialD z.phi j r / 2 := by linarith only [hC']
  change N (t,r) * (c.gamma / v * B) =
    (c.gamma / 2) * (N (t,r) * (z.pi r / v) * partialD z.phi j r)
  rw [hB]
  ring

theorem RegularADM.ricciMixed_eq {h : ScalarModel.Four → Mat3} {N φ : Function4}
    {V : Axis → Function4} {t : ℝ} {r : Space3} (H : RegularADM h N V (t,r))
    (c : Constants) (z : Fields) (p : Potentials)
    (hmetric : (fun y => h (t,y)) = z.metric c p)
    (hh : MatSmooth 1 (z.metric c p)) (hP : MatSmooth 1 (z.momentum c p))
    (hPs : ∀ y, (z.momentum c p y).IsSymm) (hp : ∀ y, (z.metric c p y).PosDef)
    (hK : ∀ y i j, secondForm h N V (t,y) i j =
      canonicalSecondForm c.gamma (h (t,y)) (z.momentum c p y) i j)
    (hφ : ∀ i : Axis, d4 φ i.succ (t,r) = partialD z.phi i r)
    (hφn : normalD V φ (t,r) = N (t,r) * (z.pi r / Real.sqrt (h (t,r)).det))
    (j : Axis) (hC : SpatialSimilarity.momentumResidual c z p r j = 0) :
    let Q := admFrame V (t,r)
    let g := admMetric h N V
    (Qᵀ * ScalarModel.ricci g (t,r) * Q) 0 j.succ =
      (c.gamma / 2) * (normalD V φ (t,r) * d4 φ j.succ (t,r)) :=
  H.ricciMixed_eq_of_germ c z p hmetric.eventuallyEq hh hP hPs hp
    (Filter.Eventually.of_forall hK) hφ hφn j hC

end QG.Scalar.Geometry.ADM
