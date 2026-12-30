import QG.Scalar.Scattering.Collision.Angular.ScalarPairLogLoop

/-! Scalar logarithmic jet envelopes before taking the spectator supremum. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private loopLinearLogCoeff scalarLogEdgeCut scalarEdgePairValue_exp_local
  from QG.Scalar.Scattering.Collision.Angular.ScalarPairLogLoop
open private exists_iteratedDeriv_mul_le from QG.Scalar.Scattering.Collision.Angular.MixedAngularLogBounds
open private scalarEdge_angle_scales from QG.Scalar.Scattering.Collision.Angular.ScalarPairEdgeSchur

private def loopLogShapePrice (A : CollisionData) (r : ℝ) : ℝ :=
  |(loopInput 1 r A.μ A.contact).re| + |(loopLinearLogCoeff r).re|

private def scalarLoopEnvelope (A : CollisionData) (η : ℝ) : ℝ :=
  let H := scalarLoopLogBound (Real.exp 1) η A.μ
  1152 * H^2 + 96 * H + 3 * |A.contact|

private theorem loopLogShapePrice_le (A : CollisionData) {r η : ℝ}
    (hr : r ∈ Ioo 0 1) (hη : 0 < η) (hf : η ≤ r*(1-r)) :
    loopLogShapePrice A r ≤ 3 * scalarLoopEnvelope A η / (r*(1-r)) := by
  let d := r*(1-r)
  let E := scalarLoopEnvelope A η
  let L₀ := loopInput 1 r A.μ A.contact
  let L₁ := loopInput (Real.exp 1) r A.μ A.contact
  let B := loopLinearLogCoeff r
  have hd : 0 < d := hη.trans_le hf
  have hd₁ : d ≤ 1 := (mul_le_of_le_one_right hr.1.le (by linarith [hr.1])).trans hr.2.le
  have he₁ : 0 < Real.exp 1 := Real.exp_pos _
  have hH : 0 ≤ scalarLoopLogBound 1 η A.μ := scalarLoopLogBound_nonneg hη (hf.trans hd₁)
  have hHE : scalarLoopLogBound 1 η A.μ ≤ scalarLoopLogBound (Real.exp 1) η A.μ := by
    simp [scalarLoopLogBound]
  have hP := norm_loopInput_le_fraction_floor A.contact he₁ hr hη hf A.small.1
  have hP₀ := norm_loopInput_le_fraction_floor A.contact one_pos hr hη hf A.small.1
  have hL₀ : |L₀.re| ≤ E/d := by
    refine (Complex.abs_re_le_norm _).trans (hP₀.trans ?_)
    simp only [one_pow, one_div]
    rw [div_eq_mul_inv E, mul_comm E]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs := pow_le_pow_left₀ hH hHE 2
    dsimp only [E,scalarLoopEnvelope]
    linarith
  have hL₁ : |L₁.re| ≤ Real.exp 2 * (E/d) := by
    refine (Complex.abs_re_le_norm _).trans (hP.trans_eq ?_)
    have he : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      norm_num
    rw [he]
    change (Real.exp 1^2 / d) * E = Real.exp 1^2 * (E/d)
    ring
  have hEq : L₁.re = Real.exp 2 * (L₀.re + B.re) := by
    have h := congrArg Complex.re (loopInput_exp_eq A hr 1)
    simpa only [L₀,L₁,B, mul_one, Complex.ofReal_one, one_mul, Complex.re_ofReal_mul, Complex.add_re] using h
  have hSum : |L₀.re+B.re| ≤ E/d := by
    rw [hEq, abs_mul, abs_of_pos (Real.exp_pos _)] at hL₁
    exact le_of_mul_le_mul_left hL₁ (Real.exp_pos _)
  have hB : |B.re| ≤ 2*(E/d) := by
    have h := (abs_sub _ _).trans (add_le_add hSum hL₀)
    rw [add_sub_cancel_left] at h
    linarith
  change |L₀.re| + |B.re| ≤ _
  calc
    _ ≤ E/d + 2*(E/d) := add_le_add hL₀ hB
    _ = _ := by dsimp only [E,d]; ring

private theorem abs_iteratedDeriv_affine_le (L B : ℝ) (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (fun y => L + y*B) x| ≤ (|L|+|B|) * (1+|x|)^(k+1) := by
  cases k with
  | zero =>
    simp only [iteratedDeriv_zero,zero_add,pow_one]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith only [abs_nonneg L,abs_nonneg B,abs_nonneg x,mul_nonneg (abs_nonneg L) (abs_nonneg x)]
  | succ k =>
    have hd (x : ℝ) : iteratedDeriv (k+1) (fun y => L + y*B) x =
        (if k+1 = 1 then 1 else 0) * B := by
      rw [iteratedDeriv_const_add (Nat.succ_pos k) L]
      change iteratedDeriv (k+1) (fun y => id y * B) x = _
      rw [iteratedDeriv_mul_const_field id,iteratedDeriv_id]
      simp
    rw [hd]
    have hK : 1 ≤ (1+|x|)^(k+1+1) := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
    split <;> simp only [zero_mul,one_mul,abs_zero]
    · exact (le_add_of_nonneg_left (abs_nonneg L)).trans
        (le_mul_of_one_le_right (by positivity) hK)
    · positivity

private theorem exists_iteratedDeriv_loopInput_exp_re_le (A : CollisionData) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ,
      |iteratedDeriv k (fun y => (loopInput (Real.exp y) r A.μ A.contact).re) x| ≤
        C * (Real.exp (2*x) * loopLogShapePrice A r) * (1+|x|)^(k+1) := by
  let I := Ioo (0 : ℝ) 1
  let f (_ : I) (x : ℝ) := Real.exp (2*x)
  let g (r : I) (x : ℝ) := (loopInput 1 r A.μ A.contact).re + x*(loopLinearLogCoeff r).re
  let W (_ : I) (x : ℝ) := Real.exp (2*x)
  let U (r : I) (x : ℝ) := loopLogShapePrice A r * (1+|x|)
  have hsF (r : I) (j : ℕ) : ContDiff ℝ j (f r) :=
    (Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul contDiff_id)
  have hsG (r : I) (j : ℕ) : ContDiff ℝ j (g r) :=
    contDiff_const.add (contDiff_id.mul contDiff_const)
  have hW (r : I) (x : ℝ) : 0 ≤ W r x := Real.exp_nonneg _
  have hU (r : I) (x : ℝ) : 0 ≤ U r x := by unfold U loopLogShapePrice; positivity
  have hf (j : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r x, |iteratedDeriv j (f r) x| ≤ C*W r x*(1+|x|)^j := by
    refine ⟨2^j,by positivity,fun r x => ?_⟩
    have he : iteratedDeriv j (f r) x = (2 : ℝ)^j * Real.exp (2*x) :=
      congrFun (iteratedDeriv_exp_const_mul j (2 : ℝ)) x
    rw [he, abs_of_nonneg (by positivity)]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
  have hg (j : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r x, |iteratedDeriv j (g r) x| ≤ C*U r x*(1+|x|)^j := by
    refine ⟨1,zero_le_one,fun r x => ?_⟩
    simpa [g,U,loopLogShapePrice,pow_succ,mul_comm (1+|x|),mul_assoc] using
      abs_iteratedDeriv_affine_le (loopInput 1 r A.μ A.contact).re (loopLinearLogCoeff r).re j x
  obtain ⟨C,hC,h⟩ := exists_iteratedDeriv_mul_le f g W U hW hU hsF hsG hf hg k
  refine ⟨C,hC,fun r hr x => ?_⟩
  have he (y : ℝ) : (loopInput (Real.exp y) r A.μ A.contact).re = f ⟨r,hr⟩ y * g ⟨r,hr⟩ y := by
    simp only [loopInput_exp_eq A hr,Complex.re_ofReal_mul,Complex.add_re,f,g]
  rw [funext he]
  exact (h ⟨r,hr⟩ x).trans_eq (by dsimp only [W,U]; rw [pow_succ]; ring)

private theorem exists_scalarLogEdgeCut_logJet_le (A : CollisionData) (k : ℕ) :
    (∀ r ∈ Ioo (0 : ℝ) 1, ContDiff ℝ k (scalarLogEdgeCut A r)) ∧
    ∃ C ≥ (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) 1, ∀ x,
      |iteratedDeriv k (scalarLogEdgeCut A r) x| ≤ C * (1+|x|)^k := by
  let d (r : ℝ) := r*(1-r)
  let l (r : ℝ) := Real.sqrt (1-d r)
  let v (r : ℝ) := d r/(1-d r)^(3/2 : ℝ)
  have hL (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      0 < l r ∧ 1/2 ≤ l r ∧ l r ≤ 1 := by
    have hd := mul_nonneg hr.1.le (sub_nonneg.mpr hr.2.le)
    refine ⟨Real.sqrt_pos.mpr ?_,Real.le_sqrt_of_sq_le ?_,Real.sqrt_le_one.mpr ?_⟩ <;>
      dsimp only [d] <;> nlinarith [sq_nonneg (r-1/2)]
  have he (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : scalarLogEdgeCut A r =
      fun y => edgeQ A.χ (Real.exp (Real.log (l r)+y)) (v r) := by
    funext y
    simp [scalarLogEdgeCut, d,l,v,Real.exp_add,Real.exp_log (hL r hr).1]
  obtain ⟨hs, C,hC,h⟩ := exists_iteratedDeriv_edgeQ_exp_le A k
  refine ⟨fun r hr => ?_, C*(1+|Real.log (1/2 : ℝ)|)^k, by positivity,fun r hr x => ?_⟩
  · rw [he r hr]
    exact (hs (v r)).comp (contDiff_const.add contDiff_id)
  · rw [he r hr,iteratedDeriv_comp_const_add k (fun y => edgeQ A.χ (Real.exp y) (v r))]
    refine (h _ _).trans ?_
    have hl : |Real.log (l r)| ≤ |Real.log (1/2 : ℝ)| := by
      rw [abs_of_nonpos (Real.log_nonpos (hL r hr).1.le (hL r hr).2.2)]
      exact (neg_le_neg (Real.log_le_log (by norm_num) (hL r hr).2.1)).trans (neg_le_abs _)
    have hh : 1+|Real.log (l r)+x| ≤ (1+|Real.log (1/2 : ℝ)|)*(1+|x|) := by
      have ha := (abs_add_le (Real.log (l r)) x).trans (add_le_add hl (le_refl |x|))
      nlinarith [mul_nonneg (abs_nonneg (Real.log (1/2 : ℝ))) (abs_nonneg x)]
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) hC

private theorem exists_scalarLoopEnvelope_edgeFloor_le (A : CollisionData) :
    ∃ C ≥ (0 : ℝ), ∀ x, scalarLoopEnvelope A (edgeFloor A (Real.exp x)) ≤ C*(1+|x|)^4 := by
  let L := |Real.log fractionPower + chiConstant A.χ|
  let F := 1 + 2*(1+|Real.log 2|)^2 + L + |Real.log (A.μ^2)| + Real.pi
  have hF : 0 ≤ F := by dsimp only [F,L]; positivity [Real.pi_pos]
  refine ⟨1152*F^2 + 96*F + 3*|A.contact|,by positivity,fun x => ?_⟩
  let η := edgeFloor A (Real.exp x)
  let J := 1+|x|
  let H := scalarLoopLogBound (Real.exp 1) η A.μ
  have hJ : 1 ≤ J := le_add_of_nonneg_right (abs_nonneg _)
  have hJ₂ : 1 ≤ J^2 := one_le_pow₀ hJ
  have hJ₄ : J^2 ≤ J^4 := pow_le_pow_right₀ hJ (by norm_num)
  have hη := edgeFloor_pos A (Real.exp x)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hH : 0 ≤ H := scalarLoopLogBound_nonneg hη hη₁
  have hLog : |Real.log (2/Real.exp x)| ≤ (1+|Real.log 2|)*J := by
    rw [Real.log_div (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
    refine (abs_sub _ _).trans ?_
    dsimp only [J]
    nlinarith [mul_nonneg (abs_nonneg (Real.log 2)) (abs_nonneg x),abs_nonneg x]
  have hFloor : Real.log η⁻¹ ≤ (2*(1+|Real.log 2|)^2 + L)*J^2 := by
    refine (edgeFloor_log_le A _).trans ?_
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hLog 2
    rw [sq_abs,mul_pow] at hpow
    change 2 * Real.log (2/Real.exp x)^2 + L ≤ _
    nlinarith [le_mul_of_one_le_right (abs_nonneg (Real.log fractionPower + chiConstant A.χ)) hJ₂]
  have hHbound : H ≤ F*J^2 := by
    have h₀ := le_mul_of_one_le_right (by positivity [Real.pi_pos] : 0 ≤ 1+|Real.log (A.μ^2)|+Real.pi) hJ₂
    dsimp only [H,scalarLoopLogBound,F]
    rw [Real.log_exp,abs_one]
    linarith
  have hHs := pow_le_pow_left₀ hH hHbound 2
  rw [mul_pow, ← pow_mul] at hHs
  norm_num at hHs
  have hHJ := hHbound.trans (mul_le_mul_of_nonneg_left hJ₄ hF)
  have hAc := le_mul_of_one_le_right (abs_nonneg A.contact) (hJ₂.trans hJ₄)
  change 1152*H^2+96*H+3*|A.contact| ≤ (1152*F^2+96*F+3*|A.contact|)*J^4
  nlinarith only [hHs,hHJ,hAc]

set_option maxHeartbeats 1000000 in
/-- Exact scalar angular derivatives have a uniform truncated-pole bound.
The contact term and the original loop phases are included. -/
theorem exists_iteratedDeriv_scalarEdgePairValue_exp_le (A : CollisionData) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, Real.exp x < A.edge/2 → Real.exp x ≤ 1 →
      |iteratedDeriv k (fun y => scalarEdgePairValue A (Real.exp y) r) x| ≤
        if edgeFloor A (Real.exp x) ≤ r*(1-r)
        then C * (Real.exp x * (1+|x|)^(k+5)) * (r*(1-r))⁻¹ else 0 := by
  let I := Ioo (0 : ℝ) 1
  let Q (r : I) := scalarLogEdgeCut A r
  let F (_ : I) (x : ℝ) := Real.exp x
  let G (r : I) (x : ℝ) := (loopInput (Real.exp x) r A.μ A.contact).re
  let W (_ : I) (x : ℝ) := Real.exp x
  let W₀ (_ : I) (_ : ℝ) := (1 : ℝ)
  let U (r : I) (x : ℝ) := Real.exp (2*x) * loopLogShapePrice A r * (1+|x|)
  have hU (r : I) (x : ℝ) : 0 ≤ U r x := by unfold U loopLogShapePrice; positivity
  have hsQ (r : I) (j : ℕ) : ContDiff ℝ j (Q r) := (exists_scalarLogEdgeCut_logJet_le A j).1 _ r.property
  have hsG (r : I) (j : ℕ) : ContDiff ℝ j (G r) :=
    Complex.reCLM.contDiff.comp (contDiff_loopInput_exp A r.property j)
  have bF (j : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r x, |iteratedDeriv j (F r) x| ≤ C*W r x*(1+|x|)^j := by
    refine ⟨1,zero_le_one,fun r x => ?_⟩
    have he : iteratedDeriv j (F r) x = Real.exp x := by
      simpa only [F,one_mul,one_pow] using congrFun (iteratedDeriv_exp_const_mul j (1 : ℝ)) x
    simp only [he,W,abs_of_pos (Real.exp_pos _),one_mul]
    exact le_mul_of_one_le_right (Real.exp_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
  have bQ (j : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r x, |iteratedDeriv j (Q r) x| ≤ C*W₀ r x*(1+|x|)^j := by
    obtain ⟨C,hC,h⟩ := (exists_scalarLogEdgeCut_logJet_le A j).2
    exact ⟨C,hC, fun r x => by simpa only [Q,W₀,mul_one] using h r r.property x⟩
  have bQ₂ (j : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r x,
      |iteratedDeriv j (fun y => (Q r y)^2) x| ≤ C*W₀ r x*(1+|x|)^j := by
    simpa only [pow_two,W₀,mul_one] using
      exists_iteratedDeriv_mul_le Q Q W₀ W₀ (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)
        hsQ hsQ bQ bQ j
  have bG (j : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r x, |iteratedDeriv j (G r) x| ≤ C*U r x*(1+|x|)^j := by
    obtain ⟨C,hC,h⟩ := exists_iteratedDeriv_loopInput_exp_re_le A j
    exact ⟨C,hC, fun r x => (h r r.property x).trans_eq (by dsimp only [U]; rw [pow_succ]; ring)⟩
  obtain ⟨C,hC,hFQ⟩ := exists_iteratedDeriv_mul_le F Q W W₀ (fun _ _ => Real.exp_nonneg _)
    (fun _ _ => zero_le_one) (fun _ _ => Real.contDiff_exp.of_le le_top) hsQ bF bQ k
  obtain ⟨D,hD,hQG⟩ := exists_iteratedDeriv_mul_le (fun r y => (Q r y)^2) G W₀ U (fun _ _ => zero_le_one)
    hU (fun r j => (hsQ r j).pow 2) hsG bQ₂ bG k
  obtain ⟨B,hB,hEnv⟩ := exists_scalarLoopEnvelope_edgeFloor_le A
  refine ⟨4*Real.pi*C+3*D*B,by positivity [Real.pi_pos],fun r hr x hx hx₁ => ?_⟩
  by_cases hc : edgeFloor A (Real.exp x) ≤ r*(1-r)
  · rw [ite_eq_left hc]
    let d := r*(1-r)
    let l := Real.sqrt (1-d)
    let v := d/(1-d)^(3/2 : ℝ)
    let L := 1+|x|
    let t := Real.exp x
    have hd : 0 < d := (edgeFloor_pos A _).trans_le hc
    have hi : r ∈ I := ⟨lt_of_le_of_ne hr.1 (by intro he; simp [d,← he] at hd),
      lt_of_le_of_ne hr.2 (by intro he; simp [d,he] at hd)⟩
    have hv := (scalarEdge_angle_scales (Real.exp_pos x) hr).2.2.2.1
    change d ≤ v at hv
    have hcoeff : |Real.pi*(4*l/v)| ≤ 4*Real.pi*d⁻¹ := by
      have hl : l ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hd.le])
      rw [abs_of_nonneg (by dsimp [l]; positivity [Real.pi_pos,hd.trans_le hv])]
      have hl₀ : 0 ≤ l := Real.sqrt_nonneg _
      calc
        _ = (4*Real.pi*l)/v := by ring
        _ ≤ (4*Real.pi)/d := div_le_div₀ (by positivity [Real.pi_pos])
          (mul_le_of_le_one_right (by positivity [Real.pi_pos]) hl) hd hv
        _ = _ := by ring
    let a : I := ⟨r,hi⟩
    have he (y : ℝ) : Real.pi*(4*l/v)*Real.exp y*scalarLogEdgeCut A r y +
        (scalarLogEdgeCut A r y)^2 * (loopInput (Real.exp y) r A.μ A.contact).re =
        Real.pi*(4*l/v)*(F a y*Q a y)+(Q a y)^2*G a y := by dsimp only [F,Q,G,a]; ring
    have hlocal := scalarEdgePairValue_exp_local A hr hx
    change (fun y => scalarEdgePairValue A (Real.exp y) r) =ᶠ[𝓝 x]
      (fun y => Real.pi*(4*l/v)*Real.exp y*scalarLogEdgeCut A r y +
        (scalarLogEdgeCut A r y)^2 * (loopInput (Real.exp y) r A.μ A.contact).re) at hlocal
    rw [hlocal.iteratedDeriv_eq k,funext he,iteratedDeriv_fun_add
      (contDiff_const.mul ((show ContDiff ℝ k (F a) from Real.contDiff_exp.of_le le_top).mul (hsQ a k))).contDiffAt
      (((hsQ a k).pow 2).mul (hsG a k)).contDiffAt]
    rw [iteratedDeriv_const_mul_field]
    have hL : 1 ≤ L := le_add_of_nonneg_right (abs_nonneg _)
    have hLoop := (loopLogShapePrice_le A hi (edgeFloor_pos A _) hc).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hEnv x) (by norm_num)) hd.le)
    have ht : 0 < t := Real.exp_pos _
    have ht₂ : Real.exp (2*x) ≤ t := by
      rw [two_mul,Real.exp_add]
      exact mul_le_of_le_one_right ht.le hx₁
    have hQ1 : |iteratedDeriv k (fun y => F a y*Q a y) x| ≤ C*t*L^k := by
      simpa only [W,W₀,mul_one,t,L] using hFQ a x
    have hQ2 : |iteratedDeriv k (fun y => (Q a y)^2*G a y) x| ≤ D*U a x*L^k := by
      simpa only [W₀,one_mul,L] using hQG a x
    have hU₂ : U a x ≤ t * (3*(B*L^4)/d) * L := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul ht₂ hLoop (by unfold loopLogShapePrice; positivity) ht.le) (by positivity)
    have h₁ : |Real.pi*(4*l/v) * iteratedDeriv k (fun y => F a y*Q a y) x| ≤
        (4*Real.pi*C)*(t*L^(k+5))*d⁻¹ := by
      rw [abs_mul]
      refine (mul_le_mul hcoeff hQ1 (abs_nonneg _) (by positivity)).trans ?_
      have hpow : L^k ≤ L^(k+5) := pow_le_pow_right₀ hL (by omega)
      calc
        _ = (4*Real.pi*d⁻¹*(C*t))*L^k := by ring
        _ ≤ (4*Real.pi*d⁻¹*(C*t))*L^(k+5) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = _ := by ring
    have h₂ : |iteratedDeriv k (fun y => (Q a y)^2*G a y) x| ≤ (3*D*B)*(t*L^(k+5))*d⁻¹ := by
      exact (hQ2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU₂ hD)
        (by positivity))).trans_eq (by rw [pow_add]; ring)
    exact ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)
  · rw [ite_eq_right hc, iteratedDeriv_scalarEdgePairValue_exp_eq_zero A k hr hx hx₁ (lt_of_not_ge hc),abs_zero]

end QG.Scalar.Scattering
