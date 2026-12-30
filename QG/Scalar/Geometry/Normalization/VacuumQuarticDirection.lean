import QG.Scalar.Geometry.Normalization.VacuumLineFactor
import QG.Scalar.Geometry.Normalization.VacuumQuarticJets
import QG.Scalar.Geometry.Normalization.VacuumMixedThirdJet
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! A fourth jet at a nonnegative zero either vanishes or has a positive
diagonal direction. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

private theorem fourth_jet_swaps {h : Function3} (hh : ContDiff ℝ 4 h) (z : Space3) :
    let T (a b c d : Space3) := iteratedFDeriv ℝ 4 h z ![a,b,c,d]
    (∀ a b c d, T a b c d = T b a c d) ∧
    (∀ a b c d, T a b c d = T a c b d) ∧
    (∀ a b c d, T a b c d = T a b d c) := by
  let T (a b c d : Space3) := iteratedFDeriv ℝ 4 h z ![a,b,c,d]
  have hR (a b c d : Space3) : T a b c d = iteratedFDeriv ℝ 3 (fderiv ℝ h) z ![a,b,c] d := by
    unfold T
    rw [iteratedFDeriv_succ_apply_right]
    rw [show Fin.init ![a,b,c,d] = ![a,b,c] by funext j; fin_cases j <;> rfl]
    rfl
  have hR₂ (a b c d : Space3) : T a b c d =
      iteratedFDeriv ℝ 2 (fderiv ℝ (fderiv ℝ h)) z ![a,b] c d := by
    rw [hR, iteratedFDeriv_succ_apply_right]
    rw [show Fin.init ![a,b,c] = ![a,b] by funext j; fin_cases j <;> rfl]
    rfl
  have hf : ContDiff ℝ 3 (fderiv ℝ h) := hh.fderiv_right (by decide)
  have hff : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ h)) := hf.fderiv_right (by decide)
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩
  · change T a b c d = T b a c d
    rw [hR₂, hR₂]
    have he := (hff.contDiffAt (x := z)).isSymmSndFDerivAt (by norm_num)
    exact congrArg (fun L : Space3 →L[ℝ] Space3 →L[ℝ] ℝ => L c d) he.iteratedFDeriv_cons
  · change T a b c d = T a c b d
    rw [hR, hR]
    have hd := hf.differentiable_iteratedFDeriv (m := 2) (by decide) z
    rw [hd.iteratedFDeriv_succ_apply_left', hd.iteratedFDeriv_succ_apply_left']
    change fderiv ℝ (fun p => iteratedFDeriv ℝ 2 (fderiv ℝ h) p ![b,c]) z a d =
      fderiv ℝ (fun p => iteratedFDeriv ℝ 2 (fderiv ℝ h) p ![c,b]) z a d
    congr 3
    funext p
    exact (hf.contDiffAt (x := p)).isSymmSndFDerivAt (by norm_num) |>.iteratedFDeriv_cons
  · change T a b c d = T a b d c
    unfold T
    have hd := hh.differentiable_iteratedFDeriv (m := 3) (by decide) z
    rw [hd.iteratedFDeriv_succ_apply_left', hd.iteratedFDeriv_succ_apply_left']
    change fderiv ℝ (fun p => iteratedFDeriv ℝ 3 h p ![b,c,d]) z a =
      fderiv ℝ (fun p => iteratedFDeriv ℝ 3 h p ![b,d,c]) z a
    congr 2
    funext p
    have hd' := hh.differentiable_iteratedFDeriv (m := 2) (by decide) p
    rw [hd'.iteratedFDeriv_succ_apply_left', hd'.iteratedFDeriv_succ_apply_left']
    change fderiv ℝ (fun q => iteratedFDeriv ℝ 2 h q ![c,d]) p b =
      fderiv ℝ (fun q => iteratedFDeriv ℝ 2 h q ![d,c]) p b
    congr 2
    funext q
    exact (hh.contDiffAt (x := q)).isSymmSndFDerivAt (by norm_num) |>.iteratedFDeriv_cons

private theorem multilinear_line_sum {A : Space3 [×4]→L[ℝ] ℝ}
    (p m : Fin 4 → Space3) (hz : ∀ t : ℝ, A (p + t • m) = 0) :
    ∑ j, A (Function.update p j (m j)) = 0 := by
  let L : ℝ →L[ℝ] (Fin 4 → Space3) :=
    ContinuousLinearMap.pi fun j => (ContinuousLinearMap.id ℝ ℝ).smulRight (m j)
  have hL (t : ℝ) : L t = t • m := rfl
  have hd : HasFDerivAt (fun t : ℝ => p + t • m) L 0 := by
    simpa only [hL] using L.hasFDerivAt.const_add p
  have hp : HasFDerivAt A (A.linearDeriv p) ((fun t : ℝ => p + t • m) 0) := by
    simpa only [zero_smul, add_zero] using A.hasFDerivAt p
  have hA := hp.comp (0 : ℝ) hd
  have hEq : (fun t : ℝ => A (p + t • m)) = fun _ => 0 := funext hz
  have hDer : HasDerivAt (fun t : ℝ => A (p + t • m)) (A.linearDeriv p m) 0 := by
    simpa only [Function.comp_def, zero_smul, add_zero, ContinuousLinearMap.comp_apply, hL,
      one_smul] using hA.hasDerivAt
  rw [hEq] at hDer
  simpa only [ContinuousMultilinearMap.linearDeriv_apply] using hDer.unique (hasDerivAt_const 0 0)

/-- If the symmetric fourth derivative has zero diagonal on every
direction, the derivative is zero as a multilinear map. -/
theorem fourth_jet_zero_of_diagonal_zero {h : Function3} (hh : ContDiff ℝ 4 h) (z : Space3)
    (hz : ∀ v : Space3, iteratedFDeriv ℝ 4 h z (fun _ => v) = 0) :
    iteratedFDeriv ℝ 4 h z = 0 := by
  let A := iteratedFDeriv ℝ 4 h z
  let T (a b c d : Space3) := A ![a,b,c,d]
  obtain ⟨hs₀, hs₁, hs₂⟩ := fourth_jet_swaps hh z
  have hv (p m : Fin 4 → Space3)
      (hz' : ∀ t : ℝ, A (fun j => p j + t • m j) = 0) :
      A (Function.update p 0 (m 0)) + A (Function.update p 1 (m 1)) +
        A (Function.update p 2 (m 2)) + A (Function.update p 3 (m 3)) = 0 := by
    simpa only [Fin.sum_univ_four] using multilinear_line_sum p m hz'
  have hVec (a b c d : Space3) (j : Fin 4) : ![a,b,c,d] j =
      if j = 0 then a else if j = 1 then b else if j = 2 then c else d := by
    fin_cases j <;> rfl
  have h₁ (a x : Space3) : T a x x x = 0 := by
    have h := hv ![x,x,x,x] ![a,a,a,a] fun t => by
      have he : (fun j => ![x,x,x,x] j + t • ![a,a,a,a] j) = fun _ => x + t • a := by
        funext j
        simp only [hVec]
        split_ifs <;> rfl
      rw [he]
      exact hz _
    change A (Function.update ![x,x,x,x] (0 : Fin 4) a) + A (Function.update ![x,x,x,x] (1 : Fin 4) a) + A (Function.update ![x,x,x,x] (2 : Fin 4) a) + A (Function.update ![x,x,x,x] (3 : Fin 4) a) = 0 at h
    have e₀ : Function.update ![x,x,x,x] (0 : Fin 4) a = ![a,x,x,x] := by funext j; fin_cases j <;> rfl
    have e₁ : Function.update ![x,x,x,x] (1 : Fin 4) a = ![x,a,x,x] := by funext j; fin_cases j <;> rfl
    have e₂ : Function.update ![x,x,x,x] (2 : Fin 4) a = ![x,x,a,x] := by funext j; fin_cases j <;> rfl
    have e₃ : Function.update ![x,x,x,x] (3 : Fin 4) a = ![x,x,x,a] := by funext j; fin_cases j <;> rfl

    rw [e₀, e₁, e₂, e₃] at h
    change T a x x x + T x a x x + T x x a x + T x x x a = 0 at h
    linarith only [h, hs₀ a x x x, hs₁ x a x x, hs₂ x x a x]
  have h₂ (a b x : Space3) : T a b x x = 0 := by
    have h := hv ![a,x,x,x] ![0,b,b,b] fun t => by
      have he : (fun j => ![a,x,x,x] j + t • ![0,b,b,b] j) = ![a,x+t•b,x+t•b,x+t•b] := by
        funext j
        simp only [hVec]
        split_ifs <;> simp
      rw [he]
      exact h₁ ..
    change A (Function.update ![a,x,x,x] (0 : Fin 4) 0) + A (Function.update ![a,x,x,x] (1 : Fin 4) b) + A (Function.update ![a,x,x,x] (2 : Fin 4) b) + A (Function.update ![a,x,x,x] (3 : Fin 4) b) = 0 at h
    have e₀ : Function.update ![a,x,x,x] (0 : Fin 4) 0 = ![0,x,x,x] := by funext j; fin_cases j <;> rfl
    have e₁ : Function.update ![a,x,x,x] (1 : Fin 4) b = ![a,b,x,x] := by funext j; fin_cases j <;> rfl
    have e₂ : Function.update ![a,x,x,x] (2 : Fin 4) b = ![a,x,b,x] := by funext j; fin_cases j <;> rfl
    have e₃ : Function.update ![a,x,x,x] (3 : Fin 4) b = ![a,x,x,b] := by funext j; fin_cases j <;> rfl

    rw [e₀, e₁, e₂, e₃] at h
    change T 0 x x x + T a b x x + T a x b x + T a x x b = 0 at h
    linarith only [h, h₁ 0 x, hs₁ a b x x, hs₂ a x b x]
  have h₃ (a b c x : Space3) : T a b c x = 0 := by
    have h := hv ![a,b,x,x] ![0,0,c,c] fun t => by
      have he : (fun j => ![a,b,x,x] j + t • ![0,0,c,c] j) = ![a,b,x+t•c,x+t•c] := by
        funext j
        simp only [hVec]
        split_ifs <;> simp
      rw [he]
      exact h₂ ..
    change A (Function.update ![a,b,x,x] (0 : Fin 4) 0) + A (Function.update ![a,b,x,x] (1 : Fin 4) 0) + A (Function.update ![a,b,x,x] (2 : Fin 4) c) + A (Function.update ![a,b,x,x] (3 : Fin 4) c) = 0 at h
    have e₀ : Function.update ![a,b,x,x] (0 : Fin 4) 0 = ![0,b,x,x] := by funext j; fin_cases j <;> rfl
    have e₁ : Function.update ![a,b,x,x] (1 : Fin 4) 0 = ![a,0,x,x] := by funext j; fin_cases j <;> rfl
    have e₂ : Function.update ![a,b,x,x] (2 : Fin 4) c = ![a,b,c,x] := by funext j; fin_cases j <;> rfl
    have e₃ : Function.update ![a,b,x,x] (3 : Fin 4) c = ![a,b,x,c] := by funext j; fin_cases j <;> rfl

    rw [e₀, e₁, e₂, e₃] at h
    change T 0 b x x + T a 0 x x + T a b c x + T a b x c = 0 at h
    linarith only [h, h₂ 0 b x, h₂ a 0 x, hs₂ a b c x]
  ext m
  have hm : m = ![m 0,m 1,m 2,m 3] := by funext j; fin_cases j <;> rfl
  nth_rw 1 [hm]
  exact h₃ ..

open private vacuum_iteratedFDeriv_one_zero vacuum_iteratedFDeriv_two_zero from QG.Scalar.Geometry.Normalization.VacuumQuarticJets

/-- The quartic diagonal at a nonnegative vacuum zero is nonnegative,
so every nonzero fourth jet has a positive direction. -/
theorem exists_positive_fourth_direction_of_nonflat {h : Function3} (hh : ContDiff ℝ 4 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {z : Space3} (hz : h z = 0) (hF : iteratedFDeriv ℝ 4 h z ≠ 0) :
    ∃ v : Space3, 0 < iteratedFDeriv ℝ 4 h z (fun _ => v) := by
  by_contra! hle
  apply hF
  refine fourth_jet_zero_of_diagonal_zero hh z fun v => le_antisymm (hle v) ?_
  let f : ℝ → ℝ := fun t => h (z + t • v)
  have hf : ContDiff ℝ 4 f := hh.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hjet (k : ℕ) (hk : k ≤ 4) :
      iteratedDeriv k f 0 = iteratedFDeriv ℝ k h z (fun _ => v) := by
    simpa only [zero_smul, add_zero] using iteratedDeriv_affineLine hh
      (by exact_mod_cast hk) z v 0
  have hlow (k : ℕ) (hk : k < 4) : iteratedDeriv k f 0 = 0 := by
    interval_cases k
    · simpa [f] using hz
    · exact (hjet 1 (by decide)).trans (vacuum_iteratedFDeriv_one_zero hn hz _)
    · exact (hjet 2 (by decide)).trans (vacuum_iteratedFDeriv_two_zero hh hn he hz _)
    · exact (hjet 3 (by decide)).trans (vacuum_iteratedFDeriv_three_zero hh hn he hz _)
  obtain ⟨A, _, hA, hA₀, hAe⟩ := exists_taylor_factor_at_zero (by decide : 0 < 4) hf hlow
  have hApos : 0 ≤ A 0 := by
    have hlim : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 (A 0)) :=
      hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have hprod : 0 ≤ f t := hn _
    rw [hAe] at hprod
    exact nonneg_of_mul_nonneg_right hprod (pow_pos ht _)
  rw [hA₀, hjet 4 (by decide)] at hApos
  rw [div_eq_mul_inv] at hApos
  exact (mul_nonneg_iff_of_pos_right (by positivity)).mp hApos

end QG.Scalar.Geometry
