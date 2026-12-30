import QG.Scalar.Fields.Newton.Angular.HighDirectionalJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonWeakJet

/-! Recover weak gradient bounds from scalar jets on finite directional charts. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory Scattering Geometry.Dirichlet
open private weakHilbert weakNorm weakNorm_nonneg weakPair_self
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private swap_final_two from QG.Scalar.Laboratory.Newton.Flow.NewtonWeakJet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private abbrev E := ↥freeSpace
private abbrev Chart (k : ℕ) := ℝ × (Fin k → ℝ)

private local instance {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup

private local instance {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace

/-- Moving one direction to the end preserves every predicate satisfied
by the remaining directions. -/
private theorem directional_slot_last (l : ℕ) {S : E → Prop} :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F},
      ContDiff ℝ ∞ G → ∀ (x : E) (v : Fin (l + 1) → E) (i : Fin (l + 1)),
      (∀ j, j ≠ i → S (v j)) →
      ∃ z : Fin l → E, (∀ j, S (z j)) ∧
        iteratedFDeriv ℝ (l + 1) G x (Fin.snoc z (v i)) = iteratedFDeriv ℝ (l + 1) G x v := by
  induction l with
  | zero =>
    intro F _ _ G _ x v i _
    have hi : i = Fin.last 0 := Fin.eq_zero i
    subst i
    refine ⟨Fin.init v, fun j => Fin.elim0 j, ?_⟩
    rw [Fin.snoc_init_self]
  | succ l ih =>
    intro F _ _ G hG x v i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro hV
      refine ⟨Fin.init v, fun j => hV j.castSucc (Fin.castSucc_ne_last j), ?_⟩
      rw [Fin.snoc_init_self]
    · intro hV
      let b := v (Fin.last (l + 1))
      have hb : S b := hV _ (Fin.castSucc_ne_last i).symm
      have hInit (j : Fin (l + 1)) (hj : j ≠ i) : S (Fin.init v j) :=
        hV j.castSucc (fun he => hj (Fin.castSucc_injective _ he))
      obtain ⟨z, hz, he⟩ := ih (hG.fderiv_right (m := ∞) (by simp)) x (Fin.init v) i hInit
      let t : Fin (l + 1) → E := Fin.snoc z b
      have ht (j : Fin (l + 1)) : S (t j) := by
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simpa only [t, Fin.snoc_last] using hb
        · simpa only [t, Fin.snoc_castSucc] using hz j
      refine ⟨t, ht, ?_⟩
      calc
        _ = iteratedFDeriv ℝ (l + 2) G x (Fin.snoc (Fin.snoc z (v i.castSucc)) b) :=
          swap_final_two hG x z b (v i.castSucc)
        _ = _ := by
          rw [iteratedFDeriv_succ_apply_right (m := Fin.snoc (Fin.snoc z (v i.castSucc)) b),
            iteratedFDeriv_succ_apply_right (m := v), Fin.init_snoc, Fin.snoc_last]
          exact congrArg (fun A : E →L[ℝ] F => A b) he

/-- Fixing the two weak slots before differentiating the scalar Hessian
gives the weak test of the corresponding gradient derivative. -/
private theorem directional_jet_test {l : ℕ} {f : E → ℝ} (hp : NewtonKernelPair f)
    (hs : ContDiff ℝ ∞ f) (hG : ContDiff ℝ ∞ (newtonGradient f))
    (x : E) (z : Fin l → E) (u w : E) :
    trialWeakPhasePair (iteratedFDeriv ℝ (l + 1) (newtonGradient f) x (Fin.snoc z u)) w =
      iteratedFDeriv ℝ l (fun y => fderiv ℝ (fderiv ℝ f) y u w) x z := by
  let g (y : E) := fderiv ℝ f y w
  let L := trialWeakPhasePair.flip w
  have hPair : L ∘ newtonGradient f = g :=
    funext fun y => DFunLike.congr_fun (hp y).fderiv.symm w
  have hTest : iteratedFDeriv ℝ (l + 1) (L ∘ newtonGradient f) x (Fin.snoc z u) =
      trialWeakPhasePair (iteratedFDeriv ℝ (l + 1) (newtonGradient f) x (Fin.snoc z u)) w := by
    rw [L.iteratedFDeriv_comp_left (contDiff_infty.mp hG (l + 1)).contDiffAt le_rfl]
    rfl
  let D := fderiv ℝ g
  let ev := ContinuousLinearMap.apply ℝ ℝ u
  have hg : ContDiff ℝ ∞ g :=
    (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp (hs.fderiv_right (by simp))
  have hD : ContDiff ℝ ∞ D := hg.fderiv_right (by simp)
  have hEval : iteratedFDeriv ℝ l (ev ∘ D) x z = iteratedFDeriv ℝ l D x z u := by
    rw [ev.iteratedFDeriv_comp_left (contDiff_infty.mp hD l).contDiffAt le_rfl]
    rfl
  have hVariation : ev ∘ D = fun y => fderiv ℝ (fderiv ℝ f) y u w :=
    funext fun y => newton_variation_fderiv hs y u w
  rw [← hTest, hPair, iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  change iteratedFDeriv ℝ l D x z u = _
  rw [← hEval, hVariation]

/-- Test a nonzero vector in its own direction, normalized to weak radius `d`. -/
private theorem weak_norm_of_tests {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (u : E)
    (h : ∀ w, weakNorm w ≤ d → |trialWeakPhasePair u w| ≤ C) :
    weakNorm u ≤ C / d := by
  by_cases hu : weakNorm u = 0
  · rw [hu]
    exact div_nonneg hC hd.le
  have hu₀ : 0 < weakNorm u := lt_of_le_of_ne' (weakNorm_nonneg _) hu
  let w := (d / weakNorm u) • u
  have hw : weakNorm w = d := by
    change ‖weakHilbert ((d / weakNorm u) • u)‖ = d
    rw [map_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hd.le hu₀.le)]
    change d / weakNorm u * weakNorm u = d
    exact div_mul_cancel₀ _ hu
  have hPair : trialWeakPhasePair u w = 2 * (weakNorm u * d) := by
    dsimp only [w]
    rw [map_smul, weakPair_self, smul_eq_mul]
    field_simp [hu]
  have hBound := (le_abs_self _).trans (h w hw.le)
  rw [hPair] at hBound
  exact (le_div_iff₀ hd).mpr ((le_mul_of_one_le_left (mul_nonneg hu₀.le hd.le)
    (by norm_num : (1 : ℝ) ≤ 2)).trans hBound)

/-- The first coordinate reaches the base point. The remaining columns
are directions evaluated on chart inputs of norm at most one. -/
private theorem directional_gradient_chart {k l : ℕ} (hl : l ≤ k) (x : E) (z : Fin l → E)
    {d t : ℝ} (hxw : weakNorm x ≤ d) (hx : ‖x‖ ≤ t)
    (hzw : ∀ j, weakNorm (z j) ≤ d) (hz : ∀ j, ‖z j‖ ≤ t) :
    ∃ T : Chart k →L[ℝ] E, T (1, 0) = x ∧
      (∀ p, ‖p‖ ≤ 12 → weakNorm (T p) ≤ 12 * ((k : ℝ) + 1) * d) ∧
      (∀ p, ‖p‖ ≤ 12 → ‖T p‖ ≤ 12 * ((k : ℝ) + 1) * t) ∧
      ∃ b : Fin l → Chart k, (∀ j, ‖b j‖ ≤ 1) ∧ (∀ j, T (b j) = z j) := by
  let e := Fin.castLEEmb hl
  let D : (Fin k → ℝ) →L[ℝ] E := ∑ j : Fin l, (ContinuousLinearMap.proj (e j)).smulRight (z j)
  let T : Chart k →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).smulRight x +
      D.comp (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ))
  have hT (p : Chart k) : T p = p.1 • x + ∑ j : Fin l, p.2 (e j) • z j := by
    simp [T, D, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
  have hAt : T (1, 0) = x := by rw [hT]; simp
  have hNorm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (A : E →L[ℝ] G)
      {r : ℝ} (hAx : ‖A x‖ ≤ r) (hAz : ∀ j, ‖A (z j)‖ ≤ r)
      (p : Chart k) (hp : ‖p‖ ≤ 12) : ‖A (T p)‖ ≤ 12 * ((k : ℝ) + 1) * r := by
    have hr : 0 ≤ r := (norm_nonneg _).trans hAx
    have hBase : ‖p.1 • A x‖ ≤ 12 * r := by
      rw [norm_smul]
      exact mul_le_mul ((norm_fst_le p).trans hp) hAx (norm_nonneg _) (by norm_num)
    have hColumn (j : Fin l) : ‖p.2 (e j) • A (z j)‖ ≤ 12 * r := by
      rw [norm_smul]
      exact mul_le_mul ((norm_le_pi_norm p.2 (e j)).trans ((norm_snd_le p).trans hp))
        (hAz j) (norm_nonneg _) (by norm_num)
    have hSum : ‖∑ j : Fin l, p.2 (e j) • A (z j)‖ ≤ ∑ _ : Fin l, 12 * r :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hColumn j)
    rw [hT, map_add, map_sum]
    simp_rw [map_smul]
    calc
      _ ≤ 12 * r + ∑ _ : Fin l, 12 * r := (norm_add_le _ _).trans (add_le_add hBase hSum)
      _ = 12 * ((l : ℝ) + 1) * r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        have hl' : (l : ℝ) ≤ k := by exact_mod_cast hl
        gcongr
  let b (j : Fin l) : Chart k := (0, Pi.single (e j) 1)
  refine ⟨T, hAt, hNorm weakHilbert hxw hzw, hNorm (ContinuousLinearMap.id ℝ E) hx hz,
    b, ?_, ?_⟩
  · intro j
    change ‖((0 : ℝ), (Pi.single (e j) 1 : Fin k → ℝ))‖ ≤ 1
    rw [Prod.norm_def, max_le_iff]
    refine ⟨by simp, (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun m => ?_⟩
    by_cases hm : m = e j
    · simp [hm]
    · simp [Pi.single_eq_of_ne hm]
  · intro j
    rw [hT]
    simp only [b, zero_smul, zero_add]
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hm
      simp [Pi.single_eq_of_ne (e.injective.ne hm)]
    · simp

/-- Uniform scalar jets on charts control the gradient in the weak norm.
In each differentiated gradient, the designated slot and the output test
use the weak radius, while the chart columns also obey the strong radius. -/
theorem high_directional_gradient (k : ℕ) {f : E → ℝ} (hp : NewtonKernelPair f)
    (hG : ContDiff ℝ ∞ (newtonGradient f)) {x : E} {d t C : ℝ}
    (hd : 0 < d) (hxw : weakNorm x ≤ d) (hx : ‖x‖ ≤ t) (hC : 0 ≤ C)
    (hChart : let M := 12 * ((k : ℝ) + 1)
      ∀ T : (ℝ × (Fin k → ℝ)) →L[ℝ] E, T (1, 0) = x →
        (∀ z, ‖z‖ ≤ 12 → weakNorm (T z) ≤ M * d) →
        (∀ z, ‖z‖ ≤ 12 → ‖T z‖ ≤ M * t) → HighDirectionalJets k (1, 0) T (M * d) f C) :
    weakNorm (newtonGradient f x) ≤ C / d ∧
      ∀ n ≤ k + 1, ∀ v : Fin n → E, (∀ j, weakNorm (v j) ≤ d) →
        ∀ i, (∀ j, j ≠ i → ‖v j‖ ≤ t) →
          weakNorm (iteratedFDeriv ℝ n (newtonGradient f) x v) ≤ C / d := by
  let M := 12 * ((k : ℝ) + 1)
  have hM : 1 ≤ M := by dsimp only [M]; nlinarith only [Nat.cast_nonneg (α := ℝ) k]
  have hMd : d ≤ M * d := le_mul_of_one_le_left hd.le hM
  obtain ⟨T₀, hAt₀, hWeak₀, hStrong₀, _⟩ :=
    directional_gradient_chart (Nat.zero_le k) x (fun j => Fin.elim0 j) hxw hx
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  have hJets₀ := hChart T₀ hAt₀ hWeak₀ hStrong₀
  refine ⟨weak_norm_of_tests hd hC _ ?_, ?_⟩
  · intro w hw
    have h := (hJets₀.first w (hw.trans hMd)).value
    change ‖fderiv ℝ f (T₀ (1, 0)) w‖ ≤ C at h
    rw [hAt₀, (hp x).fderiv, Real.norm_eq_abs] at h
    exact h
  · intro n hn v hv i hi
    cases n with
    | zero => exact Fin.elim0 i
    | succ l =>
      have hl : l ≤ k := Nat.le_of_succ_le_succ hn
      obtain ⟨z, hz, hLast⟩ := directional_slot_last l
        (S := fun y => weakNorm y ≤ d ∧ ‖y‖ ≤ t) hG x v i (fun j hj => ⟨hv j, hi j hj⟩)
      obtain ⟨T, hAt, hWeak, hStrong, b, hb, hDir⟩ :=
        directional_gradient_chart hl x z hxw hx (fun j => (hz j).1) (fun j => (hz j).2)
      have hJets := hChart T hAt hWeak hStrong
      rw [← hLast]
      apply weak_norm_of_tests hd hC
      intro w hw
      let H (y : E) := fderiv ℝ (fderiv ℝ f) y (v i) w
      have hH : ContDiff ℝ ∞ H :=
        (((hJets.smooth.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).clm_apply
          contDiff_const).clm_apply contDiff_const
      have hSecond : NewtonJets k (1, 0) (H ∘ T) C :=
        hJets.second (v i) w ((hv i).trans hMd) (hw.trans hMd)
      have hBound : ‖iteratedFDeriv ℝ l (H ∘ T) (1, 0) b‖ ≤ C := by
        simpa only [Finset.prod_const_one, mul_one] using
          ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
            (b := fun _ => 1) (hSecond.bound l hl) hb
      have hPull : iteratedFDeriv ℝ l (H ∘ T) (1, 0) b = iteratedFDeriv ℝ l H x z := by
        rw [T.iteratedFDeriv_comp_right hH (1, 0) (by simp), hAt,
          ContinuousMultilinearMap.compContinuousLinearMap_apply]
        simp_rw [hDir]
      rw [hPull, Real.norm_eq_abs] at hBound
      rw [directional_jet_test hp hJets.smooth hG x z (v i) w]
      exact hBound

end QG.Scalar.Fields
