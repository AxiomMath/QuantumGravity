import QG.Scalar.Integration.SlowRows.RegisteredSlowCubeProfile
import QG.Scalar.Integration.SlowRows.RegisteredSlowShapeSmooth
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapBounds

/-! Uniform derivatives of the framed coefficient on the unit cube. -/

noncomputable section

open Set
open scoped Classical ContDiff

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields
open private wickVertexCubeChart_affine
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem slow_template_momenta_smooth {N : ℕ}
    (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N}) :
    ContDiff ℝ ∞ (slowTemplateMomenta i) := by
  let w := fun _ : Fin 3 => 1 / (N : ℝ)
  let z := fun j => (i j).val
  let χ := wickVertexCubeChart w z
  have hχ : ContDiff ℝ ∞ χ := by
    have hEq := funext (wickVertexCubeChart_affine 1 w z)
    simp only [one_smul, one_mul] at hEq
    change ContDiff ℝ ∞ (fun x => wickVertexCubeChart w z x)
    rw [hEq]
    exact contDiff_const.add (ContinuousLinearMap.contDiff _)
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ ∞ (fun x => wickVertexMomenta (χ x) j)
  fin_cases j <;> first | exact hχ.fst | exact hχ.snd.fst | exact hχ.snd.snd

/-- One bound works through order eighteen for all allowed slow parameters,
template positions, frames, and spin triples on the closed unit cube. -/
theorem slow_cube_jets {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants) (cut : ShearCut) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
        (b : Fin 3 → Option Bool) (a : Spins 3) (w : SlowShapeParameters),
        w ∈ slowShapeRange → ContDiff ℝ ∞ (slowCubeProfile C c cut i b a w) ∧
        ∀ j ≤ 18, ∀ x, (∀ l, x l ∈ Icc (0 : ℝ) 1) →
          ‖iteratedFDeriv ℝ j (slowCubeProfile C c cut i b a w) x‖ ≤ A := by
  let τ := (Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N}) ×
    (Fin 3 → Option Bool) × Spins 3
  let F (t : τ) (y : SlowShapeParameters × (Fin 9 → ℝ)) :=
    slowCubeProfile C c cut t.1 t.2.1 t.2.2 y.1 y.2
  have hF (t : τ) (y : SlowShapeParameters × (Fin 9 → ℝ)) (hy : y.1 ∈ slowShapeRange) :
      ContDiffAt ℝ ∞ (F t) y := by
    have hChart := (slow_template_momenta_smooth t.1).contDiffAt.comp y contDiffAt_snd
    have hShape := (slow_shape_smooth c cut t.2.2 y.1 hy (slowTemplateMomenta t.1 y.2)).comp y
      (contDiffAt_fst.prodMk hChart)
    have hFrame := (wickVertexShellFrameMultiplier_smooth C t.1 t.2.1 t.2.2).contDiffAt.comp y
      contDiffAt_snd
    exact hFrame.smul hShape
  let X : Set (Fin 9 → ℝ) := univ.pi fun _ => Icc 0 1
  have hX : IsCompact X := isCompact_univ_pi fun _ => isCompact_Icc
  have hJet (t : τ) := relativeEntry_wickShell_compactJet_bound (slow_shape_compact.prod hX)
    (fun y hy => hF t y hy.1) 18
  choose J hJ hBound using hJet
  let _ : Fintype τ := inferInstanceAs (Fintype ((Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N}) ×
    (Fin 3 → Option Bool) × Spins 3))
  have hNonneg (t : τ) : 0 ≤ J t := zero_le_one.trans (hJ t)
  have hTotal : 0 ≤ ∑ t, J t := Finset.sum_nonneg fun t _ => hNonneg t
  refine ⟨(Nat.factorial 18 : ℝ) * ∑ t, J t, mul_nonneg (Nat.cast_nonneg _) hTotal, ?_⟩
  intro i b a w hw
  let t : τ := (i, b, a)
  let φ (x : Fin 9 → ℝ) : SlowShapeParameters × (Fin 9 → ℝ) := (w, x)
  let L := ContinuousLinearMap.inr ℝ SlowShapeParameters (Fin 9 → ℝ)
  have hAffine : φ = fun x => (w, 0) + L x := by
    funext x
    change (w, x) = (w + 0, 0 + x)
    simp only [add_zero, zero_add]
  have hφ : ContDiff ℝ ∞ φ := by
    rw [hAffine]
    exact contDiff_const.add L.contDiff
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => (hF t (φ x) hw).comp x hφ.contDiffAt, ?_⟩
  intro j hj x hx
  have hd : fderiv ℝ φ = fun _ => L := by
    rw [hAffine]
    funext y
    exact (L.hasFDerivAt.const_add (w, 0)).fderiv
  have hDeriv (m : ℕ) (hm : 1 ≤ m) : ‖iteratedFDeriv ℝ m φ x‖ ≤ 1 := by
    rcases m with _ | (_ | m)
    · omega
    · rw [norm_iteratedFDeriv_one, hd]
      exact ContinuousLinearMap.norm_inr_le_one ℝ SlowShapeParameters (Fin 9 → ℝ)
    · rw [← norm_iteratedFDeriv_fderiv, hd, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact zero_le_one
  have hComp := relativeEntry_wickShell_comp_bound (f := φ) (g := F t) (m := j) (D := 1)
    (hφ.of_le (by simp)).contDiffAt ((hF t (φ x) hw).of_le (by simp))
    (fun m hm => hBound t m (hm.trans hj) (φ x) ⟨hw, mem_univ_pi.mpr hx⟩)
    (fun m hm _ => by simpa only [one_pow] using hDeriv m hm)
  change ‖iteratedFDeriv ℝ j (F t ∘ φ) x‖ ≤ _
  simp only [one_pow, mul_one] at hComp
  exact hComp.trans (mul_le_mul (by exact_mod_cast Nat.factorial_le hj)
    (Finset.single_le_sum (fun u _ => hNonneg u) (Finset.mem_univ t)) (hNonneg t)
    (Nat.cast_nonneg _))

end QG.Scalar.Integration.RegisteredSplitting
