import QG.Scalar.Fields.Newton.Spin.HighSpinMovingInsert

/-! The two-slot quadratic cross term as an operator on the one-spin sector. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open private spinMixed_inner_moving from QG.Scalar.Fields.Newton.Spin.HighSpinMovingInsert
open private extend_scaled_gram from QG.Scalar.Fields.Newton.Spin.NewtonSpinInsert

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem spin_one_norm_sub (x y : ValidAmp) :
    ‖newtonSpinProduct 1 x.2 - newtonSpinProduct 1 y.2‖ = ‖ampLp x.1 - ampLp y.1‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right,
    newtonSpinProduct_inner, pow_one, ampLp_inner x.2 x.2, ampLp_inner x.2 y.2,
    ampLp_inner y.2 x.2, ampLp_inner y.2 y.2]

private theorem spin_two_slot (i : Fin 2) :
    ∃ U : ValidAmp → NewtonSpin 1 →L[ℂ] NewtonSpin 2,
      (∀ x z : ValidAmp, U x (newtonSpinProduct 1 z.2) = newtonSpinMixed {i} x.2 z.2) ∧
      ∀ x y, ‖U x - U y‖ ≤ ‖ampLp x.1 - ampLp y.1‖ := by
  let s : Finset (Fin 2) := {i}
  have hs : s.card = 1 := Finset.card_singleton i
  choose A _ hApply using fun x : ValidAmp => newton_spin_insert s hs x.2
  let X (z : ValidAmp) := newtonSpinProduct 1 z.2
  let V := (Submodule.span ℂ (Set.range X)).topologicalClosure
  let _ : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let U (x : ValidAmp) := (A x).comp V.starProjection
  have hFix (z : ValidAmp) : V.starProjection (X z) = X z :=
    V.starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨z, rfl⟩))
  refine ⟨U, ?_, ?_⟩
  · intro x z
    change A x (V.starProjection (X z)) = newtonSpinMixed s x.2 z.2
    rw [hFix]
    exact hApply x z.2
  · intro x y
    let M (z : ValidAmp) := newtonSpinMixed s x.2 z.2 - newtonSpinMixed s y.2 z.2
    have hInner (a b z z' : ValidAmp) :
        ⟪newtonSpinMixed s a.2 z.2, newtonSpinMixed s b.2 z'.2⟫_ℂ =
          ⟪X a, X b⟫_ℂ * ⟪X z, X z'⟫_ℂ :=
      spinMixed_inner_moving s a.2 b.2 z.2 z'.2
    have hGram (z z' : ValidAmp) :
        ⟪M z, M z'⟫_ℂ = (‖X x - X y‖ : ℂ)^2 * ⟪X z, X z'⟫_ℂ := calc
      _ = ⟪X x - X y, X x - X y⟫_ℂ * ⟪X z, X z'⟫_ℂ := by
        simp only [M, inner_sub_left, inner_sub_right, hInner]
        ring
      _ = _ := by rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    obtain ⟨D, hD, hDApply⟩ := extend_scaled_gram X M (norm_nonneg (X x - X y)) hGram
    have hAgree : Set.EqOn (A x - A y) D (Set.range X) := by
      rintro _ ⟨z, rfl⟩
      calc
        (A x - A y) (X z) = M z := by
          simp only [_root_.sub_apply, X, M, hApply]
        _ = D (X z) := (hDApply z).symm
    have hOn : Set.EqOn (A x - A y) D (V : Set (NewtonSpin 1)) := by
      change Set.EqOn (A x - A y) D
        (((Submodule.span ℂ (Set.range X)).topologicalClosure) : Set _)
      rw [Submodule.topologicalClosure_coe]
      exact ContinuousLinearMap.eqOn_closure_span hAgree
    rw [← spin_one_norm_sub x y]
    apply (U x - U y).opNorm_le_bound (norm_nonneg _)
    intro v
    have hv : V.starProjection v ∈ V := (V.orthogonalProjectionOnto v).property
    change ‖(A x - A y) (V.starProjection v)‖ ≤ _
    rw [hOn hv]
    exact (D.le_of_opNorm_le hD _).trans
      (mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le v) (norm_nonneg _))

private theorem spin_two_expand {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    newtonSpinProduct 2 (amplitude_add hf hg) =
      newtonSpinProduct 2 hf + newtonSpinProduct 2 hg +
        (newtonSpinMixed {(0 : Fin 2)} hf hg + newtonSpinMixed {(1 : Fin 2)} hf hg) := by
  let u := newtonSpinProduct 2 hf
  let v := newtonSpinProduct 2 hg
  let a := newtonSpinMixed {(0 : Fin 2)} hf hg
  let b := newtonSpinMixed {(1 : Fin 2)} hf hg
  apply Lp.ext
  filter_upwards [newtonSpinProduct_ae_eq 2 (amplitude_add hf hg),
    newtonSpinProduct_ae_eq 2 hf, newtonSpinProduct_ae_eq 2 hg,
    newtonSpinMixed_ae_eq {(0 : Fin 2)} hf hg, newtonSpinMixed_ae_eq {(1 : Fin 2)} hf hg,
    Lp.coeFn_add (u + v) (a + b), Lp.coeFn_add u v, Lp.coeFn_add a b]
    with q hSum hu hv ha hb hOuter hPure hMixed
  apply PiLp.ext
  intro k
  change newtonSpinProduct 2 (amplitude_add hf hg) q k = ((u + v + (a + b)) q) k
  rw [hOuter]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Pi.add_apply, PiLp.add_apply, hPure, hMixed, u, v, a, b, hSum, hu, hv, ha, hb,
    Fin.prod_univ_two, Finset.mem_singleton, ite_true, ite_false, Fin.zero_ne_one, h10]
  ring

private theorem spin_two_same (i : Fin 2) (x : ValidAmp) :
    newtonSpinMixed {i} x.2 x.2 = newtonSpinProduct 2 x.2 := by
  apply Lp.ext
  filter_upwards [newtonSpinMixed_ae_eq {i} x.2 x.2, newtonSpinProduct_ae_eq 2 x.2]
    with q hm hx
  apply PiLp.ext
  intro k
  rw [hm k, hx k]
  simp only [ite_self]

/-- The quadratic spin product has a cross term linear in its one-spin input,
and the coefficient varies continuously in operator norm along amplitude paths. -/
theorem high_spin_two :
    let X := fun (m : ℕ) (x : ValidAmp) => newtonSpinProduct m x.2
    ∃ P : ValidAmp → NewtonSpin 1 →L[ℂ] NewtonSpin 2,
      (∀ x z : ValidAmp, X 2 ⟨x.1 + z.1, amplitude_add x.2 z.2⟩ =
        X 2 x + X 2 z + P x (X 1 z)) ∧
      (∀ x, P x (X 1 x) = (2 : ℂ) • X 2 x) ∧
      ∀ (I : Set ℝ) (x : ℝ → ValidAmp), ContinuousOn (fun s => ampLp (x s).1) I →
        ContinuousOn (fun s => P (x s)) I := by
  dsimp only
  obtain ⟨U, hU, hUDiff⟩ := spin_two_slot 0
  obtain ⟨V, hV, hVDiff⟩ := spin_two_slot 1
  let P (x : ValidAmp) := U x + V x
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x z
    simp only [P, _root_.add_apply, hU, hV]
    exact spin_two_expand x.2 z.2
  · intro x
    simp only [P, _root_.add_apply, hU, hV, spin_two_same, two_smul]
  · intro I x hc
    have hCont (A : ValidAmp → NewtonSpin 1 →L[ℂ] NewtonSpin 2)
        (hDiff : ∀ z w, ‖A z - A w‖ ≤ ‖ampLp z.1 - ampLp w.1‖) :
        ContinuousOn (fun s => A (x s)) I := by
      intro s hs
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) (fun u => hDiff (x u) (x s))
        (tendsto_iff_norm_sub_tendsto_zero.mp (hc s hs))
    exact (hCont U hUDiff).add (hCont V hVDiff)

end QG.Scalar.Fields
