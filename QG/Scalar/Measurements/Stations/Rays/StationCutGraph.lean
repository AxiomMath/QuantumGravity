import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

namespace QG.Scalar.Measurements.Stations

open Set
open scoped NNReal
set_option autoImplicit false

-- A coordinate with a lower norm bound has closed range on the completed graph.
private theorem cutProjection {H A : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : H →L[ℝ] A) (U : Submodule ℝ A) {S : Set A}
    (hS : closure S = (U : Set A)) (hsub : S ⊆ range f)
    (hmem : ∀ z, f z ∈ U) (C : ℝ≥0)
    (hlower : ∀ z, ‖z‖ ≤ C * ‖f z‖) (hupper : ∀ z, ‖f z‖ ≤ ‖z‖) :
    ∃ e : H ≃L[ℝ] U, ∀ z, (e z : A) = f z := by
  have ha := f.antilipschitz_of_bound hlower
  have hr := ha.isClosed_range f.uniformContinuous
  let p := f.codRestrict U hmem
  have hbij : Function.Bijective p := by
    constructor
    · intro x y hxy
      exact ha.injective (congrArg Subtype.val hxy)
    · intro u
      have hu : (u : A) ∈ closure S := hS ▸ u.property
      obtain ⟨z, hz⟩ := closure_minimal hsub hr hu
      exact ⟨z, Subtype.ext hz⟩
  let e := LinearEquiv.ofBijective (p : H →ₗ[ℝ] U) hbij
  have he (z : H) : (e z : A) = f z := rfl
  have hinv (u : U) : ‖e.symm u‖ ≤ C * ‖u‖ := by
    have hb := hlower (e.symm u)
    rw [← he, e.apply_symm_apply] at hb
    exact hb
  exact ⟨e.toContinuousLinearEquivOfBounds 1 C (by simpa [← he] using hupper) hinv, he⟩

/-- Close the paired cut data and identify the closure with a continuous linear equivalence. -/
theorem stationCutGraph {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : Submodule ℝ (E × F)) (X : Submodule ℝ E) (Y : Submodule ℝ F)
    (hX : IsClosed (X : Set E)) (hY : IsClosed (Y : Set F))
    (hx : closure (Prod.fst '' (G : Set (E × F))) = (X : Set E))
    (hy : closure (Prod.snd '' (G : Set (E × F))) = (Y : Set F))
    {K : ℝ} (hK : 1 ≤ K)
    (h : ∀ z ∈ G, ‖z.1‖^2 ≤ K * ‖z.2‖^2 ∧ ‖z.2‖^2 ≤ K * ‖z.1‖^2) :
    ∃ T : X ≃L[ℝ] Y,
      (∀ x : X, ∀ y : Y, T x = y ↔ ((x:E),(y:F)) ∈ closure (G : Set (E × F))) ∧
      (∀ x : X, ‖T x‖^2 ≤ K * ‖x‖^2) ∧
      (∀ y : Y, ‖T.symm y‖^2 ≤ K * ‖y‖^2) := by
  let H := G.topologicalClosure
  let : CompleteSpace H := G.isClosed_topologicalClosure.completeSpace_coe
  have hh (z : H) :
      ‖(z : E × F).1‖^2 ≤ K * ‖(z : E × F).2‖^2 ∧
      ‖(z : E × F).2‖^2 ≤ K * ‖(z : E × F).1‖^2 := by
    refine closure_minimal h ?_ z.property
    have c₁ := (continuous_fst.norm.pow (2 : ℕ) : Continuous (fun w : E × F => ‖w.1‖^2))
    have c₂ := (continuous_snd.norm.pow (2 : ℕ) : Continuous (fun w : E × F => ‖w.2‖^2))
    exact (isClosed_le c₁ (continuous_const.mul c₂)).inter
      (isClosed_le c₂ (continuous_const.mul c₁))
  let p := (ContinuousLinearMap.fst ℝ E F).comp H.subtypeL
  let q := (ContinuousLinearMap.snd ℝ E F).comp H.subtypeL
  have memX (z : H) : p z ∈ X := by
    refine closure_minimal ?_ (hX.preimage continuous_fst) z.property
    intro w hw
    exact hx ▸ subset_closure ⟨w, hw, rfl⟩
  have memY (z : H) : q z ∈ Y := by
    refine closure_minimal ?_ (hY.preimage continuous_snd) z.property
    intro w hw
    exact hy ▸ subset_closure ⟨w, hw, rfl⟩
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  let C : ℝ≥0 := ⟨K, hK₀⟩
  have hb {a b : ℝ} (hb₀ : 0 ≤ b) (hab : a^2 ≤ K * b^2) : a ≤ K * b := by
    apply le_of_sq_le_sq _ (mul_nonneg hK₀ hb₀)
    calc
      a^2 ≤ K * b^2 := hab
      _ ≤ (K * K) * b^2 := mul_le_mul_of_nonneg_right
        (calc K = K * 1 := (mul_one K).symm
              _ ≤ K * K := mul_le_mul_of_nonneg_left hK hK₀) (sq_nonneg b)
      _ = (K * b)^2 := by rw [mul_pow, pow_two K]
  obtain ⟨P, hP⟩ := cutProjection p X hx (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, subset_closure hz⟩, rfl⟩) memX C (fun z =>
      max_le (le_mul_of_one_le_left (norm_nonneg _) hK)
        (hb (norm_nonneg _) (hh z).2)) (fun z => norm_fst_le (z : E × F))
  obtain ⟨Q, hQ⟩ := cutProjection q Y hy (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, subset_closure hz⟩, rfl⟩) memY C (fun z =>
      max_le (hb (norm_nonneg _) (hh z).1)
        (le_mul_of_one_le_left (norm_nonneg _) hK)) (fun z => norm_snd_le (z : E × F))
  change ∀ z : H, (P z : E) = (z : E × F).1 at hP
  change ∀ z : H, (Q z : F) = (z : E × F).2 at hQ
  have hp (x : X) : (P.symm x : E × F).1 = (x : E) := by
    rw [← hP, P.apply_symm_apply]
  have hq (y : Y) : (Q.symm y : E × F).2 = (y : F) := by
    rw [← hQ, Q.apply_symm_apply]
  refine ⟨P.symm.trans Q, ?_, ?_, ?_⟩
  · intro x y
    change Q (P.symm x) = y ↔ ((x : E), (y : F)) ∈ (H : Set (E × F))
    constructor
    · intro hxy
      have hpair : (P.symm x : E × F) = ((x : E), (y : F)) :=
        Prod.ext (hp x) (by rw [← hQ, hxy])
      exact hpair ▸ (P.symm x).property
    · intro hxy
      let z : H := ⟨((x : E), (y : F)), hxy⟩
      have hz : P z = x := Subtype.ext (hP z)
      have hz' : Q z = y := Subtype.ext (hQ z)
      rw [← hz, P.symm_apply_apply, hz']
  · intro x
    change ‖Q (P.symm x)‖^2 ≤ K * ‖x‖^2
    have hb := (hh (P.symm x)).2
    rw [hp x, ← hQ] at hb
    exact hb
  · intro y
    change ‖P (Q.symm y)‖^2 ≤ K * ‖y‖^2
    have hb := (hh (Q.symm y)).1
    rw [hq y, ← hP] at hb
    exact hb

end QG.Scalar.Measurements.Stations
