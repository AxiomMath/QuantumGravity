import QG.Scalar.Scattering.Collision.Generators.OrdinaryTransferUpper
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Uniform derivatives of the scalar factor along logarithmic dilation. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Boson

private abbrev CutoffParameters (ι : Type*) := ℝ × (ℝ × (ι → ℝ) × (ι → ℝ))

private def cutoffFamily {ι : Type*} [Fintype ι] (A : CollisionData) (d : ℕ)
    (y : ℝ × CutoffParameters ι) : ℝ :=
  Real.exp (((d : ℝ)-2)*(y.2.1+y.1)) *
    (A.zeta (Real.exp y.1 * y.2.2.1) *
      ∏ i, A.χ (y.2.2.2.1 i-y.1*y.2.2.2.2 i))

private theorem contDiff_cutoffFamily {ι : Type*} [Fintype ι]
    (A : CollisionData) (d k : ℕ) : ContDiff ℝ k (cutoffFamily (ι := ι) A d) := by
  unfold cutoffFamily CollisionData.zeta
  refine (by fun_prop : ContDiff ℝ k (fun y : ℝ × CutoffParameters ι =>
    Real.exp (((d : ℝ)-2)*(y.2.1+y.1)))).mul ?_
  refine (contDiff_const.sub ((A.smooth k).comp (by fun_prop))).mul ?_
  exact contDiff_prod fun i _ => (A.smooth k).comp (by fun_prop)

private theorem eventuallyEq_zeta_clip (A : CollisionData) (a : ℝ) :
    (fun h : ℝ => A.zeta (Real.exp h*a)) =ᶠ[𝓝 0]
      fun h => A.zeta (Real.exp h*min a 2) := by
  by_cases ha : a ≤ 2
  · simp [min_eq_left ha]
  have hp (a' : ℝ) (ha' : 1 < a') :
      ∀ᶠ h : ℝ in 𝓝 0, 1 < Real.exp h * a' := by
    have hf : ContinuousAt (fun h : ℝ => Real.exp h*a') 0 := by fun_prop
    exact hf (Ioi_mem_nhds (by simpa using ha'))
  rw [min_eq_right (le_of_not_ge ha)]
  filter_upwards [hp a (by linarith), hp 2 (by norm_num)] with h h₁ h₂
  unfold CollisionData.zeta
  rw [A.step.2.2 _ (by linarith), A.step.2.2 _ (by linarith)]

private theorem eventuallyEq_chi_clip (A : CollisionData) (a b : ℝ) :
    (fun h : ℝ => A.χ (a-h*b)) =ᶠ[𝓝 0]
      fun h => A.χ (min (max a 0) 3-h*b) := by
  have hc (a' : ℝ) : ContinuousAt (fun h : ℝ => a'-h*b) 0 := by fun_prop
  by_cases h₀ : a ≤ 0
  · rw [max_eq_right h₀, min_eq_left (by norm_num : (0 : ℝ) ≤ 3)]
    have p (a' : ℝ) (ha' : a' < 1) : ∀ᶠ h : ℝ in 𝓝 0, a'-h*b < 1 :=
      hc a' (Iio_mem_nhds (by simpa using ha'))
    filter_upwards [p a (by linarith), p 0 zero_lt_one] with h hp hq
    rw [A.step.2.1 _ hp.le, A.step.2.1 _ hq.le]
  rw [max_eq_left (le_of_not_ge h₀)]
  by_cases h₃ : a ≤ 3
  · simp [min_eq_left h₃]
  rw [min_eq_right (le_of_not_ge h₃)]
  have p (a' : ℝ) (ha' : 2 < a') : ∀ᶠ h : ℝ in 𝓝 0, 2 < a'-h*b :=
    hc a' (Ioi_mem_nhds (by simpa using ha'))
  filter_upwards [p a (by linarith), p 3 (by norm_num)] with h hp hq
  rw [A.step.2.2 _ hp.le, A.step.2.2 _ hq.le]

/-- Derivatives of the scalar prefactor are uniformly bounded whenever the
normalized transfers are in a fixed compact interval. The intercepts of the
cutoff arguments can be arbitrary. -/
theorem exists_bound_iteratedDeriv_cutoff_product {ι : Type*} [Fintype ι]
    (A : CollisionData) (d k : ℕ) (L : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (-1 : ℝ) 1, ∀ a : ℝ, 0 ≤ a →
      ∀ (u v : ι → ℝ), (∀ i, v i ∈ Icc 0 L) →
      |iteratedDeriv k (fun h : ℝ => Real.exp (((d : ℝ)-2)*(t+h)) *
        (A.zeta (Real.exp h*a) * ∏ i, A.χ (u i-h*v i))) 0| ≤ K := by
  let F := cutoffFamily (ι := ι) A d
  let R : Set (CutoffParameters ι) := Icc (-1 : ℝ) 1 ×ˢ Icc 0 2 ×ˢ
    (Set.univ.pi fun _ => Icc 0 3) ×ˢ (Set.univ.pi fun _ => Icc 0 L)
  have hR : IsCompact R := isCompact_Icc.prod (isCompact_Icc.prod
    ((isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)))
  have hF : ContDiff ℝ k F := contDiff_cutoffFamily A d k
  let j : ℝ →L[ℝ] ℝ × CutoffParameters ι :=
    (ContinuousLinearMap.id ℝ ℝ).prod 0
  let G (p : CutoffParameters ι) : ℝ :=
    ‖iteratedFDeriv ℝ k F (0,p)‖
  have hG : Continuous G := (hF.continuous_iteratedFDeriv (by simp)).comp
    (continuous_const.prodMk continuous_id) |>.norm
  obtain ⟨K, hK⟩ := hR.bddAbove_image hG.continuousOn
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  intro t ht a ha u v hv
  let p : CutoffParameters ι := (t, min a 2, (fun i => min (max (u i) 0) 3), v)
  have hp : p ∈ R := by
    refine ⟨ht, ⟨⟨le_min ha (by norm_num), min_le_right _ _⟩, ?_, ?_⟩⟩
    · exact fun i _ => ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩
    · exact fun i _ => hv i
  have hloc : (fun h : ℝ => Real.exp (((d : ℝ)-2)*(t+h)) *
      (A.zeta (Real.exp h*a) * ∏ i, A.χ (u i-h*v i))) =ᶠ[𝓝 0]
      fun h => F (j h + (0,p)) := by
    filter_upwards [eventuallyEq_zeta_clip A a,
      (Filter.eventually_all_finset Finset.univ).mpr (fun i _ => eventuallyEq_chi_clip A (u i) (v i))]
      with h ha' hb'
    simp only [F, cutoffFamily, j, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, Prod.mk_add_mk,
      add_zero, zero_add, p]
    rw [ha', Finset.prod_congr rfl hb']
  rw [hloc.iteratedDeriv_eq k]
  let Fp : ℝ × CutoffParameters ι → ℝ := fun x => F (x+(0,p))
  have hFp : ContDiff ℝ k Fp := hF.comp (by fun_prop)
  change |iteratedDeriv k (Fp ∘ j) 0| ≤ _
  rw [iteratedDeriv, j.iteratedFDeriv_comp_right hFp 0 (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  change |iteratedFDeriv ℝ k (fun x => F (x+(0,p))) 0 (fun _ => j 1)| ≤ _
  rw [iteratedFDeriv_comp_add_right, zero_add, ← Real.norm_eq_abs]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k F (0,p)‖ * ∏ _ : Fin k, ‖j 1‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ = G p := by
      have hj : ‖j 1‖ = 1 := by
        change ‖((1 : ℝ), (0 : CutoffParameters ι))‖ = 1
        simp [Prod.norm_def]
      simp [hj, G]
    _ ≤ _ := (hK ⟨p, hp, rfl⟩).trans (le_max_left _ _)

/-- The scalar factor multiplying the undilated tree and factorial. -/
def ordinaryDilationFactor (A : CollisionData) (c : Constants) {r s : ℕ}
    (p : Shell r) (q : Shell s) (t : ℝ) : ℝ :=
  Real.exp ((((r+s : ℕ) : ℝ)-2)*t) * ordinaryDilationWindow A c p q t

theorem contDiff_ordinaryDilationFactor (A : CollisionData) (c : Constants) {r s : ℕ}
    (p : Shell r) (q : Shell s) (k : ℕ) : ContDiff ℝ k (ordinaryDilationFactor A c p q) :=
  (by fun_prop : ContDiff ℝ k (fun t : ℝ => Real.exp ((((r+s : ℕ) : ℝ)-2)*t))).mul
    (contDiff_ordinaryDilationWindow A c p q k)

theorem exists_bound_iteratedDeriv_ordinaryDilationFactor
    (A : CollisionData) (r s k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A' : CollisionData), A'.χ = A.χ →
      ∀ (c : Constants) (p : Shell r) (q : Shell s),
      total p = total q → 0 < invariantMass (total p) →
      ∀ t ∈ Icc (-1 : ℝ) 1, |iteratedDeriv k (ordinaryDilationFactor A' c p q) t| ≤ K := by
  let U := internal (PairIndex r s)
  let L := 2 * ((r+s : ℕ) : ℝ)^2
  obtain ⟨K, hK, h⟩ := exists_bound_iteratedDeriv_cutoff_product (ι := ↥U) A (r+s) k L
  refine ⟨K, hK, fun A' hχ c p q hcon hm t ht => ?_⟩
  let m := invariantMass (total p)
  let z := c.vertex*m
  let a := Real.exp t * (z / A'.R (r+s))
  let V (B : Finset (PairIndex r s)) := |squareMass (signedLegs p q) B| / m^2
  let u (B : ↥U) := ((1+Real.log (1/z))-t)*V B
  have ha : 0 ≤ a := by
    have hc := vertex_pos c
    have hR := A'.decreasing.2.1 (r+s)
    unfold a z m
    change 0 < invariantMass (total p) at hm
    positivity
  have hv (B : ↥U) : V B ∈ Icc 0 L :=
    ⟨div_nonneg (abs_nonneg _) (sq_nonneg _), ordinary_normalized_transfer_le p q hm hcon _⟩
  have hb := h t ht a ha u (fun B => V B) hv
  have he : (fun h : ℝ => Real.exp (((r+s : ℕ) - (2 : ℝ))*(t+h)) *
      (A.zeta (Real.exp h*a) * ∏ i : ↥U, A.χ (u i-h*V i))) =
      fun h => ordinaryDilationFactor A' c p q (t+h) := by
    funext h
    rw [Finset.prod_coe_sort U (fun i => A.χ (((1+Real.log (1/z))-t)*V i-h*V i))]
    unfold ordinaryDilationFactor ordinaryDilationWindow
    dsimp only
    have hζ : A'.zeta = A.zeta := by
      funext x
      simp only [CollisionData.zeta, hχ]
    rw [hζ, hχ]
    congr 2
    · unfold a z m
      rw [Real.exp_add, mul_comm (Real.exp t) (Real.exp h), mul_assoc]
    · apply Finset.prod_congr rfl
      intro B _
      unfold V z m
      congr 1
      ring
  rw [he, iteratedDeriv_comp_const_add] at hb
  simpa only [add_zero] using hb

end QG.Scalar.Scattering
