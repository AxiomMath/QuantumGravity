import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedScalarInputs

/-! Ordered determinant and inverse-volume prices used in the scalar
and the lapse constraints. -/

noncomputable section
open Filter Matrix MeasureTheory
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

open private radial_cropped_prod_sup radial_cropped_prod_l2 radial_diff_word_concat from QG.Scalar.Geometry.Radial.Evolution.RadialReciprocalJets
open private radial_word_scale from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {N : ι → ℝ}

theorem coefficient_det {H : MatrixRay ι} (hN : ∀ a, 0 ≤ N a)
    (hH : ∀ i j, CoefficientRay N (fun a s x => H a s x i j)) :
    CoefficientRay N (fun a s x => (H a s x).det) := by
  simp only [Matrix.det_apply', Fin.prod_univ_three]
  exact CoefficientRay.fun_sum hN Finset.univ fun σ _ =>
    ((((hH (σ 0) 0).mul hN (hH (σ 1) 1)).mul hN (hH (σ 2) 2))).scale _

theorem radial_negative_power_jet_price {f : ι → Function3} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ t (n : ℕ), ContDiff ℝ n (f t)) (hlo : ∀ t x, 1 ≤ f t x)
    (hF : ∀ t i, RadialCoefficientJets C (partialD (f t) i))
    (hR : ∀ t i, RadialRateJets C (partialD (f t) i)) (p : ℝ) (hp : p ≤ 0) :
    ∃ B ≥ (0 : ℝ), ∀ t,
      RadialCoefficientJets B (fun x => (f t x) ^ p) ∧ RadialValueJets B (fun x => (f t x) ^ p) := by
  let b (p : ℝ) (t : ι) (x : Space3) := (f t x) ^ p
  have hpos (t : ι) (x : Space3) : 0 < f t x := zero_lt_one.trans_le (hlo t x)
  have hb (p : ℝ) (t : ι) (n : ℕ) : ContDiff ℝ n (b p t) :=
    (hf t n).rpow_const_of_ne fun x => (hpos t x).ne'
  have hb₀ (p : ℝ) (hp : p ≤ 0) (t : ι) (x : Space3) : ‖b p t x‖ ≤ 1 := by
    change ‖(f t x) ^ p‖ ≤ _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos t x).le p)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (hlo t x) hp
  have hdiff (p : ℝ) (t : ι) (i : Axis) : partialD (b p t) i =
      p • (fun x => b (p-1) t x * partialD (f t) i x) := by
    funext x
    have hd := ((hf t 1).differentiable one_ne_zero x).hasFDerivAt.rpow_const
      (p := p) (Or.inl (hpos t x).ne')
    rw [partialD, hd.fderiv]
    simp only [Pi.smul_apply, _root_.smul_apply, smul_eq_mul, partialD, b]
    ring
  have h (n : ℕ) (hn : n ≤ 6) (p : ℝ) (hp : p ≤ 0) : ∃ B ≥ (0 : ℝ), ∀ t (l : List Axis), l.length ≤ n →
      (∀ x, ‖spatialDerivative (b p t) l x‖ ≤ B) ∧
      (0 < l.length → MemLp (spatialDerivative (b p t) l) 2 volume ∧
        lpNorm (spatialDerivative (b p t) l) 2 volume ≤ B) := by
    induction n generalizing p with
    | zero =>
      refine ⟨1, zero_le_one, fun t l hl => ?_⟩
      have he := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
      subst l
      exact ⟨hb₀ p hp t, fun h => by simp at h⟩
    | succ n ih =>
      obtain ⟨B,hB,hJets⟩ := ih (n.le_succ.trans hn) (p-1) (by linarith)
      let D := ‖p‖ * (64 * (B * C))
      refine ⟨max 1 D, zero_le_one.trans (le_max_left _ _), fun t l hl => ?_⟩
      rcases l.eq_nil_or_concat' with rfl | ⟨a, i, rfl⟩
      · exact ⟨fun x => (hb₀ p hp t x).trans (le_max_left _ _), fun h => by simp at h⟩
      have ha : a.length ≤ n := by simp only [List.length_append, List.length_singleton] at hl; omega
      have ha₆ : a.length ≤ 6 := by omega
      have hs := radial_cropped_prod_sup (hb (p-1) t) (hF t i).smooth hB hC a ha₆
        (fun r hr => (hJets t r (hr.trans ha)).1)
        (fun r hr => (hF t i).bound r (hr.trans ha₆))
      have hL := radial_cropped_prod_l2 (hb (p-1) t) (hR t i).smooth hB hC a ha₆
        (fun r hr => (hJets t r (hr.trans ha)).1)
        (fun r hr => (hR t i).bound r (hr.trans ha₆))
      rw [← radial_diff_word_concat, hdiff, radial_word_scale]
      exact ⟨fun x => by
        rw [Pi.smul_apply, norm_smul]
        exact (mul_le_mul_of_nonneg_left (hs x) (norm_nonneg p)).trans (le_max_right _ _),
        fun _ => ⟨hL.1.const_smul p, by
          rw [lpNorm_const_smul, coe_nnnorm]
          exact (mul_le_mul_of_nonneg_left hL.2 (norm_nonneg p)).trans (le_max_right _ _)⟩⟩
  obtain ⟨B,hB,hJets⟩ := h 6 le_rfl p hp
  exact ⟨B,hB,fun t => ⟨⟨hb p t, fun l hl => (hJets t l hl).1⟩,
    ⟨hb p t,(hJets t [] (by simp)).1,fun l h₀ hl => (hJets t l hl).2 h₀⟩⟩⟩

theorem CoefficientRay.rpow_of_base {f : ScalarRay ι} (hN : ∀ a, 0 ≤ N a)
    (hf : CoefficientRay N f) (p : ℝ) (hpos : ∀ a x, 0 < f a 0 x)
    (hg : ∃ B ≥ 0, ∀ a, RadialCoefficientJets B (fun x => f a 0 x ^ p) ∧
      RadialValueJets B (fun x => f a 0 x ^ p))
    (hh : ∃ B ≥ 0, ∀ a, RadialCoefficientJets B (fun x => f a 0 x ^ (p-1)) ∧
      RadialValueJets B (fun x => f a 0 x ^ (p-1))) :
    CoefficientRay N (fun a s x => f a s x ^ p) := by
  obtain ⟨B,hB,d,h⟩ := hf
  obtain ⟨G,hG,g⟩ := hg
  obtain ⟨H,hH,k⟩ := hh
  let D := ‖p‖ * (64 * (H * B))
  refine ⟨max G D, hG.trans (le_max_left _ _), fun a x => p * (f a 0 x ^ (p-1) * d a x),
    fun a => ⟨fun x => ?_, (g a).1.mono (le_max_left _ _), (g a).2.mono (le_max_left _ _), ?_⟩⟩
  · convert ((h a).1 x).rpow_const (p := p) (Or.inl (hpos a x).ne') using 1; ring
  · have he := (radial_coefficient_mul_homogeneous hH (mul_nonneg hB (hN a))
      (k a).1 (k a).2 (h a).2.2.2).scale p
    exact he.mono (show ‖p‖ * (64 * (H * (B * N a))) ≤ max G D * N a from
      calc
        _ = D * N a := by dsimp only [D]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hN a))

end QG.Scalar.Geometry.Dirichlet
