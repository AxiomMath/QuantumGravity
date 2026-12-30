import QG.Scalar.Geometry.Radial.Regularity.RadialHighScalarJetBounds

/-! Compact-date ray estimates for pointwise time derivatives. -/

noncomputable section
open Filter Matrix MeasureTheory
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet.HighScalar
open QG.ScalarModel QG.Geometry

open private radial_diff_word_concat from QG.Scalar.Geometry.Radial.Evolution.RadialReciprocalJets
open private radial_word_scale from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*}
def CoefficientRay (m : ℕ) (N : ι → ℝ) (f : ScalarRay ι) : Prop :=
  ∃ B ≥ 0, ∃ d : ι → Function3, ∀ a,
    (∀ x, HasDerivAt (fun s => f a s x) (d a x) 0) ∧
    CoefficientJets m B (f a 0) ∧ ValueJets m B (f a 0) ∧
    ValueJets m (B * N a) (d a)

def RateRay (m : ℕ) (N : ι → ℝ) (f : ScalarRay ι) : Prop :=
  ∃ B ≥ 0, ∃ d : ι → Function3, ∀ a,
    (∀ x, HasDerivAt (fun s => f a s x) (d a x) 0) ∧
    CoefficientJets m B (f a 0) ∧ RateJets m B (f a 0) ∧
    RateJets m (B * N a) (d a)

variable {m : ℕ} {N : ι → ℝ} {f g : ScalarRay ι}

namespace CoefficientRay

private theorem word_const (c : ℝ) (i : Axis) (l : List Axis) :
    spatialDerivative (fun _ : Space3 => c) (i :: l) = 0 := by
  induction l generalizing i with
  | nil => funext x; simp [spatialDerivative, partialD]
  | cons j l ih =>
    change partialD (spatialDerivative (fun _ : Space3 => c) (j :: l)) i = 0
    rw [ih j, partialD_zero]

theorem const (hN : ∀ a, 0 ≤ N a) (c : ℝ) : CoefficientRay m N (fun _ _ _ => c) := by
  have h1 : CoefficientJets m ‖c‖ (fun _ : Space3 => c) :=
    ⟨fun _ => contDiff_const, fun l _ x => by
      cases l with
      | nil => exact le_rfl
      | cons i l => rw [word_const]; simp⟩
  have h2 : ValueJets m ‖c‖ (fun _ : Space3 => c) :=
    ⟨h1.smooth, fun _ => le_rfl, fun l hl _ => by
      cases l with
      | nil => simp at hl
      | cons i l =>
        rw [word_const]
        exact ⟨MemLp.zero, by simp⟩⟩
  refine ⟨‖c‖, norm_nonneg _, 0, fun a => ⟨fun x => hasDerivAt_const 0 c, h1, h2, ?_⟩⟩
  have hB := mul_nonneg (norm_nonneg c) (hN a)
  refine ⟨fun _ => contDiff_const, fun _ => by simpa using hB, fun l _ _ => ?_⟩
  simp only [Pi.zero_apply, spatialDerivative_zero, MemLp.zero, lpNorm_zero, true_and]
  exact hB

theorem add (hf : CoefficientRay m N f) (hg : CoefficientRay m N g) :
    CoefficientRay m N (f + g) := by
  obtain ⟨B, hB, u, hu⟩ := hf
  obtain ⟨C, hC, v, hv⟩ := hg
  refine ⟨B + C, add_nonneg hB hC, u + v, fun a => ⟨fun x => (hu a).1 x |>.add ((hv a).1 x),
    (hu a).2.1.add (hv a).2.1, (hu a).2.2.1.add (hv a).2.2.1, ?_⟩⟩
  rw [add_mul]
  exact (hu a).2.2.2.add (hv a).2.2.2

theorem scale (hf : CoefficientRay m N f) (c : ℝ) : CoefficientRay m N (c • f) := by
  obtain ⟨B, hB, u, hu⟩ := hf
  refine ⟨‖c‖ * B, mul_nonneg (norm_nonneg _) hB, c • u, fun a => ⟨?_,
    (hu a).2.1.scale c, (hu a).2.2.1.scale c, ?_⟩⟩
  · exact fun x => ((hu a).1 x).const_mul c
  · rw [mul_assoc]
    exact (hu a).2.2.2.scale c

theorem mul (hN : ∀ a, 0 ≤ N a) (hf : CoefficientRay m N f) (hg : CoefficientRay m N g) :
    CoefficientRay m N (fun a s x => f a s x * g a s x) := by
  obtain ⟨B, hB, u, hu⟩ := hf
  obtain ⟨C, hC, v, hv⟩ := hg
  let D := (2 ^ m) * (B * C)
  refine ⟨D + D, by dsimp [D]; positivity,
    fun a x => g a 0 x * u a x + f a 0 x * v a x, fun a => ⟨fun x => ?_, ?_, ?_, ?_⟩⟩
  · simpa only [mul_comm (g a 0 x)] using ((hu a).1 x).fun_mul ((hv a).1 x)
  · exact ((hu a).2.1.mul (hv a).2.1 hB hC).mono (le_add_of_nonneg_right (by dsimp [D]; positivity))
  · exact (coefficient_mul_homogeneous hB hC (hu a).2.1 (hu a).2.2.1
      (hv a).2.2.1).mono (le_add_of_nonneg_right (by dsimp [D]; positivity))
  · have h1 := coefficient_mul_homogeneous hC (mul_nonneg hB (hN a))
      (hv a).2.1 (hv a).2.2.1 (hu a).2.2.2
    have h2 := coefficient_mul_homogeneous hB (mul_nonneg hC (hN a))
      (hu a).2.1 (hu a).2.2.1 (hv a).2.2.2
    convert h1.add h2 using 1
    dsimp only [D]
    ring

theorem sum (hN : ∀ a, 0 ≤ N a) {κ : Type*} (s : Finset κ) {F : κ → ScalarRay ι}
    (h : ∀ i ∈ s, CoefficientRay m N (F i)) : CoefficientRay m N (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact const hN 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem fun_sum (hN : ∀ a, 0 ≤ N a) {κ : Type*} (s : Finset κ) {F : κ → ScalarRay ι}
    (h : ∀ i ∈ s, CoefficientRay m N (F i)) :
    CoefficientRay m N (fun a t x => ∑ i ∈ s, F i a t x) := by
  convert sum hN s h using 1
  funext a t x
  simp only [Finset.sum_apply]

end CoefficientRay

namespace RateRay

theorem zero : RateRay m N (0 : ScalarRay ι) := by
  refine ⟨0, le_rfl, 0, fun a => ⟨fun _ => hasDerivAt_const _ _, ?_, ?_, ?_⟩⟩
  · refine ⟨fun _ => contDiff_const, fun l _ x => ?_⟩
    change ‖spatialDerivative (0 : Function3) l x‖ ≤ 0
    rw [spatialDerivative_zero]
    simp
  · exact ⟨fun _ => contDiff_const, fun l _ => by
      change MemLp (spatialDerivative (0 : Function3) l) 2 volume ∧
        lpNorm (spatialDerivative (0 : Function3) l) 2 volume ≤ 0
      simp only [spatialDerivative_zero, MemLp.zero, lpNorm_zero, le_refl, and_self]⟩
  · exact ⟨fun _ => contDiff_const, fun l _ => by
      change MemLp (spatialDerivative (0 : Function3) l) 2 volume ∧
        lpNorm (spatialDerivative (0 : Function3) l) 2 volume ≤ 0 * N a
      simp only [spatialDerivative_zero, MemLp.zero, lpNorm_zero, zero_mul, le_refl, and_self]⟩

theorem add (hf : RateRay m N f) (hg : RateRay m N g) : RateRay m N (f + g) := by
  obtain ⟨B, hB, u, hu⟩ := hf
  obtain ⟨C, hC, v, hv⟩ := hg
  refine ⟨B + C, add_nonneg hB hC, u + v, fun a => ⟨fun x => (hu a).1 x |>.add ((hv a).1 x),
    (hu a).2.1.add (hv a).2.1, (hu a).2.2.1.add (hv a).2.2.1, ?_⟩⟩
  rw [add_mul]
  exact (hu a).2.2.2.add (hv a).2.2.2

theorem scale (hf : RateRay m N f) (c : ℝ) : RateRay m N (c • f) := by
  obtain ⟨B, hB, u, hu⟩ := hf
  refine ⟨‖c‖ * B, mul_nonneg (norm_nonneg _) hB, c • u, fun a => ⟨?_,
    (hu a).2.1.scale c, (hu a).2.2.1.scale c, ?_⟩⟩
  · exact fun x => ((hu a).1 x).const_mul c
  · rw [mul_assoc]
    exact (hu a).2.2.2.scale c

theorem sub (hf : RateRay m N f) (hg : RateRay m N g) : RateRay m N (f - g) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using hf.add (hg.scale (-1))

theorem sum {κ : Type*} (s : Finset κ) {F : κ → ScalarRay ι}
    (h : ∀ i ∈ s, RateRay m N (F i)) : RateRay m N (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (m := m) (N := N))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mul (hN : ∀ a, 0 ≤ N a) (hf : RateRay m N f) (hg : RateRay m N g) :
    RateRay m N (fun a s x => f a s x * g a s x) := by
  obtain ⟨B, hB, u, hu⟩ := hf
  obtain ⟨C, hC, v, hv⟩ := hg
  let D := (2 ^ m) * (B * C)
  refine ⟨D + D, by dsimp [D]; positivity,
    fun a x => g a 0 x * u a x + f a 0 x * v a x, fun a => ⟨fun x => ?_, ?_, ?_, ?_⟩⟩
  · simpa only [mul_comm (g a 0 x)] using ((hu a).1 x).fun_mul ((hv a).1 x)
  · exact ((hu a).2.1.mul (hv a).2.1 hB hC).mono (le_add_of_nonneg_right (by dsimp [D]; positivity))
  · exact ((hu a).2.1.mul_rate (hv a).2.2.1 hB hC).mono (le_add_of_nonneg_right (by dsimp [D]; positivity))
  · have h1 := (hv a).2.1.mul_rate (hu a).2.2.2 hC (mul_nonneg hB (hN a))
    have h2 := (hu a).2.1.mul_rate (hv a).2.2.2 hB (mul_nonneg hC (hN a))
    convert h1.add h2 using 1
    dsimp only [D]
    ring

theorem fun_sum {κ : Type*} (s : Finset κ) {F : κ → ScalarRay ι}
    (h : ∀ i ∈ s, RateRay m N (F i)) :
    RateRay m N (fun a t x => ∑ i ∈ s, F i a t x) := by
  convert sum s h using 1
  funext a t x
  simp only [Finset.sum_apply]

theorem eventuallyEq (hf : RateRay m N f)
    (he : ∀ a x, (fun s => f a s x) =ᶠ[𝓝 0] fun s => g a s x) : RateRay m N g := by
  obtain ⟨B, hB, d, h⟩ := hf
  refine ⟨B, hB, d, fun a => ⟨fun x => ((h a).1 x).congr_of_eventuallyEq (he a x).symm, ?_⟩⟩
  have hzero : f a 0 = g a 0 := funext fun x => (he a x).eq_of_nhds
  rw [← hzero]
  exact (h a).2

end RateRay

theorem CoefficientRay.mul_rate (hN : ∀ a, 0 ≤ N a) (hf : CoefficientRay m N f) (hg : RateRay m N g) :
    RateRay m N (fun a s x => f a s x * g a s x) := by
  obtain ⟨B, hB, u, hu⟩ := hf
  obtain ⟨C, hC, v, hv⟩ := hg
  let D := (2 ^ m) * (B * C)
  refine ⟨D + D, by dsimp [D]; positivity,
    fun a x => g a 0 x * u a x + f a 0 x * v a x, fun a => ⟨fun x => ?_, ?_, ?_, ?_⟩⟩
  · simpa only [mul_comm (g a 0 x)] using ((hu a).1 x).fun_mul ((hv a).1 x)
  · exact ((hu a).2.1.mul (hv a).2.1 hB hC).mono (le_add_of_nonneg_right (by dsimp [D]; positivity))
  · exact ((hu a).2.1.mul_rate (hv a).2.2.1 hB hC).mono (le_add_of_nonneg_right (by dsimp [D]; positivity))
  · have h1 := (hv a).2.1.mul_value (hv a).2.2.1 (hu a).2.2.2 hC (mul_nonneg hB (hN a))
    have h2 := (hu a).2.1.mul_rate (hv a).2.2.2 hB (mul_nonneg hC (hN a))
    convert h1.add h2 using 1
    dsimp only [D]
    ring

theorem RateRay.mul_coefficient (hN : ∀ a, 0 ≤ N a)
    (hf : RateRay m N f) (hg : CoefficientRay m N g) :
    RateRay m N (fun a s x => f a s x * g a s x) := by
  simpa only [mul_comm (g _ _ _)] using hg.mul_rate hN hf

theorem CoefficientRay.eventuallyEq {f g : ScalarRay ι} (hf : CoefficientRay m N f)
    (he : ∀ a x, (fun s => f a s x) =ᶠ[𝓝 0] fun s => g a s x) : CoefficientRay m N g := by
  obtain ⟨B, hB, d, h⟩ := hf
  refine ⟨B, hB, d, fun a => ⟨fun x => ((h a).1 x).congr_of_eventuallyEq (he a x).symm, ?_⟩⟩
  have hzero : f a 0 = g a 0 := funext fun x => (he a x).eq_of_nhds
  rw [← hzero]
  exact (h a).2

theorem coefficient_det {H : MatrixRay ι} (hN : ∀ a, 0 ≤ N a)
    (hH : ∀ i j, CoefficientRay m N (fun a s x => H a s x i j)) :
    CoefficientRay m N (fun a s x => (H a s x).det) := by
  simp only [Matrix.det_apply', Fin.prod_univ_three]
  exact CoefficientRay.fun_sum hN Finset.univ fun σ _ =>
    ((((hH (σ 0) 0).mul hN (hH (σ 1) 1)).mul hN (hH (σ 2) 2))).scale _

theorem negative_power_jet_price {f : ι → Function3} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ t (n : ℕ), ContDiff ℝ n (f t)) (hlo : ∀ t x, 1 ≤ f t x)
    (hF : ∀ t i, CoefficientJets m C (partialD (f t) i))
    (hR : ∀ t i, RateJets m C (partialD (f t) i)) (p : ℝ) (hp : p ≤ 0) :
    ∃ B ≥ (0 : ℝ), ∀ t,
      CoefficientJets m B (fun x => (f t x) ^ p) ∧ ValueJets m B (fun x => (f t x) ^ p) := by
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
  have h (n : ℕ) (hn : n ≤ m) (p : ℝ) (hp : p ≤ 0) : ∃ B ≥ (0 : ℝ), ∀ t (l : List Axis), l.length ≤ n →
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
      let D := ‖p‖ * (2 ^ n * (B * C))
      refine ⟨max 1 D, zero_le_one.trans (le_max_left _ _), fun t l hl => ?_⟩
      rcases l.eq_nil_or_concat' with rfl | ⟨a, i, rfl⟩
      · exact ⟨fun x => (hb₀ p hp t x).trans (le_max_left _ _), fun h => by simp at h⟩
      have ha : a.length ≤ n := by simp only [List.length_append, List.length_singleton] at hl; omega
      have hf' : CoefficientJets n B (b (p-1) t) :=
        ⟨hb (p-1) t, fun r hr => (hJets t r hr).1⟩
      have hC' : CoefficientJets n C (partialD (f t) i) :=
        ⟨(hF t i).smooth, fun r hr => (hF t i).bound r (hr.trans (n.le_succ.trans hn))⟩
      have hR' : RateJets n C (partialD (f t) i) :=
        ⟨(hR t i).smooth, fun r hr => (hR t i).bound r (hr.trans (n.le_succ.trans hn))⟩
      have hs := (hf'.mul hC' hB hC).bound a ha
      have hL := (hf'.mul_rate hR' hB hC).bound a ha
      rw [← radial_diff_word_concat, hdiff, radial_word_scale]
      exact ⟨fun x => by
        rw [Pi.smul_apply, norm_smul]
        exact (mul_le_mul_of_nonneg_left (hs x) (norm_nonneg p)).trans (le_max_right _ _),
        fun _ => ⟨hL.1.const_smul p, by
          rw [lpNorm_const_smul, coe_nnnorm]
          exact (mul_le_mul_of_nonneg_left hL.2 (norm_nonneg p)).trans (le_max_right _ _)⟩⟩
  obtain ⟨B,hB,hJets⟩ := h m le_rfl p hp
  exact ⟨B,hB,fun t => ⟨⟨hb p t, fun l hl => (hJets t l hl).1⟩,
    ⟨hb p t,(hJets t [] (by simp)).1,fun l h₀ hl => (hJets t l hl).2 h₀⟩⟩⟩

theorem CoefficientRay.rpow_of_base {f : ScalarRay ι} (hN : ∀ a, 0 ≤ N a)
    (hf : CoefficientRay m N f) (p : ℝ) (hpos : ∀ a x, 0 < f a 0 x)
    (hg : ∃ B ≥ 0, ∀ a, CoefficientJets m B (fun x => f a 0 x ^ p) ∧
      ValueJets m B (fun x => f a 0 x ^ p))
    (hh : ∃ B ≥ 0, ∀ a, CoefficientJets m B (fun x => f a 0 x ^ (p-1)) ∧
      ValueJets m B (fun x => f a 0 x ^ (p-1))) :
    CoefficientRay m N (fun a s x => f a s x ^ p) := by
  obtain ⟨B,hB,d,h⟩ := hf
  obtain ⟨G,hG,g⟩ := hg
  obtain ⟨H,hH,k⟩ := hh
  let D := ‖p‖ * ((2 ^ m) * (H * B))
  refine ⟨max G D, hG.trans (le_max_left _ _), fun a x => p * (f a 0 x ^ (p-1) * d a x),
    fun a => ⟨fun x => ?_, (g a).1.mono (le_max_left _ _), (g a).2.mono (le_max_left _ _), ?_⟩⟩
  · convert ((h a).1 x).rpow_const (p := p) (Or.inl (hpos a x).ne') using 1; ring
  · have he := (coefficient_mul_homogeneous hH (mul_nonneg hB (hN a))
      (k a).1 (k a).2 (h a).2.2.2).scale p
    exact he.mono (show ‖p‖ * ((2 ^ m) * (H * (B * N a))) ≤ max G D * N a from
      calc
        _ = D * N a := by dsimp only [D]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hN a))

end QG.Scalar.Geometry.Dirichlet.HighScalar
