import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedMomentumPrice

/-! Uniform arithmetic for the differentiated constraint at fixed
spatial position. A coefficient may approach a nonzero value at infinity.
A rate has the ordinary L² estimate including its uncommuted slot. -/

noncomputable section
open Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*}

abbrev ScalarRay (ι : Type*) := ι → ℝ → Function3

def CoefficientRay (N : ι → ℝ) (f : ScalarRay ι) : Prop :=
  ∃ B ≥ 0, ∃ d : ι → Function3, ∀ a,
    (∀ x, HasDerivAt (fun s => f a s x) (d a x) 0) ∧
    RadialCoefficientJets B (f a 0) ∧ RadialValueJets B (f a 0) ∧
    RadialValueJets (B * N a) (d a)

def RateRay (N : ι → ℝ) (f : ScalarRay ι) : Prop :=
  ∃ B ≥ 0, ∃ d : ι → Function3, ∀ a,
    (∀ x, HasDerivAt (fun s => f a s x) (d a x) 0) ∧
    RadialCoefficientJets B (f a 0) ∧ RadialRateJets B (f a 0) ∧
    RadialRateJets (B * N a) (d a)

variable {N : ι → ℝ} {f g : ScalarRay ι}

namespace CoefficientRay

private theorem word_const (c : ℝ) (i : Axis) (l : List Axis) :
    spatialDerivative (fun _ : Space3 => c) (i :: l) = 0 := by
  induction l generalizing i with
  | nil => funext x; simp [spatialDerivative, partialD]
  | cons j l ih =>
    change partialD (spatialDerivative (fun _ : Space3 => c) (j :: l)) i = 0
    rw [ih j, partialD_zero]

theorem const (hN : ∀ a, 0 ≤ N a) (c : ℝ) : CoefficientRay N (fun _ _ _ => c) := by
  have h1 : RadialCoefficientJets ‖c‖ (fun _ : Space3 => c) :=
    ⟨fun _ => contDiff_const, fun l _ x => by
      cases l with
      | nil => exact le_rfl
      | cons i l => rw [word_const]; simp⟩
  have h2 : RadialValueJets ‖c‖ (fun _ : Space3 => c) :=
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

theorem add (hf : CoefficientRay N f) (hg : CoefficientRay N g) :
    CoefficientRay N (f + g) := by
  obtain ⟨B, hB, u, hu⟩ := hf
  obtain ⟨C, hC, v, hv⟩ := hg
  refine ⟨B + C, add_nonneg hB hC, u + v, fun a => ⟨fun x => (hu a).1 x |>.add ((hv a).1 x),
    (hu a).2.1.add (hv a).2.1, (hu a).2.2.1.add (hv a).2.2.1, ?_⟩⟩
  rw [add_mul]
  exact (hu a).2.2.2.add (hv a).2.2.2

theorem scale (hf : CoefficientRay N f) (c : ℝ) : CoefficientRay N (c • f) := by
  obtain ⟨B, hB, u, hu⟩ := hf
  refine ⟨‖c‖ * B, mul_nonneg (norm_nonneg _) hB, c • u, fun a => ⟨?_,
    (hu a).2.1.scale c, (hu a).2.2.1.scale c, ?_⟩⟩
  · exact fun x => ((hu a).1 x).const_mul c
  · rw [mul_assoc]
    exact (hu a).2.2.2.scale c

theorem sub (hf : CoefficientRay N f) (hg : CoefficientRay N g) :
    CoefficientRay N (f - g) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using hf.add (hg.scale (-1))

theorem mul (hN : ∀ a, 0 ≤ N a) (hf : CoefficientRay N f) (hg : CoefficientRay N g) :
    CoefficientRay N (fun a s x => f a s x * g a s x) := by
  obtain ⟨B, hB, u, hu⟩ := hf
  obtain ⟨C, hC, v, hv⟩ := hg
  let D := 64 * (B * C)
  refine ⟨D + D, by dsimp [D]; positivity,
    fun a x => g a 0 x * u a x + f a 0 x * v a x, fun a => ⟨fun x => ?_, ?_, ?_, ?_⟩⟩
  · simpa only [mul_comm (g a 0 x)] using ((hu a).1 x).fun_mul ((hv a).1 x)
  · exact ((hu a).2.1.mul (hv a).2.1 hB hC).mono (le_add_of_nonneg_right (by dsimp [D]; positivity))
  · exact (radial_coefficient_mul_homogeneous hB hC (hu a).2.1 (hu a).2.2.1
      (hv a).2.2.1).mono (le_add_of_nonneg_right (by dsimp [D]; positivity))
  · have h1 := radial_coefficient_mul_homogeneous hC (mul_nonneg hB (hN a))
      (hv a).2.1 (hv a).2.2.1 (hu a).2.2.2
    have h2 := radial_coefficient_mul_homogeneous hB (mul_nonneg hC (hN a))
      (hu a).2.1 (hu a).2.2.1 (hv a).2.2.2
    convert h1.add h2 using 1
    dsimp only [D]
    ring

theorem sum (hN : ∀ a, 0 ≤ N a) {κ : Type*} (s : Finset κ) {F : κ → ScalarRay ι}
    (h : ∀ i ∈ s, CoefficientRay N (F i)) : CoefficientRay N (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact const hN 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem fun_sum (hN : ∀ a, 0 ≤ N a) {κ : Type*} (s : Finset κ) {F : κ → ScalarRay ι}
    (h : ∀ i ∈ s, CoefficientRay N (F i)) :
    CoefficientRay N (fun a t x => ∑ i ∈ s, F i a t x) := by
  convert sum hN s h using 1
  funext a t x
  simp only [Finset.sum_apply]

theorem frozen (hN : ∀ a, 0 ≤ N a) {F : ι → Function3}
    (hF : ∃ B ≥ 0, ∀ a, RadialCoefficientJets B (F a) ∧ RadialValueJets B (F a)) :
    CoefficientRay N (fun a _ x => F a x) := by
  obtain ⟨B, hB, h⟩ := hF
  refine ⟨B, hB, 0, fun a => ⟨fun x => hasDerivAt_const 0 (F a x), (h a).1, (h a).2, ?_⟩⟩
  refine ⟨fun _ => contDiff_const, fun _ => ?_, fun l _ _ => ?_⟩
  · change ‖(0 : ℝ)‖ ≤ B * N a
    simpa using mul_nonneg hB (hN a)
  · change MemLp (spatialDerivative (0 : Function3) l) 2 volume ∧
      lpNorm (spatialDerivative (0 : Function3) l) 2 volume ≤ B * N a
    simpa only [spatialDerivative_zero, MemLp.zero, lpNorm_zero, true_and] using mul_nonneg hB (hN a)

end CoefficientRay

namespace RateRay

theorem zero : RateRay N (0 : ScalarRay ι) := by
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

theorem add (hf : RateRay N f) (hg : RateRay N g) : RateRay N (f + g) := by
  obtain ⟨B, hB, u, hu⟩ := hf
  obtain ⟨C, hC, v, hv⟩ := hg
  refine ⟨B + C, add_nonneg hB hC, u + v, fun a => ⟨fun x => (hu a).1 x |>.add ((hv a).1 x),
    (hu a).2.1.add (hv a).2.1, (hu a).2.2.1.add (hv a).2.2.1, ?_⟩⟩
  rw [add_mul]
  exact (hu a).2.2.2.add (hv a).2.2.2

theorem scale (hf : RateRay N f) (c : ℝ) : RateRay N (c • f) := by
  obtain ⟨B, hB, u, hu⟩ := hf
  refine ⟨‖c‖ * B, mul_nonneg (norm_nonneg _) hB, c • u, fun a => ⟨?_,
    (hu a).2.1.scale c, (hu a).2.2.1.scale c, ?_⟩⟩
  · exact fun x => ((hu a).1 x).const_mul c
  · rw [mul_assoc]
    exact (hu a).2.2.2.scale c

theorem sub (hf : RateRay N f) (hg : RateRay N g) : RateRay N (f - g) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using hf.add (hg.scale (-1))

theorem sum {κ : Type*} (s : Finset κ) {F : κ → ScalarRay ι}
    (h : ∀ i ∈ s, RateRay N (F i)) : RateRay N (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (N := N))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mul (hN : ∀ a, 0 ≤ N a) (hf : RateRay N f) (hg : RateRay N g) :
    RateRay N (fun a s x => f a s x * g a s x) := by
  obtain ⟨B, hB, u, hu⟩ := hf
  obtain ⟨C, hC, v, hv⟩ := hg
  let D := 64 * (B * C)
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
    (h : ∀ i ∈ s, RateRay N (F i)) :
    RateRay N (fun a t x => ∑ i ∈ s, F i a t x) := by
  convert sum s h using 1
  funext a t x
  simp only [Finset.sum_apply]

theorem eventuallyEq (hf : RateRay N f)
    (he : ∀ a x, (fun s => f a s x) =ᶠ[𝓝 0] fun s => g a s x) : RateRay N g := by
  obtain ⟨B, hB, d, h⟩ := hf
  refine ⟨B, hB, d, fun a => ⟨fun x => ((h a).1 x).congr_of_eventuallyEq (he a x).symm, ?_⟩⟩
  have hzero : f a 0 = g a 0 := funext fun x => (he a x).eq_of_nhds
  rw [← hzero]
  exact (h a).2

theorem derivative (hf : RateRay N f) {d : ι → Function3}
    (hd : ∀ a x, HasDerivAt (fun s => f a s x) (d a x) 0) :
    ∃ B ≥ 0, ∀ a, RadialRateJets (B * N a) (d a) := by
  obtain ⟨B, hB, u, h⟩ := hf
  exact ⟨B, hB, fun a => (show u a = d a from
    funext fun x => ((h a).1 x).unique (hd a x)) ▸ (h a).2.2.2⟩

end RateRay

theorem CoefficientRay.mul_rate (hN : ∀ a, 0 ≤ N a) (hf : CoefficientRay N f) (hg : RateRay N g) :
    RateRay N (fun a s x => f a s x * g a s x) := by
  obtain ⟨B, hB, u, hu⟩ := hf
  obtain ⟨C, hC, v, hv⟩ := hg
  let D := 64 * (B * C)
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

theorem CoefficientRay.zero_mul_frozen (hN : ∀ a, 0 ≤ N a)
    (hf : CoefficientRay N f) (hzero : ∀ a x, f a 0 x = 0)
    (hd : ∀ a x, DifferentiableAt ℝ (fun s => g a s x) 0)
    (hg : ∃ C ≥ 0, ∀ a, RadialCoefficientJets C (g a 0) ∧ RadialRateJets C (g a 0)) :
    RateRay N (fun a s x => f a s x * g a s x) := by
  obtain ⟨B, hB, u, hu⟩ := hf
  obtain ⟨C, hC, hv⟩ := hg
  let D := 64 * (B * C)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D, hD, fun a x => g a 0 x * u a x, fun a => ⟨fun x => ?_, ?_, ?_, ?_⟩⟩
  · simpa only [hzero, zero_mul, add_zero, mul_comm (g a 0 x)] using ((hu a).1 x).fun_mul (hd a x).hasDerivAt
  · change RadialCoefficientJets D (fun x => f a 0 x * g a 0 x)
    rw [show (fun x => f a 0 x * g a 0 x) = 0 by funext x; simp [hzero]]
    exact ⟨fun _ => contDiff_const, fun l _ x => by rw [spatialDerivative_zero]; simpa using hD⟩
  · change RadialRateJets D (fun x => f a 0 x * g a 0 x)
    rw [show (fun x => f a 0 x * g a 0 x) = 0 by funext x; simp [hzero]]
    exact ⟨fun _ => contDiff_const, fun l _ => by
      simpa only [spatialDerivative_zero, MemLp.zero, lpNorm_zero, true_and] using hD⟩
  · have h := (hv a).1.mul_value (hv a).2 (hu a).2.2.2 hC (mul_nonneg hB (hN a))
    convert h using 1
    dsimp only [D]
    ring

theorem RateRay.mul_coefficient (hN : ∀ a, 0 ≤ N a)
    (hf : RateRay N f) (hg : CoefficientRay N g) :
    RateRay N (fun a s x => f a s x * g a s x) := by
  simpa only [mul_comm (g _ _ _)] using hg.mul_rate hN hf

end QG.Scalar.Geometry.Dirichlet
