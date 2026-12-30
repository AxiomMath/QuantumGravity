import QG.Scalar.Scattering.Clustering.ClusterNorm
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! The product rule for the finite Fock product of count-entire paths. -/

noncomputable section

open Filter Function UniformSpace
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private countMass_sum_comparison clusterMultiplies_unique from QG.Scalar.Scattering.Clustering.ClusterProduct

variable {c : Constants} {x : Realized c}

/-- The finite Fock product selected by its wave definition. -/
def clusterProduct (x : Realized c) {k : ℕ} (u : Fin k → x.H.E) : x.H.E :=
  Classical.epsilon (BosonProduct x (List.ofFn u))

theorem clusterProduct_spec (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {k : ℕ} {u : Fin k → x.H.E} (hu : ∀ i, CountEntire S (u i)) :
    BosonProduct x (List.ofFn u) (clusterProduct x u) := by
  obtain ⟨w, hw, _, _⟩ := exists_bosonProduct_countEntire S hF ho u hu
  exact Classical.epsilon_spec ⟨w, hw⟩

/-- The sum of products with one factor replaced by its tangent. -/
def clusterTangent (x : Realized c) {k : ℕ} (u v : Fin k → x.H.E) : x.H.E :=
  ∑ i, clusterProduct x (Function.update u i (v i))

private def clusterEntireSpace {H : Hilbert} (S : Sectors H) : Submodule ℂ H.E where
  carrier := {v | CountEntire S v}
  zero_mem' := by
    change CountEntire S 0
    intro B _
    simp
  add_mem' := by
    intro u v hu hv B hB
    exact (countMass_sum_comparison S hu hv (fun n => by rw [map_add]; exact norm_add_le _ _) B hB).1
  smul_mem' := by
    intro z v hv B hB
    have hh : CountEntire S v := hv
    simpa only [map_smul, norm_smul, mul_left_comm] using (hh B hB).mul_left ‖z‖

private def clusterBinaryValue {H : Hilbert} (S : Sectors H) (ħ : ℝ)
    (a b : clusterEntireSpace S) : clusterEntireSpace S :=
  let h := exists_multiplies_countEntire S ħ a.property b.property
  ⟨h.choose, h.choose_spec.2.1⟩

private theorem clusterBinaryValue_spec {H : Hilbert} (S : Sectors H) (ħ : ℝ)
    (a b : clusterEntireSpace S) : Multiplies (S.fock ħ) (a : H.E) (b : H.E)
      (clusterBinaryValue S ħ a b : H.E) :=
  (exists_multiplies_countEntire S ħ a.property b.property).choose_spec.1

private theorem clusterBinaryValue_count {H : Hilbert} (S : Sectors H) (ħ : ℝ)
    (a b : clusterEntireSpace S) (n : ℕ) :
    orderedCount S n (clusterBinaryValue S ħ a b : H.E) =
      ∑ i ∈ Finset.range (n+1),
        (orderedSplit S i (n-i)).adjoint (orderedPure (a : H.E) (b : H.E)) :=
  (multiplies_iff_orderedCount S ħ _ _ _).mp (clusterBinaryValue_spec S ħ a b) n

private def clusterBinaryLinear {H : Hilbert} (S : Sectors H) (ħ : ℝ) :
    clusterEntireSpace S →ₗ[ℂ] clusterEntireSpace S →ₗ[ℂ] clusterEntireSpace S where
  toFun a :=
    { toFun := clusterBinaryValue S ħ a
      map_add' := by
        intro b d
        apply Subtype.ext
        apply clusterMultiplies_unique S (clusterBinaryValue_spec S ħ a (b+d))
        rw [multiplies_iff_orderedCount]
        intro n
        simp only [Submodule.coe_add, map_add, clusterBinaryValue_count, orderedPure,
          TensorProduct.tmul_add, Completion.coe_add, Finset.sum_add_distrib]
      map_smul' := by
        intro z b
        apply Subtype.ext
        apply clusterMultiplies_unique S (clusterBinaryValue_spec S ħ a (z • b))
        rw [multiplies_iff_orderedCount]
        intro n
        simp only [RingHom.id_apply, Submodule.coe_smul, map_smul, clusterBinaryValue_count,
          orderedPure, TensorProduct.tmul_smul, Completion.coe_smul, Finset.smul_sum] }
  map_add' := by
    intro a d
    apply LinearMap.ext
    intro b
    change clusterBinaryValue S ħ (a+d) b =
      clusterBinaryValue S ħ a b + clusterBinaryValue S ħ d b
    apply Subtype.ext
    apply clusterMultiplies_unique S (clusterBinaryValue_spec S ħ (a+d) b)
    rw [multiplies_iff_orderedCount]
    intro n
    simp only [Submodule.coe_add, map_add, clusterBinaryValue_count, orderedPure,
      TensorProduct.add_tmul, Completion.coe_add, Finset.sum_add_distrib]
  map_smul' := by
    intro z a
    apply LinearMap.ext
    intro b
    change clusterBinaryValue S ħ (z • a) b = z • clusterBinaryValue S ħ a b
    apply Subtype.ext
    apply clusterMultiplies_unique S (clusterBinaryValue_spec S ħ (z • a) b)
    rw [multiplies_iff_orderedCount]
    intro n
    simp only [Submodule.coe_smul, map_smul, clusterBinaryValue_count, orderedPure,
      ← TensorProduct.smul_tmul', Completion.coe_smul, Finset.smul_sum]

private def clusterMultilinear {H : Hilbert} (S : Sectors H) (ħ : ℝ) (k : ℕ) :
    MultilinearMap ℂ (fun _ : Fin k => clusterEntireSpace S) (clusterEntireSpace S) :=
  match k with
  | 0 => MultilinearMap.constOfIsEmpty ℂ _ ⟨S.vac, countEntire_vac S⟩
  | k+1 =>
    let B := clusterBinaryLinear S ħ
    let rest := clusterMultilinear S ħ k
    let head : clusterEntireSpace S →ₗ[ℂ]
        MultilinearMap ℂ (fun _ : Fin k => clusterEntireSpace S) (clusterEntireSpace S) :=
      { toFun := fun a => (B a).compMultilinearMap rest
        map_add' := by
          intro a b
          apply MultilinearMap.ext
          intro m
          simp [map_add]
        map_smul' := by intro z a; rw [map_smul, LinearMap.smul_compMultilinearMap]; rfl }
    head.uncurryLeft

private theorem clusterMultilinear_spec (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) {k : ℕ} (u : Fin k → clusterEntireSpace S) :
    BosonProduct x (List.ofFn fun i => (u i : x.H.E))
      (clusterMultilinear S c.hbar k u : x.H.E) := by
  induction k with
  | zero =>
    rw [List.ofFn_zero]
    change S.vac = x.o
    exact ho.symm
  | succ k ih =>
    rw [List.ofFn_succ]
    refine ⟨(clusterMultilinear S c.hbar k (Fin.tail u) : x.H.E), ih (Fin.tail u), ?_⟩
    rw [hF]
    exact clusterBinaryValue_spec S c.hbar (u 0) (clusterMultilinear S c.hbar k (Fin.tail u))

private def clusterMultilinearValue (S : Sectors x.H) (k : ℕ) :
    MultilinearMap ℂ (fun _ : Fin k => clusterEntireSpace S) x.H.E :=
  (clusterEntireSpace S).subtype.compMultilinearMap (clusterMultilinear S c.hbar k)

private theorem clusterMultilinearValue_eq (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) {k : ℕ} (u : Fin k → clusterEntireSpace S) :
    clusterMultilinearValue S k u = clusterProduct x (fun i => (u i : x.H.E)) :=
  bosonProduct_unique S hF (clusterMultilinear_spec S hF ho u)
    (clusterProduct_spec S hF ho (fun i => (u i).property))

private theorem clusterMultilinearValue_update_eq (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) {k : ℕ} (u : Fin k → clusterEntireSpace S) (i : Fin k)
    (z : clusterEntireSpace S) :
    clusterMultilinearValue S k (Function.update u i z) =
      clusterProduct x (Function.update (fun j => (u j : x.H.E)) i (z : x.H.E)) := by
  rw [clusterMultilinearValue_eq S hF ho]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

/-- The insertion sum is complex homogeneous in the tangent factors. -/
theorem clusterTangent_smul (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {k : ℕ} {u v : Fin k → x.H.E} (hu : ∀ i, CountEntire S (u i))
    (hv : ∀ i, CountEntire S (v i)) (z : ℂ) :
    clusterTangent x u (fun i => z • v i) = z • clusterTangent x u v := by
  let a (i : Fin k) : clusterEntireSpace S := ⟨u i, hu i⟩
  let b (i : Fin k) : clusterEntireSpace S := ⟨v i, hv i⟩
  simp only [clusterTangent, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := (clusterMultilinearValue S k).map_update_smul a i z (b i)
  simpa only [clusterMultilinearValue_update_eq S hF ho, a, b, Submodule.coe_smul] using hh

private theorem clusterProduct_tendsto (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) {k : ℕ} {l : Filter ℝ} {u : ℝ → Fin k → x.H.E}
    {v : Fin k → x.H.E} (hu : ∀ s i, CountEntire S (u s i)) (hv : ∀ i, CountEntire S (v i))
    (hlim : ∀ i, Tendsto (fun s => countMass S ((2 : ℝ)^k) (u s i - v i)) l (𝓝 0)) :
    Tendsto (fun s => clusterProduct x (u s)) l (𝓝 (clusterProduct x v)) := by
  let A : ℝ := 2^k
  have hA : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  let δ (s : ℝ) := ∑ i, countMass S A (u s i - v i)
  let R₀ := ∑ i, countMass S A (v i)
  have hR₀ : 0 ≤ R₀ := Finset.sum_nonneg fun _ _ => countMass_nonneg S hA₀ _
  have hδ₀ (s : ℝ) : 0 ≤ δ s := Finset.sum_nonneg fun _ _ => countMass_nonneg S hA₀ _
  have hδ (s : ℝ) (i : Fin k) : countMass S A (u s i - v i) ≤ δ s :=
    Finset.single_le_sum (f := fun j => countMass S A (u s j - v j))
      (fun _ _ => countMass_nonneg S hA₀ _) (Finset.mem_univ i)
  have hV (i : Fin k) : countMass S A (v i) ≤ R₀ :=
    Finset.single_le_sum (fun _ _ => countMass_nonneg S hA₀ _) (Finset.mem_univ i)
  have hU (s : ℝ) (i : Fin k) : countMass S A (u s i) ≤ R₀ + δ s := calc
    _ = countMass S A ((u s i - v i) + v i) := by rw [sub_add_cancel]
    _ ≤ countMass S A (u s i - v i) + countMass S A (v i) :=
      countMass_add_le S hA (countEntire_sub S (hu s i) (hv i)) (hv i)
    _ ≤ _ := (add_le_add (hδ s i) (hV i)).trans_eq (add_comm _ _)
  have hδlim : Tendsto δ l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hlim i)
  have hBndLim : Tendsto (fun s => (k : ℝ) * δ s * (R₀ + δ s)^(k-1)) l (𝓝 0) := by
    simpa only [mul_zero, add_zero, zero_mul] using
      (hδlim.const_mul (k : ℝ)).mul ((hδlim.const_add R₀).pow (k-1))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) hBndLim)
  have hp := clusterProduct_spec S hF ho (hu s)
  have hq := clusterProduct_spec S hF ho hv
  have hpE := (bosonProduct_countEntire S hF ho (hu s) hp).1
  have hqE := (bosonProduct_countEntire S hF ho hv hq).1
  refine (norm_le_countMass S (B := 1) le_rfl (countEntire_sub S hpE hqE)).trans ?_
  exact bosonProduct_countMass_sub_le S hF ho (hu s) hv hp hq
    le_rfl (add_nonneg hR₀ (hδ₀ s)) (hδ₀ s) (by simpa only [mul_one] using hU s)
    (by simpa only [mul_one] using fun i => (hV i).trans (le_add_of_nonneg_right (hδ₀ s)))
    (by simpa only [mul_one] using hδ s)

/-- Weighted continuity and convergence of each factor's real difference
quotient imply the Hilbert-space product rule for the selected Fock product. -/
theorem hasDerivAt_clusterProduct (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {k : ℕ} {u : ℝ → Fin k → x.H.E} {v : Fin k → x.H.E} {t : ℝ}
    (hu : ∀ s i, CountEntire S (u s i)) (hv : ∀ i, CountEntire S (v i))
    (hcont : ∀ i (B : ℝ), 1 ≤ B →
      Tendsto (fun s => countMass S B (u s i - u t i)) (𝓝 t) (𝓝 0))
    (hdiff : ∀ i (B : ℝ), 1 ≤ B →
      Tendsto (fun s => countMass S B (((s-t)⁻¹ : ℝ) • (u s i - u t i) - v i))
        (𝓝[≠] t) (𝓝 0)) :
    HasDerivAt (fun s => clusterProduct x (u s)) (clusterTangent x (u t) v) t := by
  let A (s : ℝ) (i : Fin k) : clusterEntireSpace S := ⟨u s i, hu s i⟩
  let V (i : Fin k) : clusterEntireSpace S := ⟨v i, hv i⟩
  let M := clusterMultilinearValue S k
  let P (s : ℝ) (i j : Fin k) := if j < i then A s j else A t j
  let W (s : ℝ) (i : Fin k) := Function.update (P s i) i
    ((↑((s-t)⁻¹) : ℂ) • (A s i - A t i))
  -- Telescoping changes one slot at a time, so the divided increment
  -- appears in just one slot of each term.
  have hsub (s : ℝ) : M (A s) - M (A t) =
      ∑ i, M (Function.update (P s i) i (A s i - A t i)) := by
    have hh := M.map_sub_map_piecewise (A s) (A t) Finset.univ
    simp only [Finset.piecewise_univ, Finset.mem_univ, true_implies] at hh
    rw [hh]
    refine Finset.sum_congr rfl fun i _ => congrArg M (funext fun j => ?_)
    by_cases hj : j = i
    · subst j
      simp
    · simp [P, hj, Ne.symm hj]
  have hslope (s : ℝ) : slope (fun r => clusterProduct x (u r)) t s = ∑ i, M (W s i) := by
    have hM (r : ℝ) : M (A r) = clusterProduct x (u r) :=
      clusterMultilinearValue_eq S hF ho (A r)
    rw [slope, vsub_eq_sub, ← Complex.coe_smul, ← hM s, ← hM t, hsub, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (M.map_update_smul _ _ _ _).symm
  have hterm (i : Fin k) : Tendsto (fun s => M (W s i)) (𝓝[≠] t)
      (𝓝 (M (Function.update (A t) i (V i)))) := by
    simp only [M, clusterMultilinearValue_eq S hF ho]
    apply clusterProduct_tendsto S hF ho
      (fun s j => (W s i j).property) (fun j => (Function.update (A t) i (V i) j).property)
    intro j
    have hB : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
    by_cases hj : j = i
    · subst j
      simp only [W, Function.update_self]
      change Tendsto (fun s => countMass S ((2 : ℝ)^k)
        ((↑((s-t)⁻¹) : ℂ) • (u s i - u t i) - v i)) (𝓝[≠] t) (𝓝 0)
      simpa only [Complex.coe_smul] using hdiff i ((2 : ℝ)^k) hB
    · by_cases hjlt : j < i
      · simpa only [W, Function.update_of_ne hj, P, ite_eq_left hjlt, A] using
          (hcont j ((2 : ℝ)^k) hB).mono_left nhdsWithin_le_nhds
      · simp only [W, Function.update_of_ne hj, P, ite_eq_right hjlt, sub_self, countMass_zero]
        exact tendsto_const_nhds
  apply hasDerivAt_iff_tendsto_slope.mpr
  simp only [funext hslope, clusterTangent]
  simpa only [M, clusterMultilinearValue_update_eq S hF ho, A, V] using
    tendsto_finsetSum Finset.univ fun i _ => hterm i

end QG.Scalar.Scattering
