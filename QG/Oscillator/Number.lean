import QG.Oscillator.Radial
import QG.Spectral.Diagonal

/-! The occupation resolution and its maximal number domains. -/

noncomputable section

open MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Oscillator

open ScalarModel Spectral

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

/-- The number spectrum has the total occupation as its eigenvalue. -/
def number : Spectrum H :=
  basisSpectrum (occupationBasis hh U) (fun m => (level m : ℝ))

theorem number_nonnegative : (number hh U).nonnegative :=
  (basisDiagonal (occupationBasis hh U) (fun m => (level m : ℝ))).nonnegative
    (basisTotal _) (fun _ => Nat.cast_nonneg _)

theorem weight_graph (a : Occupation n → ℝ) (p : CorePoly n) :
    Graph (basisSpectrum (occupationBasis hh U) a).operator
      (core hh U p) (core hh U (weight hh U a p)) := by
  let A := (basisSpectrum (occupationBasis hh U) a).operator
  let L := (core hh U).prod ((core hh U).comp (weight hh U a))
  have h : (⊤ : Submodule ℂ (CorePoly n)) ≤ A.graph.comap L := by
    rw [← span_unitPoly hh U]
    apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    change (core hh U (unitPoly hh U m), core hh U (weight hh U a (unitPoly hh U m))) ∈ A.graph
    apply Recognition.graphMem.mp
    rw [weight_unitPoly, map_smul, ← occupationBasis_apply]
    exact (basisDiagonal (occupationBasis hh U) a).graphAt Recognition.freqMeas m
  exact Recognition.graphMem.mpr (h (Submodule.mem_top (x := p)))

theorem weight_core (a : Occupation n → ℝ) :
    ∀ v w, Graph (basisSpectrum (occupationBasis hh U) a).operator v w ↔
      (v, w) ∈ closure (Set.range fun p => (core hh U p, core hh U (weight hh U a p))) := by
  let A := (basisSpectrum (occupationBasis hh U) a).operator
  have h := (basisDiagonal (occupationBasis hh U) a).core (basisTotal _) Recognition.freqMeas
  change IsGraphCore A (Submodule.span ℂ (Set.range (occupationBasis hh U)) : Set H.E) at h
  rw [span_occupationBasis] at h
  have he : {z : H.E × H.E | z.1 ∈ (core hh U).range ∧ Graph A z.1 z.2} =
      Set.range (fun p => (core hh U p, core hh U (weight hh U a p))) := by
    ext ⟨v, w⟩
    constructor
    · rintro ⟨⟨p, rfl⟩, hgraph⟩
      exact ⟨p, Prod.ext rfl (graphUnique (weight_graph hh U a p) hgraph)⟩
    · rintro ⟨p, hp⟩
      rw [← hp]
      exact ⟨LinearMap.mem_range_self _ _, weight_graph hh U a p⟩
  intro v w
  rw [← he]
  exact h v w

private theorem radiusSq_number_weight :
    weyl hbar (radiusSq n) =
      (↑(2 * hbar) : ℂ) • weight hh U (fun m => (level m : ℝ)) +
        (↑(hbar * (n : ℝ)) : ℂ) • 1 := by
  rw [← pow_one (radiusSq n), radial_weight hh U]
  apply (polyBasis hh U).ext
  intro m
  rw [polyBasis_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    weight_unitPoly, weight_unitPoly, Module.End.one_apply, smul_smul, ← add_smul, radialEigen_one]
  congr 1
  push_cast
  ring

theorem number_hermite (f : Wave n) (hf : Hermite hbar f) (v : H.E)
    (hv : Represents U v f) :
    ∃ w, Graph (number hh U).operator v w ∧ Represents U w fun x =>
      ((∑ i : Fin n, (canonical hbar (.inl i) (canonical hbar (.inl i) f) x +
        canonical hbar (.inr i) (canonical hbar (.inr i) f) x)) -
        (hbar * (n : ℕ) : ℝ) * f x) / (2 * hbar) := by
  obtain ⟨p, rfl⟩ := hermite_iff.mp hf
  obtain rfl := (represents_iff hh U v p).mp hv
  refine ⟨_, weight_graph hh U (fun m => (level m : ℝ)) p, ?_⟩
  refine Filter.EventuallyEq.trans (core_rep hh U (weight hh U (fun m => (level m : ℝ)) p))
    (Filter.EventuallyEq.of_eq (funext fun x => ?_))
  have he := congrArg (fun A : Module.End ℂ (CorePoly n) => realize hbar (A p) x)
    (radiusSq_weyl_one (hbar := hbar) (n := n))
  simp only [LinearMap.sum_apply, LinearMap.add_apply, sq, Module.End.mul_apply, map_sum, map_add,
    Finset.sum_apply, Pi.add_apply, ← canonical_realize hh] at he
  change realize hbar (weight hh U (fun m => (level m : ℝ)) p) x = _
  rw [← he, radiusSq_number_weight hh U, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, Module.End.one_apply, map_add]
  simp only [map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
  ring

/-- Positive weights comparable to the k-th power of one plus the occupation have that domain. -/
theorem weight_domain (a : Occupation n → ℝ) (k : ℕ) {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ m, c * (1 + (level m : ℝ)) ^ k ≤ a m)
    (hu : ∀ m, a m ≤ C * (1 + (level m : ℝ)) ^ k) :
    (basisSpectrum (occupationBasis hh U) a).operator.domain = ((number hh U).power (k : ℝ)).domain := by
  ext v
  let b := occupationBasis hh U
  let l : Occupation n → ℝ := fun m => level m
  let g : ℝ → ℂ := fun e => ((1 + e)^k : ℝ)
  have hg : Measurable g := by unfold g; fun_prop
  change v ∈ ((basisResolution b a).mult Recognition.freq).domain ↔
    v ∈ ((basisResolution b l).mult fun e => ((1 + e) ^ (k : ℝ) : ℝ)).domain
  simp_rw [Real.rpow_natCast]
  rw [basisDomain b a Recognition.freqMeas v, basisDomain b l hg v]
  let r (m : Occupation n) := (1 + (level m : ℝ))^k
  have hr (m : Occupation n) : 0 ≤ r m := by unfold r; positivity
  have ha (m : Occupation n) : 0 ≤ a m := (mul_nonneg hc.le (hr m)).trans (hl m)
  change Summable (fun m => ‖(a m : ℂ) * b.repr v m‖ ^ 2) ↔
    Summable (fun m => ‖(r m : ℂ) * b.repr v m‖ ^ 2)
  simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (h.mul_left (c⁻¹ ^ 2))
    have hm : r m ≤ c⁻¹ * a m := by
      have he := mul_le_mul_of_nonneg_left (hl m) (inv_nonneg.mpr hc.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at he
    calc
      _ ≤ (c⁻¹ * a m)^2 * ‖b.repr v m‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr m) hm 2) (sq_nonneg _)
      _ = _ := by ring
  · intro h
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (h.mul_left (C ^ 2))
    calc
      _ ≤ (C * r m)^2 * ‖b.repr v m‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          ((sq_le_sq₀ (ha m) (mul_nonneg hC.le (hr m))).mpr (hu m)) (sq_nonneg _)
      _ = _ := by ring

end QG.Oscillator
