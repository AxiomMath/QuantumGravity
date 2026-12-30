import QG.Scalar.Scattering.Collision.Generators.AnalyticClosure
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic

/-! Essential self-adjointness from occupation bounds on energy-local cores. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A linear upper-occupation bound on an invariant core yields absolute
convergence of its exponential series in the disk `‖z‖ * C < 1`. -/
theorem summable_count_filtered_core {D : Submodule ℂ H} (A : D →ₗ[ℂ] D)
    (grade : ℕ → D → Prop) {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ n x, grade n x →
      grade (n + 1) (A x) ∧ ‖A x‖ ≤ C * ((n : ℝ) + 1) * ‖x‖)
    {N : ℕ} {x : D} (hx : grade N x) (z : ℂ) (hz : ‖z‖ * C < 1) :
    Summable fun k => ‖(z ^ k / (k.factorial : ℂ)) • ((A ^ k) x : H)‖ := by
  have hgrade (k : ℕ) : grade (N + k) ((A ^ k) x) := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ' A, Module.End.mul_apply, ← Nat.add_assoc]
      exact (hstep _ _ ih).1
  have hnorm (k : ℕ) : ‖((A ^ (k + 1)) x : H)‖ ≤
      C * ((N + k : ℕ) + 1 : ℝ) * ‖((A ^ k) x : H)‖ := by
    rw [pow_succ' A, Module.End.mul_apply]
    exact (hstep _ _ (hgrade k)).2
  exact summable_norm_count_analytic (fun k => ((A ^ k) x : H)) N hC hnorm z hz

variable [CompleteSpace H]

/-- A densely defined symmetric partial operator is essentially self-adjoint
when it restricts to invariant dense cores on closed subspaces with dense
union, each admitting its own positive analytic radius. -/
theorem isSelfAdjoint_closure_of_local_analytic_cores {ι : Type*}
    (T : H →ₗ.[ℂ] H) (hD : Dense (T.domain : Set H)) (hT : T.IsFormalAdjoint T)
    (space : ι → Submodule ℂ H) (hclosed : ∀ i, IsClosed (space i : Set H))
    (hspace : Dense (⋃ i, (space i : Set H)))
    (core : (i : ι) → Submodule ℂ (space i))
    (A : (i : ι) → core i →ₗ[ℂ] core i)
    (hcore : ∀ i, Dense (core i : Set (space i)))
    (hgraph : ∀ i (x : core i), (((x : space i) : H), ((A i x : space i) : H)) ∈ T.graph)
    (R : ι → ℝ) (hR : ∀ i, 0 < R i)
    (hseries : ∀ i (x : core i) (z : ℂ), ‖z‖ < R i →
      Summable fun k => ‖(z ^ k / (k.factorial : ℂ)) • ((A i ^ k) x : space i)‖) :
    IsSelfAdjoint T.closure := by
  apply isSelfAdjoint_closure_of_dense_imaginary_shifts T hD hT
  intro b hb
  let rangeAmbient := Set.range (fun x : T.domain => T x + b • (x : H))
  change Dense rangeAmbient
  have hlocal (i : ι) : (space i : Set H) ⊆ closure rangeAmbient := by
    let _ : CompleteSpace (space i) := (hclosed i).completeSpace_coe
    have hsym (x y : core i) :
        ⟪(A i x : space i), (y : space i)⟫_ℂ = ⟪(x : space i), (A i y : space i)⟫_ℂ := by
      obtain ⟨tx, hx, hAx⟩ := (T.mem_graph_iff).mp (hgraph i x)
      obtain ⟨ty, hy, hAy⟩ := (T.mem_graph_iff).mp (hgraph i y)
      change ⟪((A i x : space i) : H), ((y : space i) : H)⟫_ℂ =
        ⟪((x : space i) : H), ((A i y : space i) : H)⟫_ℂ
      dsimp only at hx hy hAx hAy
      rw [← hx, ← hy, ← hAx, ← hAy]
      exact hT tx ty
    let shift (x : core i) := (A i x : space i) + b • (x : space i)
    have hd : DenseRange shift :=
      dense_range_imaginary_shifts_of_analytic_core (A i) (hcore i) hsym (hR i) (hseries i) b hb
    intro x hx
    have hmem : (⟨x, hx⟩ : space i) ∈ closure (Set.range shift) := hd _
    refine closure_minimal (t := (Subtype.val : space i → H) ⁻¹' closure rangeAmbient) ?_
      (isClosed_closure.preimage continuous_subtype_val) hmem
    rintro _ ⟨y, rfl⟩
    apply subset_closure
    obtain ⟨ty, hy, hAy⟩ := (T.mem_graph_iff).mp (hgraph i y)
    exact ⟨ty, by simp only [shift, Submodule.coe_add, Submodule.coe_smul, hy, hAy]⟩
  intro x
  exact closure_minimal (Set.iUnion_subset hlocal) isClosed_closure (hspace x)

/-- On each energy subspace the count bound is uniform in occupation after
dividing by `n + 1`. Its constant may depend on the energy subspace. -/
theorem isSelfAdjoint_closure_of_local_count_bounds {ι : Type*}
    (T : H →ₗ.[ℂ] H) (hD : Dense (T.domain : Set H)) (hT : T.IsFormalAdjoint T)
    (space : ι → Submodule ℂ H) (hclosed : ∀ i, IsClosed (space i : Set H))
    (hspace : Dense (⋃ i, (space i : Set H)))
    (core : (i : ι) → Submodule ℂ (space i))
    (A : (i : ι) → core i →ₗ[ℂ] core i)
    (hcore : ∀ i, Dense (core i : Set (space i)))
    (hgraph : ∀ i (x : core i), (((x : space i) : H), ((A i x : space i) : H)) ∈ T.graph)
    (grade : (i : ι) → ℕ → core i → Prop) (hcover : ∀ i x, ∃ N, grade i N x)
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hstep : ∀ i n x, grade i n x →
      grade i (n + 1) (A i x) ∧ ‖A i x‖ ≤ C i * ((n : ℝ) + 1) * ‖x‖) :
    IsSelfAdjoint T.closure := by
  refine isSelfAdjoint_closure_of_local_analytic_cores T hD hT space hclosed hspace core A hcore hgraph
    (fun i => 1 / (C i + 1)) (fun i => by have := hC i; positivity) ?_
  intro i x z hz
  obtain ⟨N, hN⟩ := hcover i x
  have hpos : 0 < C i + 1 := by have := hC i; positivity
  have hz' := (lt_div_iff₀ hpos).mp hz
  have hmul : ‖z‖ * C i ≤ ‖z‖ * (C i + 1) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg z)
  exact summable_count_filtered_core (A i) (grade i) (hC i) (hstep i) hN z (hmul.trans_lt hz')

end QG.Scalar.Scattering
