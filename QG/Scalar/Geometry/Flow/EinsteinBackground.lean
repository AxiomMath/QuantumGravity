import QG.Scalar.Geometry.Flow.EinsteinHistory

/-! Install the same flow and history differential at the selected chart
and obtain one two-sided tangent bound per good family. -/

noncomputable section
open Set
namespace QG.Scalar.Geometry.EinsteinFlow
open ScalarModel Canonical

variable {c : Constants}

/-- One length bound controls the two-sided tangent on each canonical good family. -/
theorem goodFamily_tangent_bound {C : Chart c} {e : Canonical.Evolution C}
    {S : History → ScalarModel.Tangent} {K : ℝ} (hK : 1 ≤ K)
    (h : ∀ w, Canonical.Regular e w → TangentBound (K ^ w.length) (S w))
    (D : Set History) (hD : Canonical.GoodFamily e D) :
    ∃ B ≥ 1, ∀ w ∈ D, TangentBound B (S w) := by
  have hlen : ∃ n, ∀ a ∈ D, List.length a = n := by
    rcases hD with ⟨⟨n, A, _, rfl⟩, _, _⟩ | ⟨a, _, rfl⟩
    · refine ⟨n, ?_⟩
      rintro _ ⟨p, _, rfl⟩
      exact List.length_ofFn
    · exact ⟨a.length, fun _ ha => congrArg List.length (mem_singleton_iff.mp ha)⟩
  obtain ⟨n, hn⟩ := hlen
  refine ⟨K ^ n, one_le_pow₀ hK, fun a ha => ?_⟩
  rw [← hn a ha]
  exact h a (Fields.regular_of_goodFamily e hD ha)


/-- Chart identification is supplied by the realization. The two
geometric inputs are exactly those of the evolution assembly. -/
theorem background (F : EinsteinFlow c) (x : Realized c)
    (hchart : x.Q.cutoff.chart = QG.Geometry.einsteinChart c) :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
      (TangentBuffer.Flow c F.radius d τ F.gradient.grad F.base.lift F.flow →
      (∀ y δ, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 d →
        ∀ t, |t| ≤ τ / δ → ∀ r,
          fieldEq c (metricPath c F.base.lift (F.flow y)) (scalarPath (F.flow y)) (t,r) = 0) →
      ∃ e : Canonical.Background x,
        e.flow = F.flow ∧ e.lift = F.base.lift ∧ e.small = d ∧ e.time = τ ∧
        ∃ S : History → ScalarModel.Tangent, Canonical.Linearizes e S ∧
          ∀ D, Canonical.GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h)) := by
  unfold Canonical.Background
  rw [hchart]
  obtain ⟨d, hd, hdF, τ, hτ, hτF, K, hK, h⟩ := F.linearizes
  refine ⟨d, hd, hdF, τ, hτ, hτF, ?_⟩
  intro buffer equation
  obtain ⟨e, hf, hl, hs, ht, S, hS, hb⟩ := h buffer equation
  exact ⟨e, hf, hl, hs, ht, S, hS, goodFamily_tangent_bound hK hb⟩

end QG.Scalar.Geometry.EinsteinFlow
