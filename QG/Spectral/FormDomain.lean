import QG.Spectral.Forms

/-! Identification of the form space with the full domain of the spectral
square root. J is the original inclusion, with the form inner product on
its source. No compactness is needed for the identification. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] {J : V →L[ℂ] H.E} {B : Spectrum H}

theorem formOperator_positive (hd : DenseRange J) (he : B.operator = formOperator J) :
    B.nonnegative := by
  rw [nonnegative_iff, he]
  exact fun _ _ h => formOperator_nonnegative J hd h

private theorem operatorRootNorm (hd : DenseRange J) (he : B.operator = formOperator J)
    {x y z : H.E} (hy : Graph B.operator x y) (hz : Graph B.root x z) :
    ‖z‖ = ‖J.adjoint y‖ := by
  have hb := formOperator_positive hd he
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [rootMoment hb hz, ← operatorPair hy]
  exact formOperator_re_inner J hd (he ▸ hy)

private theorem adjointRootDist (hd : DenseRange J) (he : B.operator = formOperator J)
    {x u y v z w : H.E} (hy : Graph B.operator x y) (hz : Graph B.root x z)
    (hv : Graph B.operator u v) (hw : Graph B.root u w) :
    dist z w = dist (J.adjoint y) (J.adjoint v) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact operatorRootNorm hd he (graphSub hy hv) (graphSub hz hw)

theorem formEmbeddingNorm (hi : Function.Injective J) (hd : DenseRange J)
    (he : B.operator = formOperator J) (u : V) :
    ∃ z, Graph B.root (J u) z ∧ ‖z‖ = ‖u‖ := by
  obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.mp (form_adjoint_denseRange J hi u)
  choose y hy using hx
  simp_rw [← funext hy] at hl
  have h (n : ℕ) : Graph B.operator (J (J.adjoint (y n))) (y n) := by
    rw [he, formOperator_graph_eq J hd]
  choose z hz using fun n => graphExists.mp
    (operatorToRoot (formOperator_positive hd he) (h n).choose)
  have hc : CauchySeq z := by
    rw [Metric.cauchySeq_iff']
    simpa only [fun m n => adjointRootDist hd he (h m) (hz m) (h n) (hz n)] using
      (Metric.cauchySeq_iff'.mp hl.cauchySeq)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v, graphLimit (multClosed B radMeas) ((J.continuous.tendsto _).comp hl)
    hv (Eventually.of_forall hz), ?_⟩
  exact tendsto_nhds_unique
    (hv.norm.congr fun n => operatorRootNorm hd he (h n) (hz n)) hl.norm

theorem formOperator_root_domain (hi : Function.Injective J) (hd : DenseRange J)
    (he : B.operator = formOperator J) : B.root.domain = J.range := by
  ext x
  constructor
  · intro hx
    have hg : Graph B.root x (B.root ⟨x,hx⟩) := ⟨hx, rfl⟩
    obtain ⟨u, z, h, hu, hz⟩ := (domainCore B freqMeas radMeas).approximate hg
    let w (n : ℕ) := B.operator ⟨u n, (h n).1⟩
    have hw (n) : Graph B.operator (u n) (w n) := ⟨(h n).1, rfl⟩
    have hc : CauchySeq (fun n => J.adjoint (w n)) := by
      rw [Metric.cauchySeq_iff']
      simpa only [fun m n => adjointRootDist hd he (hw m) (h m).2 (hw n) (h n).2] using
        (Metric.cauchySeq_iff'.mp hz.cauchySeq)
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
    have heq (n) : J (J.adjoint (w n)) = u n :=
      (formOperator_graph_eq J hd _ _).mp (he ▸ hw n)
    exact ⟨v, tendsto_nhds_unique (((J.continuous.tendsto _).comp hv).congr heq) hu⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨_, hz, _⟩ := formEmbeddingNorm hi hd he u
    exact hz.choose

/-- The spectral square root composed with J is an isometry in the form norm. -/
def formRootIsometry (hi : Function.Injective J) (hd : DenseRange J)
    (he : B.operator = formOperator J) : V →ₗᵢ[ℂ] H.E where
  toLinearMap := B.root.toFun.comp (J.toLinearMap.codRestrict B.root.domain fun u =>
    (formOperator_root_domain hi hd he).symm ▸ (show J u ∈ J.range from ⟨u, rfl⟩))
  norm_map' u := by
    obtain ⟨z, hz, hn⟩ := formEmbeddingNorm hi hd he u
    exact (congrArg norm (graphValue hz _)).trans hn

theorem formOperator_form (hi : Function.Injective J) (hd : DenseRange J)
    (he : B.operator = formOperator J) (u v : V) (b : ℂ) :
    B.form (J u) (J v) b ↔ ⟪u,v⟫_ℂ = b := by
  let L := formRootIsometry hi hd he
  have h (x : V) : Graph B.root (J x) (L x) := by
    refine ⟨?_, rfl⟩
    rw [formOperator_root_domain hi hd he]
    exact ⟨x, rfl⟩
  constructor
  · rintro ⟨a, a', ha, ha', rfl⟩
    rw [graphUnique ha (h u), graphUnique ha' (h v), L.inner_map_map]
  · intro hb
    exact ⟨_, _, h u, h v, (L.inner_map_map _ _).trans hb⟩

/-- A compact embedding gives a spectral realization together with its
exact form domain and pairing on the original Hilbert space. -/
theorem compactFormSpectrum (hi : Function.Injective J) (hd : DenseRange J)
    (hc : IsCompactOperator J) :
    ∃ S : Spectrum H, S.operator = formOperator J ∧ S.nonnegative ∧
      S.root.domain = J.range ∧ (∀ u v b, S.form (J u) (J v) b ↔ ⟪u,v⟫_ℂ = b) ∧
      IsCompactOperator (S.bounded (inverseShift id)) := by
  have hr := formOperator_inverseAt J hd
  have hk := formOperator_inverse_compact J hc
  obtain ⟨S, he, _⟩ := spectrumOfCompact (formOperator_selfAdjoint J hi hd) hr hk
  refine ⟨S, he, formOperator_positive hd he, formOperator_root_domain hi hd he,
    formOperator_form hi hd he, ?_⟩
  exact hr.compact (he ▸ inverseAtI S) hk

end QG.Spectral
