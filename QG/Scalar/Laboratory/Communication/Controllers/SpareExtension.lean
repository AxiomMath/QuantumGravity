import QG.Scalar.Laboratory.Communication.Controllers.SpareProjection

/-! Add a missing real direction together with its projected complex
quarter turn. This gives a normalized pair of opposite reflection
parities without leaving the original complex plane. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.WorkingPlane

open ScalarModel Boson
open private QG.Scalar.Laboratory.self_pair_im_zero from QG.Scalar.Laboratory.Controls.WorkingCorrection

set_option autoImplicit false

variable {ι : Type} [Fintype ι] {f g : Amp}

omit [Fintype ι] in
private theorem shift_of_skew {q p : ι → Amp}
    (hAmp : ∀ i, Amplitude (q i) ∧ Amplitude (p i))
    (hQ : ∀ i, reflection (q i) = -q i) (hP : ∀ i, reflection (p i) = p i)
    (h : ∀ i j, skew (q i) (p j) = if i = j then 1 else 0) : Shift q p := by
  have hn (i : ι) : realMate (q i) = (-1 : ℝ) • q i := by rw [neg_one_smul]; exact hQ i
  have hp (i : ι) : realMate (p i) = (1 : ℝ) • p i := by rw [one_smul]; exact hP i
  exact ⟨hAmp, fun i j => ⟨QG.Scalar.Laboratory.self_pair_im_zero (-1) (.inr rfl) (hn i) (hn j),
    QG.Scalar.Laboratory.self_pair_im_zero 1 (.inl rfl) (hp i) (hp j), h i j⟩⟩

private theorem skew_I (hf : Amplitude f) :
    skew f (Complex.I • f) = 2 * normAmp f ^ 2 := by
  rw [skew, pair_smul_right, pair_norm_sq hf, ← Complex.ofReal_pow, Complex.mul_im]
  simp only [Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]

/-- The relevant equality of one-particle representatives is a.e. -/
def represented (U : Submodule ℝ Amp) (f : Amp) : Prop := ∃ g ∈ U, f =ᵐ[volume] g

namespace Axes

variable (P : Axes ι)

private theorem append_pair (u v : Amp) (hu : Amplitude u) (hv : Amplitude v)
    (hKind : ∃ t, u ∈ species t ∧ v ∈ species t)
    (hQ : reflection u = -u) (hP : reflection v = v)
    (hU : P.orthogonal u) (hV : P.orthogonal v) (hUV : skew u v = 1) :
    ∃ Q : Axes (Option ι),
      (∀ i, Q.q (some i) = P.q i ∧ Q.p (some i) = P.p i) ∧
      Q.q none = u ∧ Q.p none = v := by
  let q := fun i : Option ι => i.elim u P.q
  let p := fun i : Option ι => i.elim v P.p
  have hn : ∀ i, reflection (q i) = -q i := by
    rintro (_ | i)
    · exact hQ
    · exact P.negative i
  have hp : ∀ i, reflection (p i) = p i := by
    rintro (_ | i)
    · exact hP
    · exact P.positive i
  have hs : Shift q p := by
    refine shift_of_skew ?_ hn hp ?_
    · rintro (_ | i)
      · exact ⟨hu, hv⟩
      · exact P.pairs.1 i
    · rintro (_ | i) (_ | j)
      · rw [ite_eq_left rfl]; exact hUV
      · rw [ite_eq_right (by simp)]; exact (hU j).2
      · rw [ite_eq_right (by simp)]
        change skew (P.q i) v = 0
        rw [skew_swap, (hV i).1, neg_zero]
      · simp only [Option.some.injEq]; exact (P.pairs.2 i j).2.2
  refine ⟨⟨q, p, hs, ?_, hn, hp⟩, fun _ => ⟨rfl, rfl⟩, rfl, rfl⟩
  rintro (_ | i)
  · exact hKind
  · exact P.kind i

private theorem residual_kind {t : Bool} (hf : f ∈ species t) : P.residual f ∈ species t :=
  (species t).sub_mem hf (P.project_kind hf)

private theorem residual_neg (hf : reflection f = -f) : reflection (P.residual f) = -P.residual f := by
  rw [residual, map_sub, hf, P.project_negative hf, neg_sub_neg, neg_sub]

private theorem residual_pos (hf : reflection f = f) : reflection (P.residual f) = P.residual f := by
  rw [residual, map_sub, hf, P.project_positive hf]

private theorem scale_orthogonal (r : ℝ) (hf : P.orthogonal f) : P.orthogonal (r • f) := by
  have zero (g : Amp) (h : skew f g = 0) : skew (r • f) g = 0 := by
    rw [skew_swap, skew_smul, skew_swap g f, h]; simp
  exact fun i => ⟨zero _ (hf i).1, zero _ (hf i).2⟩

private theorem swap_pair (h : skew f g = 1) : skew (-g) f = 1 := by
  rw [skew_swap, ← neg_one_smul ℝ g, skew_smul, h]
  norm_num

/-- Orthogonalize one homogeneous candidate in the prescribed ambient
complex span. In the dependent case its missing part is null a.e. -/
private theorem step (M : Submodule ℂ Amp) (hM : P.plane ≤ M.restrictScalars ℝ)
    (hf : Amplitude f) (hmem : f ∈ M) (hParity : reflection f = -f ∨ reflection f = f)
    (hKind : ∃ t, f ∈ species t) :
    represented P.plane f ∨
      ∃ Q : Axes (Option ι),
        (∀ i, Q.q (some i) = P.q i ∧ Q.p (some i) = P.p i) ∧
        P.plane ≤ Q.plane ∧ Q.plane ≤ M.restrictScalars ℝ ∧ f ∈ Q.plane := by
  let u := P.residual f
  have hu : Amplitude u := P.residual_valid hf
  by_cases h₀ : normAmp u = 0
  · have he : ampLp f = ampLp (P.project f) := by
      rw [← ampLp_norm hu, norm_eq_zero, show u = f - P.project f from rfl,
        ampLp_sub hf (P.project_valid _), sub_eq_zero] at h₀
      exact h₀
    exact .inl ⟨P.project f, P.project_mem f, (frameRep_ampLp hf).symm.trans
      (he.symm ▸ frameRep_ampLp (P.project_valid f))⟩
  right
  let r := (2 * normAmp u ^ 2)⁻¹
  let v := r • P.residual (Complex.I • u)
  have hI := amplitude_smul Complex.I hu
  have hv : Amplitude v := by
    dsimp only [v]
    rw [← Complex.coe_smul]
    exact amplitude_smul _ (P.residual_valid hI)
  have hU : P.orthogonal u := P.residual_orthogonal hf
  have hV : P.orthogonal v := P.scale_orthogonal r (P.residual_orthogonal hI)
  have hUV : skew u v = 1 := by
    rw [show v = r • P.residual (Complex.I • u) from rfl, skew_smul, P.skew_residual hu hU hI,
      skew_I hu]
    exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero _ h₀))
  obtain ⟨t, ht⟩ := hKind
  have hut : u ∈ species t := P.residual_kind ht
  have hvt : v ∈ species t := (species t).restrictScalars ℝ |>.smul_mem r
    (P.residual_kind ((species t).smul_mem Complex.I hut))
  have hum : u ∈ M := M.sub_mem hmem (hM (P.project_mem f))
  have hvm : v ∈ M := (M.restrictScalars ℝ).smul_mem r
    (M.sub_mem (M.smul_mem Complex.I hum) (hM (P.project_mem _)))
  have hStep : ∃ Q : Axes (Option ι),
      (∀ i, Q.q (some i) = P.q i ∧ Q.p (some i) = P.p i) ∧
      Q.q none ∈ M ∧ Q.p none ∈ M ∧ u ∈ Q.plane := by
    rcases hParity with h | h
    · have hu' : reflection u = -u := P.residual_neg h
      have hv' : reflection v = v := by
        have e : reflection (Complex.I • u) = Complex.I • u := by
          rw [reflection_I, hu', smul_neg, neg_neg]
        dsimp only [v]
        rw [map_smul, P.residual_pos e]
      obtain ⟨Q, hQ, eu, ev⟩ := P.append_pair u v hu hv ⟨t, hut, hvt⟩ hu' hv' hU hV hUV
      exact ⟨Q, hQ, eu.symm ▸ hum, ev.symm ▸ hvm, eu ▸ Q.q_mem none⟩
    · have hu' : reflection u = u := P.residual_pos h
      have hv' : reflection (-v) = -(-v) := by
        have e : reflection (Complex.I • u) = -(Complex.I • u) := by rw [reflection_I, hu']
        dsimp only [v]
        rw [map_neg, map_smul, P.residual_neg e, smul_neg]
      have hvO : P.orthogonal (-v) := by
        rw [← neg_one_smul ℝ v]
        exact P.scale_orthogonal _ hV
      obtain ⟨Q, hQ, ev, eu⟩ := P.append_pair (-v) u (amplitude_neg hv) hu
        ⟨t, (species t).neg_mem hvt, hut⟩ hv' hu' hvO hU (swap_pair hUV)
      exact ⟨Q, hQ, ev.symm ▸ M.neg_mem hvm, eu.symm ▸ hum, eu ▸ Q.p_mem none⟩
  obtain ⟨Q, hQ, hm, hn, hIn⟩ := hStep
  have le : P.plane ≤ Q.plane := by
    apply Submodule.span_le.mpr
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · rw [← (hQ i).1]; exact Q.q_mem _
    · rw [← (hQ i).2]; exact Q.p_mem _
  refine ⟨Q, hQ, le, ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ (⟨_ | i, rfl⟩ | ⟨_ | i, rfl⟩)
    · exact hm
    · rw [(hQ i).1]; exact hM (P.q_mem _)
    · exact hn
    · rw [(hQ i).2]; exact hM (P.p_mem _)
  · have h := Q.plane.add_mem hIn (le (P.project_mem f))
    rwa [show u = f - P.project f from rfl, sub_add_cancel] at h

private theorem extend_finset (M : Submodule ℂ Amp) (hM : P.plane ≤ M.restrictScalars ℝ)
    (s : Finset Amp) (hs : ∀ f ∈ s, Amplitude f ∧ f ∈ M ∧
      (reflection f = -f ∨ reflection f = f) ∧ ∃ t, f ∈ species t) :
    ∃ (κ : Type) (_ : Fintype κ) (Q : Axes κ) (e : ι ↪ κ),
      (∀ i, Q.q (e i) = P.q i ∧ Q.p (e i) = P.p i) ∧
      Q.plane ≤ M.restrictScalars ℝ ∧ ∀ f ∈ s, represented Q.plane f := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨ι, inferInstance, P, Function.Embedding.refl _, fun _ => ⟨rfl, rfl⟩, hM, by simp⟩
  | @insert f s _ ih =>
    obtain ⟨κ, inst, Q, e, hQ, hle, hRep⟩ :=
      ih (fun g hg => hs g (Finset.mem_insert_of_mem hg))
    obtain ⟨hf, hm, hp, hk⟩ := hs f (Finset.mem_insert_self _ _)
    rcases Q.step M hle hf hm hp hk with h | ⟨R, hR, hQR, hRM, hfR⟩
    · refine ⟨κ, inst, Q, e, hQ, hle, fun g hg => ?_⟩
      rcases Finset.mem_insert.mp hg with rfl | hs
      · exact h
      · exact hRep g hs
    let e' : ι ↪ Option κ := ⟨fun i => some (e i), fun _ _ h => e.injective (Option.some.inj h)⟩
    refine ⟨Option κ, inferInstance, R, e', fun i => ⟨(hR (e i)).1.trans (hQ i).1,
      (hR (e i)).2.trans (hQ i).2⟩, hRM, fun g hg => ?_⟩
    rcases Finset.mem_insert.mp hg with rfl | hs
    · exact ⟨_, hfR, .rfl⟩
    obtain ⟨u, hu, h⟩ := hRep g hs
    exact ⟨u, hQR hu, h⟩

private def renumber {κ : Type} [Fintype κ] (Q : Axes κ) (e : ι ≃ κ) : Axes ι where
  q := Q.q ∘ e
  p := Q.p ∘ e
  pairs := by
    refine ⟨fun i => Q.pairs.1 _, fun i j => ?_⟩
    simpa only [Function.comp_apply, e.injective.eq_iff] using Q.pairs.2 (e i) (e j)
  kind i := Q.kind (e i)
  negative i := Q.negative (e i)
  positive i := Q.positive (e i)

/-- Install a finite family of homogeneous directions by adjoining
spare pairs. No new directions outside M are used. -/
theorem extend (M : Submodule ℂ Amp) (hM : P.plane ≤ M.restrictScalars ℝ)
    (s : Finset Amp) (hs : ∀ f ∈ s, Amplitude f ∧ f ∈ M ∧
      (reflection f = -f ∨ reflection f = f) ∧ ∃ t, f ∈ species t) :
    ∃ m : ℕ, ∃ Q : Axes (ι ⊕ Fin m),
      (∀ i, Q.q (.inl i) = P.q i ∧ Q.p (.inl i) = P.p i) ∧
      Q.plane ≤ M.restrictScalars ℝ ∧ ∀ f ∈ s, represented Q.plane f := by
  obtain ⟨κ, inst, Q, j, hj, hm, h⟩ := P.extend_finset M hM s hs
  let m := Fintype.card (↥((range j)ᶜ : Set κ))
  let e : ι ⊕ Fin m ≃ κ := (Equiv.sumCongr (Equiv.ofInjective j j.injective)
      (Fintype.equivFin (↥((range j)ᶜ : Set κ))).symm).trans (Equiv.Set.sumCompl (range j))
  have hp : (renumber Q e).plane = Q.plane := by
    change Submodule.span ℝ (range (Q.q ∘ e) ∪ range (Q.p ∘ e)) = _
    rw [e.surjective.range_comp, e.surjective.range_comp]
    rfl
  refine ⟨m, renumber Q e, fun i => hj i, ?_⟩
  rw [hp]
  exact ⟨hm, h⟩

end Axes

end QG.Scalar.Measurements.Laboratory.WorkingPlane
