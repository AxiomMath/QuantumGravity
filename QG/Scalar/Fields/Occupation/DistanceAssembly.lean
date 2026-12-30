import QG.Scalar.Fields.Occupation.OutsideDistance
import QG.Scalar.Fields.Occupation.FockBlocks
import QG.Scalar.Fields.Operators.SpectralUnion

/-! Assembly of the spatial distance spectrum from the bounded pair and outside forms. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel BH Boson Recognition QG.Spectral

variable {H : Hilbert} (S : Sectors H)

private def distanceCutObservable (c : Constants) : ShellObservable ℝ where
  value n k := max (n : ℝ) (Guard.A c k)
  measurable n := measurable_const.max (measurable_guardA c n)
  perm n σ k := congrArg (max (n : ℝ)) ((roundedObservable c).perm n σ k)

private def distanceCut (c : Constants) (N : ℕ) : Op H :=
  ((distanceCutObservable c).spectral S).P (Set.Iic (N : ℝ))

private theorem distanceCut_product (c : Constants) (N : ℕ) :
    distanceCut S c N = particleCut S N * roundedCut S c N := by
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  filter_upwards [(distanceCutObservable c).spectral_event S (Set.Iic (N : ℝ))
    measurableSet_Iic n v, particleCut_wave S N n (roundedCut S c N v),
    roundedCut_wave S c N n v] with k h hC hR
  change S.wave n (distanceCut S c N v) k = S.wave n (particleCut S N (roundedCut S c N v)) k
  rw [distanceCut, h, hC]
  simp only [distanceCutObservable, Set.mem_Iic, max_le_iff, Nat.cast_le]
  by_cases hn : n ≤ N <;> simp [hn, hR]

private theorem distanceCut_star (c : Constants) (N : ℕ) :
    IsSelfAdjoint (distanceCut S c N) :=
  ((distanceCutObservable c).spectral S).symm _ measurableSet_Iic

private theorem distanceCut_mono (c : Constants) (N M : ℕ) (h : N ≤ M) :
    distanceCut S c M * distanceCut S c N = distanceCut S c N := by
  let A := (distanceCutObservable c).spectral S
  change A.P (Set.Iic (M : ℝ)) * A.P (Set.Iic (N : ℝ)) = A.P (Set.Iic (N : ℝ))
  have hi : Set.Iic (N : ℝ) ⊆ Set.Iic (M : ℝ) := Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr h)
  rw [← A.inter _ _ measurableSet_Iic measurableSet_Iic, Set.inter_eq_self_of_subset_right hi]

private theorem distanceCut_strong (c : Constants) (v : H.E) :
    Tendsto (fun N => distanceCut S c N v) atTop (𝓝 v) := by
  let A := (distanceCutObservable c).spectral S
  have ht := boundedTendsto A (l := atTop) (u := fun n : ℕ => ind (Set.Iic (n : ℝ)))
    (fun _ => indBB measurableSet_Iic) bbOne v (C := 1)
    (Eventually.of_forall fun n => ae_of_all _ fun x => by
      by_cases hx : x ∈ Set.Iic (n : ℝ) <;> simp [ind, hx])
    (ae_of_all _ fun x => tendsto_const_nhds.congr' (by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
      exact (Set.indicator_of_mem (show x ∈ Set.Iic (n : ℝ) from hn) _).symm))
  simp only [boundedInd _ measurableSet_Iic, boundedOne] at ht
  exact ht

private theorem positive_mul_projection {U P : Op H} (hU : U.IsPositive)
    (hP : IsSelfAdjoint P) (hpp : P * P = P) (hc : Commute U P) :
    (U * P).IsPositive := by
  have h := hU.conj_adjoint P
  change (P * (U * P.adjoint)).IsPositive at h
  rwa [hP.adjoint_eq, ← mul_assoc, hc.symm.eq, mul_assoc, hpp] at h

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}

/-- Assemble a distance spectrum and propagate the commutant of the pair
blocks for projections coming from shell observables. -/
theorem distance_exists_with_commutation (b : Guard.Cut x s J) (j : ℕ) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : b.a = (roundedObservable c).spectral S)
    (T : ℕ → Op x.H) (hT : ∀ N, (T N).IsPositive)
    (hTP : ∀ N M, N ≤ M → T M * particleCut S N = T N)
    (hTC : ∀ N (B : Set ℝ), MeasurableSet B → Commute (T N) (b.a.P B))
    (hpair : ∀ N (v : x.H.E), particleCut S N v = v →
      HasSum (fun n => ∑ i, ∑ t, if i ≠ t then
        ∑' p, Guard.cellPair c j i t (S.wave n v) p else 0) (⟪v, T N v⟫_ℂ).re) :
    ∃ L : Spectrum x.H, Guard.distance b j L ∧
      ∀ {X : Type} [MeasurableSpace X] (A : ShellObservable X) {B : Set X},
        MeasurableSet B → (∀ N, Commute (T N) ((A.spectral S).P B)) →
          ∀ {f : ℝ → ℂ}, IsBoundedBorel f → Commute ((A.spectral S).P B) (L.bounded f) := by
  let C := particleCut S
  let R := roundedCut S c
  let O := outsideDistance S c j
  let K (N : ℕ) := O N * C N + T N * R N
  have hRstar (N : ℕ) : IsSelfAdjoint (R N) :=
    ((roundedObservable c).spectral S).symm _ measurableSet_Iic
  have hRmono (N M : ℕ) (h : N ≤ M) : R M * R N = R N := by
    let A := (roundedObservable c).spectral S
    change A.P (Set.Iic (M : ℝ)) * A.P (Set.Iic (N : ℝ)) = A.P (Set.Iic (N : ℝ))
    have hi : Set.Iic (N : ℝ) ⊆ Set.Iic (M : ℝ) := Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr h)
    rw [← A.inter _ _ measurableSet_Iic measurableSet_Iic, Set.inter_eq_self_of_subset_right hi]
  have hCR (N M : ℕ) : Commute (C N) (R M) :=
    shell_commute S ShellObservable.number (roundedObservable c) measurableSet_Iic measurableSet_Iic
  have hTR (N M : ℕ) : Commute (T N) (R M) := by
    rw [show R M = b.a.P (Set.Iic (M : ℝ)) by rw [ha]; rfl]
    exact hTC N _ measurableSet_Iic
  have hKpos (N : ℕ) : (K N).IsPositive :=
    (positive_mul_projection (outsideDistance_positive S c j N) (particleCut_star S N)
      (particleCut_mono S N N le_rfl)
      (outsideDistance_commute_number S c j N measurableSet_Iic)).add
    (positive_mul_projection (hT N) (hRstar N) (hRmono N N le_rfl) (hTR N N))
  have hKcons (N M : ℕ) (hNM : N ≤ M) : K M * distanceCut S c N = K N := by
    rw [distanceCut_product]
    change (O M * C M + T M * R M) * (C N * R N) = O N * C N + T N * R N
    rw [add_mul]
    congr 1
    · calc
        (O M * C M) * (C N * R N) = O M * (C N * R N) := by
          rw [mul_assoc, ← mul_assoc (C M), particleCut_mono S N M hNM]
        _ = O N * C N := by
          rw [(hCR N N).eq, ← mul_assoc, outsideDistance_consistent S c j hNM]
    · calc
        (T M * R M) * (C N * R N) = (T M * C N) * (R M * R N) :=
          (hCR N M).symm.mul_mul_mul_comm _ _
        _ = T N * R N := by rw [hTP N M hNM, hRmono N M hNM]
  have hKcomm {X : Type} [MeasurableSpace X] (A : ShellObservable X) {B : Set X}
      (hB : MeasurableSet B) (N : ℕ) (hTN : Commute (T N) ((A.spectral S).P B)) :
      Commute ((A.spectral S).P B) (K N) :=
    ((outsideDistance_commute S c j N A hB).symm.mul_right
      (shell_commute S A ShellObservable.number hB measurableSet_Iic)).add_right
      (hTN.symm.mul_right (shell_commute S A (roundedObservable c) hB measurableSet_Iic))
  obtain ⟨L, hL, hgraph, hcomm⟩ := spectralUnion (distanceCut S c) K
    (distanceCut_star S c) (distanceCut_mono S c) (distanceCut_strong S c) hKpos hKcons
  refine ⟨L, ⟨hL, ?_, ?_⟩, ?_⟩
  · intro B hB D hD
    rw [ha, ← boundedInd L hD]
    exact hcomm _ (fun N => hKcomm (roundedObservable c) hB N (ha ▸ hTC N B hB)) (indBB hD)
  · intro N v hvC hvR
    have hc : C N v = v := by rwa [hF] at hvC
    have hr : R N v = v := by rwa [ha] at hvR
    have hp : distanceCut S c N v = v := by
      rw [distanceCut_product]
      change C N (R N v) = v
      rw [hr, hc]
    refine ⟨K N v, hgraph N v hp, ?_⟩
    have hk : K N v = O N v + T N v := by
      change O N (C N v) + T N (R N v) = _
      rw [hc, hr]
    rw [hF, hk, inner_add_right, Complex.add_re]
    exact (outsideDistance_hasSum S c j N v hr).add (hpair N v hc)
  · intro X _ A B hB hTA f hf
    exact hcomm _ (fun N => hKcomm A hB N (hTA N)) hf

/-- Positive particle blocks for the pair term, compatible with particle cuts
and commuting with the rounded spectral events, determine a distance spectrum. -/
theorem distance_exists (b : Guard.Cut x s J) (j : ℕ) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : b.a = (roundedObservable c).spectral S)
    (T : ℕ → Op x.H) (hT : ∀ N, (T N).IsPositive)
    (hTP : ∀ N M, N ≤ M → T M * particleCut S N = T N)
    (hTC : ∀ N (B : Set ℝ), MeasurableSet B → Commute (T N) (b.a.P B))
    (hpair : ∀ N (v : x.H.E), particleCut S N v = v →
      HasSum (fun n => ∑ i, ∑ t, if i ≠ t then
        ∑' p, Guard.cellPair c j i t (S.wave n v) p else 0) (⟪v, T N v⟫_ℂ).re) :
    ∃ L : Spectrum x.H, Guard.distance b j L := by
  obtain ⟨L, hL, _⟩ := distance_exists_with_commutation b j S hF ha T hT hTP hTC hpair
  exact ⟨L, hL⟩

end QG.Scalar.Fields
