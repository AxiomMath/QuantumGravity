import QG.Scalar.Fields.Reconstruction.FourierSample
import QG.Scalar.Fields.Reconstruction.RankTests

/-! Finite Fourier choices for a compact family of classical sample functions. -/

noncomputable section
open Set

namespace QG.Scalar.Fields
open ScalarModel

variable {n : ℕ} {a : Sampling n}

/-- One finite list of Fourier polynomials works for all parameters in the compact set. -/
theorem fourier_sample_finite_menu {P : Type*} [PseudoMetricSpace P] {K : Set P}
    (hK : IsCompact K) {Q : Set (SampleSpace a)} (hQ : IsCompact Q)
    (F : P × SampleSpace a → ℝ) (hF : ContinuousOn F (K ×ˢ Q)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (select : P → PolynomialRead a) (menu : List (PolynomialRead a)),
      (∀ p, select p ∈ menu) ∧ ∀ p ∈ K, ∀ u ∈ Q, ‖FourierRead (select p) u - F (p, u)‖ ≤ ε := by
  classical
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod hQ).uniformContinuousOn_of_continuous hF) (ε / 2) hhalf
  obtain ⟨T, hTK, hT, hcover⟩ := hK.finite_cover_balls hδ
  let _ : Fintype T := hT.fintype
  have hnear (p : P) (hp : p ∈ K) : ∃ q : T, dist p q.val < δ := by
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hcover hp)
    obtain ⟨hqT, hpq⟩ := mem_iUnion.mp hq
    exact ⟨⟨q, hqT⟩, Metric.mem_ball.mp hpq⟩
  have hsection (q : T) : ContinuousOn (fun u => F (q.val, u)) Q :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hu => ⟨hTK q.property, hu⟩)
  choose R hR using fun q : T => fourier_sample_approx hQ (fun u => F (q.val, u)) (hsection q) (ε / 2) hhalf
  let select (p : P) : PolynomialRead a := if hp : p ∈ K then R (hnear p hp).choose else []
  let menu : List (PolynomialRead a) := [] :: (Finset.univ.toList.map R)
  refine ⟨select, menu, ?_, ?_⟩
  · intro p
    by_cases hp : p ∈ K
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(hnear p hp).choose,
        Finset.mem_toList.mpr (Finset.mem_univ _), by simp [select, hp]⟩)
    · simp [select, menu, hp]
  · intro p hp u hu
    let q := (hnear p hp).choose
    have hpq : dist p q.val < δ := (hnear p hp).choose_spec
    have hd : dist (p, u) (q.val, u) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hpq
    have hFdiff : ‖((F (q.val, u) : ℝ) : ℂ) - F (p, u)‖ < ε / 2 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm, dist_comm]
      exact hmod (p, u) ⟨hp, hu⟩ (q.val, u) ⟨hTK q.property, hu⟩ hd
    have hsel : select p = R q := dite_eq_left hp
    rw [hsel]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F (q.val, u) : ℂ) _).trans
      (by linarith [hR q u hu, hFdiff])

/-- A finite family of reading functions admits a single menu for all parameters and indices. -/
theorem fourier_sample_finite_family_menu {P R : Type*} [PseudoMetricSpace P] [Finite R]
    {K : Set P} (hK : IsCompact K) {Q : Set (SampleSpace a)} (hQ : IsCompact Q)
    (F : R → P × SampleSpace a → ℝ) (hF : ∀ r, ContinuousOn (F r) (K ×ˢ Q))
    {ε : ℝ} (hε : 0 < ε) : ∃ (select : P → R → PolynomialRead a) (menu : List (PolynomialRead a)),
      (∀ p r, select p r ∈ menu) ∧ ∀ p ∈ K, ∀ r u, u ∈ Q → ‖FourierRead (select p r) u - F r (p, u)‖ ≤ ε := by
  classical
  let _ := Fintype.ofFinite R
  choose select menu hmem happ using fun r => fourier_sample_finite_menu hK hQ (F r) (hF r) hε
  refine ⟨fun p r => select r p, Finset.univ.toList.flatMap menu, ?_, ?_⟩
  · intro p r
    exact List.mem_flatMap.mpr ⟨r, Finset.mem_toList.mpr (Finset.mem_univ _), hmem r p⟩
  · exact fun p hp r u hu => happ r p hp u hu

private abbrev ReadingCode := (Index × Index × (Σ l : Fin 3, Fin l.val → Index)) ⊕
  ((Σ l : Fin 2, Fin l.val → Index) ⊕ ((Index × Index × Index × Index) ⊕
    ((Index × Index) ⊕ (Index × Index))))

private def readingOfCode : ReadingCode → Reading
  | .inl (i, j, ⟨l, f⟩) => .metric i j (List.ofFn f) (by
      rw [List.length_ofFn]
      exact Nat.le_of_lt_succ l.isLt)
  | .inr (.inl ⟨l, f⟩) => .scalar (List.ofFn f) (by
      rw [List.length_ofFn]
      exact Nat.le_of_lt_succ l.isLt)
  | .inr (.inr (.inl (a, b, i, j))) => .curvature a b i j
  | .inr (.inr (.inr (.inl (i, j)))) => .einstein i j
  | .inr (.inr (.inr (.inr (i, j)))) => .matter i j

/-- All canonical reading indices form a finite type, including the permitted jet lists. -/
theorem reading_finite : Finite Reading :=
  Finite.of_surjective readingOfCode (by
    intro r
    cases r with
    | metric i j indices ho =>
      exact ⟨.inl (i, j, ⟨⟨indices.length, Nat.lt_succ_of_le ho⟩, indices.get⟩), by
        simp [readingOfCode, List.ofFn_get]⟩
    | scalar indices ho =>
      exact ⟨.inr (.inl ⟨⟨indices.length, Nat.lt_succ_of_le ho⟩, indices.get⟩), by
        simp [readingOfCode, List.ofFn_get]⟩
    | curvature a b i j => exact ⟨.inr (.inr (.inl (a, b, i, j))), rfl⟩
    | einstein i j => exact ⟨.inr (.inr (.inr (.inl (i, j)))), rfl⟩
    | matter i j => exact ⟨.inr (.inr (.inr (.inr (i, j)))), rfl⟩)

private theorem coeff_sum_nonneg (P : PolynomialRead a) : 0 ≤ (P.map fun t => ‖t.1‖).sum := by
  induction P with
  | nil => exact le_rfl
  | cons t P ih => exact add_nonneg (norm_nonneg t.1) ih

private theorem menu_coeff_bound (menu : List (PolynomialRead a)) :
    ∃ C : ℝ, 0 < C ∧ ∀ P ∈ menu, (P.map fun t => ‖t.1‖).sum ≤ C := by
  induction menu with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons P menu ih =>
    obtain ⟨C, hC, hbound⟩ := ih
    let s := (P.map fun t => ‖t.1‖).sum
    have hs : 0 ≤ s := coeff_sum_nonneg P
    refine ⟨s + C, add_pos_of_nonneg_of_pos hs hC, ?_⟩
    intro Q hQ
    rcases List.mem_cons.mp hQ with rfl | hQ
    · exact le_add_of_nonneg_right hC.le
    · exact (hbound Q hQ).trans (le_add_of_nonneg_left hs)

/-- The whole menu uses a finite list of admissible probes and a common coefficient sum bound. -/
theorem fourier_menu_probes_and_coeff_bound (menu : List (PolynomialRead a)) (c : Constants)
    {b : ℕ → Amp} (hb : XBasis b) : ∃ (probes : List Amp) (C : ℝ), 0 < C ∧
    (∀ f ∈ probes, Probe c f) ∧ ∀ P ∈ menu, (P.map fun t => ‖t.1‖).sum ≤ C ∧
      ∀ t ∈ P, ∀ j, rankTest c b (t.2 j) ∈ probes := by
  let probes := menu.flatMap fun P => P.flatMap fun t => List.ofFn fun j : Fin a.count => rankTest c b (t.2 j)
  obtain ⟨C, hC, hbound⟩ := menu_coeff_bound menu
  refine ⟨probes, C, hC, ?_, ?_⟩
  · intro f hf
    obtain ⟨P, _, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨t, _, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hf
    exact rankTest_probe c hb (t.2 j)
  · intro P hP
    refine ⟨hbound P hP, fun t ht j => List.mem_flatMap.mpr ⟨P, hP, ?_⟩⟩
    exact List.mem_flatMap.mpr ⟨t, ht, (List.mem_ofFn' _ _).mpr ⟨j, rfl⟩⟩

end QG.Scalar.Fields
