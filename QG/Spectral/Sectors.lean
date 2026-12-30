import QG.Recognition.JointDomains
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Spectral resolutions associated with diagonal actions on Hilbert spaces. -/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Classical InnerProductSpace Topology ENNReal

namespace QG.Spectral

open ScalarModel Recognition

variable {H : Hilbert} {X : Type} [MeasurableSpace X]

private def finiteUnion (D : ℕ → Set X) (s : Finset ℕ) : Set X := ⋃ n ∈ s, D n

private theorem finiteUnion_measurable {D : ℕ → Set X} (hd : ∀ n, MeasurableSet (D n))
    (s : Finset ℕ) : MeasurableSet (finiteUnion D s) :=
  MeasurableSet.biUnion s.countable_toSet fun n _ => hd n

private def spectralOfEvents (E : Events H X) (he : E.P ∅ = 0)
    (hu : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t →
      E.P (s ∪ t) = E.P s + E.P t)
    (hl : ∀ (D : ℕ → Set X), (∀ n, MeasurableSet (D n)) →
      Pairwise (fun i j => Disjoint (D i) (D j)) → ∀ v,
      Tendsto (fun s : Finset ℕ => E.P (finiteUnion D s) v) atTop
        (𝓝 (E.P (⋃ n, D n) v))) : ScalarModel.Spectral H X := by
  have ha (D : ℕ → Set X) (hd : ∀ n, MeasurableSet (D n))
      (hj : Pairwise (fun i j => Disjoint (D i) (D j))) (v : H.E) :
      HasSum (fun n => E.P (D n) v) (E.P (⋃ n, D n) v) := by
    have hf (s : Finset ℕ) : ∑ n ∈ s, E.P (D n) = E.P (finiteUnion D s) := by
      induction s using Finset.induction_on with
      | empty => simp [finiteUnion, he]
      | @insert a s hs ih =>
        have hdisj : Disjoint (D a) (finiteUnion D s) := by
          apply Set.disjoint_left.mpr
          intro p hp hw
          obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.mp hw
          exact Set.disjoint_left.mp (hj (show a ≠ i by rintro rfl; contradiction)) hp hpi
        have hins : finiteUnion D (insert a s) = D a ∪ finiteUnion D s := by
          simp [finiteUnion]
        rw [hins, hu _ _ (hd a) (finiteUnion_measurable hd s) hdisj, Finset.sum_insert hs, ih]
    change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, E.P (D n) v) atTop _
    simp_rw [← _root_.sum_apply, hf]
    exact hl D hd hj v
  choose law hfin hm using scalarLaw E he ha
  exact PVM.spectral ⟨E, ha, law, hfin, hm⟩

/-- A total family of eigenvectors defines a spectral resolution whenever
vectors of different eigenvalues are orthogonal. -/
theorem diagonalSpectral {H : Hilbert} {X ι : Type} [MeasurableSpace X]
    (u : ι → H.E) (value : ι → X) (ht : Recognition.Total u)
    (ho : ∀ i j, value i ≠ value j → ⟪u i, u j⟫_ℂ = 0) :
    ∃ S : ScalarModel.Spectral H X, ∀ s, MeasurableSet s → ∀ i,
      S.P s (u i) = if value i ∈ s then u i else 0 := by
  have hP (s : Set X) : ∃ T : Op H, ∀ i, T (u i) = if value i ∈ s then u i else 0 := by
    apply extendProjection ht
    intro i j
    by_cases hi : value i ∈ s <;> by_cases hj : value j ∈ s
    · simp [hi, hj]
    · simp [hj]
    · have hij : value i ≠ value j := fun h => hi (h ▸ hj)
      simp [hi, hj, ho i j hij]
    · simp [hj]
  choose P hp using hP
  have hunit : P Set.univ = 1 := onTotal ht fun i => by simp [hp]
  have hsymm (s : Set X) : IsSelfAdjoint (P s) := by
    apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    apply onTotal ht
    intro j
    apply eqByTotal ht
    intro i
    rw [ContinuousLinearMap.adjoint_inner_right, hp, hp]
    by_cases hi : value i ∈ s <;> by_cases hj : value j ∈ s
    · simp [hi, hj]
    · have hij : value i ≠ value j := fun h => hj (h ▸ hi)
      simp [hi, hj, ho i j hij]
    · have hij : value i ≠ value j := fun h => hi (h ▸ hj)
      simp [hi, hj, ho i j hij]
    · simp [hi, hj]
  have hinter (s t : Set X) : P (s ∩ t) = P s * P t := by
    apply onTotal ht
    intro i
    change P (s ∩ t) (u i) = P s (P t (u i))
    rw [hp, hp]
    by_cases hs : value i ∈ s <;> by_cases hT : value i ∈ t <;> simp [hs, hT, hp]
  let E : Events H X := ⟨P, hunit, fun s _ => hsymm s, fun s t _ _ => hinter s t⟩
  have hempty : E.P ∅ = 0 := onTotal ht fun i => by simp [E, hp]
  have hunion (s t : Set X) (_ : MeasurableSet s) (_ : MeasurableSet t) (hd : Disjoint s t) :
      E.P (s ∪ t) = E.P s + E.P t := by
    apply onTotal ht
    intro i
    have hdisj (hs : value i ∈ s) (ht : value i ∈ t) : False := Set.disjoint_left.mp hd hs ht
    by_cases hs : value i ∈ s <;> by_cases hT : value i ∈ t
    · exact (hdisj hs hT).elim
    · simp [E, hp, hs, hT]
    · simp [E, hp, hs, hT]
    · simp [E, hp, hs, hT]
  refine ⟨spectralOfEvents E hempty hunion ?_, fun s _ => hp s⟩
  intro D hd _ v
  have hm := MeasurableSet.iUnion hd
  apply contractionsOnTotal ht (fun s => E.P (finiteUnion D s)) _
    (fun s => E.contract (finiteUnion_measurable hd s)) (E.contract hm)
  intro i
  apply tendsto_const_nhds.congr'
  by_cases hi : value i ∈ ⋃ n, D n
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hi
    filter_upwards [eventually_finset_mem_atTop n] with s hs
    have hmem : value i ∈ finiteUnion D s := Set.mem_iUnion₂.mpr ⟨n, hs, hn⟩
    simp [E, hp, hi, hmem]
  · apply Eventually.of_forall
    intro s
    have hmem : value i ∉ finiteUnion D s := by
      intro hs
      obtain ⟨n, _, hn⟩ := Set.mem_iUnion₂.mp hs
      exact hi (Set.mem_iUnion.mpr ⟨n, hn⟩)
    simp [E, hp, hi, hmem]

private theorem lintegral_sq_enorm_eq {A : Type} [MeasurableSpace A] {μ : Measure A}
    (f : Lp ℂ 2 μ) : (∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (Lp.aestronglyMeasurable f),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- A jointly isometric family of scalar `L²` representations defines a spectral
resolution if its joint range is invariant under the label indicators. -/
theorem sectorSpectral {ι : Type} {A : ι → Type} [∀ i, MeasurableSpace (A i)]
    (μ : ∀ i, Measure (A i)) (T : ∀ i, H.E →ₗ[ℂ] Lp ℂ 2 (μ i))
    (hT : ∀ v, HasSum (fun i => ‖T i v‖ ^ 2) (‖v‖ ^ 2))
    (q : ∀ i, A i → X) (hq : ∀ i, Measurable (q i))
    (hinv : ∀ s : Set X, MeasurableSet s → ∀ v : H.E,
      ∃ w : H.E, ∀ i, ∀ᵐ a ∂μ i, T i w a = if q i a ∈ s then T i v a else 0) :
    ∃ S : ScalarModel.Spectral H X, ∀ s : Set X, MeasurableSet s → ∀ (v : H.E) i,
      ∀ᵐ a ∂μ i, T i (S.P s v) a = if q i a ∈ s then T i v a else 0 := by
  let inLp (v : H.E) : lp (fun i => Lp ℂ 2 (μ i)) 2 :=
    ⟨fun i => T i v, memℓp_gen (by simpa using (hT v).summable)⟩
  let J : H.E →ₗᵢ[ℂ] lp (fun i => Lp ℂ 2 (μ i)) 2 :=
    { toFun := inLp
      map_add' := fun v w => lp.ext (funext fun i => map_add (T i) v w)
      map_smul' := fun c v => lp.ext (funext fun i => map_smul (T i) c v)
      norm_map' := fun v => by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        have h := lp.norm_rpow_eq_tsum (by norm_num) (inLp v)
        norm_num at h
        exact h.trans (hT v).tsum_eq }
  have hjoint {v w : H.E} (hw : ∀ i, T i v = T i w) : v = w :=
    J.injective (lp.ext (funext hw))
  have hinner (v w : H.E) : ⟪v, w⟫_ℂ = ∑' i, ⟪T i v, T i w⟫_ℂ :=
    (J.inner_map_map v w).symm.trans (lp.inner_eq_tsum (J v) (J w))
  choose cut hcut using fun (s : {s : Set X // MeasurableSet s}) v => hinv s s.property v
  let L (s : {s : Set X // MeasurableSet s}) : H.E →ₗ[ℂ] H.E :=
    { toFun := cut s
      map_add' := fun v w => by
        apply hjoint
        intro i
        rw [map_add]
        apply Lp.ext
        filter_upwards [hcut s (v + w) i, hcut s v i, hcut s w i,
          Lp.coeFn_add (T i (cut s v)) (T i (cut s w)), Lp.coeFn_add (T i v) (T i w)]
          with a ha hv hw hadd hab
        simp only [Pi.add_apply] at hadd hab
        rw [ha, hadd, hv, hw, map_add, hab]
        by_cases hm : q i a ∈ s.val <;> simp [hm]
      map_smul' := fun c v => by
        apply hjoint
        intro i
        rw [map_smul, RingHom.id_apply]
        apply Lp.ext
        filter_upwards [hcut s (c • v) i, hcut s v i,
          Lp.coeFn_smul c (T i (cut s v)), Lp.coeFn_smul c (T i v)] with a ha hv hmul hab
        simp only [Pi.smul_apply] at hmul hab
        rw [ha, hmul, hv, map_smul, hab]
        by_cases hm : q i a ∈ s.val <;> simp [hm] }
  have hsymm (s : {s : Set X // MeasurableSet s}) : (L s).IsSymmetric := by
    intro v w
    change ⟪cut s v, w⟫_ℂ = ⟪v, cut s w⟫_ℂ
    rw [hinner, hinner]
    apply tsum_congr
    intro i
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hcut s v i, hcut s w i] with a hv hw
    by_cases hm : q i a ∈ s.val <;> simp [hm, hv, hw]
  let P (s : Set X) : Op H := if hs : MeasurableSet s then ⟨L ⟨s, hs⟩, (hsymm ⟨s, hs⟩).continuous⟩ else 0
  have hp (s : Set X) (hs : MeasurableSet s) (v : H.E) (i : ι) :
      ∀ᵐ a ∂μ i, T i (P s v) a = if q i a ∈ s then T i v a else 0 := by
    rw [show P s = ⟨L ⟨s, hs⟩, (hsymm ⟨s, hs⟩).continuous⟩ from dite_eq_left hs]
    exact hcut ⟨s, hs⟩ v i
  have hunit : P Set.univ = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    apply hjoint
    intro i
    apply Lp.ext
    change ∀ᵐ a ∂μ i, T i (P Set.univ v) a = T i v a
    simpa only [Set.mem_univ, ite_true] using hp Set.univ MeasurableSet.univ v i
  have hinter (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      P (s ∩ t) = P s * P t := by
    apply ContinuousLinearMap.ext
    intro v
    change P (s ∩ t) v = P s (P t v)
    apply hjoint
    intro i
    apply Lp.ext
    filter_upwards [hp (s ∩ t) (hs.inter ht) v i, hp s hs (P t v) i, hp t ht v i]
      with a hst hsa hta
    rw [hst, hsa, hta]
    by_cases hms : q i a ∈ s <;> by_cases hmt : q i a ∈ t <;> simp [hms, hmt]
  let E : Events H X := ⟨P, hunit, fun s hs => by
    rw [show P s = ⟨L ⟨s, hs⟩, (hsymm ⟨s, hs⟩).continuous⟩ from dite_eq_left hs]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (hsymm ⟨s, hs⟩), hinter⟩
  have hempty : E.P ∅ = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    apply hjoint
    intro i
    change T i (P ∅ v) = T i 0
    rw [map_zero]
    apply Lp.ext
    filter_upwards [hp ∅ MeasurableSet.empty v i, Lp.coeFn_zero ℂ 2 (μ i)] with a ha hzero
    simp only [Set.notMem_empty, ite_false] at ha
    exact ha.trans hzero.symm
  have hunion (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
      E.P (s ∪ t) = E.P s + E.P t := by
    apply ContinuousLinearMap.ext
    intro v
    change P (s ∪ t) v = P s v + P t v
    apply hjoint
    intro i
    rw [map_add]
    apply Lp.ext
    filter_upwards [hp (s ∪ t) (hs.union ht) v i, hp s hs v i, hp t ht v i,
      Lp.coeFn_add (T i (P s v)) (T i (P t v))] with a hst hsa hta hadd
    simp only [Pi.add_apply] at hadd
    rw [hst, hadd, hsa, hta]
    by_cases hms : q i a ∈ s <;> by_cases hmt : q i a ∈ t
    · exact (Set.disjoint_left.mp hd hms hmt).elim
    · simp [hms, hmt]
    · simp [hms, hmt]
    · simp [hms, hmt]
  refine ⟨spectralOfEvents E hempty hunion ?_, hp⟩
  intro D hd hj v
  let ν : Measure X := Measure.sum fun i =>
    ((μ i).withDensity (fun a => ‖T i v a‖ₑ ^ (2 : ℝ))).map (q i)
  have hmass (s : Set X) (hs : MeasurableSet s) : ν s = ENNReal.ofReal (‖E.P s v‖ ^ 2) := by
    have hm (i : ι) : ENNReal.ofReal (‖T i (P s v)‖ ^ 2) =
        ∫⁻ a in (q i) ⁻¹' s, ‖T i v a‖ₑ ^ (2 : ℝ) ∂μ i := by
      rw [← lintegral_sq_enorm_eq, ← lintegral_indicator (hq i hs)]
      apply lintegral_congr_ae
      filter_upwards [hp s hs v i] with a ha
      by_cases hm : q i a ∈ s <;> simp [Set.indicator, Set.mem_preimage, ha, hm]
    simp only [ν, Measure.sum_apply _ hs, Measure.map_apply (hq _) hs, withDensity_apply _ (hq _ hs),
      ← hm, E]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg ‖T i (P s v)‖) (hT _).summable,
      (hT (P s v)).tsum_eq]
  have : IsFiniteMeasure ν := ⟨by rw [hmass _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  have hmReal (s : Set X) (hs : MeasurableSet s) : ν.real s = ‖E.P s v‖ ^ 2 := by
    rw [measureReal_def, hmass s hs, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hm := MeasurableSet.iUnion hd
  have hsum : HasSum (fun n => ν (D n)) (ν (⋃ n, D n)) := by
    rw [measure_iUnion hj hd]
    exact ENNReal.summable.hasSum
  have hlim : Tendsto (fun s => ν.real (finiteUnion D s)) atTop (𝓝 (ν.real (⋃ n, D n))) := by
    apply ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hsum).congr
    intro s
    rw [measureReal_def, show ν (finiteUnion D s) = ∑ n ∈ s, ν (D n) from
      measure_biUnion_finset (fun _ _ _ _ hij => hj hij) (fun n _ => hd n)]
    rfl
  rw [tendsto_iff_dist_tendsto_zero]
  have hsubset (s : Finset ℕ) : finiteUnion D s ⊆ ⋃ n, D n :=
    Set.iUnion₂_subset fun n _ => Set.subset_iUnion D n
  simp only [E.nested (finiteUnion_measurable hd _) hm (hsubset _), ← hmReal _ hm,
    ← hmReal _ (finiteUnion_measurable hd _)]
  simpa using ((tendsto_const_nhds (x := ν.real (⋃ n, D n))).sub hlim).sqrt

/-- The single-sector case for an isometric scalar `L²` representation. -/
theorem continuousSpectral {A : Type} [MeasurableSpace A] {μ : Measure A}
    (T : H.E →ₗᵢ[ℂ] Lp ℂ 2 μ) (q : A → X) (hq : Measurable q)
    (hinv : ∀ s : Set X, MeasurableSet s → ∀ v : H.E,
      ∃ w : H.E, ∀ᵐ a ∂μ, T w a = if q a ∈ s then T v a else 0) :
    ∃ S : ScalarModel.Spectral H X, ∀ s : Set X, MeasurableSet s → ∀ v : H.E,
      ∀ᵐ a ∂μ, T (S.P s v) a = if q a ∈ s then T v a else 0 := by
  obtain ⟨S, hS⟩ := sectorSpectral (ι := Unit) (A := fun _ => A) (fun _ => μ)
    (fun _ => T.toLinearMap) (fun v => by simp) (fun _ => q) (fun _ => hq) (by
      intro s hs v
      obtain ⟨w, hw⟩ := hinv s hs v
      exact ⟨w, fun _ => hw⟩)
  exact ⟨S, fun s hs v => hS s hs v ()⟩

/-- A Hilbert direct sum with a single label per sector has a resolution acting
by selecting precisely the sectors whose labels belong to the event. -/
theorem directSumSpectral {ι : Type} {G : ι → Type} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, InnerProductSpace ℂ (G i)] (U : H.E ≃ₗᵢ[ℂ] lp G 2) (value : ι → X) :
    ∃ S : ScalarModel.Spectral H X, ∀ s : Set X, MeasurableSet s → ∀ (v : H.E) i,
      U (S.P s v) i = if value i ∈ s then U v i else 0 := by
  let u (j : Sigma G) : H.E := U.symm (lp.single 2 j.1 j.2)
  have hsum (v : H.E) : HasSum (fun i => u ⟨i, U v i⟩) v := by
    simpa [u] using (lp.hasSum_single ENNReal.ofNat_ne_top (U v)).mapL
      U.symm.toLinearIsometry.toContinuousLinearMap
  have ht : Total u := by
    apply (totalSpan _).mpr
    intro v
    apply mem_closure_of_tendsto (hsum v)
    exact Eventually.of_forall fun s =>
      Submodule.sum_mem _ fun i _ =>
        Submodule.subset_span (Set.mem_range_self (f := u) (⟨i, U v i⟩ : Sigma G))
  have ho (i j : Sigma G) (hij : value i.1 ≠ value j.1) : ⟪u i, u j⟫_ℂ = 0 := by
    dsimp [u]
    rw [U.symm.inner_map_map, lp.inner_single_left, lp.single_apply_ne _ _ _ (ne_of_apply_ne _ hij),
      inner_zero_right]
  obtain ⟨S, hS⟩ := diagonalSpectral u (fun j => value j.1) ht ho
  refine ⟨S, fun s hs v i => ?_⟩
  let C := (lp.evalCLM ℂ (E := G) (p := 2) i).comp U.toLinearIsometry.toContinuousLinearMap
  have hC (w : H.E) : C w = U w i := rfl
  have hdiag : C.comp (S.P s) = if value i ∈ s then C else 0 := by
    apply onTotal ht
    intro j
    change C (S.P s (u j)) = (if value i ∈ s then C else 0) (u j)
    rw [hS s hs j]
    by_cases hij : i = j.1
    · by_cases hj : value j.1 ∈ s <;> simp [hij, hj]
    · have hz : C (u j) = 0 := by
        rw [hC]
        change U (U.symm (lp.single 2 j.1 j.2)) i = 0
        rw [U.apply_symm_apply, lp.single_apply_ne _ _ _ hij]
      by_cases hi : value i ∈ s <;> by_cases hj : value j.1 ∈ s <;> simp [hi, hj, hz]
  by_cases hi : value i ∈ s <;> simpa [hC, hi] using DFunLike.congr_fun hdiag v

end QG.Spectral
