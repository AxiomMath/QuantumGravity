import QG.Scalar.Scattering.Clustering.ClusterNormCoherent
import QG.Scalar.Scattering.Clustering.ClusterDomain
import QG.Scalar.Scattering.Clustering.ClusterCoherentDense

/-! The norm clause of clustering on the completed Fock space. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

/-- A weighted count mass at weight at least one bounds the Hilbert norm. -/
theorem norm_le_countMass {H : Hilbert} (S : Sectors H) {B : ℝ} (hB : 1 ≤ B)
    {u : H.E} (hu : CountEntire S u) : ‖u‖ ≤ countMass S B u := by
  have hNorm : Summable (fun n : ℕ => ‖orderedCount S n u‖) := by
    simpa only [one_pow, one_mul] using hu 1 le_rfl
  have hSum : HasSum (fun n => orderedCount S n u) u := wickVertexDyadic_numberSector_sum S u
  calc
    ‖u‖ = ‖∑' n, orderedCount S n u‖ := by rw [hSum.tsum_eq]
    _ ≤ ∑' n, ‖orderedCount S n u‖ := norm_tsum_le_tsum_norm hNorm
    _ = countMass S 1 u := by simp only [countMass, one_pow, one_mul]
    _ ≤ _ := countMass_mono_weight S le_rfl hB hu

variable {c : Constants} {x : Realized c} (S : Sectors x.H)

private theorem clusterNorm_exists_translated (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {k : ℕ} (u : Fin k → x.H.E) (hu : ∀ i, CountEntire S (u i)) (y : ℕ → Fin k → Four) :
    ∃ w : ℕ → x.H.E, ∀ m, BosonProduct x (List.ofFn fun i => freeTranslation x (y m i) (u i)) (w m) := by
  have h (m : ℕ) : ∃ v, BosonProduct x (List.ofFn fun i => freeTranslation x (y m i) (u i)) v := by
    obtain ⟨v, hv, _, _⟩ := exists_bosonProduct_countEntire S hF ho
      (fun i => freeTranslation x (y m i) (u i))
      (fun i => (countEntire_freeTranslation_iff S hF (y m i) (u i)).mpr (hu i))
    exact ⟨v, hv⟩
  exact Classical.skolem.mp h

private theorem clusterNorm_countMass_sub_comm {H : Hilbert} (S : Sectors H)
    (B : ℝ) (a b : H.E) : countMass S B (a-b) = countMass S B (b-a) := by
  simp only [countMass, map_sub, norm_sub_rev]

/-- For any witnesses of the canonical translated product of count-entire
inputs, the norm tends to the product of the input norms. -/
theorem tendsto_bosonProduct_norm_spacelike (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {k : ℕ} (u : Fin k → x.H.E) (hu : ∀ i, CountEntire S (u i))
    (y : ℕ → Fin k → Four)
    (hSep : ∀ i j, i ≠ j → Tendsto (fun m =>
      minkowski (y m i-y m j) (y m i-y m j)) atTop atTop)
    {w : ℕ → x.H.E}
    (hw : ∀ m, BosonProduct x (List.ofFn fun i => freeTranslation x (y m i) (u i)) (w m)) :
    Tendsto (fun m => ‖w m‖) atTop (𝓝 (∏ i, ‖u i‖)) := by
  let A : ℝ := 2^k
  have hA : 1 ≤ A := one_le_pow₀ (by norm_num)
  let R : ℝ := 1 + ∑ i, countMass S A (u i)
  have hR : 0 ≤ R := add_nonneg zero_le_one
    (Finset.sum_nonneg fun i _ => countMass_nonneg S (zero_le_one.trans hA) (u i))
  have hU (i : Fin k) : countMass S A (u i) + 1 ≤ R := by
    have h := Finset.single_le_sum (f := fun j => countMass S A (u j))
      (fun j _ => countMass_nonneg S (zero_le_one.trans hA) (u j)) (Finset.mem_univ i)
    dsimp only [R]
    linarith
  let Q : ℝ := k * R^(k-1)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let P (p : Fin k → ℝ) : ℝ := ∏ i, p i
  have hP : Continuous P := continuous_finsetProd _ fun i _ => continuous_apply i
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨η, hη, hScale⟩ := Metric.continuousAt_iff.mp
    (hP.continuousAt (x := fun i => ‖u i‖)) (ε/3) (by positivity)
  let δ := min 1 (min η (ε / (3*(1+Q))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδη : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hδQ : δ*Q < ε/3 := by
    have h : δ ≤ ε / (3*(1+Q)) := (min_le_right _ _).trans (min_le_right _ _)
    have hb := (le_div_iff₀ (by positivity : 0 < 3*(1+Q))).mp h
    nlinarith only [hb, hδ]
  choose v hvSpan hv hvNear using fun i => exists_coherentSpan_countMass_lt S (hu i) hA hδ
  obtain ⟨z, hz⟩ := clusterNorm_exists_translated S hF ho v hv y
  have hV (i : Fin k) : countMass S A (v i) ≤ R := by
    calc
      _ = countMass S A ((v i-u i) + u i) := by rw [sub_add_cancel]
      _ ≤ countMass S A (v i-u i) + countMass S A (u i) :=
        countMass_add_le S hA (countEntire_sub S (hv i) (hu i)) (hu i)
      _ ≤ R := by
        rw [clusterNorm_countMass_sub_comm]
        linarith [hU i, hvNear i]
  have hVNorm (i : Fin k) : dist ‖v i‖ ‖u i‖ < η := by
    rw [dist_comm]
    exact ((dist_norm_norm_le _ _).trans
      (norm_le_countMass S hA (countEntire_sub S (hu i) (hv i)))).trans_lt
      ((hvNear i).trans_le hδη)
  have hProd : dist (∏ i, ‖v i‖) (∏ i, ‖u i‖) < ε/3 :=
    hScale ((dist_pi_lt_iff hη).mpr hVNorm)
  have hClose (m : ℕ) : dist ‖w m‖ ‖z m‖ < ε/3 := by
    have hTu (i : Fin k) : CountEntire S (freeTranslation x (y m i) (u i)) :=
      (countEntire_freeTranslation_iff S hF _ _).mpr (hu i)
    have hTv (i : Fin k) : CountEntire S (freeTranslation x (y m i) (v i)) :=
      (countEntire_freeTranslation_iff S hF _ _).mpr (hv i)
    have hWM := (bosonProduct_countEntire S hF ho hTu (hw m)).1
    have hZM := (bosonProduct_countEntire S hF ho hTv (hz m)).1
    have hMass := bosonProduct_countMass_sub_le S hF ho hTu hTv (hw m) (hz m) (B := 1)
      le_rfl hR hδ.le
      (fun i => by simpa only [mul_one, countMass_freeTranslation S hF]
        using (le_add_of_nonneg_right zero_le_one).trans (hU i))
      (fun i => by simpa only [mul_one, countMass_freeTranslation S hF] using hV i)
      (fun i => by
        rw [← map_sub, countMass_freeTranslation S hF, mul_one]
        exact (hvNear i).le)
    calc
      dist ‖w m‖ ‖z m‖ ≤ ‖w m-z m‖ := dist_norm_norm_le _ _
      _ ≤ countMass S 1 (w m-z m) := norm_le_countMass S le_rfl (countEntire_sub S hWM hZM)
      _ ≤ k*δ*R^(k-1) := hMass
      _ = δ*Q := by dsimp [Q]; ring
      _ < ε/3 := hδQ
  have hZ := tendsto_bosonProduct_norm_coherentSpan S hF ho v hvSpan y hSep hz
  filter_upwards [Metric.tendsto_nhds.mp hZ (ε/3) (by positivity)] with m hm
  have h1 := dist_triangle ‖w m‖ ‖z m‖ (∏ i, ‖u i‖)
  have h2 := dist_triangle ‖z m‖ (∏ i, ‖v i‖) (∏ i, ‖u i‖)
  linarith [hClose m]

/-- Exponential-domain inputs admit canonical products at every separation
index and their norms satisfy the cluster limit. -/
theorem exists_bosonProduct_norm_spacelike_of_expDomain (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) {k : ℕ} (u : Fin k → x.H.E) (hu : ∀ i, ExpDomain x (u i))
    (y : ℕ → Fin k → Four)
    (hSep : ∀ i j, i ≠ j → Tendsto (fun m =>
      minkowski (y m i-y m j) (y m i-y m j)) atTop atTop) :
    ∃ w : ℕ → x.H.E,
      (∀ m, BosonProduct x (List.ofFn fun i => freeTranslation x (y m i) (u i)) (w m)) ∧
      Tendsto (fun m => ‖w m‖) atTop (𝓝 (∏ i, ‖u i‖)) := by
  have hEntire (i : Fin k) := countEntire_of_expDomain S hF (hu i)
  obtain ⟨w, hw⟩ := clusterNorm_exists_translated S hF ho u hEntire y
  exact ⟨w, hw, tendsto_bosonProduct_norm_spacelike S hF ho u hEntire y hSep hw⟩

end QG.Scalar.Scattering
