import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateWholeMean
import QG.Spectral.Continuous

/-! The literal unrestricted good and bad one-date shell dyads, including
both aggregated first intervals, exhaust the original state strongly. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical Topology

namespace QG.Scalar.Laboratory.OneDateOrdinaryGuard

open QG.ScalarModel Recognition

private def gridBand (n : ℕ) : Set ℝ :=
  band (decide (n = 0)) 2 ((2 : ℝ) ^ n)

private theorem gridBand_succ (n : ℕ) :
    gridBand (n + 1) = Ico ((2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ (n + 2)) := by
  simp [gridBand, band, pow_succ' (2 : ℝ) (n+1)]

private theorem gridBand_zero : gridBand 0 = Iio 2 := by simp [gridBand, band]

private theorem gridBand_pairwise : Pairwise (fun i j => Disjoint (gridBand i) (gridBand j)) := by
  suffices ∀ i j, i < j → Disjoint (gridBand i) (gridBand j) by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact this i j h
    · exact (this j i h).symm
  intro i j hij
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [gridBand_succ]
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hy₁ : (2 : ℝ) ^ (j+1) ≤ x := hy.1
  cases i with
  | zero =>
    rw [gridBand_zero] at hx
    have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ j+1 by omega)
    exact (show x < (2 : ℝ) ^ 1 by simpa using hx).not_ge (hh.trans hy₁)
  | succ i =>
    rw [gridBand_succ] at hx
    have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show i+2 ≤ j+1 by omega)
    exact hx.2.not_ge (hh.trans hy₁)

private theorem mem_some_gridBand (x : ℝ) : ∃ n, x ∈ gridBand n := by
  by_cases h : x < 2
  · exact ⟨0, by rwa [gridBand_zero]⟩
  obtain ⟨n, hn, hN⟩ := exists_nat_pow_near (show 1 ≤ x by linarith) (by norm_num : (1 : ℝ) < 2)
  cases n with
  | zero =>
    exact ⟨0, by rw [gridBand_zero]; simpa using hN⟩
  | succ n =>
    exact ⟨n+1, by rw [gridBand_succ]; exact ⟨hn, hN⟩⟩

def gridEvent (G : OneDateOrdinaryGuard) (good : Bool) (n : ℕ) : Set (ℝ × ℝ) :=
  G.event good (decide (n = 0)) 2 ((2 : ℝ) ^ n)

theorem gridEvent_measurable (G : OneDateOrdinaryGuard) (good : Bool) (n : ℕ) :
    MeasurableSet (G.gridEvent good n) := G.measurable_event ..

theorem gridEvent_pairwise (G : OneDateOrdinaryGuard) :
    Pairwise (fun i j : Bool × ℕ => Disjoint (G.gridEvent i.1 i.2) (G.gridEvent j.1 j.2)) := by
  rintro ⟨i, n⟩ ⟨j, m⟩ h
  apply Set.disjoint_left.mpr
  intro x hx hy
  cases i <;> cases j
  · have hn : n ≠ m := fun hnm => h (Prod.ext rfl hnm)
    exact Set.disjoint_left.mp (gridBand_pairwise hn) hx.2 hy.2
  · exact hx.1 hy.1
  · exact hy.1 hx.1
  · have hn : n ≠ m := fun hnm => h (Prod.ext rfl hnm)
    exact Set.disjoint_left.mp (gridBand_pairwise hn) hx.2 hy.2

theorem iUnion_gridEvent (G : OneDateOrdinaryGuard) (good : Bool) :
    (⋃ n, G.gridEvent good n) = if good then G.good else G.goodᶜ := by
  ext x
  rw [mem_iUnion]
  cases good
  · change (∃ n, x ∈ G.goodᶜ ∧ x.1 ∈ gridBand n) ↔ x ∈ G.goodᶜ
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx =>
      let ⟨n, hn⟩ := mem_some_gridBand x.1
      ⟨n, hx, hn⟩⟩
  · change (∃ n, x ∈ G.good ∧ G.scale x.1 ∈ gridBand n) ↔ x ∈ G.good
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx =>
      let ⟨n, hn⟩ := mem_some_gridBand (G.scale x.1)
      ⟨n, hx, hn⟩⟩

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)

open QG.Boson QG.Witness
open private boundedAdd from QG.Spectral.Continuous

def gridDyad (G : OneDateOrdinaryGuard) (good : Bool) (n : ℕ) : Op H :=
  G.dyad F good (decide (n = 0)) 2 ((2 : ℝ) ^ n)

theorem gridDyad_hasSum (G : OneDateOrdinaryGuard) (good : Bool) (v : H.E) :
    HasSum (fun n => G.gridDyad F good n v)
      ((G.observable.spectral (faceFockSectors F)).P (if good then G.good else G.goodᶜ) v) := by
  let S := G.observable.spectral (faceFockSectors F)
  rw [← iUnion_gridEvent]
  exact S.add (G.gridEvent good) (G.gridEvent_measurable good)
    (fun i j h => @gridEvent_pairwise G (good, i) (good, j)
      (fun he => h (congrArg Prod.snd he))) v

/-- Both expanding prefixes converge on the same input vector. No
energy truncation or dephasing is used in this strong sum. -/
theorem gridDyad_partialSum_tendsto (G : OneDateOrdinaryGuard) (v : H.E) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      (G.gridDyad F true n v + G.gridDyad F false n v)) atTop (𝓝 v) := by
  let S := G.observable.spectral (faceFockSectors F)
  have hGood : MeasurableSet G.good := by
    rw [← show (⋃ n, G.gridEvent true n) = G.good from G.iUnion_gridEvent true]
    exact MeasurableSet.iUnion (G.gridEvent_measurable true)
  have hInd : ind G.good + ind G.goodᶜ = (1 : ℝ × ℝ → ℂ) := by
    funext z
    by_cases hz : z ∈ G.good <;> simp [ind, hz]
  have hCompl : S.P G.good v + S.P G.goodᶜ v = v := by
    rw [← boundedInd S hGood, ← boundedInd S hGood.compl,
      ← boundedAdd _ (indBB hGood) (indBB hGood.compl), hInd, boundedOne]
  have ht := ((G.gridDyad_hasSum F true v).add (G.gridDyad_hasSum F false v)).tendsto_sum_nat
  change Tendsto _ atTop (𝓝 (S.P G.good v + S.P G.goodᶜ v)) at ht
  rwa [hCompl] at ht


/-- The countable spectral resolution used for coherent sums on the
original joint input and any retained reference. -/
theorem gridDyad_hasSum_all (G : OneDateOrdinaryGuard) (v : H.E) :
    HasSum (fun j : Bool × ℕ => G.gridDyad F j.1 j.2 v) v := by
  let S := G.observable.spectral (faceFockSectors F)
  let e : ℕ ≃ Bool × ℕ := Classical.choice inferInstance
  have hCover : (⋃ k, G.gridEvent (e k).1 (e k).2) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases h : x ∈ G.good
    · obtain ⟨n, hn⟩ := mem_some_gridBand (G.scale x.1)
      exact ⟨e.symm (true, n), by simpa only [Equiv.apply_symm_apply] using
        (show x ∈ G.gridEvent true n from ⟨h, hn⟩)⟩
    · obtain ⟨n, hn⟩ := mem_some_gridBand x.1
      exact ⟨e.symm (false, n), by simpa only [Equiv.apply_symm_apply] using
        (show x ∈ G.gridEvent false n from ⟨h, hn⟩)⟩
  apply e.hasSum_iff.mp
  have hs := S.add (fun k => G.gridEvent (e k).1 (e k).2)
    (fun k => G.gridEvent_measurable (e k).1 (e k).2)
    (fun _ _ h => G.gridEvent_pairwise (fun he => h (e.injective he))) v
  rwa [hCover, S.unit, one_apply_eq_self] at hs

/-- The whole-mean estimate controls the infinite price sum of the
actual disjoint grid. Its summability includes the two initial bins. -/
theorem gridDyadCost_summable (G : OneDateOrdinaryGuard) (ρ : State H)
    {K m : ℝ} (hm : 1 ≤ m) (hMean : MeanBound ρ (G.lowerSpectrum F) (K * m)) :
    let fee (j : Bool × ℕ) :=
      dyadMass ρ (G.gridDyad F j.1 j.2) * oneDateComponentCost j.1 ((2 : ℝ) ^ j.2)
    Summable fee ∧ (∑' j, fee j) ≤ ((1 + G.κ ^ (8/5 : ℝ)) * (1 + K)) * m := by
  let fee (j : Bool × ℕ) :=
    dyadMass ρ (G.gridDyad F j.1 j.2) * oneDateComponentCost j.1 ((2 : ℝ) ^ j.2)
  have hScale (n : ℕ) : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hp (j : Bool × ℕ) : 0 ≤ fee j := by
    have hs : 1 ≤ (2 : ℝ) ^ j.2 := hScale j.2
    have hslow := oneDateSlowPrice_pos hs
    unfold fee oneDateComponentCost
    exact mul_nonneg (tsum_nonneg fun _ => sq_nonneg _) (by split <;> positivity)
  have hFinite (J : Finset (Bool × ℕ)) :
      (∑ j ∈ J, fee j) ≤ ((1 + G.κ ^ (8/5 : ℝ)) * (1 + K)) * m := by
    apply G.dyadCost_sum_le_of_meanBound F ρ J Prod.fst
      (fun j => decide (j.2 = 0)) (fun _ => 2) (fun j => (2 : ℝ) ^ j.2)
      (fun j _ => hScale j.2) _ (fun i _ j _ h => G.gridEvent_pairwise h) hm hMean
    intro j _ hn
    rw [of_decide_eq_true hn, pow_zero]
  have hs := summable_of_sum_le hp hFinite
  refine ⟨hs, ?_⟩
  exact le_of_tendsto_of_tendsto' hs.hasSum tendsto_const_nhds hFinite

end QG.Scalar.Laboratory.OneDateOrdinaryGuard
