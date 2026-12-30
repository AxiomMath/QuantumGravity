import QG.ScalarModel.Collections
import QG.Witness.Apparatus

/-! Finite weighted channel comparisons on the full receiver and idle. -/

noncomputable section

open Filter
open scoped Classical ComplexOrder InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness

set_option autoImplicit false

variable {H K : Hilbert} {ι : Type} [Fintype ι]

private theorem stationSumWeighted {α β : Type} [Fintype α] [Fintype β]
    (w : ι → ℂ) (a : ι → α → β → ℂ) :
    (∑ j, ∑ l, ∑ i, w i * a i j l) = ∑ i, w i * (∑ j, ∑ l, a i j l) := by
  calc
    _ = ∑ j, ∑ i, ∑ l, w i * a i j l :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ l, w i * a i j l := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

/-- Form a normal channel from all the original branch weights. -/
theorem stationWeightedChannel (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h₁ : ∑ i, w i = 1) (A : ι → Channel H K) :
    ∃ C : Channel H K, ∀ X, C.pull X = ∑ i, (w i : ℂ) • (A i).pull X := by
  let C : Channel H K :=
    { pull := ∑ i, (w i : ℂ) • (A i).pull
      cp := by
        intro n T hT x
        simp only [sum_apply, smul_apply, inner_sum, inner_smul_right, stationSumWeighted]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast hw i) ((A i).cp n T hT x)
      normal := by
        intro ρ
        choose σ hσ using fun i => channelState (A i) ρ
        let v (p : ι × ℕ) := (Real.sqrt (w p.1) : ℂ) • (σ p.1).vec p.2
        have hTerm (i : ι) (n : ℕ) : ‖v (i,n)‖ ^ 2 = w i * ‖(σ i).vec n‖ ^ 2 := by
          simp only [v, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            mul_pow, Real.sq_sqrt (hw i)]
        have hRow (i : ι) : HasSum (fun n => ‖v (i,n)‖ ^ 2) (w i) := by
          simpa only [hTerm, mul_one] using ((σ i).trace_one.mul_left (w i))
        have hs : Summable (fun p => ‖v p‖ ^ 2) :=
          (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
            ⟨fun i => (hRow i).summable, Summable.of_finite⟩
        obtain ⟨z, hz, hRead⟩ := countSquares hs
        refine ⟨z, hz.summable, ?_, fun X => ?_⟩
        · rw [hz.tsum_eq, hs.tsum_prod, tsum_fintype]
          simpa only [(hRow _).tsum_eq, h₁] using (le_refl (1 : ℝ))
        · have hX := Summable.of_norm_bounded (hs.mul_left ‖X‖)
            fun p => diagonalBound (T := X) le_rfl (v p)
          rw [(hRead X).tsum_eq, hX.tsum_prod, tsum_fintype, sum_apply]
          change readFunctional ρ (∑ i, ((w i : ℂ) • (A i).pull) X) = _
          simp only [smul_apply, map_sum, map_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          change (w i : ℂ) * ρ.read ((A i).pull X) = _
          rw [hσ i X, Density.read, ← tsum_mul_left]
          apply tsum_congr
          intro n
          simp only [v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
            ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw i)]
      total := by
        simp only [sum_apply, smul_apply, Channel.total, ← Finset.sum_smul, ← Complex.ofReal_sum,
          h₁, Complex.ofReal_one, one_smul] }
  exact ⟨C, fun X => by simp only [C, sum_apply, smul_apply]⟩

private theorem stationWeightedBlock {R : Type} [Countable R] (ρ : Density (Idle H R)) (j l : R)
    (w : ι → ℂ) (F : ι → Op H) :
    block ρ j l (∑ i, w i • F i) = ∑ i, w i * block ρ j l (F i) := by
  have hUnits : unitBlock j l (∑ i, w i • F i) = ∑ i, w i • unitBlock j l (F i) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [unitBlock, ContinuousLinearMap.comp_apply, sum_apply, smul_apply, map_sum, map_smul]
  rw [← readBlock]
  change ρ.read (unitBlock j l (∑ i, w i • F i)) = _
  rw [hUnits]
  change readFunctional (H := joint H R) ρ _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, ← readBlock]
  rfl

private theorem stationWeightedApplies {R : Type} [Countable R]
    (w : ι → ℝ) (A : ι → Channel H K) (C : Channel H K)
    (hC : ∀ X, C.pull X = ∑ i, (w i : ℂ) • (A i).pull X)
    (ρ : Density (Idle H R)) (σ : Density (Idle K R)) (hσ : Applies C ρ σ)
    (τ : ι → Density (Idle K R)) (hτ : ∀ i, Applies (A i) ρ (τ i))
    (X : Op (joint K R)) :
    σ.read X = ∑ i, (w i : ℂ) * (τ i).read X := by
  have hb (j l : R) (T : Op K) :
      block σ j l T = ∑ i, (w i : ℂ) * block (τ i) j l T := by
    rw [hσ, hC, stationWeightedBlock]
    exact Finset.sum_congr rfl fun i _ => congrArg ((w i : ℂ) * ·) (hτ i j l T).symm
  refine tendsto_nhds_unique (readSections σ X) ?_
  refine (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_const_nhds.mul (readSections (τ i) X)).congr' (Eventually.of_forall fun s => ?_)
  simp only [hb, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := s)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The Bell loss is bounded by the original weighted sum of branch losses. -/
theorem stationWeightedBell (w δ : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h₁ : ∑ i, w i = 1) (Φ : ι → Pull H H) (C : Pull H H)
    (hC : ∀ X, C X = ∑ i, (w i : ℂ) • Φ i X)
    (h : ∀ i, BellError (Φ i) (δ i)) :
    BellError C (∑ i, w i * δ i) := by
  choose A hA using fun i => (h i).1
  obtain ⟨G, hG⟩ := stationWeightedChannel w hw h₁ A
  have hPull (X : Op H) : C X = G.pull X := by simp only [hC, hG, hA]
  refine ⟨⟨G, hPull⟩, ?_⟩
  intro R hR v hv
  choose B hB τ hτ hLoss using fun i => (h i).2 R v hv
  let ρ := Density.pure v hv
  have hApplied (i : ι) : Applies (A i) ρ (τ i) := by
    intro j l T
    rw [hτ i, ← hB i T, hA i T]
  obtain ⟨σ, hσ, _⟩ := extendedState G ρ
  refine ⟨G, hPull, σ, hσ, ?_⟩
  let X : Op (joint H R) := InnerProductSpace.rankOne ℂ v v
  have hRead : (σ.read X).re = ∑ i, w i * ((τ i).read X).re := by
    rw [stationWeightedApplies w A G hG ρ σ hσ τ hApplied X]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    1 - (σ.read X).re = ∑ i, w i * (1 - ((τ i).read X).re) := by
      simp only [hRead, mul_sub, mul_one, Finset.sum_sub_distrib, h₁]
    _ ≤ ∑ i, w i * δ i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hLoss i) (hw i)

/-- Restricted matrix tests retain their weighted cost on the same receiver algebra. -/
theorem stationWeightedRestricted (w δ : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h₁ : ∑ i, w i = 1) (A B : ι → Pull H K) (C D : Pull H K) (M : Algebra K)
    (hC : ∀ X, C X = ∑ i, (w i : ℂ) • A i X)
    (hD : ∀ X, D X = ∑ i, (w i : ℂ) • B i X)
    (h : ∀ i, restrictedError (A i) (B i) M (δ i)) :
    restrictedError C D M (∑ i, w i * δ i) := by
  choose P hP using fun i => (h i).1
  choose Q hQ using fun i => (h i).2.1
  obtain ⟨G, hG⟩ := stationWeightedChannel w hw h₁ P
  obtain ⟨J, hJ⟩ := stationWeightedChannel w hw h₁ Q
  refine ⟨⟨G, fun X => by simp only [hC, hG, hP]⟩,
    ⟨J, fun X => by simp only [hD, hJ, hQ]⟩, ?_⟩
  intro n ρ F hF hBound
  have hDiff (X : Op K) :
      C X - D X = ∑ i, (w i : ℂ) • (A i X - B i X) := by
    simp only [hC, hD, smul_sub, Finset.sum_sub_distrib]
  simp only [hDiff, stationWeightedBlock, stationSumWeighted]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left ((h i).2.2 n ρ F hF hBound) (hw i)

end QG.Scalar.Measurements.Stations
