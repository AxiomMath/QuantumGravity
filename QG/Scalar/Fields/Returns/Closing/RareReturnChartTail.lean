import QG.Scalar.Fields.Occupation.FockBlocks
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCount

/-! Isolate the installed chart estimate on a finite-count, soft
input and price the discarded coherent column by its exact Poisson law. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral MeasureTheory ProbabilityTheory
open scoped NNReal InnerProductSpace

variable {H : Hilbert}

private theorem number_poisson (S : Sectors H) {g : Amp} (hg : Amplitude g) :
    let rate : ℝ≥0 := ⟨(normAmp g)^2, sq_nonneg _⟩
    (ShellObservable.number.spectral S).law (S.displacement g S.vac) =
      (poissonMeasure rate).map (Nat.cast : ℕ → ℝ) := by
  have hObs : sharpBandCount (Set.univ : Set Space3) MeasurableSet.univ =
      ShellObservable.number := by
    have hvalue (n : ℕ) (k : Shell n) :
        (sharpBandCount (Set.univ : Set Space3) MeasurableSet.univ).value n k =
          ShellObservable.number.value n k := by
      simp [sharpBandCount_eq_sum, ShellObservable.number]
    cases hA : sharpBandCount (Set.univ : Set Space3) MeasurableSet.univ
    cases hB : ShellObservable.number
    simp only [hA,hB] at hvalue
    congr
    funext n k
    exact hvalue n k
  have hv (n : ℕ) : ∀ᵐ k ∂volume, ∀ σ, S.wave n S.vac k σ ≠ 0 →
      ∀ j : Fin n, k j ∉ (Set.univ : Set Space3) := by
    by_cases hn : n = 0
    · subst n
      exact ae_of_all _ fun _ _ _ j => Fin.elim0 j
    · have h := vacuum_positive (S.fock 1) hn
      filter_upwards [h] with k hk σ hσ
      exact False.elim (hσ (congrFun hk σ))
  have h := sharpReturn_bandCount_poisson S (V := Set.univ) MeasurableSet.univ hg
    (ae_of_all _ fun _ hn => (hn (Set.mem_univ _)).elim) S.vac_norm hv
  rw [hObs] at h
  exact h

private theorem coherent_vacuum_distance (S : Sectors H) {g : Amp} (hg : Amplitude g) :
    ‖S.displacement g S.vac - S.vac‖ ≤ normAmp g := by
  have h := S.displacement_expect hg
  change ⟪S.vac, S.displacement g S.vac⟫_ℂ = _ at h
  have hre : (⟪S.vac, S.displacement g S.vac⟫_ℂ).re =
      Real.exp (-(normAmp g)^2/2) := by
    rw [h, pair_norm_sq hg]
    have harg : -((normAmp g : ℝ) : ℂ)^2 / 2 =
        ((-(normAmp g)^2/2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ),
    (S.displacement g).norm_map, S.vac_norm, RCLike.re_to_complex, hre]
  change 1 ^ 2 - 2 * Real.exp (-(normAmp g)^2/2) + 1 ^ 2 ≤ (normAmp g)^2
  have hPrice := Real.add_one_le_exp (-(normAmp g)^2/2)
  linarith

private theorem coherent_cut_support (c : Constants) (S : Sectors H) {g : Amp}
    (hg : Amplitude g) {r : ℝ} (hr : 0 ≤ r) (hgr : ∀ k, r < ‖k‖ → g k = 0)
    (N n : ℕ) :
    ∀ᵐ k ∂volume, ∀ σ,
      S.wave n (particleCut S N (S.displacement g S.vac - S.vac)) k σ ≠ 0 →
      n ≤ N ∧ (freeTotal c.hbar k).1 ≤ c.hbar * (N : ℝ) * r := by
  let u := S.displacement g S.vac
  by_cases hn : n = 0
  · subst n
    apply ae_of_all
    intro k σ _
    refine ⟨Nat.zero_le _, ?_⟩
    rw [freeTotal_time, Finset.univ_eq_empty, Finset.sum_empty]
    positivity [c.quantum]
  have hv : S.wave n S.vac =ᵐ[volume] 0 := vacuum_positive (S.fock c.hbar) hn
  have hsub : S.wave n (u - S.vac) =ᵐ[volume] S.wave n u := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ]
    filter_upwards [S.wave_add n u ((-1 : ℂ) • S.vac), S.wave_smul n (-1) S.vac, hv]
      with k ha hm hz
    rw [ha, Pi.add_apply, hm, Pi.smul_apply, hz]; simp
  have hcoh : S.wave n u =ᵐ[volume]
      Complex.exp (-pairAmp g g/2) • exponentialSector g n := by
    have h := S.displacement_vac hg
    change u = _ at h
    rw [h]
    exact (S.wave_smul n _ _).trans
      ((S.exponential hg n).mono fun _ hk => congrArg (fun v => Complex.exp (-pairAmp g g/2) • v) hk)
  filter_upwards [particleCut_wave S N n (u - S.vac), hsub, hcoh] with k hk hs hc σ hne
  change S.wave n (particleCut S N (u - S.vac)) k σ ≠ 0 at hne
  by_cases hN : n ≤ N
  · refine ⟨hN, ?_⟩
    rw [ite_eq_left hN, hs, hc] at hk
    have hlegs (j : Fin n) : ‖k j‖ ≤ r := by
      by_contra! hh
      have hzero := hgr (k j) hh
      have hprod : (∏ i : Fin n, g (k i) (σ i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (congrFun hzero (σ j))
      apply hne
      rw [hk]
      simp [exponentialSector, hprod]
    rw [freeTotal_time]
    calc
      _ ≤ ∑ _ : Fin n, c.hbar * r :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hlegs j) c.quantum.le
      _ = c.hbar * (n : ℝ) * r := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hN) c.quantum.le) hr
  · rw [ite_eq_right hN] at hk
    exact (hne (congrFun hk σ)).elim

/-- A finite-count soft-sector bound for the actual chart implies a bound on
its coherent defect, with the exact Poisson tail and an input factor
vanishing at zero amplitude. -/
theorem rareReturn_chart_defect_of_count {c : Constants} (S : Sectors H) (U : Unitary H H)
    {g : Amp} (hg : Amplitude g) {r η : ℝ} (hr : 0 ≤ r) (hη : 0 ≤ η)
    (hgr : ∀ k, r < ‖k‖ → g k = 0) (N : ℕ)
    (hLow : ∀ w : H.E,
      (∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n w k σ ≠ 0 →
        n ≤ N ∧ (freeTotal c.hbar k).1 ≤ c.hbar * (N : ℝ) * r) →
      ‖U w - w‖ ≤ η * ‖w‖) :
    let v := S.displacement g S.vac - S.vac
    let rate : ℝ≥0 := ⟨(normAmp g)^2, sq_nonneg _⟩
    ‖U v - v‖ ≤ η * normAmp g +
      2 * Real.sqrt ((poissonMeasure rate).real (Set.Ioi N)) := by
  let v := S.displacement g S.vac - S.vac
  let A := ShellObservable.number.spectral S
  let w := particleCut S N v
  let z := A.P (Set.Ioi (N:ℝ)) (S.displacement g S.vac)
  have hv : v = w + z := by
    apply S.ext
    intro n
    by_cases hN : n ≤ N
    · have hNR : (n : ℝ) ≤ N := by exact_mod_cast hN
      filter_upwards [S.wave_add n w z, particleCut_wave S N n v,
        ShellObservable.number.spectral_event S (Set.Ioi (N:ℝ)) measurableSet_Ioi n
          (S.displacement g S.vac)] with k ha hw hz
      rw [ha, Pi.add_apply, show S.wave n w k = _ from hw, show S.wave n z k = _ from hz]
      simp [hN, ShellObservable.number, not_lt.mpr hNR]
    · have hn : n ≠ 0 := by omega
      have hNR : (N : ℝ) < n := by exact_mod_cast (Nat.lt_of_not_ge hN)
      have hv₀ : S.wave n S.vac =ᵐ[volume] 0 := vacuum_positive (S.fock 1) hn
      have hvSub : S.wave n v =ᵐ[volume] S.wave n (S.displacement g S.vac) := by
        dsimp [v]
        rw [sub_eq_add_neg, ← neg_one_smul ℂ]
        filter_upwards [S.wave_add n (S.displacement g S.vac) ((-1 : ℂ) • S.vac),
          S.wave_smul n (-1 : ℂ) S.vac, hv₀] with k ha hm hz
        rw [ha, Pi.add_apply, hm, Pi.smul_apply, hz]; simp
      filter_upwards [S.wave_add n w z, particleCut_wave S N n v, hvSub,
        ShellObservable.number.spectral_event S (Set.Ioi (N:ℝ)) measurableSet_Ioi n
          (S.displacement g S.vac)] with k ha hw hs hz
      rw [ha, Pi.add_apply, show S.wave n w k = _ from hw, show S.wave n z k = _ from hz, hs]
      simp [hN, ShellObservable.number, hNR]
  have hwBound : ‖w‖ ≤ ‖v‖ := by
    have hOp : ‖particleCut S N‖ ≤ 1 := by
      rw [particleCut, ← boundedInd A measurableSet_Iic]
      exact boundedNorm A (indBB measurableSet_Iic) zero_le_one fun t => by
        by_cases ht : t ∈ Set.Iic (N : ℝ) <;> simp [ind, ht]
    exact ((particleCut S N).le_opNorm v).trans
      (by simpa using mul_le_mul_of_nonneg_right hOp (norm_nonneg v))
  have hzBound : ‖z‖ = Real.sqrt ((poissonMeasure (⟨(normAmp g)^2, sq_nonneg _⟩ : ℝ≥0)).real
      (Set.Ioi N)) := by
    rw [← Real.sqrt_sq (norm_nonneg z)]
    congr 1
    rw [← A.mass _ _ measurableSet_Ioi, number_poisson S hg, measureReal_def,
      Measure.map_apply (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)) measurableSet_Ioi, ← measureReal_def]
    have he : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Ioi (N : ℝ) = Set.Ioi N := by
      ext n
      simp
    rw [he]
  have hwDefect := (hLow w (coherent_cut_support c S hg hr hgr N)).trans
    (mul_le_mul_of_nonneg_left (hwBound.trans (coherent_vacuum_distance S hg)) hη)
  change ‖U v - v‖ ≤ _
  rw [hv, map_add]
  calc
    _ = ‖(U w - w) + (U z - z)‖ := by congr 1; abel
    _ ≤ ‖U w - w‖ + ‖U z - z‖ := norm_add_le _ _
    _ ≤ η * normAmp g + 2 * ‖z‖ := add_le_add hwDefect
      ((norm_sub_le _ _).trans_eq (by rw [U.norm_map]; ring))
    _ = _ := by rw [hzBound]

end QG.Scalar.Fields
