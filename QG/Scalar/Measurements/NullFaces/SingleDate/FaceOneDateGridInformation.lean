import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateDyadRemainder
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateDyadWeights

/-! Uniform finite-reference information on the actual countable dyad grid. -/

noncomputable section

open Filter
open scoped Classical ENNReal Topology

namespace QG.Scalar.Laboratory.OneDateOrdinaryGuard
open QG.ScalarModel QG.Boson QG.Witness QG.Recognition QG.Scalar.Records

private def flagPrefix (N : ℕ) : Finset (Bool × ℕ) :=
  Finset.univ ×ˢ Finset.range N

private def flags (N : ℕ) : Finset (Option (Bool × ℕ)) :=
  insert none ((flagPrefix N).map ⟨some, Option.some_injective _⟩)

private theorem sum_flags {A : Type*} [AddCommMonoid A] (N : ℕ)
    (f : Option (Bool × ℕ) → A) :
    ∑ i ∈ flags N, f i = (∑ j ∈ flagPrefix N, f (some j)) + f none := by
  rw [flags, Finset.sum_insert (by simp), Finset.sum_map, add_comm]
  rfl

private theorem sum_flagPrefix {A : Type*} [AddCommMonoid A] (N : ℕ)
    (f : Bool × ℕ → A) :
    ∑ j ∈ flagPrefix N, f j = ∑ n ∈ Finset.range N, (f (true,n) + f (false,n)) := by
  rw [flagPrefix, Finset.sum_product, Finset.sum_comm]
  simp [add_comm]

private theorem finiteReferenceInfo_le_dimensions {R E : Hilbert} [FiniteDimensional ℂ R.E]
    {n : ℕ} (Y : Split (Dits n) R E) (τ : State E) {I : ℝ≥0∞}
    (hI : Comm.quantumInfo Y τ I) :
    I ≤ ENNReal.ofReal
      (Real.log (Module.finrank ℂ (Dits n).E) + Real.log (Module.finrank ℂ R.E)) := by
  let b := productBasis Y (stdOrthonormalBasis ℂ (Dits n).E) (stdOrthonormalBasis ℂ R.E)
  let : FiniteDimensional ℂ E.E := b.toBasis.finiteDimensional_of_finite
  rw [(quantumInfo_iff_splitEntropyInformation Y τ I).mp hI]
  apply ENNReal.ofReal_le_ofReal
  unfold splitEntropyInformation
  exact (sub_le_self _ (finiteEntropy τ).2.1).trans
    (add_le_add (entropy_le_log_rank (finiteEntropy _)) (entropy_le_log_rank (finiteEntropy _)))

private theorem finiteReference_exists_remainder_scale {R E : Hilbert} {n : ℕ}
    [FiniteDimensional ℂ R.E] (Y : Split (Dits n) R E)
    {K B m : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B) (hm : 1 ≤ m) :
    ∃ s : ℝ, 1 ≤ s ∧ ∀ (τ : State E) {I : ℝ≥0∞}, Comm.quantumInfo Y τ I →
      I ≤ ENNReal.ofReal (K * oneDateComponentProfile B m false s) := by
  let L := Real.log (Module.finrank ℂ (Dits n).E) + Real.log (Module.finrank ℂ R.E)
  let a := max 1 L
  have ha : 1 ≤ a := le_max_left _ _
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  let s := a ^ (4 : ℝ)
  have hs : 1 ≤ s := Real.one_le_rpow ha (by norm_num)
  have hsa : s ^ (1/4 : ℝ) = a := by
    rw [← Real.rpow_mul ha₀, show (4 : ℝ) * (1/4) = 1 by norm_num, Real.rpow_one]
  have hProf := oneDateComponentProfile_overhead hB hm hs false
  rw [hsa] at hProf
  refine ⟨s, hs, fun τ I hI => (finiteReferenceInfo_le_dimensions Y τ hI).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  exact (le_max_right 1 L).trans (hProf.trans (le_mul_of_one_le_left (ha₀.trans hProf) hK))

variable {H : Hilbert} {hbar : ℝ} (G : OneDateOrdinaryGuard) (F : Fock H hbar)

/-- One constant for all finite extractions and finite reference heads.
The last flag is the real spectral complement and can be charged within the
same whole-mean allowance by taking a sufficiently long finite prefix. -/
theorem gridFiniteReferenceInformationBound (ratio K Kinfo : ℝ)
    (hratio : 1 ≤ ratio) (hK : 0 ≤ K) (hInfo : 1 ≤ Kinfo) :
    ∃ C ≥ 0, ∀ {R L E : Hilbert} [FiniteDimensional ℂ R.E]
      {M : Algebra H} {n : ℕ} (X : Split H R L) (Y : Split (Dits n) R E)
      (D : Channel H (Dits n)) (Λ : Channel L E),
      Accessible M D.pull →
      ProductAction X Y D.pull (identityOp R) Λ.pull →
      ∀ {ρ : State H} {ω : State L}, Reduced X.left.pull ω ρ →
      ∀ {τ : State E}, Reduced Λ.pull ω τ →
      ∀ {I : ℝ≥0∞}, Comm.quantumInfo Y τ I →
      ∀ {B m μ : ℝ}, 1 ≤ B → 1 ≤ m → 0 < μ → B ≤ ratio * m →
      MeanBound ρ (G.lowerSpectrum F) (K * m) →
      (∀ j : Bool × ℕ, 0 < dyadMass ρ (G.gridDyad F j.1 j.2) →
        ∀ (ω' : State L) (ρ' : State H) (τ' : State E) (I' : ℝ≥0∞),
        (∀ T, dyadRead ω (X.left.pull (G.gridDyad F j.1 j.2)) T =
          (dyadMass ρ (G.gridDyad F j.1 j.2) : ℂ) * ω'.read T) →
        Reduced X.left.pull ω' ρ' →
        (∀ T, dyadRead ρ (G.gridDyad F j.1 j.2) T =
          (dyadMass ρ (G.gridDyad F j.1 j.2) : ℂ) * ρ'.read T) →
        Reduced Λ.pull ω' τ' → Comm.quantumInfo Y τ' I' → Comm.referenceTest M ρ' I' →
        I' ≤ ENNReal.ofReal (Kinfo * oneDateComponentProfile B m j.1 ((2 : ℝ)^j.2))) →
      I ≤ ENNReal.ofReal (C * m ^ (65/32 : ℝ)) := by
  let budget := (1 + G.κ ^ (8/5 : ℝ)) * (1 + K)
  have hBudget : 0 ≤ budget := by
    have hκ := G.κ_pos.le
    dsimp [budget]
    positivity
  obtain ⟨W₀, hW₀, hInverse⟩ := oneDateDyadFlagWeight_normalization_with_remainder
  have hW₀' : 0 < W₀ := (by norm_num : (0:ℝ) < 2).trans_le hW₀
  obtain ⟨C, hC, hFinite⟩ := oneDateFiniteReferenceInformationBound ratio Kinfo (budget+1) W₀
    hratio (zero_le_one.trans hInfo) (by positivity) hW₀'.le
  refine ⟨C, hC, ?_⟩
  intro R L E _ M n X Y D Λ hD hprod ρ ω hρ τ hτ I hI B m μ hB hm hμ hBm hMean hComponent
  obtain ⟨tailSize, hTailSize, hTailRead⟩ :=
    finiteReference_exists_remainder_scale Y hInfo hB hm
  let tailFee := oneDateComponentCost false tailSize
  have hSmall : ∀ᶠ N in atTop, dyadMass ρ (G.gridRemainder F N) * tailFee ≤ 1 := by
    have h := (G.gridRemainder_mass_tendsto F ρ).mul_const tailFee
    rw [zero_mul] at h
    exact (h.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hN => hN.le
  obtain ⟨N,hN⟩ := hSmall.exists
  let P : Option (Bool × ℕ) → Op H := fun j =>
    j.elim (G.gridRemainder F N) (fun j => G.gridDyad F j.1 j.2)
  let good : Option (Bool × ℕ) → Bool := fun j => j.elim false Prod.fst
  let s : Option (Bool × ℕ) → ℝ := fun j => j.elim tailSize (fun j => (2 : ℝ)^j.2)
  let W : Option (Bool × ℕ) → ℝ := fun j => j.elim 1 (oneDateDyadFlagWeight B μ)
  have hs j : 1 ≤ s j := by cases j <;> simp [s, hTailSize, one_le_pow₀]
  have hW j : 0 < W j := by cases j <;> simp [W, oneDateDyadFlagWeight_pos B μ]
  have hNorm : ∑ j ∈ flags N, P j = 1 := by
    rw [sum_flags, sum_flagPrefix]
    exact G.gridPrefix_add_remainder F N
  have hRecip : (∑ j ∈ flags N, (W₀ * W j)⁻¹) ≤ 1 := by
    rw [sum_flags]
    have h₁ := hInverse (zero_lt_one.trans_le hB) hμ (flagPrefix N)
    have h₂ : W₀⁻¹ ≤ (1/2 : ℝ) := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hW₀
    simp only [W, Option.elim_some, Option.elim_none, mul_one]
    linarith only [h₁, h₂]
  have hWeights j : W j ≤ 1 + (Real.log (s j))^2 := by
    cases j with
    | none => exact le_add_of_nonneg_right (sq_nonneg _)
    | some j => exact oneDateDyadFlagWeight_le_scale B μ j
  have hGood j : good j = true → W j ≤ 1 + (Real.log (s j / oneDateCrossover B))^2 := by
    rcases j with _ | ⟨b,n⟩
    · simp [good]
    · cases b
      · simp [good]
      · exact fun _ => oneDateDyadFlagWeight_le_crossover B μ (true,n)
  have hSize : (∑ j ∈ flags N, 1 / (4 * (s j)^2)) ≤ 1 := by
    rw [sum_flags]
    have hLast : 1 / (4 * tailSize^2) ≤ (1/4 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by nlinarith only [hTailSize, sq_nonneg (tailSize-1)])
    exact add_le_add (oneDateDyadReciprocalSquares (flagPrefix N)) hLast |>.trans (by norm_num)
  let fee (j : Bool × ℕ) :=
    dyadMass ρ (G.gridDyad F j.1 j.2) * oneDateComponentCost j.1 ((2 : ℝ)^j.2)
  have hFee (j : Bool × ℕ) : 0 ≤ fee j := by
    have hs₀ : 1 ≤ (2 : ℝ)^j.2 := one_le_pow₀ (by norm_num)
    have hSlow := oneDateSlowPrice_pos hs₀
    unfold fee oneDateComponentCost
    exact mul_nonneg (tsum_nonneg fun _ => sq_nonneg _) (by split <;> positivity)
  obtain ⟨hSummable, hTotal⟩ := G.gridDyadCost_summable F ρ hm hMean
  have hPrefixFee : (∑ j ∈ flagPrefix N, fee j) ≤ budget * m :=
    (hSummable.sum_le_tsum _ (fun j _ => hFee j)).trans hTotal
  have hCost : (∑ j ∈ flags N, dyadMass ρ (P j) * oneDateComponentCost (good j) (s j)) ≤
      (budget + 1) * m := by
    rw [sum_flags]
    change (∑ j ∈ flagPrefix N, fee j) + dyadMass ρ (G.gridRemainder F N) * tailFee ≤ _
    rw [add_mul, one_mul]
    exact add_le_add hPrefixFee (hN.trans hm)
  apply hFinite X Y D Λ hD hprod hρ hτ hI (flags N) P good s W
    hB hm hBm hNorm (fun j _ => mul_pos hW₀' (hW j)) hRecip
    (fun j _ => hs j) (fun j _ => (hW j).le) (fun j _ => hWeights j)
    (fun j _ => hGood j) hSize hCost
  intro j _ hp ω' ρ' τ' I' hω' hρ' hField hτ' hI' hRef
  cases j with
  | none => exact hTailRead τ' hI'
  | some j => exact hComponent j hp ω' ρ' τ' I' hω' hρ' hField hτ' hI' hRef

end QG.Scalar.Laboratory.OneDateOrdinaryGuard
