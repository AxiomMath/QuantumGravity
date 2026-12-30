import QG.Scalar.Laboratory.Newton.Probes.NewtonHitLadder
import QG.Scalar.Fields.Occupation.FockBlocks

/-! Coherent action and count compatibility of the physical clipped annihilator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition Removal QG.Spectral
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private countAnnihilation_other countAnnihilationVector_norm
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical
open private one_mode_norm_sq from QG.Boson.Removal.Linear

set_option autoImplicit false

private theorem hitLower_count_sum (n : ℕ) (v : completedHilbert.E) :
    (∑ k ∈ Finset.range (n + 1), countNumberSector completedSectors k v) = newtonHitQ n v := by
  let S := completedSectors
  apply S.ext
  intro m
  have hEach (k : ℕ) : ∀ᵐ p ∂volume, S.wave m (countNumberSector S k v) p =
      if k = m then S.wave m v p else 0 := by
    simpa only [countNumberSector, ShellObservable.number, mem_singleton_iff, Nat.cast_inj, eq_comm] using
      ShellObservable.number.spectral_event S {(k : ℝ)} (measurableSet_singleton _) m v
  have hCut : S.wave m (newtonHitQ n v) =ᵐ[volume] if m ≤ n then S.wave m v else 0 :=
    particleCut_wave S n m v
  filter_upwards [wave_sum S (Finset.range (n + 1)) (fun k => countNumberSector S k v) m,
    ae_all_iff.mpr hEach, hCut] with p hsum he hc
  rw [hsum, hc]
  by_cases hm : m ≤ n <;> simp [he, hm]

/-- On coherent inputs the clipped annihilator gives the usual mode
coefficient and the total output count through `n`. -/
theorem newtonHitLower_coherent (n : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    newtonHitLower (n + 1) hf (completedSectors.expVec g) =
      pairAmp f g • newtonHitQ n (completedSectors.expVec g) := by
  rw [newtonHitLower, sum_apply]
  simp_rw [relativeEntry_wickAnnihilation_coherent completedSectors _ hf hg, ← Finset.smul_sum,
    hitLower_count_sum]

private theorem hitLower_atom_q (k n : ℕ) (v : completedHilbert.E) :
    countNumberSector completedSectors k (newtonHitQ n v) =
      if k ≤ n then countNumberSector completedSectors k v else 0 := by
  let A := ShellObservable.number.spectral completedSectors
  let I : Set ℝ := {(k : ℝ)}
  let J : Set ℝ := Iic (n : ℝ)
  change (A.P I * A.P J) v = _
  rw [← A.inter _ _ (measurableSet_singleton _) measurableSet_Iic]
  by_cases h : k ≤ n
  · have hSub : I ⊆ J := singleton_subset_iff.mpr (show (k : ℝ) ≤ n by exact_mod_cast h)
    rw [inter_eq_self_of_subset_left hSub, ite_eq_left h]
    rfl
  · have hDis : I ∩ J = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨hx, hx'⟩
      have hkn : (k : ℝ) ≤ n := (mem_singleton_iff.mp hx) ▸ hx'
      exact h (by exact_mod_cast hkn)
    rw [hDis, ite_eq_right h]
    exact (lawZero A MeasurableSet.empty v).mp measure_empty

private theorem hitLower_block_right (k n : ℕ) {K : Modes 1 → ℂ} (hK : MemLp K 2 (dm 1)) :
    relativeEntry_countAnnihilation completedSectors k hK * newtonHitQ n =
      if k < n then relativeEntry_countAnnihilation completedSectors k hK else 0 := by
  let U := relativeEntry_countAnnihilation completedSectors k hK
  apply ContinuousLinearMap.ext
  intro v
  change U (newtonHitQ n v) = (if k < n then U else 0) v
  rw [← relativeEntry_countAnnihilation_input completedSectors k hK (newtonHitQ n v), hitLower_atom_q]
  by_cases hk : k < n
  · rw [ite_eq_left hk, ite_eq_left (show 1 + k ≤ n by omega)]
    exact relativeEntry_countAnnihilation_input completedSectors k hK v
  · rw [ite_eq_right hk, ite_eq_right (show ¬1 + k ≤ n by omega), map_zero, zero_apply]

private theorem hitLower_block_left (k n : ℕ) {K : Modes 1 → ℂ} (hK : MemLp K 2 (dm 1)) :
    newtonHitQ n * relativeEntry_countAnnihilation completedSectors k hK =
      if k ≤ n then relativeEntry_countAnnihilation completedSectors k hK else 0 := by
  let S := completedSectors
  let U := relativeEntry_countAnnihilation S k hK
  apply ContinuousLinearMap.ext
  intro v
  have hApply : (if k ≤ n then U else 0) v = if k ≤ n then U v else 0 := by
    split <;> simp
  change newtonHitQ n (U v) = (if k ≤ n then U else 0) v
  rw [hApply]
  apply S.ext
  intro m
  have hCut : S.wave m (newtonHitQ n (U v)) =ᵐ[volume] if m ≤ n then S.wave m (U v) else 0 :=
    particleCut_wave S n m (U v)
  by_cases hm : m = k
  · subst m
    by_cases hk : k ≤ n
    · simpa only [hk, ite_true] using hCut
    · rw [ite_eq_right hk] at hCut ⊢
      exact hCut.trans (wave_zero S k).symm
  · have hOther := countAnnihilation_other S k m hm hK v
    have hZero := wave_zero S m
    filter_upwards [hCut, hOther, hZero] with p hp hOther' hz
    change S.wave m (U v) p = 0 at hOther'
    rw [hp]
    by_cases hk : k ≤ n <;> by_cases hm' : m ≤ n <;> simp [hk, hm', hOther', hz]

/-- Cutting the input of a larger clipped annihilator gives the smaller
annihilator at exactly the cut count. -/
theorem newtonHitLower_right {n m : ℕ} (h : n ≤ m) {f : Amp} (hf : Amplitude f) :
    newtonHitLower m hf * newtonHitQ n = newtonHitLower n hf := by
  unfold newtonHitLower
  rw [Finset.sum_mul]
  simp_rw [hitLower_block_right, ← Finset.sum_filter]
  have hRange : (Finset.range m).filter (· < n) = Finset.range n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hRange]

/-- Cutting the output of a larger clipped annihilator retains input counts
through one above the cut. -/
theorem newtonHitLower_left {n m : ℕ} (h : n < m) {f : Amp} (hf : Amplitude f) :
    newtonHitQ n * newtonHitLower m hf = newtonHitLower (n + 1) hf := by
  unfold newtonHitLower
  rw [Finset.mul_sum]
  simp_rw [hitLower_block_left, ← Finset.sum_filter]
  have hRange : (Finset.range m).filter (· ≤ n) = Finset.range (n + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hRange]

theorem newtonHitLower_add (n : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    newtonHitLower n (amplitude_add hf hg) = newtonHitLower n hf + newtonHitLower n hg := by
  cases n with
  | zero => simp [newtonHitLower]
  | succ n =>
    apply onTotal completedSectors.total
    rintro ⟨u, hu⟩
    have hPair : pairAmp (f + g) u = pairAmp f u + pairAmp g u := by
      rw [← ampLp_inner (amplitude_add hf hg) hu, ampLp_add hf hg, inner_add_left,
        ampLp_inner hf hu, ampLp_inner hg hu]
    change newtonHitLower (n + 1) (amplitude_add hf hg) (completedSectors.expVec u) =
      (newtonHitLower (n + 1) hf + newtonHitLower (n + 1) hg) (completedSectors.expVec u)
    rw [add_apply, newtonHitLower_coherent n (amplitude_add hf hg) hu,
      newtonHitLower_coherent n hf hu, newtonHitLower_coherent n hg hu, hPair, add_smul]

/-- The removed mode is a covector, so multiplying it by a complex scalar
multiplies the operator by the conjugate scalar. -/
theorem newtonHitLower_smul (n : ℕ) (z : ℂ) {f : Amp} (hf : Amplitude f) :
    newtonHitLower n (amplitude_smul z hf) = conj z • newtonHitLower n hf := by
  cases n with
  | zero => simp [newtonHitLower]
  | succ n =>
    apply onTotal completedSectors.total
    rintro ⟨u, hu⟩
    have hPair : pairAmp (z • f) u = conj z * pairAmp f u := by
      rw [← ampLp_inner (amplitude_smul z hf) hu, ampLp_smul z hf, inner_smul_left, ampLp_inner hf hu]
    change newtonHitLower (n + 1) (amplitude_smul z hf) (completedSectors.expVec u) =
      (conj z • newtonHitLower (n + 1) hf) (completedSectors.expVec u)
    rw [smul_apply, newtonHitLower_coherent n (amplitude_smul z hf) hu,
      newtonHitLower_coherent n hf hu, hPair, mul_smul]

private theorem hitLower_block_norm (k : ℕ) {f : Amp} (hf : Amplitude f) :
    ‖relativeEntry_countAnnihilation completedSectors k (relativeEntry_countProbe_memLp hf 0)‖ ≤
      Real.sqrt ((k : ℝ) + 1) * normAmp f := by
  have hNorm : 0 ≤ normAmp f := Real.sqrt_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hNorm)
  intro v
  have hSq : (∫ a, ‖relativeEntry_countProbe f 0 a‖ ^ 2 ∂dm 1) = normAmp f ^ 2 := by
    rw [← one_mode_norm_sq hf]
    apply integral_congr_ae
    exact ae_of_all _ fun a => by
      simp [relativeEntry_countProbe, modeProd, cis]
  have hBound := countAnnihilationVector_norm completedSectors k (relativeEntry_countProbe_memLp hf 0) v
  rw [hSq, Real.sqrt_sq hNorm, mul_comm (normAmp f)] at hBound
  exact hBound

private theorem hitLower_norm (n : ℕ) {f : Amp} (hf : Amplitude f) :
    ‖newtonHitLower n hf‖ ≤ (∑ k ∈ Finset.range n, Real.sqrt ((k : ℝ) + 1)) * normAmp f := by
  unfold newtonHitLower
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => hitLower_block_norm k hf))

private theorem hitLower_congr (n : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (h : f = g) :
    newtonHitLower n hf = newtonHitLower n hg := by
  subst g
  rfl

/-- At fixed input count the clipped annihilator is Lipschitz in the
physical one-particle `L²` norm, with a constant depending only on `n`. -/
theorem newtonHitLower_lipschitz (n : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    dist (newtonHitLower n hf) (newtonHitLower n hg) ≤
      (∑ k ∈ Finset.range n, Real.sqrt ((k : ℝ) + 1)) * dist (ampLp f) (ampLp g) := by
  have hAdd : newtonHitLower n hf =
      newtonHitLower n (amplitude_sub hf hg) + newtonHitLower n hg :=
    (hitLower_congr n hf (amplitude_add (amplitude_sub hf hg) hg) (sub_add_cancel f g).symm).trans
      (newtonHitLower_add n (amplitude_sub hf hg) hg)
  have hDiff := (sub_eq_iff_eq_add).mpr hAdd
  rw [dist_eq_norm, hDiff, dist_eq_norm, ← ampLp_sub hf hg, ampLp_norm (amplitude_sub hf hg)]
  exact hitLower_norm n (amplitude_sub hf hg)

end QG.Scalar.Laboratory
