import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixCovariance
import QG.Scalar.Measurements.Stations.Pulses.StationPortNorm

noncomputable section
open scoped Classical ComplexConjugate
namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Boson QG.Canonical.StationFlags
open private stationPairSum from QG.Scalar.Measurements.Stations.Pulses.StationQuadratureProjection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {Row ι : Type} {I : Row → Finset ι}


-- The dependent rows are kept separate in both synthesis and the count.
def stationPrefixSynthesis (g : ∀ i, AxisIndex ↥(I i) → Amp)
    (s : Finset Row) (a : ∀ i, AxisIndex ↥(I i) → ℝ) : Amp :=
  ∑ i ∈ s, ∑ j, a i j • g i j

def stationPrefixCoordinateNorm (s : Finset Row) (a : ∀ i, AxisIndex ↥(I i) → ℝ) : ℝ :=
  Real.sqrt (∑ i ∈ s, ∑ j, (a i j)^2)

def stationPrefixAxisCount (I : Row → Finset ι) (s : Finset Row) : ℕ :=
  ∑ i ∈ s, Fintype.card (AxisIndex ↥(I i))

def StationPrefixSynthesisBound (g : ∀ i, AxisIndex ↥(I i) → Amp)
    (s : Finset Row) (R : ℝ) : Prop :=
  ∀ a, normAmp (stationPrefixSynthesis g s a) ≤ R * stationPrefixCoordinateNorm s a

def stationPrefixResidual (g : ∀ i, AxisIndex ↥(I i) → Amp) (l : List Row) (f : Amp) : Amp :=
  l.foldr (fun i r => stationReturnedResidual (g i) r) f

variable [DecidableEq Row] in
def stationPrefixBackward (g : ∀ i, AxisIndex ↥(I i) → Amp) :
    List Row → Amp → ∀ i, AxisIndex ↥(I i) → ℝ
  | [], _ => fun _ _ => 0
  | i :: l, f => Function.update (stationPrefixBackward g l f) i
      (stationReturnedCoeff (g i) (stationPrefixResidual g l f))

variable [DecidableEq Row] in
theorem stationPrefixResidual_eq (g : ∀ i, AxisIndex ↥(I i) → Amp)
    (l : List Row) (hl : l.Nodup) (f : Amp) :
    stationPrefixResidual g l f =
      f - stationPrefixSynthesis g l.toFinset (stationPrefixBackward g l f) := by
  induction l with
  | nil => simp [stationPrefixResidual, stationPrefixSynthesis]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hi' : i ∉ l.toFinset := by simpa using hi
    rw [show stationPrefixResidual g (i :: l) f =
      stationReturnedResidual (g i) (stationPrefixResidual g l f) from rfl,
      stationReturnedResidual_eq, stationPrefixSynthesis, List.toFinset_cons, Finset.sum_insert hi']
    have hsum :
        (∑ r ∈ l.toFinset, ∑ j, stationPrefixBackward g (i :: l) f r j • g r j) =
        stationPrefixSynthesis g l.toFinset (stationPrefixBackward g l f) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hri : r ≠ i := by intro h; subst r; exact hi' hr
      simp [stationPrefixBackward, Function.update_of_ne hri]
    rw [hsum]
    simp only [stationPrefixBackward, Function.update_self]
    rw [← sub_sub, ih hl]
    abel

variable [DecidableEq Row] in
theorem stationPrefixCovariance_fold_eq (d : ℝ) (g : ∀ i, AxisIndex ↥(I i) → Amp)
    (l : List Row) (hl : l.Nodup) (C : Amp → Amp → ℝ) (f h : Amp) :
    (l.foldl (fun D i => stationPrefixCovariance d (g i) D) C) f h =
      C (stationPrefixResidual g l f) (stationPrefixResidual g l h) +
      d * ∑ i ∈ l.toFinset, ∑ j, stationPrefixBackward g l f i j * stationPrefixBackward g l h i j := by
  induction l generalizing C with
  | nil => simp [stationPrefixResidual]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hi' : i ∉ l.toFinset := by simpa using hi
    simp only [List.foldl_cons, ih hl, stationPrefixCovariance, stationPrefixResidual, List.foldr_cons,
      List.toFinset_cons, Finset.sum_insert hi', stationPrefixBackward, Function.update_self]
    have hsum :
        (∑ r ∈ l.toFinset, ∑ j, stationPrefixBackward g l f r j * stationPrefixBackward g l h r j) =
        ∑ r ∈ l.toFinset, ∑ j,
          Function.update (stationPrefixBackward g l f) i
            (stationReturnedCoeff (g i) (l.foldr (fun i r => stationReturnedResidual (g i) r) f)) r j *
          Function.update (stationPrefixBackward g l h) i
            (stationReturnedCoeff (g i) (l.foldr (fun i r => stationReturnedResidual (g i) r) h)) r j := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hri : r ≠ i := by intro h; subst r; exact hi' hr
      simp [Function.update_of_ne hri]
    rw [← hsum]
    ring

theorem stationPrefixSynthesis_valid {g : ∀ i, AxisIndex ↥(I i) → Amp}
    (hg : ∀ i j, Amplitude (g i j)) (s : Finset Row) (a : ∀ i, AxisIndex ↥(I i) → ℝ) :
    Amplitude (stationPrefixSynthesis g s a) :=
  (stationPairSum s (fun i => ∑ j, a i j • g i j)
    (fun i _ => (stationAxis_sum (g i) (hg i) (a i)).1) zero_amplitude).1

private theorem stationPrefix_pair_synthesis {g : ∀ i, AxisIndex ↥(I i) → Amp}
    (hg : ∀ i j, Amplitude (g i j)) (s : Finset Row) (a : ∀ i, AxisIndex ↥(I i) → ℝ)
    {u : Amp} (hu : Amplitude u) :
    (pairAmp u (stationPrefixSynthesis g s a)).im =
      ∑ i ∈ s, ∑ j, a i j * (pairAmp u (g i j)).im := by
  unfold stationPrefixSynthesis
  rw [(stationPairSum s (fun i => ∑ j, a i j • g i j)
    (fun i _ => (stationAxis_sum (g i) (hg i) (a i)).1) hu).2]
  simp only [stationPair_sum _ (hg _) hu, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]

theorem stationPrefixDirect_bound {g : ∀ i, AxisIndex ↥(I i) → Amp}
    (hg : ∀ i j, Amplitude (g i j)) {s : Finset Row} {R : ℝ} (hR : 0 ≤ R)
    (hS : StationPrefixSynthesisBound g s R) {f : Amp} (hf : Amplitude f) :
    stationPrefixCoordinateNorm s (fun i => stationReturnedCoeff (g i) f) ≤ 2 * R * normAmp f := by
  let a (i : Row) (j : AxisIndex ↥(I i)) := 2 * (pairAmp (g i j) f).im
  let A := ∑ i ∈ s, ∑ j, (a i j)^2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : stationPrefixCoordinateNorm s (fun i => stationReturnedCoeff (g i) f) = Real.sqrt A := by
    unfold stationPrefixCoordinateNorm A
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, stationReturnedCoeff, a,
      Bool.false_eq_true, ite_false, ite_true, neg_mul, neg_sq]
    exact Finset.sum_congr rfl fun _ _ => add_comm _ _
  have hpair : A = 2 * (pairAmp (stationPrefixSynthesis g s a) f).im := by
    rw [← pair_conj f, Complex.conj_im, stationPrefix_pair_synthesis hg s a hf]
    unfold A a
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← pair_conj f, Complex.conj_im]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hBound : A ≤ (2 * R * normAmp f) * Real.sqrt A := by
    calc
      A = 2 * (pairAmp (stationPrefixSynthesis g s a) f).im := hpair
      _ ≤ 2 * (normAmp (stationPrefixSynthesis g s a) * normAmp f) :=
        mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
            (pair_bound (stationPrefixSynthesis_valid hg s a) hf))) (by norm_num)
      _ ≤ 2 * ((R * Real.sqrt A) * normAmp f) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hS a) (Real.sqrt_nonneg _)) (by norm_num)
      _ = _ := by ring
  rw [he]
  rcases hA.eq_or_lt with hz | hp
  · rw [← hz, Real.sqrt_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hR) (Real.sqrt_nonneg _)
  · apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hp)
    rwa [Real.mul_self_sqrt hA]


private def stationPrefixAbsSum (s : Finset Row) (a : ∀ i, AxisIndex ↥(I i) → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j, |a i j|

private theorem prefixCoeff_sub {α : Type} {g : AxisIndex α → Amp}
    (hg : ∀ j, Amplitude (g j)) {f h : Amp} (hf : Amplitude f) (hh : Amplitude h)
    (j : AxisIndex α) :
    stationReturnedCoeff g (f - h) j = stationReturnedCoeff g f j - stationReturnedCoeff g h j := by
  have hp (u : Amp) (hu : Amplitude u) : pairAmp u (f - h) = pairAmp u f - pairAmp u h := by
    rw [← ampLp_inner hu (amplitude_sub hf hh), ampLp_sub hf hh, inner_sub_right,
      ampLp_inner hu hf, ampLp_inner hu hh]
  rcases j with ⟨j,_|_⟩ <;> simp [stationReturnedCoeff, hp _ (hg _), Complex.sub_im] <;> ring

private theorem stationPrefixCoeff_synthesis_le {g : ∀ i, AxisIndex ↥(I i) → Amp}
    (hg : ∀ i j, Amplitude (g i j)) (s : Finset Row) (a : ∀ i, AxisIndex ↥(I i) → ℝ)
    (i : Row) {δ : ℝ} (hOff : ∀ r ∈ s, ∀ p q, |stationSkew (g i) (g r) p q| ≤ δ)
    (j : AxisIndex ↥(I i)) :
    |stationReturnedCoeff (g i) (stationPrefixSynthesis g s a) j| ≤ δ * stationPrefixAbsSum s a := by
  have h (p : AxisIndex ↥(I i)) :
      |2 * (pairAmp (g i p) (stationPrefixSynthesis g s a)).im| ≤ δ * stationPrefixAbsSum s a := by
    rw [stationPrefix_pair_synthesis hg s a (hg i p), Finset.mul_sum, stationPrefixAbsSum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [show 2 * (a r q * (pairAmp (g i p) (g r q)).im) =
      stationSkew (g i) (g r) p q * a r q by unfold stationSkew; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (hOff r hr p q) (abs_nonneg _)
  rcases j with ⟨j,_|_⟩
  · simpa [stationReturnedCoeff, neg_mul] using h (j,true)
  · simpa [stationReturnedCoeff] using h (j,false)

variable [DecidableEq Row] in
/-- The triangular equation sees only the rows later in the list. The
right side below enlarges their absolute sum to the entire list. -/
theorem stationPrefixBackward_defect {g : ∀ i, AxisIndex ↥(I i) → Amp}
    (hg : ∀ i j, Amplitude (g i j)) (l : List Row) (hl : l.Nodup)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hOff : ∀ i ∈ l, ∀ r ∈ l, i ≠ r → ∀ p q, |stationSkew (g i) (g r) p q| ≤ δ)
    {f : Amp} (hf : Amplitude f) (i : Row) (hi : i ∈ l) (j : AxisIndex ↥(I i)) :
    |stationPrefixBackward g l f i j - stationReturnedCoeff (g i) f j| ≤
      δ * ∑ r ∈ l.toFinset, ∑ q, |stationPrefixBackward g l f r q| := by
  induction l with
  | nil => simp at hi
  | cons r l ih =>
    obtain ⟨hr, htail⟩ := List.nodup_cons.mp hl
    have ht : r ∉ l.toFinset := by simpa using hr
    let a := stationPrefixBackward g l f
    have hs : stationPrefixAbsSum l.toFinset a ≤
        ∑ i ∈ (r :: l).toFinset, ∑ q, |stationPrefixBackward g (r :: l) f i q| := by
      rw [List.toFinset_cons, Finset.sum_insert ht]
      have tail :
          (∑ i ∈ l.toFinset, ∑ q, |stationPrefixBackward g (r :: l) f i q|) =
          stationPrefixAbsSum l.toFinset a := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ r := by intro he; subst i; exact ht hi
        simp [stationPrefixBackward, Function.update_of_ne hne, a]
      rw [tail]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rcases List.mem_cons.mp hi with rfl | hi
    · have hhead : stationPrefixBackward g (i :: l) f i j =
          stationReturnedCoeff (g i) (stationPrefixResidual g l f) j := by
        simp [stationPrefixBackward]
      rw [hhead, stationPrefixResidual_eq g l htail,
        prefixCoeff_sub (hg _) hf (stationPrefixSynthesis_valid hg _ _) j,
        sub_sub_cancel_left, abs_neg]
      exact (stationPrefixCoeff_synthesis_le hg _ a i
        (fun q hq => hOff i (List.mem_cons_self ..) q
          (List.mem_cons_of_mem _ (List.mem_toFinset.mp hq))
          (fun he => ht (he.symm ▸ hq))) j).trans (mul_le_mul_of_nonneg_left hs hδ)
    · have hne : i ≠ r := by intro he; subst i; exact hr hi
      rw [stationPrefixBackward, Function.update_of_ne hne]
      exact (ih htail (fun i hi r hr => hOff i (List.mem_cons_of_mem _ hi)
        r (List.mem_cons_of_mem _ hr)) hi).trans (mul_le_mul_of_nonneg_left hs hδ)

end QG.Scalar.Measurements.Stations
