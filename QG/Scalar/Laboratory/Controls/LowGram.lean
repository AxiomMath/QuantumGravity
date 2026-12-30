import QG.Scalar.Laboratory.Controls.LowCutoff
import QG.Scalar.Laboratory.Controls.WorkingCorrection
import Mathlib.Topology.Instances.Matrix

/-! Invertibility of the mixed low-plane Gram after sufficiently large
physical dilation, before correcting its skew. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology ComplexConjugate

namespace QG.Scalar.Laboratory
open ScalarModel Boson Canonical.InstalledSupply

variable {c : Constants} (x : Realized c)

private def referenceCut (L : ℝ) (f : Amp) : Amp :=
  weightedAmp f (fun k => lowCutoff x (c.length * ‖k‖ / max 1 L))

private theorem referenceCut_valid {L : ℝ} {f : Amp} (hf : X 0 f) :
    Amplitude (referenceCut x L f) := by
  have hχ := ((lowCutoff_spec x).1 0).continuous.measurable
  have hw : Measurable (fun k : Space3 => lowCutoff x (c.length * ‖k‖ / max 1 L)) :=
    hχ.comp ((measurable_norm.const_mul c.length).div_const (max 1 L))
  refine (QG.Scalar.Geometry.weighted_amplitude_of_X hf hw (B := 1) fun k => ?_).1
  simpa only [pow_zero, mul_one, abs_of_nonneg ((lowCutoff_spec x).2.1 _).1] using
    ((lowCutoff_spec x).2.1 (c.length * ‖k‖ / max 1 L)).2

private theorem referenceCut_physical {L : ℝ} (hL : 1 ≤ L) (f : Amp) :
    dilate L (referenceCut x L f) = cutAmp c (lowCutoff x) (dilate L f) := by
  have hpos := zero_lt_one.trans_le hL
  ext p a
  simp only [referenceCut, cutAmp, dilate, weightedAmp, Pi.smul_apply, Complex.real_smul,
    max_eq_right hL, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
  have h : c.length * (L * ‖p‖) / L = c.length * ‖p‖ := by field_simp
  rw [h, mul_left_comm]

private theorem referenceCut_tendsto {f : Amp} (hf : X 1 f) :
    Tendsto (fun L => ampLp (referenceCut x L f)) atTop (𝓝 (ampLp f)) := by
  have hf₀ := (QG.Scalar.Geometry.lower_X (show 0 ≤ (1 : ℕ) by omega) hf).1
  have hz : ∀ y : Amp, xWeight 0 y = y := by
    intro y
    funext k
    simp [xWeight, weightedAmp]
  have hfA : Amplitude f := by simpa only [X, hz] using hf₀
  apply (ampLp_tendsto (fun _ => referenceCut_valid x hf₀) hfA).2
  let C : ℝ := (2 * c.length / lowEdge x) * xNorm 1 f
  have hC : Tendsto (fun L : ℝ => C * L⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C
  apply squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _ ) ?_ hC
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  have hpos := zero_lt_one.trans_le hL
  have he : dilate L (referenceCut x L f - f) =
      cutAmp c (lowCutoff x) (dilate L f) - dilate L f := by
    rw [← referenceCut_physical x hL]
    ext p a
    simp [dilate, mul_sub]
  have hn : normAmp (dilate L (referenceCut x L f - f)) = normAmp (referenceCut x L f - f) :=
    by simp only [normAmp, dilate_pair hpos]
  have heq : pricedAmp c 0 (cutAmp c (lowCutoff x) (dilate L f) - dilate L f) =
      dilate L (referenceCut x L f - f) := by
    rw [he]
    funext k
    simp [pricedAmp, weightedAmp]
  have h := (priced_lowCutoff_error x hL 0 1 (by simpa using hf)).2
  simp only [heq, hn, pow_zero, pow_one, one_mul, zero_add] at h
  refine h.trans_eq ?_
  dsimp only [C]
  rw [← div_div, div_eq_mul_inv (2 * c.length / lowEdge x) L]
  ring

/-- A single eventual dilation works for all entries of the full mixed
working and clock matrix. The uncut reference frame provides the exact
identity limit. -/
theorem lowCutoff_gram_tendsto {ι : Type} [Fintype ι] {q p : ι → Amp}
    (h : Shift q p) (hq : ∀ i, X 1 (q i)) (hp : ∀ i, X 1 (p i)) :
    Tendsto (fun L : ℝ => workingGram (cutAmp c (lowCutoff x) ∘ dilate L ∘ q)
      (cutAmp c (lowCutoff x) ∘ dilate L ∘ p)) atTop (𝓝 1) := by
  have hq₀ (i : ι) := (QG.Scalar.Geometry.lower_X (show 0 ≤ (1 : ℕ) by omega) (hq i)).1
  have hp₀ (i : ι) := (QG.Scalar.Geometry.lower_X (show 0 ≤ (1 : ℕ) by omega) (hp i)).1
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have ht := pair_tendsto (fun _ => referenceCut_valid x (hq₀ i))
    (fun _ => referenceCut_valid x (hp₀ j)) (h.1 i).1 (h.1 j).2
    (referenceCut_tendsto x (hq i)) (referenceCut_tendsto x (hp j))
  have hv : Tendsto (fun L : ℝ => 2 * (pairAmp (referenceCut x L (q i))
      (referenceCut x L (p j))).im) atTop (𝓝 (2 * (pairAmp (q i) (p j)).im)) :=
    (Complex.continuous_im.continuousAt.tendsto.comp ht).const_mul 2
  have hh : 2 * (pairAmp (q i) (p j)).im = (1 : Matrix ι ι ℝ) i j := by
    by_cases he : i = j <;> simpa [Matrix.one_apply, he] using (h.2 i j).2.2
  rw [hh] at hv
  apply hv.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  have hL' := zero_lt_one.trans_le hL
  change 2 * _ = 2 * (pairAmp (cutAmp c (lowCutoff x) (dilate L (q i)))
    (cutAmp c (lowCutoff x) (dilate L (p j)))).im
  rw [← referenceCut_physical x hL, ← referenceCut_physical x hL, dilate_pair hL']

/-- The actual cutoff amplitudes have an invertible mixed pairing at
one common dilation threshold. -/
theorem eventually_lowCutoff_gram_unit {ι : Type} [Fintype ι] {q p : ι → Amp}
    (h : Shift q p) (hq : ∀ i, X 1 (q i)) (hp : ∀ i, X 1 (p i)) :
    ∀ᶠ L : ℝ in atTop, IsUnit (workingGram (cutAmp c (lowCutoff x) ∘ dilate L ∘ q)
      (cutAmp c (lowCutoff x) ∘ dilate L ∘ p)).det := by
  have hc : Continuous (Matrix.det : Matrix ι ι ℝ → ℝ) := continuous_id.matrix_det
  have hd := (hc.continuousAt (x := (1 : Matrix ι ι ℝ))).tendsto.comp
    (lowCutoff_gram_tendsto x h hq hp)
  rw [Matrix.det_one] at hd
  exact (hd.eventually_ne (by norm_num : (1 : ℝ) ≠ 0)).mono fun _ hn => isUnit_iff_ne_zero.mpr hn


private theorem cutDilate_parity {L a : ℝ} (f : Amp) (hf : realMate f = a • f) :
    realMate (cutAmp c (lowCutoff x) (dilate L f)) =
      a • cutAmp c (lowCutoff x) (dilate L f) := by
  ext k i
  have h := congrFun (congrFun hf (L • k)) i
  simp only [realMate, Pi.smul_apply, Complex.real_smul] at h
  simp only [realMate, cutAmp, weightedAmp, Pi.smul_apply, dilate, norm_neg,
    Complex.real_smul, map_mul, Complex.conj_ofReal, smul_neg, h]
  ring

/-- Correct the mixed pairing of the whole cutoff plane at sufficiently
large dilation. Mate-odd configuration and mate-even momentum remain
isotropic before and after the exact real change of basis. -/
theorem eventually_lowWorkingCorrection {ι : Type} [Fintype ι] {q p : ι → Amp}
    (h : Shift q p) (hq : ∀ i, X 1 (q i)) (hp : ∀ i, X 1 (p i))
    (hqParity : ∀ i, realMate (q i) = (-1 : ℝ) • q i)
    (hpParity : ∀ i, realMate (p i) = p i) :
    ∀ᶠ L : ℝ in atTop,
      let qL := cutAmp c (lowCutoff x) ∘ dilate L ∘ q
      let pL := cutAmp c (lowCutoff x) ∘ dilate L ∘ p
      Shift qL (correctMomentum qL pL) ∧ sameSpan qL (correctMomentum qL pL) qL pL := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_lowCutoff_gram_unit x h hq hp] with L hL hG
  have hpos : 0 < L := zero_lt_one.trans_le hL
  have hvalid {f : Amp} (hf : X 1 f) : Amplitude (cutAmp c (lowCutoff x) (dilate L f)) := by
    rw [← referenceCut_physical x hL]
    exact dilate_valid hpos (referenceCut_valid x (QG.Scalar.Geometry.lower_X (by omega) hf).1)
  apply workingCorrection _ _ (fun i => hvalid (hq i)) (fun i => hvalid (hp i))
  · exact fun i => cutDilate_parity x (q i) (hqParity i)
  · intro i
    simpa only [Function.comp_apply, one_smul] using cutDilate_parity x (p i)
      (a := 1) (by simpa only [one_smul] using hpParity i)
  · exact hG

private theorem correctMomentum_tendsto_on_reference {ι : Type} [Fintype ι] {q p : ι → Amp}
    (h : Shift q p) (hq : ∀ i, X 1 (q i)) (hp : ∀ i, X 1 (p i)) (j : ι) :
    Tendsto (fun L : ℝ => ampLp (correctMomentum (referenceCut x L ∘ q)
      (referenceCut x L ∘ p) j)) atTop (𝓝 (ampLp (p j))) := by
  let G (L : ℝ) := workingGram (referenceCut x L ∘ q) (referenceCut x L ∘ p)
  have hG : Tendsto G atTop (𝓝 1) := by
    apply (lowCutoff_gram_tendsto x h hq hp).congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    ext i k
    dsimp [G, workingGram]
    rw [← referenceCut_physical x hL, ← referenceCut_physical x hL,
      dilate_pair (zero_lt_one.trans_le hL)]
  have hInv : ContinuousAt (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) 1 := by
    apply continuousAt_matrix_inv
    simp only [Matrix.det_one, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have hM : Tendsto (fun L => (G L)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, inv_one] using hInv.tendsto.comp hG
  have hpA (L : ℝ) (i : ι) : Amplitude (referenceCut x L (p i)) :=
    referenceCut_valid x (QG.Scalar.Geometry.lower_X (by omega) (hp i)).1
  have hSum (L : ℝ) (s : Finset ι) :
      ampLp (∑ i ∈ s, ((G L)⁻¹ i j) • referenceCut x L (p i)) =
        ∑ i ∈ s, ((G L)⁻¹ i j) • ampLp (referenceCut x L (p i)) := by
    let u (i : ι) := ((G L)⁻¹ i j) • referenceCut x L (p i)
    have hu (i : ι) : Amplitude (u i) := by
      rw [show u i = ((G L)⁻¹ i j : ℂ) • referenceCut x L (p i) from Complex.coe_smul .. |>.symm]
      exact amplitude_smul _ (hpA L i)
    have hValid (t : Finset ι) : Amplitude (∑ i ∈ t, u i) := by
      induction t using Finset.induction_on with
      | empty =>
        simpa only [Finset.sum_empty] using zero_amplitude
      | insert i t hi ht => simpa only [Finset.sum_insert hi] using amplitude_add (hu i) ht
    induction s using Finset.induction_on with
    | empty => simp
    | insert i t hi ht =>
      change ampLp (∑ i ∈ insert i t, u i) = _
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ampLp_add (hu i) (hValid t), ht]
      have hTerm : ampLp (u i) = ((G L)⁻¹ i j) • ampLp (referenceCut x L (p i)) := by
        calc
          ampLp (u i) = ampLp (((G L)⁻¹ i j : ℂ) • referenceCut x L (p i)) :=
            congrArg ampLp (Complex.coe_smul ..).symm
          _ = ((G L)⁻¹ i j : ℂ) • ampLp (referenceCut x L (p i)) := ampLp_smul _ (hpA L i)
          _ = _ := Complex.coe_smul _ _
      rw [hTerm]
  have ht : Tendsto (fun L => ∑ i : ι, ((G L)⁻¹ i j) • ampLp (referenceCut x L (p i)))
      atTop (𝓝 (∑ i : ι, (1 : Matrix ι ι ℝ) i j • ampLp (p i))) := by
    apply tendsto_finsetSum
    intro i _
    have hEntry := ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM i)) j)
    exact hEntry.smul (referenceCut_tendsto x (hp i))
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at ht
  exact ht.congr fun L => (hSum L Finset.univ).symm

private theorem correctMomentum_cut_dilate {ι : Type} [Fintype ι] (q p : ι → Amp)
    {L : ℝ} (hL : 1 ≤ L) (j : ι) :
    correctMomentum (cutAmp c (lowCutoff x) ∘ dilate L ∘ q)
        (cutAmp c (lowCutoff x) ∘ dilate L ∘ p) j =
      dilate L (correctMomentum (referenceCut x L ∘ q) (referenceCut x L ∘ p) j) := by
  let Q := referenceCut x L ∘ q
  let P := referenceCut x L ∘ p
  have hPhys (a : ι → Amp) : cutAmp c (lowCutoff x) ∘ dilate L ∘ a =
      dilate L ∘ referenceCut x L ∘ a := funext fun i => (referenceCut_physical x hL (a i)).symm
  have hGram : workingGram (dilate L ∘ Q) (dilate L ∘ P) = workingGram Q P := by
    ext i k
    dsimp only [workingGram, Function.comp_apply]
    rw [dilate_pair (zero_lt_one.trans_le hL)]
  rw [hPhys q, hPhys p]
  change (∑ i, ((workingGram (dilate L ∘ Q) (dilate L ∘ P))⁻¹ i j) • dilate L (P i)) =
    dilate L (∑ i, ((workingGram Q P)⁻¹ i j) • P i)
  rw [hGram]
  ext k a
  simp only [dilate, Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem pricedAmp_of_lowEdge {f : Amp} (hf : Amplitude f)
    (hs : ∀ k, lowEdge x ≤ c.length * ‖k‖ → f k = 0) (n : ℕ) :
    Amplitude (pricedAmp c n f) ∧ normAmp (pricedAmp c n f) ≤
      (1 + lowEdge x) ^ n * normAmp f := by
  let m (k : Space3) := (1 + min (c.length * ‖k‖) (lowEdge x)) ^ n
  have hm : Measurable m := by dsimp [m]; fun_prop
  have he : pricedAmp c n f = weightedAmp f m := by
    ext k j
    by_cases hk : lowEdge x ≤ c.length * ‖k‖
    · simp [pricedAmp, weightedAmp, hs k hk]
    · simp [pricedAmp, weightedAmp, m, min_eq_left (le_of_not_ge hk)]
  rw [he]
  have hz : ∀ a : Amp, xWeight 0 a = a := by intro a; funext k; simp [xWeight, weightedAmp]
  have hv := QG.Scalar.Geometry.weighted_amplitude_of_X
    (m := 0) (show X 0 f from by simpa [X, hz] using hf) hm
    (B := (1 + lowEdge x) ^ n) (fun k => by
      have hn : 0 ≤ min (c.length * ‖k‖) (lowEdge x) :=
        le_min (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (zero_le_one.trans (le_max_left _ _))
      simpa only [m, pow_zero, mul_one, abs_of_nonneg (show 0 ≤
        (1 + min (c.length * ‖k‖) (lowEdge x)) ^ n by positivity)] using
        (pow_le_pow_left₀ (show 0 ≤ 1 + min (c.length * ‖k‖) (lowEdge x) by positivity)
          (add_le_add_right (min_le_right _ _) 1) n))
  simpa only [xNorm, hz] using hv

private theorem eventually_priced_cutoff_small {f : Amp} (k : ℕ) (hf : X (k + 1) f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop,
      let d := pricedAmp c k (cutAmp c (lowCutoff x) (dilate L f) - dilate L f)
      Amplitude d ∧ normAmp d < ε := by
  let C := (1 + c.length) ^ k * (2 * c.length / lowEdge x) * xNorm (k + 1) f
  have ht : Tendsto (fun L : ℝ => C * L⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually_lt_const hε] with L hL he
  refine ⟨(priced_lowCutoff_error x hL k 1 hf).1, lt_of_le_of_lt
    (priced_lowCutoff_error x hL k 1 hf).2 ?_⟩
  convert he using 1
  rw [pow_one, ← div_div, div_eq_mul_inv (2 * c.length / lowEdge x) L]
  dsimp only [C]
  ring

/-- At fixed finite working and spare reference planes, the exact real
momentum correction converges in each finite priced amplitude norm.
A single threshold works for every port and every order up to the
specified finite bound. -/
theorem eventually_priced_workingCorrection {ι : Type} [Fintype ι] {q p : ι → Amp}
    (h : Shift q p) (order : ℕ)
    (hq : ∀ i, X (order + 1) (q i)) (hp : ∀ i, X (order + 1) (p i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ i k, k ≤ order →
      let qL := cutAmp c (lowCutoff x) ∘ dilate L ∘ q
      let pL := cutAmp c (lowCutoff x) ∘ dilate L ∘ p
      let dq := pricedAmp c k (qL i - dilate L (q i))
      let dp := pricedAmp c k (correctMomentum qL pL i - dilate L (p i))
      Amplitude dq ∧ Amplitude dp ∧ normAmp dq + normAmp dp ≤ ε := by
  suffices ∀ᶠ L : ℝ in atTop, ∀ i (k : Fin (order + 1)),
      let qL := cutAmp c (lowCutoff x) ∘ dilate L ∘ q
      let pL := cutAmp c (lowCutoff x) ∘ dilate L ∘ p
      let dq := pricedAmp c k.val (qL i - dilate L (q i))
      let dp := pricedAmp c k.val (correctMomentum qL pL i - dilate L (p i))
      Amplitude dq ∧ Amplitude dp ∧ normAmp dq + normAmp dp ≤ ε by
    exact this.mono fun L hL i k hk => hL i ⟨k, Nat.lt_succ_of_le hk⟩
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro k
  let Q (L : ℝ) := referenceCut x L ∘ q
  let P (L : ℝ) := referenceCut x L ∘ p
  let E (L : ℝ) := correctMomentum (Q L) (P L) i - P L i
  have hpA (L : ℝ) (j : ι) : Amplitude (P L j) :=
    referenceCut_valid x (QG.Scalar.Geometry.lower_X (by omega) (hp j)).1
  have heA (L : ℝ) : Amplitude (E L) :=
    amplitude_sub (correctMomentum_amplitude _ _ (hpA L) i) (hpA L i)
  have hp1 (i : ι) : X 1 (p i) := (QG.Scalar.Geometry.lower_X (by omega) (hp i)).1
  have hq1 (i : ι) : X 1 (q i) := (QG.Scalar.Geometry.lower_X (by omega) (hq i)).1
  have hErr : Tendsto (fun L => normAmp (E L)) atTop (𝓝 0) := by
    have ht := (correctMomentum_tendsto_on_reference x h hq1 hp1 i).sub
      (referenceCut_tendsto x (hp1 i))
    rw [sub_self] at ht
    apply (by simpa only [norm_zero] using ht.norm : Tendsto _ _ _).congr
    intro L
    rw [← ampLp_norm (heA L), ampLp_sub (correctMomentum_amplitude _ _ (hpA L) i) (hpA L i)]
    rfl
  have hPrice : Tendsto (fun L => (1 + lowEdge x) ^ k.val * normAmp (E L)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hErr.const_mul _
  have hthird : 0 < ε / 3 := by positivity
  have hqk := (QG.Scalar.Geometry.lower_X (Nat.succ_le_of_lt k.isLt) (hq i)).1
  have hpk := (QG.Scalar.Geometry.lower_X (Nat.succ_le_of_lt k.isLt) (hp i)).1
  filter_upwards [eventually_ge_atTop (1 : ℝ), hPrice.eventually_lt_const hthird,
    eventually_priced_cutoff_small x k.val hqk hthird,
    eventually_priced_cutoff_small x k.val hpk hthird] with L hL he hqc hpc
  let qL := cutAmp c (lowCutoff x) ∘ dilate L ∘ q
  let pL := cutAmp c (lowCutoff x) ∘ dilate L ∘ p
  let u := correctMomentum qL pL i - pL i
  have heq : u = dilate L (E L) := by
    dsimp only [u, E]
    rw [show qL = cutAmp c (lowCutoff x) ∘ dilate L ∘ q from rfl,
      show pL = cutAmp c (lowCutoff x) ∘ dilate L ∘ p from rfl,
      correctMomentum_cut_dilate x q p hL i]
    change dilate L (correctMomentum (Q L) (P L) i) -
      cutAmp c (lowCutoff x) (dilate L (p i)) = _
    rw [← referenceCut_physical x hL]
    ext a b
    simp [P, dilate, mul_sub]
  have hLA := zero_lt_one.trans_le hL
  have hU : Amplitude u := heq ▸ dilate_valid hLA (heA L)
  have hpzero (j : ι) (z : Space3) (hz : lowEdge x ≤ c.length * ‖z‖) : pL j z = 0 :=
    by simp [pL, cutAmp, weightedAmp, (lowCutoff_spec x).2.2.2 _ hz]
  have hZero (z : Space3) (hz : lowEdge x ≤ c.length * ‖z‖) : u z = 0 := by
    change correctMomentum qL pL i z - pL i z = 0
    rw [correctMomentum_vanish qL pL (fun j => hpzero j z hz), hpzero i z hz, sub_zero]
  have hUE := pricedAmp_of_lowEdge x hU hZero k.val
  have hUN : normAmp u = normAmp (E L) := by rw [heq]; simp only [normAmp, dilate_pair hLA]
  let v := pricedAmp c k.val (pL i - dilate L (p i))
  let d := pricedAmp c k.val (correctMomentum qL pL i - dilate L (p i))
  have hd : d = pricedAmp c k.val u + v := by
    ext a b
    simp only [d, v, u, pricedAmp, weightedAmp, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
      Complex.real_smul]
    ring
  have hv : Amplitude v := hpc.1
  have hD : Amplitude d := hd ▸ amplitude_add hUE.1 hv
  have hdn : normAmp d ≤ normAmp (pricedAmp c k.val u) + normAmp v := by
    rw [hd, ← ampLp_norm (amplitude_add hUE.1 hv), ampLp_add hUE.1 hv,
      ← ampLp_norm hUE.1, ← ampLp_norm hv]
    exact norm_add_le _ _
  have hUn : normAmp (pricedAmp c k.val u) < ε / 3 :=
    hUE.2.trans_lt (by simpa only [hUN] using he)
  refine ⟨hqc.1, hD, ?_⟩
  change normAmp (pricedAmp c k.val (qL i - dilate L (q i))) + normAmp d ≤ ε
  have hDn : normAmp d < ε / 3 + ε / 3 := hdn.trans_lt (add_lt_add hUn hpc.2)
  exact (add_le_add hqc.2.le hDn.le).trans (by ring_nf; rfl)

end QG.Scalar.Laboratory
