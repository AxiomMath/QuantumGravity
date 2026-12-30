import QG.Scalar.Laboratory.Communication.Offers.ShiftedPilot
import QG.Scalar.Laboratory.Dials.LabCirclePulse
import QG.Scalar.Fields.Returns.Gap.RareReturnGapRotationRemainder
import QG.Scalar.Fields.Returns.Closing.RareReturnWickProduct

/-! Fourth-moment control and strong differentiation of the moving ordinary pilot shift. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition
open private graph_hasSum occupation_raise_injective norm_sq_of_orthogonal_hasSum
  from QG.Scalar.Laboratory.Communication.Offers.ResetCoverage
open private amplitude_finset_sum pair_finset_sum from QG.Scalar.Laboratory.Controls.WorkingCorrection
open private physicalSectors physicalWeyl_eq physicalWeyl_mul
  from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
open private stoneOrbit_continuous from QG.Scalar.Fields.Returns.Gap.RareReturnGapRotationRemainder
open private moving_action_derivative from QG.Scalar.Fields.Returns.Closing.RareReturnWickProduct
open private fock_displacement_zero from QG.Scalar.Laboratory.Communication.Offers.ShiftedPilot

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι}

/-- The actual ordinary momentum has two successive graph applications
on every column reset at that coordinate, with its spectator retained. -/
theorem zeroOccupation_momentum_graphs (D : Ordinary A) (i : ι) {v : x.H.E}
    (hv : v ∈ zeroOccupation D.toColumns i) :
    let P := w.freeΦ (A.p i)
    ∃ a b, Graph P.operator v a ∧ Graph P.operator a b ∧ ‖b‖ ≤ 3 * ‖v‖ := by
  let P := w.freeΦ (A.p i)
  let G := {a : ι → ℕ // a i = 0}
  let s : ℂ := Complex.I / Real.sqrt 2
  obtain ⟨z, hz⟩ := (mem_zeroOccupation_iff D.toColumns i v).mp hv
  let V (k : ℕ) (a : G) := D.V (changeNumber a.val i k)
  let r (k : ℕ) := ∑' a : G, V k a (z a)
  have hAll : OrthogonalFamily ℂ (fun _ => D.rem.E) D.V := D.orthogonal
  have hzSq := norm_sq_of_orthogonal_hasSum (hAll.comp Subtype.val_injective) hz
  have hOrth (k : ℕ) : OrthogonalFamily ℂ (fun _ => D.rem.E) (V k) :=
    hAll.comp (occupation_raise_injective i k)
  have hSum (k : ℕ) : HasSum (fun a => V k a (z a)) (r k) :=
    (((hOrth k).summable_iff_norm_sq_summable z).mpr hzSq.summable).hasSum
  have hNorm (k : ℕ) : ‖r k‖ = ‖v‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (hzSq.unique (norm_sq_of_orthogonal_hasSum (hOrth k) (hSum k))).symm
  have hFirst : Graph P.operator v (s • r 1) := by
    apply graph_hasSum P hz ((hSum 1).const_smul s)
    intro a
    simpa only [a.property, Nat.cast_zero, zero_add, Real.sqrt_one, one_smul, Real.sqrt_zero,
      zero_smul, sub_zero, s, V] using (D.ladder i a.val (z a)).2
  have hNext : Graph P.operator (r 1) (s • (Real.sqrt 2 • r 2 - v)) := by
    apply graph_hasSum P (hSum 1) ((((hSum 2).const_smul (Real.sqrt 2)).sub hz).const_smul s)
    intro a
    have hUp : changeNumber (changeNumber a.val i 1) i 2 = changeNumber a.val i 2 := by
      simp [changeNumber, Function.update_idem]
    have hDown : changeNumber (changeNumber a.val i 1) i 0 = a.val := by
      rw [changeNumber, changeNumber, Function.update_idem]
      exact (congrArg (Function.update a.val i) a.property.symm).trans (Function.update_eq_self _ _)
    have hi : changeNumber a.val i 1 i = 1 := by simp [changeNumber]
    simpa only [hi, Nat.cast_one, Nat.reduceAdd, Nat.reduceSub, show (1 : ℝ) + 1 = 2 by norm_num,
      Real.sqrt_one, one_smul, hUp, hDown, V, s] using (D.ladder i (changeNumber a.val i 1) (z a)).2
  let b := s • (s • (Real.sqrt 2 • r 2 - v))
  have hSecond : Graph P.operator (s • r 1) b :=
    graphMem.mpr (P.operator.graph.smul_mem s (graphMem.mp hNext))
  have hRoot : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hSmall : ‖s‖ ≤ 1 := by
    dsimp [s]
    rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_iff₀ (by positivity)).mpr (by
      simpa only [one_mul] using (Real.le_sqrt_of_sq_le (x := 1) (by norm_num : (1 : ℝ)^2 ≤ 2)))
  have hInner : ‖Real.sqrt 2 • r 2 - v‖ ≤ 3 * ‖v‖ := calc
    _ ≤ ‖Real.sqrt 2 • r 2‖ + ‖v‖ := norm_sub_le _ _
    _ = (Real.sqrt 2 + 1) * ‖v‖ := by rw [norm_smul, hNorm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  refine ⟨_, b, hFirst, hSecond, ?_⟩
  rw [show ‖b‖ = ‖s‖ * (‖s‖ * ‖Real.sqrt 2 • r 2 - v‖) by simp [b, norm_smul]]
  calc
    _ ≤ 1 * (1 * (3 * ‖v‖)) := by gcongr
    _ = _ := by simp

private theorem momentumClip_borel {M : ℝ} (hM : 0 < M) :
    IsBoundedBorel (fun e => (QG.Scalar.Laboratory.labMomentumClip M e : ℂ)) := by
  have hc : Continuous (fun e => (QG.Scalar.Laboratory.labMomentumClip M e : ℂ)) :=
    Complex.continuous_ofReal.comp (QG.Scalar.Laboratory.labMomentumClip_smooth M 0).continuous
  have hs : HasCompactSupport (fun e => (QG.Scalar.Laboratory.labMomentumClip M e : ℂ)) := by
    refine (QG.Scalar.Laboratory.labMomentumClip_valid hM).2.1.mono ?_
    intro e he
    exact fun h => he (by simp only [Complex.ofReal_eq_zero, h])
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hc
  exact ⟨hc.measurable, B, hB⟩

/-- Smooth clipping has a first-order graph error controlled by the
second application of the original momentum, without bounding the input energy. -/
theorem momentumClip_graph_error {H : Hilbert} (P : Spectrum H) {M : ℝ} (hM : 0 < M)
    {v a b : H.E} (ha : Graph P.operator v a) (hb : Graph P.operator a b) :
    ‖a - P.bounded (fun e => (QG.Scalar.Laboratory.labMomentumClip M e : ℂ)) v‖ ≤ M⁻¹ * ‖b‖ := by
  let f (e : ℝ) : ℂ := (e - QG.Scalar.Laboratory.labMomentumClip M e : ℝ)
  let g : ℝ → ℂ := freq * freq
  have hf : Measurable f := by
    exact Complex.continuous_ofReal.measurable.comp
      (measurable_id.sub (QG.Scalar.Laboratory.labMomentumClip_smooth M 0).continuous.measurable)
  have hg : Measurable g := freqMeas.mul freqMeas
  have hPow : Graph (P.mult g) v b := (Spectral.graphProduct freqMeas freqMeas ha).mp hb
  have hPoint (e : ℝ) : ‖f e‖ ≤ M⁻¹ * ‖g e‖ := by
    have hg' : ‖g e‖ = |e| ^ 2 := by simp only [g, Pi.mul_apply, norm_mul, freq,
      Complex.norm_real, Real.norm_eq_abs, pow_two]
    rw [hg']
    by_cases he : |e| ≤ M
    · simp [f, QG.Scalar.Laboratory.labMomentumClip_eq hM he]
      positivity
    · have he' : M ≤ |e| := le_of_not_ge he
      have hFactor : 0 ≤ 1 - Real.smoothTransition ((4 - (e/M)^2)/3) :=
        sub_nonneg.mpr (Real.smoothTransition.le_one _)
      have hAbs : |e - QG.Scalar.Laboratory.labMomentumClip M e| =
          |e| * (1 - Real.smoothTransition ((4 - (e/M)^2)/3)) := by
        rw [QG.Scalar.Laboratory.labMomentumClip, ← mul_one_sub, abs_mul, abs_of_nonneg hFactor]
      rw [show ‖f e‖ = |e - QG.Scalar.Laboratory.labMomentumClip M e| by
        change ‖((e - QG.Scalar.Laboratory.labMomentumClip M e : ℝ) : ℂ)‖ = _
        exact Complex.norm_real _, hAbs]
      calc
        _ ≤ |e| * 1 := mul_le_mul_of_nonneg_left
          (sub_le_self _ (Real.smoothTransition.nonneg _)) (abs_nonneg _)
        _ ≤ M⁻¹ * |e| ^ 2 := by
          rw [mul_one, ← div_eq_inv_mul, le_div_iff₀ hM, pow_two]
          exact mul_le_mul_of_nonneg_left he' (abs_nonneg _)
  obtain ⟨z, hz, hNorm⟩ := Spectral.graphOfDomination hf hg hPow
    (inv_nonneg.mpr hM.le) (ae_of_all _ hPoint)
  have hClip := Spectral.graphBounded P (momentumClip_borel hM) v
  have hSub := Spectral.graphAdd freqMeas ((momentumClip_borel hM).1.const_smul (-1 : ℂ))
    ha (Spectral.graphSmul (momentumClip_borel hM).1 hClip (-1))
  have hSymbol : freq + (-1 : ℂ) • (fun e => (QG.Scalar.Laboratory.labMomentumClip M e : ℂ)) = f := by
    ext e
    simp [f, freq, sub_eq_add_neg]
  rw [hSymbol, neg_one_smul, ← sub_eq_add_neg] at hSub
  exact (Spectral.graphUnique hSub hz) ▸ hNorm

/-- Finite simultaneous momentum shifts, also for a subset of the
working coordinates. -/
def pilotMomentumLabel (A : OscFrame w ι) (s : Finset ι) (a : ι → ℝ) : Amp :=
  ∑ i ∈ s, a i • A.p i

theorem pilotMomentumLabel_valid (A : OscFrame w ι) (s : Finset ι) (a : ι → ℝ) :
    Amplitude (pilotMomentumLabel A s a) :=
  amplitude_finset_sum _ _ fun i _ => amplitude_smul (a i : ℂ) (A.skew.1 i).2

private theorem momentum_pair_im (A : OscFrame w ι) (s : Finset ι) (a : ι → ℝ)
    (i : ι) (t : ℝ) : (pairAmp (t • A.p i) (pilotMomentumLabel A s a)).im = 0 := by
  have ht : Amplitude (t • A.p i) := amplitude_smul (t : ℂ) (A.skew.1 i).2
  let f (j : ι) : Amp := a j • A.p j
  change (pairAmp (t • A.p i) (∑ j ∈ s, f j)).im = 0
  rw [pair_finset_sum f s ht (fun j _ => amplitude_smul (a j : ℂ) (A.skew.1 j).2),
    Complex.im_sum]
  apply Finset.sum_eq_zero
  intro j _
  change (pairAmp ((t : ℂ) • A.p i) ((a j : ℂ) • A.p j)).im = 0
  simp only [pair_smul_left, pair_smul_right, Complex.conj_ofReal, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, (A.skew.2 i j).2.1, mul_zero, zero_mul, add_zero]

private theorem config_momentum_pair_im (A : OscFrame w ι) (s : Finset ι) (a : ι → ℝ)
    (i : ι) (hi : i ∉ s) (t : ℝ) : (pairAmp (t • A.q i) (pilotMomentumLabel A s a)).im = 0 := by
  let f (j : ι) : Amp := a j • A.p j
  have ht : Amplitude (t • A.q i) := amplitude_smul (t : ℂ) (A.skew.1 i).1
  change (pairAmp (t • A.q i) (∑ j ∈ s, f j)).im = 0
  rw [pair_finset_sum f s ht (fun j _ => amplitude_smul (a j : ℂ) (A.skew.1 j).2),
    Complex.im_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  have him := (A.skew.2 i j).2.2
  rw [ite_eq_right hij, mul_eq_zero] at him
  have h0 := him.resolve_left (by norm_num)
  change (pairAmp ((t : ℂ) • A.q i) ((a j : ℂ) • A.p j)).im = 0
  simp only [pair_smul_left, pair_smul_right, Complex.conj_ofReal, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, h0, mul_zero, zero_mul, add_zero]

private theorem commute_displacement_of_im_zero (f g : Amp) (hf : Amplitude f) (hg : Amplitude g)
    (h : (pairAmp f g).im = 0) (v : x.H.E) : x.F.D f (x.F.D g v) = x.F.D g (x.F.D f v) := by
  have h' : (pairAmp g f).im = 0 := by rw [← pair_conj, Complex.conj_im, h, neg_zero]
  rw [physicalWeyl_mul x.F hf hg, physicalWeyl_mul x.F hg hf, add_comm f]
  simp [ordinaryPhase, h, h']

private theorem momentum_displacement_commutes (A : OscFrame w ι) (s : Finset ι)
    (a : ι → ℝ) (i : ι) (t : ℝ) (v : x.H.E) :
    x.F.D (t • A.p i) (x.F.D (pilotMomentumLabel A s a) v) =
      x.F.D (pilotMomentumLabel A s a) (x.F.D (t • A.p i) v) := by
  have ht : Amplitude (t • A.p i) := amplitude_smul (t : ℂ) (A.skew.1 i).2
  exact commute_displacement_of_im_zero _ _ ht (pilotMomentumLabel_valid A s a)
    (momentum_pair_im A s a i t) v

/-- The simultaneous displacement commutes with both quadratures of each
coordinate outside its finite support. -/
theorem pilotMomentum_lines (A : OscFrame w ι) (s : Finset ι) (a : ι → ℝ)
    (i : ι) (hi : i ∉ s) (t : ℝ) (v : x.H.E) :
    let U := x.F.D (pilotMomentumLabel A s a)
    x.F.D (t • A.q i) (U v) = U (x.F.D (t • A.q i) v) ∧
      x.F.D (t • A.p i) (U v) = U (x.F.D (t • A.p i) v) :=
  ⟨commute_displacement_of_im_zero _ _ (amplitude_smul (t : ℂ) (A.skew.1 i).1)
    (pilotMomentumLabel_valid A s a) (config_momentum_pair_im A s a i hi t) v,
    momentum_displacement_commutes A s a i t v⟩

/-- Any simultaneous ordinary momentum shift preserves each momentum
graph exactly, even at a coordinate that is itself shifted. -/
theorem pilotMomentum_graph_map (A : OscFrame w ι) (s : Finset ι)
    (a : ι → ℝ) (i : ι) {v b : x.H.E} (h : Graph (w.freeΦ (A.p i)).operator v b) :
    Graph (w.freeΦ (A.p i)).operator (x.F.D (pilotMomentumLabel A s a) v)
      (x.F.D (pilotMomentumLabel A s a) b) := by
  let U := x.F.D (pilotMomentumLabel A s a)
  have hStone := w.ordinary _ (A.skew.1 i).2
  have hLine := Fields.stone_law hStone hStone U (fun t v => momentum_displacement_commutes A s a i t v)
  exact (transferGraph hLine freqMeas v b).mp h

/-- The momentum clip error after the simultaneous shift is uniform in
the signed displacement, the other occupations, and the spectator. -/
theorem pilotMomentum_clip_error (D : Ordinary A) (s : Finset ι) (a : ι → ℝ)
    (i : ι) {M : ℝ} (hM : 0 < M) {v : x.H.E} (hv : v ∈ zeroOccupation D.toColumns i) :
    let P := w.freeΦ (A.p i)
    let u := x.F.D (pilotMomentumLabel A s a) v
    ∃ b, Graph P.operator u b ∧
      ‖b - P.bounded (fun e => (QG.Scalar.Laboratory.labMomentumClip M e : ℂ)) u‖ ≤ (3/M) * ‖v‖ := by
  obtain ⟨b, d, hb, hd, hNorm⟩ := zeroOccupation_momentum_graphs D i hv
  let U := x.F.D (pilotMomentumLabel A s a)
  have hB := pilotMomentum_graph_map A s a i hb
  have hD := pilotMomentum_graph_map A s a i hd
  refine ⟨U b, hB, (momentumClip_graph_error _ hM hB hD).trans ?_⟩
  rw [show ‖x.F.D (pilotMomentumLabel A s a) d‖ = ‖d‖ from U.norm_map _]
  calc
    _ ≤ M⁻¹ * (3 * ‖v‖) := mul_le_mul_of_nonneg_left hNorm (inv_nonneg.mpr hM.le)
    _ = _ := by ring

theorem pilotMomentum_insert (A : OscFrame w ι) {s : Finset ι} {i : ι}
    (hi : i ∉ s) (a : ι → ℝ) (v : x.H.E) :
    x.F.D (pilotMomentumLabel A (insert i s) a) v =
      x.F.D (a i • A.p i) (x.F.D (pilotMomentumLabel A s a) v) := by
  have hu : Amplitude (a i • A.p i) := amplitude_smul (a i : ℂ) (A.skew.1 i).2
  rw [physicalWeyl_mul x.F hu (pilotMomentumLabel_valid A s a)]
  unfold pilotMomentumLabel
  rw [Finset.sum_insert hi]
  have hPhase : ordinaryPhase (a i • A.p i) (∑ j ∈ s, a j • A.p j) = 1 := by
    change ordinaryPhase (a i • A.p i) (pilotMomentumLabel A s a) = 1
    rw [ordinaryPhase, momentum_pair_im A s a i (a i)]
    simp
  rw [hPhase, one_smul]

/-- The finite simultaneous displacement is strongly continuous at every
vector when its addressed coefficients are continuous. -/
theorem pilotMomentum_continuousAt (A : OscFrame w ι) (s : Finset ι)
    (a : ι → ℝ → ℝ) (t : ℝ) (ha : ∀ i ∈ s, ContinuousAt (a i) t) (v : x.H.E) :
    ContinuousAt (fun u => x.F.D (pilotMomentumLabel A s (fun i => a i u)) v) t := by
  induction s using Finset.induction_on with
  | empty => simpa only [pilotMomentumLabel, Finset.sum_empty] using
      (continuousAt_const : ContinuousAt (fun _ : ℝ => x.F.D 0 v) t)
  | insert i s hi ih =>
    simp_rw [pilotMomentum_insert A hi]
    have hLine := stoneOrbit_continuous (w.ordinary _ (A.skew.1 i).2)
    exact unitary_tendsto_apply
      (fun z => ((hLine z).continuousAt.comp (ha i (Finset.mem_insert_self ..))).tendsto)
      (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))).tendsto

/-- Differentiate a finite simultaneous momentum shift on precisely the
original momentum graph domain of the addressed coordinates. -/
theorem pilotMomentum_hasDerivAt (A : OscFrame w ι) (s : Finset ι)
    (a : ι → ℝ → ℝ) (t : ℝ) (a' : ι → ℝ) (ha : ∀ i ∈ s, HasDerivAt (a i) (a' i) t)
    {v : x.H.E} (b : ι → x.H.E) (hb : ∀ i ∈ s, Graph (w.freeΦ (A.p i)).operator v (b i)) :
    HasDerivAt (fun u => x.F.D (pilotMomentumLabel A s (fun i => a i u)) v)
      (Complex.I • x.F.D (pilotMomentumLabel A s (fun i => a i t))
        (∑ i ∈ s, a' i • b i)) t := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [pilotMomentumLabel, Finset.sum_empty, fock_displacement_zero, smul_zero]
      using hasDerivAt_const t v
  | insert i s hi ih =>
    let F (u : ℝ) := x.F.D (a i u • A.p i)
    let V (u : ℝ) := x.F.D (pilotMomentumLabel A s (fun j => a j u))
    let z := ∑ j ∈ s, a' j • b j
    have hStone := w.ordinary _ (A.skew.1 i).2
    have hCont (u : x.H.E) : ContinuousAt (fun r => F r u) t :=
      ((stoneOrbit_continuous hStone u).continuousAt.comp (ha i (Finset.mem_insert_self ..)).continuousAt)
    have hib : Graph (w.freeΦ (A.p i)).operator (V t v) (V t (b i)) :=
      pilotMomentum_graph_map A s (fun j => a j t) i (hb i (Finset.mem_insert_self ..))
    have hOuter : HasDerivAt (fun u => F u (V t v))
        (a' i • (Complex.I • F t (V t (b i)))) t :=
      ((Spectral.stoneAlong hStone hib (a i t)).2.scomp t (ha i (Finset.mem_insert_self ..)))
    have hInner : HasDerivAt (fun u => V u v) (Complex.I • V t z) t :=
      ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
        (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    simp_rw [pilotMomentum_insert A hi]
    have h := moving_action_derivative F hCont hInner hOuter
    change HasDerivAt (fun u => F u (V u v)) (Complex.I • F t (V t (∑ j ∈ insert i s, a' j • b j))) t
    rw [Finset.sum_insert hi, map_add, map_add, smul_add]
    simp only [z, ← Complex.coe_smul, map_smul] at h ⊢
    exact h.congr_deriv (by rw [smul_comm (a' i : ℂ) Complex.I])

end QG.Scalar.Measurements.Laboratory
