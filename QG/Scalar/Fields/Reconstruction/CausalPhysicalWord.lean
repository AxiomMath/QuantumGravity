import Mathlib.Data.List.Forall2
import QG.Scalar.Fields.Reconstruction.CausalMeshIdle
import QG.Scalar.Fields.Operators.Extension
import QG.Scalar.Fields.Reconstruction.ReconstructRank
import QG.Scalar.Fields.Returns.Laws.ReturnWaveDensity
import QG.Scalar.Fields.Operators.Marks
import QG.Scalar.Fields.Reconstruction.ReadingBasis

/-! The actual returned phase word is the corresponding centered fluctuation word. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology Interval

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

open private annular_weight_away energyRoot_contDiffAt energyRoot_pos from QG.Scalar.Fields.Reconstruction.ReconstructRank
open private annular_const_smul from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private annularNeg from QG.Scalar.Fields.Returns.Laws.ReturnWaveDensity

variable {c : Constants} {x : Realized c}

private theorem smul_negLabel (t : ℝ) (f : Amp) : t • (-f) = (-t) • f := by
  rw [smul_neg, neg_smul]

/-- The physical spectral law changes by reflection on the negative line. -/
theorem field_law_neg (w : Field x) {f : Amp} (hf : Amplitude f) (v : x.H.E) :
    (w.Φ (-f)).law v = Measure.map (fun s : ℝ => -s) ((w.Φ f).law v) := by
  let := (w.Φ f).finite v
  let := (w.Φ (-f)).finite v
  apply waveDetermines
  intro t
  rw [integral_map measurable_neg.aemeasurable (waveBB t).1.aestronglyMeasurable]
  have he (s : ℝ) : wave t (-s) = wave (-t) s := by simp [wave]
  simp_rw [he]
  rw [← boundedDiag _ (waveBB t), ← boundedDiag _ (waveBB (-t))]
  exact congrArg (fun u => ⟪v,u⟫_ℂ) (((w.physical (-f) (amplitude_neg hf)).1 t v).symm.trans
    ((congrArg (fun g => w.W g v) (smul_negLabel t f)).trans ((w.physical f hf).1 (-t) v)))

/-- The physical displacement of the negative label is the adjoint. -/
theorem field_unitaryOp_neg (w : Field x) {f : Amp} (hf : Amplitude f) :
    unitaryOp (w.W (-f)) = (unitaryOp (w.W f)).adjoint := by
  have h (t : ℝ) : unitaryOp (w.W (t • f)) = (w.Φ f).bounded (wave t) := by
    ext v
    exact (w.physical f hf).1 t v
  have h₁ := h 1
  rw [one_smul] at h₁
  rw [h₁, boundedAdj _ (waveBB 1), ← waveNeg, ← h, neg_smul, one_smul]

private theorem adjoint_unitaryOp {H : Hilbert} (U : Unitary H H) :
    (unitaryOp U).adjoint = unitaryOp U.symm := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v u
  change ⟪U.symm v, u⟫_ℂ = ⟪v, U u⟫_ℂ
  rw [← U.inner_map_map (U.symm v) u, U.apply_symm_apply]

private theorem pullOp_adjoint {H : Hilbert} (U : Unitary H H) (A : Op H) :
    (pullOp U A).adjoint = pullOp U A.adjoint := by
  rw [pullOp, ← ContinuousLinearMap.star_eq_adjoint, star_mul, star_mul]
  simp only [pullOp, ContinuousLinearMap.star_eq_adjoint, adjoint_unitaryOp, LinearIsometryEquiv.symm_symm, mul_assoc]

private theorem dilate_neg_label (L : ℝ) (f : Amp) : dilate L (-f) = -dilate L f := by
  funext k i
  simp [dilate]

private theorem responseProbe_neg (L : ℝ) (f : Amp) : responseProbe L (-f) = -responseProbe L f := by
  rw [responseProbe, dilate_neg_label, smul_neg, responseProbe]

private theorem Zmean_neg (w : Field x) {L : ℝ} (hL : 0 < L) (h : History) {f : Amp}
    (hf : Amplitude f) : Zmean w L h (-f) = -Zmean w L h f := by
  have hf' : Amplitude (responseProbe L f) := line_valid (dilate_valid hL hf) _
  simp only [Zmean, responseProbe_neg, rawMean, firstMoment, field_law_neg w hf']
  rw [integral_map measurable_neg.aemeasurable continuous_id.aestronglyMeasurable]
  exact integral_neg _

/-- On each marked incident history the negative centered letter is the
adjoint of the positive one, including its measured scalar phase. -/
theorem fluctuation_neg_adjoint (w : Field x) {L : ℝ} (hL : 0 < L) (h : History) {f : Amp}
    (hf : Amplitude f) : fluctuation w L (h, -f) = (fluctuation w L (h, f)).adjoint := by
  simp only [fluctuation, Zmean_neg w hL h hf, dilate_neg_label, returned,
    field_unitaryOp_neg w (dilate_valid hL hf), ← pullOp_adjoint]
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_smul]
  congr 1
  simp [cis, ← Complex.exp_conj, mul_neg]

private def negativeLetter (a : History × Amp) : History × Amp := (a.1, -a.2)

private def bareReturned (w : Field x) (L : ℝ) (a : History × Amp) : Op x.H :=
  returned w L a.1 (dilate L a.2)

private def meanAngle (w : Field x) (L : ℝ) (a : History × Amp) : ℝ :=
  -L * Zmean w L a.1 a.2

private theorem centeredWord_factor (w : Field x) (L : ℝ) (s : List (History × Amp)) :
    (s.map (fluctuation w L)).prod =
      cis (s.map (meanAngle w L)).sum • (s.map (bareReturned w L)).prod := by
  induction s with
  | nil => simp [cis]
  | cons a s ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih]
    change (cis (meanAngle w L a) • bareReturned w L a) *
      (cis _ • _) = _
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    simp only [cis, ← Complex.exp_add, Complex.ofReal_add, mul_add]

private theorem meanAngle_negList (w : Field x) {L : ℝ} (hL : 0 < L) (s : List (History × Amp))
    (hs : ∀ a ∈ s, Amplitude a.2) :
    ((s.map negativeLetter).map (meanAngle w L)).sum = -(s.map (meanAngle w L)).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.sum_cons, ih (fun b hb => hs b (List.mem_cons_of_mem _ hb))]
    rw [show meanAngle w L (negativeLetter a) = -meanAngle w L a by
      simp [meanAngle, negativeLetter, Zmean_neg w hL a.1 (hs a (List.mem_cons_self ..))] ]
    ring

private theorem proveProbe_annular (c : Constants) {f : Amp} (hf : Annular f) : Probe c f := by
  refine ⟨hf.1, fun m => (annular_weight_away hf fun q k hk => ?_).1⟩
  exact ((contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_norm ℝ hk))).pow m).mul
    (contDiffAt_const.add ((energyRoot_contDiffAt c q hk).inv (energyRoot_pos c hk).ne'))

private theorem proveProbe_real_smul {f : Amp} (hf : Annular f) (s : ℝ) :
    Probe c (s • f) := by
  have he : s • f = (s : ℂ) • f := by
    funext k i
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [he]
  exact proveProbe_annular c (annular_const_smul (s : ℂ) hf)

private theorem Mark_atDate_of_interior {d : History} {i : ℕ} (hi : i < d.length)
    {t : ℝ} (ht : t ∈ interior d i) : Mark d (atDate d i t) := by
  right
  refine ⟨i, hi, t / waitTime d i, ?_, rfl⟩
  change t ∈ uIoo 0 (waitTime d i) at ht
  rcases le_or_gt 0 (waitTime d i) with h | h
  · rw [uIoo_of_le h] at ht
    exact ⟨div_nonneg ht.1.le h, (div_le_iff₀ (ht.1.trans ht.2)).mpr (by simpa using ht.2.le)⟩
  · rw [uIoo_of_ge h.le] at ht
    exact ⟨div_nonneg_of_nonpos ht.2.le h.le, (div_le_iff_of_neg h).mpr (by simpa using ht.1.le)⟩

private def halfWaitLetters (d : History) (i : ℕ) (P : ScalarModel.Partition (interior d i))
    (a : Fin P.n → Amp) : List (History × Amp) :=
  List.ofFn (fun j => (atDate d i (P.node j), (P.width j / 2) • a j))

private def waitPalLetters (d : History) (i : ℕ) (P : ScalarModel.Partition (interior d i))
    (a : Fin P.n → Amp) : List (History × Amp) :=
  let s := halfWaitLetters d i P a
  s ++ s.reverse

private theorem halfWaitLetters_neg (d : History) (i : ℕ) (P : ScalarModel.Partition (interior d i))
    (a : Fin P.n → Amp) :
    halfWaitLetters d i P (-a) = (halfWaitLetters d i P a).map negativeLetter := by
  rw [halfWaitLetters, halfWaitLetters, List.map_ofFn]
  congr 1
  funext j
  simp only [Function.comp_def, Pi.neg_apply, smul_neg, negativeLetter]

private theorem waitPalLetters_neg (d : History) (i : ℕ) (P : ScalarModel.Partition (interior d i))
    (a : Fin P.n → Amp) :
    waitPalLetters d i P (-a) = (waitPalLetters d i P a).map negativeLetter := by
  simp only [waitPalLetters, halfWaitLetters_neg, List.map_append, List.map_reverse]

private theorem waitPalLetters_marked (d : History) (i : ℕ) (hi : i < d.length)
    (P : ScalarModel.Partition (interior d i)) (a : Fin P.n → Amp) (ha : ∀ j, Annular (a j)) :
    ∀ b ∈ waitPalLetters d i P a, Mark d b.1 ∧ Probe c b.2 := by
  intro b hb
  have h : b ∈ halfWaitLetters d i P a := by simpa [waitPalLetters] using hb
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
  exact ⟨Mark_atDate_of_interior hi (waitPartition_node_mem d i P j), proveProbe_real_smul (ha j) _⟩

private theorem waitPalLetters_bare (w : Field x) (d : History) (i : ℕ) (L : ℝ)
    (P : ScalarModel.Partition (interior d i)) (a : Fin P.n → Amp) :
    ((waitPalLetters d i P a).map (bareReturned w L)).prod = palindrome w d i L P a := by
  simp only [waitPalLetters, List.map_append, List.prod_append, List.map_reverse,
    halfWaitLetters, List.map_ofFn, Function.comp_def, bareReturned, palindrome]

private def meshLetters (d : History) (i : ℕ) (P : ScalarModel.Partition (interior d i))
    (a b : Fin P.n → Amp) : List (History × Amp) :=
  waitPalLetters d i P a ++ waitPalLetters d i P b ++
    waitPalLetters d i P (-a) ++ waitPalLetters d i P (-b)

private theorem meshLetters_marked (d : History) (i : ℕ) (hi : i < d.length)
    (P : ScalarModel.Partition (interior d i)) (a b : Fin P.n → Amp)
    (ha : ∀ j, Annular (a j)) (hb : ∀ j, Annular (b j)) :
    ∀ q ∈ meshLetters d i P a b, Mark d q.1 ∧ Probe c q.2 := by
  intro q hq
  simp only [meshLetters, List.mem_append] at hq
  rcases hq with ((ha' | hb') | ha') | hb'
  · exact waitPalLetters_marked d i hi P a ha q ha'
  · exact waitPalLetters_marked d i hi P b hb q hb'
  · exact waitPalLetters_marked d i hi P (-a) (fun j => annularNeg (ha j)) q ha'
  · exact waitPalLetters_marked d i hi P (-b) (fun j => annularNeg (hb j)) q hb'

private theorem centeredMesh_eq (w : Field x) (d : History) (i : ℕ) (hi : i < d.length)
    {L : ℝ} (hL : 0 < L) (P : ScalarModel.Partition (interior d i)) (a b : Fin P.n → Amp)
    (ha : ∀ j, Annular (a j)) (hb : ∀ j, Annular (b j)) :
    ((meshLetters d i P a b).map (fluctuation w L)).prod =
      meshCommutator w d i L P a b := by
  rw [centeredWord_factor]
  have hzero : ((meshLetters d i P a b).map (meanAngle w L)).sum = 0 := by
    simp only [meshLetters, List.map_append, List.sum_append]
    rw [waitPalLetters_neg, waitPalLetters_neg, meanAngle_negList w hL _
      (fun q hq => (waitPalLetters_marked (c := c) d i hi P a ha q hq).2.1), meanAngle_negList w hL _
      (fun q hq => (waitPalLetters_marked (c := c) d i hi P b hb q hq).2.1)]
    ring
  rw [hzero, show cis 0 = 1 by simp [cis], one_smul]
  simp only [meshLetters, meshCommutator, List.map_append, List.prod_append, waitPalLetters_bare]

private theorem incidentAdjoint_eq (w : Field x) {L : ℝ} (hL : 0 < L)
    (s : List (History × Amp)) (hs : ∀ q ∈ s, Amplitude q.2) :
    ((s.map (fluctuation w L)).prod).adjoint =
      ((s.reverse.map negativeLetter).map (fluctuation w L)).prod := by
  induction s with
  | nil => simp [← ContinuousLinearMap.star_eq_adjoint]
  | cons q s ih =>
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
      List.prod_append]
    rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))]
    exact congrArg (_ * ·) (fluctuation_neg_adjoint w hL q.1 (hs q (List.mem_cons_self ..))).symm

/-- The vacuum test of a single centered word is exactly the physical
four-block expectation on the incident marked word. -/
theorem meshCommutator_eq_markedWord (w : Field x) (d : History) (i : ℕ) (hi : i < d.length)
    {L : ℝ} (hL : 0 < L) (P : ScalarModel.Partition (interior d i)) (a b : Fin P.n → Amp)
    (ha : ∀ j, Annular (a j)) (hb : ∀ j, Annular (b j))
    (s : List (History × Amp)) (hs : ∀ q ∈ s, Amplitude q.2) :
    ev (incidentWord w L s) (meshCommutator w d i L P a b) =
      ev x.o (((s.reverse.map negativeLetter ++ meshLetters d i P a b ++ s).map (fluctuation w L)).prod) := by
  simp only [incidentWord, ev, List.map_append, List.prod_append, mul_apply_eq_comp]
  rw [centeredMesh_eq w d i hi hL P a b ha hb, ← incidentAdjoint_eq w hL s hs,
    ContinuousLinearMap.adjoint_inner_right]


open QG.Scalar.Geometry.DifferenceProof (amplitudeReal mapValid mapZero normCongr)
open QG.Scalar.Geometry (boundedReal_congr)

private theorem mapRealSmul {F : Amp → Amp} (hF : BoundedReal F)
    {a : Amp} (ha : Amplitude a) (s : ℝ) : F (s • a) =ᵐ[volume] s • F a := by
  have h := (hF.choose_spec a ha).2.2 0 zero_amplitude s
  rw [add_zero] at h
  filter_upwards [h, mapZero hF] with k hk h0
  simpa only [Pi.add_apply, h0, Pi.zero_apply, add_zero] using hk

private theorem mapNegative {F : Amp → Amp} (hF : BoundedReal F)
    {a : Amp} (ha : Amplitude a) : F (-a) =ᵐ[volume] -F a := by
  simpa only [neg_one_smul] using mapRealSmul hF ha (-1)

private theorem probe_negative {a : Amp} (ha : Probe c a) : Probe c (-a) := by
  refine ⟨amplitude_neg ha.1, fun n => ?_⟩
  convert amplitude_neg (ha.2 n) using 1
  funext k
  simp [probeWeight, weightedAmp]

private theorem gaussianWord_congr {s t : List Amp}
    (h : List.Forall₂ (fun a b => a =ᵐ[volume] b) s t) : gaussianWord s = gaussianWord t := by
  have he : s.sum =ᵐ[volume] t.sum ∧ orderedPhase s = orderedPhase t := by
    induction h with
    | nil => exact ⟨EventuallyEq.rfl, rfl⟩
    | cons h₁ _ ih =>
      refine ⟨h₁.add ih.1, ?_⟩
      simp only [orderedPhase, realFrame_pair_congr h₁ ih.1, ih.2]
  simp only [gaussianWord, normCongr he.1, he.2]

private theorem gaussianWord_map_markedHalf
    (d : History) (i : ℕ) (P : ScalarModel.Partition (interior d i)) (a : Fin P.n → Amp)
    (S : History → Tangent) (R : ℝ → Tangent) (ha : ∀ j, Amplitude (a j))
    (hFactor : ∀ t ∈ uIcc 0 (waitTime d i), ∀ f, Amplitude f →
      (S (atDate d i t)).inverse f =ᵐ[volume]
        (S (d.take i)).inverse ((R t).inverse f)) :
    List.Forall₂ (fun f g : Amp => f =ᵐ[volume] g)
      ((halfWaitLetters d i P a).map fun q => (S q.1).inverse q.2)
      (transportedHalfWaitWord P (S (d.take i)) R a) := by
  simp only [halfWaitLetters, List.map_ofFn, transportedHalfWaitWord, Function.comp_def]
  apply List.forall₂_of_length_eq_of_get (by simp only [List.length_ofFn])
  intro j hj _
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  let j : Fin P.n := ⟨j, by simpa only [List.length_ofFn] using hj⟩
  let t := P.node j
  let w := P.width j / 2
  let A := (R t).inverse
  let B := (S (d.take i)).inverse
  have hA : BoundedReal A := (R t).continuous.2
  have hB : BoundedReal B := (S (d.take i)).continuous.2
  have ht := uIoo_subset_uIcc_self (waitPartition_node_mem d i P j)
  exact (hFactor t ht _ (amplitudeReal w (ha j))).trans
    ((boundedReal_congr hB (mapValid hA (amplitudeReal w (ha j)))
      (amplitudeReal w (mapValid hA (ha j))) (mapRealSmul hA (ha j) w)).trans
      (mapRealSmul hB (mapValid hA (ha j)) w))

private theorem map_markedNegative (S : History → Tangent) (s : List (History × Amp))
    (hs : ∀ q ∈ s, Amplitude q.2) :
    List.Forall₂ (fun f g : Amp => f =ᵐ[volume] g)
      ((s.map negativeLetter).map fun q => (S q.1).inverse q.2)
      ((s.map fun q => (S q.1).inverse q.2).map (-·)) := by
  induction s with
  | nil => exact .nil
  | cons q s ih =>
    exact .cons (mapNegative (S q.1).continuous.2 (hs q (List.mem_cons_self ..)))
      (ih fun a ha => hs a (List.mem_cons_of_mem _ ha))

private theorem markedMesh_gaussian (d : History) (i : ℕ)
    (P : ScalarModel.Partition (interior d i)) (a b : Fin P.n → Amp)
    (ha : ∀ j, Annular (a j)) (hb : ∀ j, Annular (b j))
    (S : History → Tangent) (R : ℝ → Tangent)
    (hFactor : ∀ t ∈ uIcc 0 (waitTime d i), ∀ f, Amplitude f →
      (S (atDate d i t)).inverse f =ᵐ[volume]
        (S (d.take i)).inverse ((R t).inverse f))
    (s : List (History × Amp)) (hs : ∀ q ∈ s, Amplitude q.2) :
    gaussianWord ((s.reverse.map negativeLetter ++ meshLetters d i P a b ++ s).map
      fun q => (S q.1).inverse q.2) =
      causalWeylPhase (ampLp (transportedWaitSum P R a)) (ampLp (transportedWaitSum P R b)) := by
  let z := s.map fun q => (S q.1).inverse q.2
  have hz : ∀ f ∈ z, Amplitude f := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    exact mapValid (S q.1).continuous.2 (hs q hq)
  rw [← gaussianWord_transported_commutator P (S (d.take i)) R
    (fun j => (ha j).1) (fun j => (hb j).1) hz]
  apply gaussianWord_congr
  have hpos {a : Fin P.n → Amp} (ha : ∀ j, Annular (a j)) :=
    gaussianWord_map_markedHalf d i P a S R (fun j => (ha j).1) hFactor
  have hhalfValid {a : Fin P.n → Amp} (ha : ∀ j, Annular (a j)) :
      ∀ q ∈ halfWaitLetters d i P a, Amplitude q.2 := by
    intro q hq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    exact amplitudeReal _ (ha j).1
  have hneg {a : Fin P.n → Amp} (ha : ∀ j, Annular (a j)) :
      List.Forall₂ (fun f g : Amp => f =ᵐ[volume] g)
        (((halfWaitLetters d i P a).map negativeLetter).map fun q => (S q.1).inverse q.2)
        ((transportedHalfWaitWord P (S (d.take i)) R a).map (-·)) := by
    have h₁ := map_markedNegative S _ (hhalfValid ha)
    have h₂ : List.Forall₂ (fun f g : Amp => f =ᵐ[volume] g)
        (((halfWaitLetters d i P a).map fun q => (S q.1).inverse q.2).map (-·))
        ((transportedHalfWaitWord P (S (d.take i)) R a).map (-·)) := by
      apply List.forall₂_map_left_iff.mpr
      apply List.forall₂_map_right_iff.mpr
      exact (hpos ha).imp fun _ _ h => h.neg
    apply List.forall₂_of_length_eq_of_get (h₁.length_eq.trans h₂.length_eq)
    intro j hj hk
    have hm : j < _ := h₁.length_eq ▸ hj
    exact (h₁.get hj hm).trans (h₂.get hm hk)
  have hinc := map_markedNegative S s.reverse (fun q hq => hs q (List.mem_reverse.mp hq))
  have hrefl : List.Forall₂ (fun f g : Amp => f =ᵐ[volume] g) z z :=
    List.forall₂_same.mpr fun _ _ => EventuallyEq.rfl
  simp only [meshLetters, waitPalLetters, List.map_append, halfWaitLetters_neg,
    List.map_reverse, z, List.append_assoc] at *
  exact List.rel_append hinc <|
    List.rel_append (hpos ha) <| List.rel_append (List.rel_reverse (hpos ha)) <|
    List.rel_append (hpos hb) <| List.rel_append (List.rel_reverse (hpos hb)) <|
    List.rel_append (hneg ha) <| List.rel_append (List.rel_reverse (hneg ha)) <|
    List.rel_append (hneg hb) <| List.rel_append (List.rel_reverse (hneg hb)) hrefl

/-- The prescribed centered characteristic functions on fixed marked words
of every regular history, at the original physical scale. -/
def MarkedCharacteristics (w : Field x) (e : Canonical.Background x)
    (S : History → Tangent) : Prop :=
  ∀ d, Canonical.Regular e d → ∀ s : List (History × Amp),
    (∀ a ∈ s, Mark d a.1 ∧ Probe c a.2) →
    Tendsto (fun L : ℝ => ev x.o (s.map (fluctuation w L)).prod) atTop
      (𝓝 (gaussianWord (s.map fun a => (S a.1).inverse a.2)))

/-- The certified trajectory statement supplies the bounded characteristic
functions on each regular history, with the original centering. -/
theorem markedCharacteristics_of_trajectories (w : Field x) (e : Canonical.Background x)
    (S : History → Tangent) (hS : Canonical.Trajectories w e S) : MarkedCharacteristics w e S := by
  intro d hd q hq
  let hn := q.map Prod.fst
  let fn := q.map Prod.snd
  have hz : q = hn.zip fn := List.zip_of_prod rfl rfl
  have hWord := (hS.2 {d} (Or.inr ⟨d, hd, rfl⟩)).2 fn (by
    rintro f hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    exact (hq p hp).2)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hWord ε hε] with L hL
  have hL := hL d (Set.mem_singleton d) hn (by simp [hn, fn]) (by
    rintro h hh
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hh
    exact (hq p hp).1)
  rw [← hz] at hL
  rw [dist_eq_norm]
  exact hL.2.1

/-- The fixed-node commutator on every prescribed incident word follows from
the centered characteristic functions on the same background. -/
theorem meshCommutator_of_characteristics (w : Field x) (e : Canonical.Background x)
    (S : History → Tangent) (hS : MarkedCharacteristics w e S)
    (d : History) (hd : Canonical.Regular e d) (i : ℕ) (hi : i < d.length)
    (R : ℝ → Tangent)
    (hFactor : ∀ t ∈ uIcc 0 (waitTime d i), ∀ f, Amplitude f →
      (S (atDate d i t)).inverse f =ᵐ[volume]
        (S (d.take i)).inverse ((R t).inverse f))
    (P : ScalarModel.Partition (interior d i)) (a b : Fin P.n → Amp)
    (ha : ∀ j, Annular (a j)) (hb : ∀ j, Annular (b j))
    (s : List (History × Amp)) (hs : ∀ q ∈ s, Mark d q.1 ∧ Probe c q.2) :
    Tendsto (fun L : ℝ => ev (incidentWord w L s) (meshCommutator w d i L P a b)) atTop
      (𝓝 (causalWeylPhase (ampLp (transportedWaitSum P R a))
        (ampLp (transportedWaitSum P R b)))) := by
  let q := s.reverse.map negativeLetter ++ meshLetters d i P a b ++ s
  have hq : ∀ p ∈ q, Mark d p.1 ∧ Probe c p.2 := by
    intro p hp
    simp only [q, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      exact ⟨(hs r (List.mem_reverse.mp hr)).1, probe_negative (hs r (List.mem_reverse.mp hr)).2⟩
    · exact meshLetters_marked d i hi P a b ha hb p hp
    · exact hs p hp
  have hWord := hS d hd q hq
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hWord ε hε, eventually_gt_atTop (0 : ℝ)] with L hL hpos
  have hG := markedMesh_gaussian d i P a b ha hb S R hFactor s (fun p hp => (hs p hp).2.1)
  change gaussianWord (q.map fun p => (S p.1).inverse p.2) = _ at hG
  rw [meshCommutator_eq_markedWord w d i hi hpos P a b ha hb s (fun p hp => (hs p hp).2.1),
    dist_eq_norm, ← hG]
  simpa only [dist_eq_norm] using hL


/-- The classical Peierls identification and the bounded characteristic
functions give the physical phase test in the prescribed order of limits. -/
theorem phaseTest_of_characteristics (w : Field x) (e : Canonical.Background x)
    (S : History → Tangent) (hS : MarkedCharacteristics w e S)
    (d : History) (hd : Canonical.Regular e d) (i : ℕ) (hi : i < d.length)
    (R : ℝ → Tangent)
    (hFactor : ∀ t ∈ uIcc 0 (waitTime d i), ∀ f, Amplitude f →
      (S (atDate d i t)).inverse f =ᵐ[volume]
        (S (d.take i)).inverse ((R t).inverse f))
    {f g : ℝ → Amp} {p : ℝ}
    (hf : ContinuousOn (fun t => ampLp ((R t).inverse (f t))) (uIcc 0 (waitTime d i)))
    (hg : ContinuousOn (fun t => ampLp ((R t).inverse (g t))) (uIcc 0 (waitTime d i)))
    (hp : p = 2 * c.hbar * (⟪∫ t in 0..waitTime d i, ampLp ((R t).inverse (f t)),
      ∫ t in 0..waitTime d i, ampLp ((R t).inverse (g t))⟫_ℂ).im) :
    PhaseTest w d i f g p :=
  phaseTest_of_mesh_ordered w d i R hf hg hp
    (meshCommutator_of_characteristics w e S hS d hd i hi R hFactor)

end QG.Scalar.Fields
