import QG.Scalar.BlackHoles.Records.Memory.PeakRead
import QG.Scalar.BlackHoles.Records.Histories.RunClock
import QG.Scalar.BlackHoles.Records.Memory.RunSizes
import QG.Scalar.BlackHoles.Records.Histories.ThermalPeakEntropy
import QG.Scalar.BlackHoles.Records.Histories.ThermalScheduleBounds
import QG.Scalar.BlackHoles.Records.Memory.Triangle
import QG.Scalar.BlackHoles.Records.Histories.Timing
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Entropy on the actual dated cuts of one installed record. -/

noncomputable section
open Filter
open scoped Classical ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven

section Dates

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape}

/-- Count released ports using the same dates as the actual radiation tape. -/
def measuredPrefixLength (L : Route t) (y : ℝ) : ℕ :=
  (Finset.univ.filter (fun u : t.Port => L.recv u / R ^ 3 ≤ y)).card

theorem measuredPrefixLength_le_total (L : Route t) (y : ℝ) :
    measuredPrefixLength L y ≤ t.slots * t.rounds := by
  simpa only [measuredPrefixLength, Fintype.card_fin] using
    (Finset.card_le_univ (Finset.univ.filter (fun u : t.Port => L.recv u / R ^ 3 ≤ y)))

theorem measuredPrefixLength_lt_iff (L : Route t) (hR : 0 < R) (y : ℝ) (u : t.Port) :
    u.val < measuredPrefixLength L y ↔ L.recv u / R ^ 3 ≤ y := by
  let S := Finset.univ.filter (fun u : t.Port => L.recv u / R ^ 3 ≤ y)
  have hmono : StrictMono (fun u : t.Port => L.recv u / R ^ 3) :=
    fun _ _ huv => div_lt_div_of_pos_right (L.delivered.1 huv) (pow_pos hR 3)
  have hIic : (Finset.univ.filter (fun j : t.Port => j ≤ u)).card = u.val + 1 := by
    rw [show (Finset.univ.filter (fun j : t.Port => j ≤ u)) = Finset.Iic u by ext j; simp]
    simp
  have hIio : (Finset.univ.filter (fun j : t.Port => j < u)).card = u.val := by
    rw [show (Finset.univ.filter (fun j : t.Port => j < u)) = Finset.Iio u by ext j; simp]
    simp
  constructor
  · intro hu
    by_contra! hn
    have hs : S ⊆ Finset.univ.filter (fun j : t.Port => j < u) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra! h
      exact (not_le_of_gt (hn.trans_le (hmono.monotone h))) (Finset.mem_filter.mp hj).2
    have hc := Finset.card_le_card hs
    rw [hIio] at hc
    exact (not_le_of_gt hu) hc
  · intro hu
    have hs : Finset.univ.filter (fun j : t.Port => j ≤ u) ⊆ S := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hmono.monotone (Finset.mem_filter.mp hj).2).trans hu⟩
    have hc := Finset.card_le_card hs
    rw [hIic] at hc
    exact hc

/-- Every nonempty chronological prefix is attained at its last port's
actual receive date. -/
theorem measuredPrefixLength_recv (L : Route t) (hR : 0 < R) (u : t.Port) :
    measuredPrefixLength L (L.recv u / R ^ 3) = u.val + 1 := by
  unfold measuredPrefixLength
  have hh : (Finset.univ.filter (fun j : t.Port => L.recv j / R ^ 3 ≤ L.recv u / R ^ 3)) =
      Finset.Iic u := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
      div_le_div_iff_of_pos_right (pow_pos hR 3), L.delivered.1.le_iff_le]
  rw [hh]
  simp

/-- Date of an attained prefix on the detector clock. -/
theorem measuredPrefixDate_recv (L : Route t) (hR : 0 < R) (u : t.Port) :
    L.recv u / R ^ 3 - thermalPrefixDate t (measuredPrefixLength L (L.recv u / R ^ 3)) =
      (L.recv u - t.date u + 3) / R ^ 3 := by
  rw [measuredPrefixLength_recv L hR u, thermalPrefixDate_port t hR u, loadTime]
  field_simp [hR.ne']
  ring

/-- The exact thermal date comparison pays only the receiver flight delay
and the fixed offset already present in the physical schedule. -/
theorem measuredPrefixDate_recv_bound (L : Route t) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q)
    (u : t.Port) :
    |L.recv u / R ^ 3 - thermalPrefixDate t (measuredPrefixLength L (L.recv u / R ^ 3))| ≤
      (9 * Lw d R + 3) / R ^ 3 := by
  rw [measuredPrefixDate_recv L hR u, abs_div, abs_of_pos (pow_pos hR 3)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    exact add_le_add (route_receive_bound L hR hm u).2 le_rfl)) (pow_nonneg hR.le _)

/-- An actual cut from the admission date onward contains all the old digits
and all modes of exactly the released chronological prefix. -/
theorem measuredCut_mem_iff (D₀ : Receiver t L P) (hR : 0 < R) {y : ℝ} (hy : 120 ≤ y)
    (j : Fin P.n) :
    j ∈ P.through y ↔ j ∈ D₀.old ∨
      ∃ u : t.Port, u.val < measuredPrefixLength L y ∧ ∃ k, D₀.fresh u k = j := by
  by_cases hj : j ∈ D₀.old
  · have hd := (D₀.oldDates j hj).trans hy
    simp [Tape.through, hj, hd]
  · have hnew : j ∈ Set.range (Function.uncurry D₀.fresh) := by
      by_contra hn
      exact hj ((Set.ext_iff.mp D₀.split j).mpr hn)
    obtain ⟨⟨u, k⟩, hjk⟩ := hnew
    change D₀.fresh u k = j at hjk
    subst j
    simp only [Tape.through, Finset.mem_filter, Finset.mem_univ,
      true_and, D₀.newDates, hj, false_or]
    rw [← measuredPrefixLength_lt_iff L hR y u]
    constructor
    · exact fun hu => ⟨u, hu, k, rfl⟩
    · rintro ⟨v, hv, l, hl⟩
      have he : (v, l) = (u, k) := D₀.distinct hl
      rw [show v = u from congrArg Prod.fst he] at hv
      exact hv

end Dates

section GramRestriction

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem sameRead_of_ket_density {a b : State (Register ι)}
    (he : ∀ i j : ι, ⟪ket i, densityOperator a (ket j)⟫_ℂ =
      ⟪ket i, densityOperator b (ket j)⟫_ℂ) (T : Op (Register ι)) : a.read T = b.read T := by
  have hd := op_ext_ket (S := densityOperator a) (T := densityOperator b) he
  have hout (x y : (Register ι).E) : a.read (ScalarModel.outer x y) = b.read (ScalarModel.outer x y) := by
    rw [← densityOperator_entry, ← densityOperator_entry, hd]
  refine (testSquares b.trace_one.summable a.trace_one.summable (fun x y => ?_) T).tsum_eq
  have h := readSum a (ScalarModel.outer x y)
  rwa [hout x y] at h

private theorem normalizedPSD_ket (G : Matrix ι ι ℂ) (hG : G.PosSemidef)
    (hw : 0 < G.trace.re) (i j : ι) :
    ⟪ket i, densityOperator (normalizedPSDState G hG hw) (ket j)⟫_ℂ =
      (G.trace.re : ℂ)⁻¹ * G i j := by
  let b := EuclideanSpace.basisFun ι ℂ
  change ⟪b i, (densityOperator (normalizedPSDState G hG hw)).toLinearMap (b j)⟫_ℂ = _
  rw [normalizedPSDState_densityOperator]
  change ⟪b i, Matrix.toLin b.toBasis b.toBasis (((G.trace.re : ℂ)⁻¹) • G) (b j)⟫_ℂ = _
  rw [← b.repr_apply_apply, ← b.coe_toBasis_repr_apply]
  change b.toBasis.repr (Matrix.toLin b.toBasis b.toBasis
    (((G.trace.re : ℂ)⁻¹) • G) (b.toBasis j)) i = _
  rw [← LinearMap.toMatrix_apply, LinearMap.toMatrix_toLin]
  rfl

private theorem gramRestriction_label (e : κ ↪ ι) (G : Matrix ι ι ℂ) (K : Matrix κ κ ℂ)
    (hG : G.PosSemidef) (hK : K.PosSemidef) (hweight : G.trace.re = K.trace.re)
    (hw : 0 < K.trace.re) (hin : ∀ i j, G (e i) (e j) = K i j)
    (hzero : ∀ i j, (i ∉ Set.range e ∨ j ∉ Set.range e) → G i j = 0) :
    Reduced (isometry (labelIso e)) (normalizedPSDState K hK hw)
      (normalizedPSDState G hG (hweight.symm ▸ hw)) := by
  let E := labelIso e
  let a := normalizedPSDState K hK hw
  let b := normalizedPSDState G hG (hweight.symm ▸ hw)
  obtain ⟨q, hq⟩ := channelState (inclusionChannel E) a
  have hr : Reduced (isometry E) a q := fun T => by rw [← inclusion_pull]; exact (hq T).symm
  have hAdj (i : κ) : E.toContinuousLinearMap.adjoint (ket (e i)) = ket i := by
    rw [← labelIso_ket e i, adjointIso]
  have hzeroAdj (j : ι) (hj : j ∉ Set.range e) : E.toContinuousLinearMap.adjoint (ket j) = 0 := by
    apply eqByTotal (ket_total κ)
    intro i
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    change ⟪labelIso e (ket i), ket j⟫_ℂ = 0
    rw [labelIso_ket, ket_inner, ite_eq_right (fun he => hj ⟨i, he⟩)]
  have hentry (i j : ι) :
      ⟪ket i, densityOperator q (ket j)⟫_ℂ = ⟪ket i, densityOperator b (ket j)⟫_ℂ := by
    rw [densityOperator_entry, hr, normalizedPSD_ket, hweight]
    have he (T U : (Register ι).E) : isometry E (ScalarModel.outer T U) =
        ScalarModel.outer (E.toContinuousLinearMap.adjoint T) (E.toContinuousLinearMap.adjoint U) := by
      apply ContinuousLinearMap.ext
      intro x
      change E.toContinuousLinearMap.adjoint (ScalarModel.outer T U (E x)) = _
      simp only [ScalarModel.outer, InnerProductSpace.rankOne_apply, map_smul, ContinuousLinearMap.adjoint_inner_left]
      rfl
    rw [he]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨i', rfl⟩ := hi
      by_cases hj : j ∈ Set.range e
      · obtain ⟨j', rfl⟩ := hj
        rw [hAdj, hAdj, ← densityOperator_entry, normalizedPSD_ket, hin]
      · rw [hzeroAdj j hj, hzero _ _ (.inr hj)]
        simp [ScalarModel.outer, Density.read]
    · rw [hzeroAdj i hi, hzero _ _ (.inl hi)]
      simp [ScalarModel.outer, Density.read]
  exact fun T => (sameRead_of_ket_density hentry T).symm.trans (hr T)

private theorem binaryGram_entropy_loss (label : ι → Fin 2) (U : Matrix κ ι ℂ)
    (hW : (Uᴴ * U).trace.re = 1)
    (hK : 0 < ((gramBinColumn label 0 U)ᴴ * gramBinColumn label 0 U).trace.re) :
    let G := Uᴴ * U
    let K := (gramBinColumn label 0 U)ᴴ * gramBinColumn label 0 U
    let a := normalizedPSDState G (Matrix.posSemidef_conjTranspose_mul_self U)
      (hW.symm ▸ zero_lt_one)
    let b := normalizedPSDState K (Matrix.posSemidef_conjTranspose_mul_self _) hK
    |entropy a - entropy b| ≤ Real.log 2 + (1 - K.trace.re) * Real.log (Fintype.card κ) := by
  intro G K a b
  let hw : 0 < (Uᴴ * U).trace.re := hW.symm ▸ zero_lt_one
  let q := gramBinProbability label 1 U
  let c := gramBinState label 1 U hw
  have hmass : gramBinProbability label 0 U + q = 1 := by
    have h := congrArg (fun N : Matrix ι ι ℂ => N.trace.re) (gramBinColumn_gram_sum label U)
    simp only [pinchMatrix_trace, Fin.sum_univ_two, Matrix.trace_add, Complex.add_re, hW] at h
    simpa only [gramBinProbability, q, hW, div_one] using h
  have hp₀ : 0 ≤ gramBinProbability label 0 U := by
    unfold gramBinProbability
    exact div_nonneg hK.le hw.le
  have hq : 0 ≤ q := by
    unfold q gramBinProbability
    exact div_nonneg (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1 hw.le
  have hqK : q = 1 - K.trace.re := by
    have h : gramBinProbability label 0 U = K.trace.re := by simp [gramBinProbability, K, hW]
    linarith only [hmass, h]
  have hstate : gramBinState label 0 U hw = b := dite_eq_left hK
  have hentropy (j : Fin 2) : entropy (gramBinState label j U hw) ≤ Real.log (Fintype.card κ) := by
    unfold gramBinState
    split
    · exact (entropy_normalizedGram_le_log_cards _ ‹_›).trans (min_le_right _ _)
    · exact (entropy_normalizedGram_le_log_cards U hw).trans (min_le_right _ _)
  have ha := entropy_normalizedGram_binned (by decide : 0 < 2) label U hw
  dsimp only at ha
  rw [Fin.sum_univ_two, hstate] at ha
  have hb₀ := (finiteEntropy b).2.1
  have hc₀ := (finiteEntropy c).2.1
  have hb₁ : entropy b ≤ Real.log (Fintype.card κ) := hstate ▸ hentropy 0
  have hc₁ : entropy c ≤ Real.log (Fintype.card κ) := hentropy 1
  have hlabel : (∑ j, entropyWeight (gramBinProbability label j U)) ≤ Real.log 2 := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using entropy_le_log_card (gramBinProbability label · U)
      (fun j => Fin.cases hp₀ (fun j => Fin.eq_zero j ▸ hq) j) (by rwa [Fin.sum_univ_two])
  have hl := ha.1
  have hr := ha.2.trans (add_le_add_right hlabel _)
  change _ - Real.log 2 ≤ entropy a at hl
  change entropy a ≤ _ at hr
  have hp₀eq : gramBinProbability label 0 U = 1 - q := by linarith only [hmass]
  rw [hp₀eq] at hl hr
  change (1 - q) * entropy b + q * entropy c - Real.log 2 ≤ entropy a at hl
  change entropy a ≤ (1 - q) * entropy b + q * entropy c + Real.log 2 at hr
  rw [← hqK]
  refine abs_le.mpr ⟨?_, ?_⟩
  · nlinarith only [hl, mul_le_mul_of_nonneg_left hb₁ hq, mul_nonneg hq hc₀]
  · nlinarith only [hr, mul_le_mul_of_nonneg_left hc₁ hq, mul_nonneg hq hb₀]

end GramRestriction

section Bare

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)
variable {A : Type} [Fintype A]

/-- The full bare prefix has one column per received history and old
coordinate, with no deletion at level zero. -/
def bareMeasuredEntropy (m : ℕ) (τ : Path t) (z : Draw t)
    (V : Matrix (Fin (D d R s₀)) A ℂ)
    (hW : let U := selectedHistoryColumn t z (fixedSuffixHistories t m τ) m V
      0 < (Uᴴ * U).trace.re) : ℝ :=
  let U := selectedHistoryColumn t z (fixedSuffixHistories t m τ) m V
  entropy (normalizedPSDState _ (Matrix.posSemidef_conjTranspose_mul_self U) hW)

/-- The normalized prefix column carries exactly the summed Born masses of
its selected histories, including level zero when that level is selected. -/
theorem selectedHistoryColumn_born_trace (z : Draw t) (S : Finset (Path t)) (m : ℕ)
    (V : Matrix (Fin (D d R s₀)) A ℂ) :
    let U := selectedHistoryColumn t z S m V
    (Uᴴ * U).trace.re = ∑ π ∈ S, matrixHistoryMass t z π m (V * Vᴴ) := by
  intro U
  rw [Matrix.trace_mul_comm Uᴴ U, selectedHistoryColumn_body_gram, Matrix.trace_blockDiagonal']
  simp only [selectedHistoryMatrix, Matrix.trace_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  let e : Fin (s₀ + 1) := ⟨prior t π m, Nat.lt_succ_of_le (by
    have hp := prior_antitone t π (Nat.zero_le m)
    rwa [prior_zero] at hp)⟩
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
  · exact congrArg Complex.re (selectedHistoryTerm_trace_eq t z π m (V * Vᴴ))
  · intro j _ hj
    have hne : prior t π m ≠ j.val := fun he => hj (Fin.ext he.symm)
    simp [selectedHistoryTerm, hne]

/-- The full bare column has exactly unit Born weight for every normalized
finite input, at every finite chronological prefix. -/
theorem bareMeasuredEntropy_weight (hR : 0 < R) (z : Draw t) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t) (V : Matrix (Fin (D d R s₀)) A ℂ)
    (hV : (Vᴴ * V).trace = 1) :
    let U := selectedHistoryColumn t z (fixedSuffixHistories t m τ) m V
    (Uᴴ * U).trace.re = 1 := by
  intro U
  rw [selectedHistoryColumn_born_trace,
    fixedSuffixHistories_sum_eq t m hm τ (fun π => matrixHistoryMass t z π m (V * Vᴴ)),
    matrixHistoryMass_sum t hR z _ (by rwa [Matrix.trace_mul_comm]) hm,
    div_self (by unfold continuationCount; positivity)]
  intro π π' he
  have h := congrArg (fun N => N.trace.re)
    (selectedHistoryTerm_eq_of_prefix_agrees t z hm he (prior t π m) (V * Vᴴ))
  rw [selectedHistoryTerm_trace_eq,
    show (selectedHistoryTerm t z π' m (prior t π m) (V * Vᴴ)).trace.re =
      (selectedHistoryTerm t z π' m (prior t π' m) (V * Vᴴ)).trace.re by
        rw [prior_eq_of_prefix_agrees t he], selectedHistoryTerm_trace_eq] at h
  exact h

/-- The omitted Born mass is exactly the zero-end weight among the fixed
suffix representatives. Surprisal overflow is part of the retained column. -/
theorem retainedMeasuredEntropy_loss (hR : 0 < R) (z : Draw t) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t) (V : Matrix (Fin (D d R s₀)) A ℂ)
    (hV : (Vᴴ * V).trace = 1) :
    let U := selectedHistoryColumn t z (historyScoreGridPaths t m τ) m V
    1 - (Uᴴ * U).trace.re = ∑ π ∈ (fixedSuffixHistories t m τ).filter (fun π => prior t π m = 0),
      matrixHistoryMass t z π m (V * Vᴴ) := by
  intro U
  rw [selectedHistoryColumn_born_trace, ← bareMeasuredEntropy_weight t hR z hm τ V hV,
    selectedHistoryColumn_born_trace, historyScoreGridPaths]
  have hs := Finset.sum_filter_add_sum_filter_not (s := fixedSuffixHistories t m τ)
    (fun π => 0 < prior t π m) (fun π => matrixHistoryMass t z π m (V * Vᴴ))
  simp only [not_lt, Nat.le_zero] at hs
  linarith only [hs]

/-- The setting-average discarded Born mass is the exact zero-end path event. -/
theorem retainedMeasuredEntropy_loss_average (hR : 0 < R) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t) (V : Matrix (Fin (D d R s₀)) A ℂ)
    (hV : (Vᴴ * V).trace = 1) :
    let W (z : Draw t) := selectedHistoryColumn t z (historyScoreGridPaths t m τ) m V
    realAverage (fun z => 1 - ((W z)ᴴ * W z).trace.re) =
      pathEventWeight t (fun π => prior t π m = 0) := by
  intro W
  have hfun : (fun z => 1 - ((W z)ᴴ * W z).trace.re) =
      (fun z => ∑ π ∈ (fixedSuffixHistories t m τ).filter (fun π => prior t π m = 0),
        matrixHistoryMass t z π m (V * Vᴴ)) :=
    funext fun z => retainedMeasuredEntropy_loss t hR z hm τ V hV
  rw [hfun, realAverage_formula, Finset.sum_comm, Finset.sum_div]
  calc
    _ = ∑ π ∈ (fixedSuffixHistories t m τ).filter (fun π => prior t π m = 0), pathLaw t π m := by
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [← realAverage_formula]
      exact matrixHistoryMass_average t hR π hm _ (Matrix.posSemidef_self_mul_conjTranspose V)
        (by rwa [Matrix.trace_mul_comm])
    _ = _ := historySelection_weight_eq t hR hm τ _
      (fun _ _ hp => by rw [prior_eq_of_prefix_agrees t hp])

/-- Finite-draw simultaneous control at every prefix. The event uses the
original input matrix and the actual Born normalization at each prefix. -/
theorem retainedMeasuredEntropy_loss_all (hR : 0 < R) {last : ℕ}
    (hlast : last ≤ t.slots * t.rounds) (τ : Path t) (V : Matrix (Fin (D d R s₀)) A ℂ)
    (hV : (Vᴴ * V).trace = 1) {q g : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hpath : ∀ m ≤ last, pathEventWeight t (fun π => prior t π m = 0) ≤ g) :
    1 - ((last + 1 : ℝ) * (g / q)) ≤ probabilityOf (fun z : Draw t => ∀ m ≤ last,
      let W := selectedHistoryColumn t z (historyScoreGridPaths t m τ) m V
      0 < (Wᴴ * W).trace.re ∧ 1 - (Wᴴ * W).trace.re ≤ q) := by
  let : NeZero t.modulus := ⟨(Nat.zero_lt_of_lt t.layers.choose_spec.2.1).ne'⟩
  let loss (m : ℕ) (z : Draw t) :=
    1 - ((selectedHistoryColumn t z (historyScoreGridPaths t m τ) m V)ᴴ *
      selectedHistoryColumn t z (historyScoreGridPaths t m τ) m V).trace.re
  let good (m : Fin (last + 1)) (z : Draw t) := loss m.val z ≤ q
  have hn (m : ℕ) (hm : m ≤ last) (z : Draw t) : 0 ≤ loss m z := by
    dsimp only [loss]
    rw [retainedMeasuredEntropy_loss t hR z (hm.trans hlast) τ V hV]
    exact Finset.sum_nonneg fun π _ => matrixHistoryMass_nonneg t z π m _
      (Matrix.posSemidef_self_mul_conjTranspose V)
  have hs (m : Fin (last + 1)) : probabilityOf (fun z => ¬ good m z) ≤ g / q := by
    have hm := Nat.le_of_lt_succ m.isLt
    have h := probabilityOf_markov (loss m.val) (hn m.val hm) hq
    rw [← realAverage_formula] at h
    dsimp only [loss] at h
    rw [retainedMeasuredEntropy_loss_average t hR (hm.trans hlast) τ V hV] at h
    exact (probabilityOf_mono (fun z hz => (lt_of_not_ge hz).le)).trans
      (h.trans (div_le_div_of_nonneg_right (hpath m.val hm) hq.le))
  refine (probabilityOf_forall_fintype_lower good (fun _ => g / q) hs ?_).trans
    (probabilityOf_mono fun z hz m hm => ?_)
  · simp [nsmul_eq_mul]
  · have h := hz ⟨m, Nat.lt_succ_of_le hm⟩
    change loss m z ≤ q at h
    exact ⟨by dsimp only [loss] at h; linarith only [h, hq₁], h⟩

/-- The actual zero-end Born loss is at most `R^(-3/2)` on a single good
setting event across all live prefixes, for every supplied normalized input. -/
theorem retainedMeasuredEntropy_loss_eventually {M B : ℝ}
    (hM : d.θ ≤ M) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
      ∀ {last : ℕ}, last ≤ t.slots * t.rounds → thermalPrefixDate t last ≤ t.endDate →
      ∀ {A : Type} [Fintype A] (τ : Path t) (V : Matrix (Fin (D d R s₀)) A ℂ),
        (Vᴴ * V).trace = 1 → 1 - ε ≤ probabilityOf (fun z : Draw t => ∀ m ≤ last,
          let W := selectedHistoryColumn t z (historyScoreGridPaths t m τ) m V
          0 < (Wᴴ * W).trace.re ∧ 1 - (Wᴴ * W).trace.re ≤ R ^ (-3 / 2 : ℝ)) := by
  have hθ := d.positive.2.2.2.1.1
  obtain ⟨E, W, K, η, _, _, hK, hη, hprob⟩ :=
    thermalMassWindow_allPrefixes_uniform (d := d) (F := F) (half_pos hθ) (half_lt_self hθ) hM hB
  let c := η ^ 2 * B / (4 * K)
  let P := (d.list.card : ℝ) / d.δ * B + 1
  have hc : 0 < c := by dsimp only [c]; positivity
  have hlim := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 2)).const_mul P
  have hlim' := hlim.eventually (gt_mem_nhds (by simpa only [mul_zero] using hε))
  have hexp : ∀ᶠ R : ℝ in atTop, (2 * P) * (R ^ 12 * Real.exp (-(c * R ^ 2))) ≤ 1 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 c hc).comp
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have h' := (h.const_mul (2 * P)).eventually (gt_mem_nhds
      (show (2 * P) * 0 < (1 : ℝ) by simp))
    filter_upwards [h'] with R hR
    have he : (R ^ 2) ^ 6 = R ^ 12 := by ring
    have hle := hR.le
    change (2 * P) * ((R ^ 2) ^ (6 : ℝ) * Real.exp (-c * R ^ 2)) ≤ 1 at hle
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, he, neg_mul] at hle
    exact hle
  filter_upwards [hprob, eventually_gt_atTop (1 : ℝ), hlim', hexp] with R hprob hR hlim hexp
  intro s₀ t hstart hround last hlast hdate A _ τ V hV
  have hR₀ := zero_lt_one.trans hR
  have hj : (jMax d R : ℝ) ≤ R ^ 2 / d.δ := calc
    _ ≤ Real.log R ^ 2 / d.δ := Nat.floor_le (by positivity [d.positive.2.1])
    _ ≤ _ := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Real.log_nonneg hR.le)
        ((Real.log_le_sub_one_of_pos hR₀).trans (by linarith)) 2) d.positive.2.1.le
  have hslots : (t.slots : ℝ) ≤ (d.list.card : ℝ) / d.δ * R ^ 2 := by
    rw [thermalSlots_card t, Nat.cast_mul]
    calc
      _ ≤ (d.list.card : ℝ) * (R ^ 2 / d.δ) := mul_le_mul_of_nonneg_left hj (by positivity)
      _ = _ := by ring
  have hports : (last : ℝ) + 1 ≤ P * R ^ 4 := calc
    _ ≤ (t.slots : ℝ) * t.rounds + 1 := by exact_mod_cast Nat.add_le_add_right hlast 1
    _ ≤ ((d.list.card : ℝ) / d.δ * R ^ 2) * (B * R ^ 2) + R ^ 4 :=
      add_le_add (mul_le_mul hslots hround (by positivity) (by positivity [d.positive.2.1])) (one_le_pow₀ hR.le)
    _ = _ := by dsimp only [P]; ring
  have hq : 0 < R ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos hR₀ _
  have hq₁ : R ^ (-3 / 2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hR (by norm_num)
  have hpath (m : ℕ) (hm : m ≤ last) :
      pathEventWeight t (fun π => prior t π m = 0) ≤ (R ^ 8)⁻¹ := by
    have hdate' := (thermalPrefixDate_monotone t hR₀ hm).trans hdate
    have hrange := scheduleFlow_mem_massInterval t hstart (thermalPrefixDate_mem t hR₀ le_rfl hdate')
    have h := hprob t hstart hround (hm.trans hlast) hdate' hrange.1 hη.le le_rfl
    have hfloor : 0 < thermalMassFloor d (d.θ / 2) R :=
      Nat.ceil_pos.mpr (by positivity [d.positive.2.1])
    have hsub (π : Path t) (hzero : prior t π m = 0) : ∃ j : Fin (m + 1),
        prior t π j.val < thermalMassFloor d (d.θ / 2) R ∨
        (η * (B * R ^ 2) + E) * Real.exp W <
          |d.δ * (prior t π j.val : ℝ) - thermalPrefixReference t j.val| :=
      ⟨⟨m, Nat.lt_succ_self _⟩, .inl (by rwa [hzero])⟩
    refine (pathEventWeight_mono t hR₀ (fun π _ hz => hsub π hz)).trans ?_
    have hcR : η ^ 2 * (B * R ^ 2) / (4 * K) = c * R ^ 2 := by dsimp only [c]; ring
    rw [hcR] at h
    refine h.trans ?_
    rw [← one_div]
    apply (le_div_iff₀ (pow_pos hR₀ 8)).mpr
    have hmR := (add_le_add (Nat.cast_le.mpr hm : (m : ℝ) ≤ last) (le_refl (1 : ℝ))).trans hports
    calc
      _ ≤ (P * R ^ 4) * (2 * Real.exp (-(c * R ^ 2))) * R ^ 8 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmR (by positivity)) (pow_nonneg hR₀.le _)
      _ = _ := by ring
      _ ≤ 1 := hexp
  have hgood := retainedMeasuredEntropy_loss_all t hR₀ hlast τ V hV hq hq₁ hpath
  have hcost : ((last : ℝ) + 1) * ((R ^ 8)⁻¹ / R ^ (-3 / 2 : ℝ)) ≤ ε := by
    have hcost := mul_le_mul_of_nonneg_right hports (show 0 ≤ (R ^ 8)⁻¹ / R ^ (-3 / 2 : ℝ) by positivity)
    refine hcost.trans ?_
    have he : R ^ 4 * ((R ^ 8)⁻¹ / R ^ (-3 / 2 : ℝ)) = R ^ (-(5 / 2) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg hR₀.le,
        ← Real.rpow_sub hR₀, ← Real.rpow_add hR₀]
      norm_num
    rw [mul_assoc, he]
    exact hlim.le
  exact (sub_le_sub_left hcost _).trans hgood

/-- Removing zero-end histories from the full bare column costs at most one
binary label entropy plus the discarded Born mass times the body log rank. -/
theorem measuredEntropy_discard (hR : 0 < R) (z : Draw t) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t) (V : Matrix (Fin (D d R s₀)) A ℂ)
    (hV : (Vᴴ * V).trace = 1)
    (hK : let W := selectedHistoryColumn t z (historyScoreGridPaths t m τ) m V
      0 < (Wᴴ * W).trace.re) :
    let W := selectedHistoryColumn t z (historyScoreGridPaths t m τ) m V
    let hU : 0 < ((selectedHistoryColumn t z (fixedSuffixHistories t m τ) m V)ᴴ *
      selectedHistoryColumn t z (fixedSuffixHistories t m τ) m V).trace.re :=
      (bareMeasuredEntropy_weight t hR z hm τ V hV).symm ▸ zero_lt_one
    |bareMeasuredEntropy t m τ z V hU - thermalPeakRetainedEntropy t m τ z V hK| ≤
      Real.log 2 + (1 - (Wᴴ * W).trace.re) *
        Real.log (Fintype.card (Σ e : Fin (s₀ + 1), Fin (D d R e.val))) := by
  intro W hU
  let S := fixedSuffixHistories t m τ
  let T := historyScoreGridPaths t m τ
  let U := selectedHistoryColumn t z S m V
  let label (j : ↥S × A) : Fin 2 := if 0 < prior t j.1.val m then 0 else 1
  let e : (↥T × A) ↪ (↥S × A) :=
    ⟨fun j => (⟨j.1.val, (Finset.mem_filter.mp j.1.property).1⟩, j.2), by
      intro i j h
      exact Prod.ext (Subtype.ext (congrArg (fun v : ↥S × A => v.1.val) h)) (congrArg (fun v : ↥S × A => v.2) h)⟩
  have hrange (j : ↥S × A) : j ∈ Set.range e ↔ label j = 0 := by
    constructor
    · rintro ⟨j, rfl⟩
      exact ite_eq_left (Finset.mem_filter.mp j.1.property).2
    · intro hj
      have hj' : 0 < prior t j.1.val m := by
        by_contra h
        simp [label, h] at hj
      exact ⟨(⟨j.1.val, Finset.mem_filter.mpr ⟨j.1.property, hj'⟩⟩, j.2), rfl⟩
  let G := (gramBinColumn label 0 U)ᴴ * gramBinColumn label 0 U
  let K := Wᴴ * W
  have hin (i j : ↥T × A) : G (e i) (e j) = K i j := by
    dsimp only [G]
    rw [gramBinColumn_gram_apply, ite_eq_left ⟨(hrange _).mp ⟨i, rfl⟩, (hrange _).mp ⟨j, rfl⟩⟩]
    rfl
  have hzero (i j : ↥S × A) (hij : i ∉ Set.range e ∨ j ∉ Set.range e) : G i j = 0 := by
    dsimp only [G]
    rw [gramBinColumn_gram_apply]
    exact ite_eq_right (fun h => hij.elim (fun hi => hi ((hrange i).mpr h.1))
      (fun hj => hj ((hrange j).mpr h.2)))
  have htrace : G.trace.re = K.trace.re := by
    apply congrArg Complex.re
    change (∑ i, G i i) = ∑ i, K i i
    have heq : (∑ i ∈ Finset.univ.map e, G i i) = ∑ i, K i i := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ => hin j j
    refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) ?_).symm.trans heq
    intro j _ hj
    exact hzero j j (.inl (fun ⟨a, ha⟩ => hj (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)))
  have hG : 0 < G.trace.re := htrace.symm ▸ hK
  have hred := gramRestriction_label e G K (Matrix.posSemidef_conjTranspose_mul_self _)
    (Matrix.posSemidef_conjTranspose_mul_self _) htrace hK hin hzero
  have he := congrArg ENNReal.toReal (vonNeumann_isometry (labelIso e) hred)
  have h := binaryGram_entropy_loss label U (bareMeasuredEntropy_weight t hR z hm τ V hV) hG
  change |bareMeasuredEntropy t m τ z V hU -
    entropy (normalizedPSDState G (Matrix.posSemidef_conjTranspose_mul_self _) hG)| ≤ _ at h
  change entropy (normalizedPSDState G (Matrix.posSemidef_conjTranspose_mul_self _) hG) =
    thermalPeakRetainedEntropy t m τ z V hK at he
  rwa [he, htrace] at h

end Bare

section Physical

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- Rank of a common cut support with an explicitly supplied extension of
the installed occupied labels. The extension and the actual failure labels
both remain in the count. -/
theorem run_measuredLabels_rank (V : Run Q r) {y : ℝ}
    (labels extra : Finset (Canonical.BodyLaunch.CutString (Q.tape.through y)))
    (hlabels : labels ⊆ V.occupiedLabels (Q.tape.through y) ∪ extra) :
    labels.card ≤ ((Q.tape.through y).card + (V.oldReceipt.cap + Q.start)).choose
      (V.oldReceipt.cap + Q.start) + (V.occupiedRead.flags (Q.tape.through y)).card + extra.card :=
  (Finset.card_le_card hlabels).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (V.occupiedRank (Q.tape.through y)) _))

/-- Compare the actual and central cut entropies of one common pair of final
states. The central state may require extra occupied labels on a cut. -/
theorem run_measuredEntropy_clock (V : Run Q r) (ρ : State Letters) {η : ℝ}
    (herror : ErrorLE V.read.record.pull (V.inverse.read 0) η) (hη : η ≤ 1) :
    ∃ (α β : State Q.tape.H), Reduced V.read.record.pull ρ α ∧
      Reduced (V.inverse.read 0) ρ β ∧
      ∀ (y : ℝ) (s : Finset (Canonical.BodyLaunch.CutString (Q.tape.through y))),
        V.occupiedLabels (Q.tape.through y) ⊆ s →
        β.read (Canonical.BodyLaunch.occupiedEffect V.occupiedRead.coords (Q.tape.through y) s) = 1 →
        ∃ a b, V.read.d.size α (Q.tape.through y) a ∧
          V.read.d.size β (Q.tape.through y) b ∧
          |a - b| ≤ η * (2 + Real.log s.card - Real.log η) := by
  obtain ⟨α, hα⟩ := channelState V.read.record ρ
  have hα' : Reduced V.read.record.pull ρ α := fun T => (hα T).symm
  have hc := herror
  obtain ⟨_, D, hp, _⟩ := hc
  obtain ⟨β, hβ⟩ := channelState D ρ
  have hβ' : Reduced (V.inverse.read 0) ρ β := fun T => by rw [(hp T).2]; exact (hβ T).symm
  have hd := predual_of_error herror (Set.mem_univ ρ) hα' hβ'
  refine ⟨α, β, hα', hβ', fun y s hsub hb => ?_⟩
  let A₀ := Q.tape.through y
  let K := V.occupiedRead.coords
  have hs : α.read (Canonical.BodyLaunch.occupiedEffect K A₀ s) = 1 := by
    obtain ⟨v, hv⟩ := channelState (V.read.d.split A₀).left α
    have hv' : Reduced (V.read.d.read A₀) α v := fun T => (hv T).symm
    obtain ⟨u, hu⟩ := occupied_compress K (V.occupiedLabels A₀) (run_occupied V hα' A₀) hv'
    rw [occupiedEffect_eq, ← hv', hu]
    have hfix (z : (Register ↥(V.occupiedLabels A₀)).E) :
        projector (occupiedIso K s) (occupiedIso K (V.occupiedLabels A₀) z) =
          occupiedIso K (V.occupiedLabels A₀) z := by
      let I : ↥(V.occupiedLabels A₀) ↪ ↥s :=
        ⟨fun a => ⟨a.val, hsub a.property⟩, fun a b he => Subtype.ext (congrArg (fun j : ↥s => j.val) he)⟩
      have he : occupiedIso K (V.occupiedLabels A₀) = (occupiedIso K s).comp (labelIso I) := by
        apply LinearIsometry.toContinuousLinearMap_injective
        apply onTotal (ket_total ↥(V.occupiedLabels A₀))
        intro j
        change (K.layout A₀) (labelInclusion (V.occupiedLabels A₀) (ket j)) =
          (K.layout A₀) (labelInclusion s (labelIso I (ket j)))
        unfold labelInclusion
        erw [labelIso_ket I j, labelIso_ket, labelIso_ket]
        rfl
      rw [he]
      change occupiedIso K s ((occupiedIso K s).toContinuousLinearMap.adjoint
        (occupiedIso K s (labelIso I z))) = _
      rw [adjointIso]
      rfl
    rw [show isometry (occupiedIso K (V.occupiedLabels A₀)) (projector (occupiedIso K s)) = 1 by
      apply ContinuousLinearMap.ext
      intro z
      change (occupiedIso K (V.occupiedLabels A₀)).toContinuousLinearMap.adjoint
        (projector (occupiedIso K s) (occupiedIso K (V.occupiedLabels A₀) z)) = z
      rw [hfix, adjointIso], readOne]
  obtain ⟨a, ha, _⟩ := occupied_size K s hs
  obtain ⟨b, hb', _⟩ := occupied_size K s hb
  exact ⟨a, b, ha, hb', occupied_continuity K s hs hb ha hb' hd hη⟩

/-- Any two entropy readings of the same marginal on the same final state
agree, including for an installed layout whose carrier is not definitionally
its coordinate register. -/
theorem measuredSize_unique {P : Tape} (D₀ : Marginals P) {β : State P.H} {S : P.Part}
    {a b : ℝ} (ha : D₀.size β S a) (hb : D₀.size β S b) : a = b := by
  obtain ⟨u, hu, ha⟩ := ha
  obtain ⟨v, hv, hb⟩ := hb
  have he (q : State (D₀.H S)) : Diagonalizes u q ↔ Diagonalizes v q := by
    constructor
    · rintro ⟨he, ho⟩
      exact ⟨fun T => (hv T).trans ((hu T).symm.trans (he T)), ho⟩
    · rintro ⟨he, ho⟩
      exact ⟨fun T => (hu T).trans ((hv T).symm.trans (he T)), ho⟩
  have huve : vonNeumann u = vonNeumann v := by
    unfold vonNeumann
    apply le_antisymm
    · exact iSup_le fun q => le_iSup_of_le ⟨q.val, (he _).mp q.property⟩ le_rfl
    · exact iSup_le fun q => le_iSup_of_le ⟨q.val, (he _).mpr q.property⟩ le_rfl
  exact entropyRead_unique ha ⟨by obtain ⟨q, hq⟩ := hb.1; exact ⟨q, (he _).mpr hq⟩,
    hb.2.1, huve.trans hb.2.2⟩

/-- The exact bare Gram entropy may include a finite idle purifying the
logical input. Taking the measured marginal then costs only the idle entropy. -/
theorem measuredEntropy_remove_idle {P : Tape} {D₀ : Marginals P} (coords : Canonical.BodyLaunch.CutRead P D₀)
    {β : State P.H} {S : P.Part} {a g : ℝ}
    {v : State (D₀.H S)} (hv : Reduced (D₀.read S) β v)
    {I K : Hilbert} [FiniteDimensional ℂ I.E] (J₀ : Split (D₀.H S) I K)
    {q : State K} {u : State I} (hq : Reduced J₀.left.pull q v) (hu : Reduced J₀.right.pull q u)
    (hbare : EntropyRead q a) (hidle : entropy u ≤ g) :
    ∃ b, D₀.size β S b ∧ |b - a| ≤ g := by
  let : FiniteDimensional ℂ (D₀.H S).E :=
    FiniteDimensional.of_injective (coords.layout S).symm.toLinearEquiv.toLinearMap
      (coords.layout S).symm.injective
  let : FiniteDimensional ℂ K.E := finiteDimensional_split J₀
  have he := entropyRead_unique (finiteEntropy q) hbare
  have h' := (entropy_triangle J₀ hq hu).trans hidle
  rw [he, abs_sub_comm] at h'
  exact ⟨entropy v, ⟨v, hv, finiteEntropy v⟩, h'⟩

/-- Exact identification of the full bare Gram with a joint state whose
measured marginal is the central record on the same physical cut. -/
def MeasuredBareGram (V : Run Q r) (ρ : State Letters) (Y : Set ℝ)
    {α : Type} [Fintype α] (τ : Path Q.timing)
    (X : Matrix (Fin (D d R Q.start)) α ℂ) (hR : 0 < R) (hX : (Xᴴ * X).trace = 1)
    (g : ℝ) : Prop :=
  ∀ β, Reduced (V.inverse.read 0) ρ β → ∀ y ∈ Y,
      let m := measuredPrefixLength Q.route y
      let hU : 0 < ((selectedHistoryColumn Q.timing r (fixedSuffixHistories Q.timing m τ) m X)ᴴ *
        selectedHistoryColumn Q.timing r (fixedSuffixHistories Q.timing m τ) m X).trace.re :=
        (bareMeasuredEntropy_weight Q.timing hR r (measuredPrefixLength_le_total Q.route y) τ X hX).symm ▸
          zero_lt_one
      ∃ (v : State (V.read.d.H (Q.tape.through y))) (I K : Hilbert)
        (J₀ : Split (V.read.d.H (Q.tape.through y)) I K) (q : State K) (u : State I),
        FiniteDimensional ℂ I.E ∧ Reduced (V.read.d.past y) β v ∧
        Reduced J₀.left.pull q v ∧ Reduced J₀.right.pull q u ∧
        EntropyRead q (bareMeasuredEntropy Q.timing m τ r X hU) ∧ entropy u ≤ g

/-- On one final density, the measured cut entropies compare to the retained
bare column through three independent costs. The apparatus premise matches
an exact central reduction to the full bare Gram, optionally with an idle. -/
theorem run_measuredEntropy_retained (V : Run Q r) (ρ : State Letters)
    {Y : Set ℝ} {last : ℕ} {η g : ℝ} (hR : 0 < R) (hη : η ≤ 1)
    (herror : ErrorLE V.read.record.pull (V.inverse.read 0) η)
    (hdates : ∀ y ∈ Y, 120 ≤ y ∧ y ≤ V.read.last ∧ measuredPrefixLength Q.route y ≤ last)
    {α : Type} [Fintype α] (τ : Path Q.timing)
    (X : Matrix (Fin (D d R Q.start)) α ℂ) (hX : (Xᴴ * X).trace = 1)
    (labels : ∀ y : ℝ, Finset (Canonical.BodyLaunch.CutString (Q.tape.through y)))
    (hlabels : ∀ y ∈ Y, V.occupiedLabels (Q.tape.through y) ⊆ labels y)
    (hsupport : ∀ β, Reduced (V.inverse.read 0) ρ β → ∀ y ∈ Y,
      β.read (Canonical.BodyLaunch.occupiedEffect V.occupiedRead.coords (Q.tape.through y) (labels y)) = 1)
    (hbare : MeasuredBareGram V ρ Y τ X hR hX g)
    (hret : ∀ m ≤ last,
      0 < ((selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m X)ᴴ *
        selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m X).trace.re) :
    ∃ a : State Q.tape.H, Reduced V.read.record.pull ρ a ∧ ∀ y, ∀ hy : y ∈ Y,
      let m := measuredPrefixLength Q.route y
      let W := selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m X
      ∃ H, V.read.d.size a (Q.tape.through y) H ∧
        |H - thermalPeakRetainedEntropy Q.timing m τ r X (hret m (hdates y hy).2.2)| ≤
          η * (2 + Real.log (labels y).card - Real.log η) + g + Real.log 2 +
            (1 - (Wᴴ * W).trace.re) * Real.log (Fintype.card (Σ e : Fin (Q.start + 1), Fin (D d R e.val))) := by
  obtain ⟨a, β, ha, hb, hclock⟩ := run_measuredEntropy_clock V ρ herror hη
  refine ⟨a, ha, fun y hy => ?_⟩
  let m := measuredPrefixLength Q.route y
  have hm := measuredPrefixLength_le_total Q.route y
  have hK := hret m (hdates y hy).2.2
  obtain ⟨H, G, hH, hG, hc⟩ := hclock y (labels y) (hlabels y hy) (hsupport β hb y hy)
  obtain ⟨v, I, K, J₀, q, u, hI, hv, hq, hu, hS, hg⟩ := hbare β hb y hy
  let : FiniteDimensional ℂ I.E := hI
  obtain ⟨G', hG', hidle⟩ := measuredEntropy_remove_idle V.occupiedRead.coords hv J₀ hq hu hS hg
  have he := measuredSize_unique V.read.d hG hG'
  have hdiscard := measuredEntropy_discard Q.timing hR r hm τ X hX hK
  subst G'
  refine ⟨H, hH, ?_⟩
  exact ((abs_sub_le _ G _).trans (add_le_add hc ((abs_sub_le _ _ _).trans (add_le_add hidle hdiscard)))).trans_eq
    (by ring)

end Physical

section Rates

/-- The body side uses only the direct sum of the actual remaining levels. -/
theorem bareMeasured_log_rank {d : Mesh} {R M : ℝ} {s₀ : ℕ} (hR : 1 ≤ R)
    (hstart : massLevel d R s₀ / R ≤ M) :
    let N := Fintype.card (Σ e : Fin (s₀ + 1), Fin (D d R e.val))
    0 ≤ Real.log N ∧ Real.log N ≤ (M / d.δ + d.rate * M ^ 2) * R ^ 2 := by
  intro N
  have hR₀ := zero_lt_one.trans_le hR
  have hδ := d.positive.2.1
  have hr := d.positive.2.2.2.2.2.1
  have hs := (div_le_iff₀ hR₀).mp hstart
  have hN₀ : 0 < N := Fintype.card_pos_iff.mpr
    ⟨⟨0, ⟨0, dim_pos d R 0⟩⟩⟩
  have hN : N ≤ (s₀ + 1) * D d R s₀ := by
    dsimp only [N]
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Fin (s₀ + 1), D d R s₀ := by
        refine Finset.sum_le_sum fun e _ => ?_
        simpa only [Fintype.card_fin] using dimension_mono d hR₀ (Nat.le_of_lt_succ e.isLt)
      _ = _ := by simp
  have hlevel : (s₀ : ℝ) ≤ M / d.δ * R ^ 2 := by
    have h := hs
    unfold massLevel gap at h
    rw [← mul_div_assoc] at h
    have h := (div_le_iff₀ hR₀).mp h
    rw [show M / d.δ * R ^ 2 = ((M * R) * R) / d.δ by ring]
    exact (le_div_iff₀ hδ).mpr h
  have hD : Real.log (D d R s₀ : ℝ) ≤ d.rate * M ^ 2 * R ^ 2 := calc
    _ ≤ Real.log (Real.exp (d.rate * massLevel d R s₀ ^ 2)) :=
      Real.log_le_log (Nat.cast_pos.mpr (dim_pos d R s₀)) (Nat.floor_le (Real.exp_nonneg _))
    _ = d.rate * massLevel d R s₀ ^ 2 := Real.log_exp _
    _ ≤ d.rate * (M * R) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold massLevel gap; positivity) hs 2) hr.le
    _ = _ := by ring
  refine ⟨Real.log_nonneg (Nat.one_le_cast.mpr hN₀), ?_⟩
  calc
    _ ≤ Real.log ((s₀ + 1) * (D d R s₀ : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr hN₀) (by exact_mod_cast hN)
    _ = Real.log ((s₀ : ℝ) + 1) + Real.log (D d R s₀ : ℝ) :=
      Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (dim_pos d R s₀).ne')
    _ ≤ M / d.δ * R ^ 2 + d.rate * M ^ 2 * R ^ 2 :=
      add_le_add ((Real.log_le_sub_one_of_pos (by positivity : 0 < (s₀ : ℝ) + 1)).trans
        (by linarith only [hlevel])) hD
    _ = _ := by ring

/-- A power bound on the occupied log rank and the clock and Born errors
makes the combined loss uniformly sublinear in radius. -/
theorem eventually_measuredEntropy_normalized_budget (K g : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, 1 < R ∧ ∀ L₀ L₁ q : ℝ,
      L₀ ≤ K * R ^ (9 / 4 : ℝ) → 0 ≤ L₁ → L₁ ≤ K * R ^ (9 / 4 : ℝ) →
      0 ≤ q → q ≤ R ^ (-3 / 2 : ℝ) →
      R ^ (-3 / 2 : ℝ) * (2 + L₀ - Real.log (R ^ (-3 / 2 : ℝ))) + g + Real.log 2 + q * L₁ ≤ ε * R := by
  have hlim₀ := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (2 * K + 4)
  have hlim₁ := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 by norm_num)).const_mul (g + Real.log 2)
  have hlim := hlim₀.add hlim₁
  have hlim' := hlim.eventually (gt_mem_nhds (show (2 * K + 4) * 0 + (g + Real.log 2) * 0 < ε by
    simpa only [mul_zero, add_zero] using hε))
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlim'] with R hR hlarge
  refine ⟨hR, fun L₀ L₁ q hL₀ hL₁ hL₁' _ hq => ?_⟩
  have hR₀ := zero_lt_one.trans hR
  let P := R ^ (9 / 4 : ℝ)
  have hP : R ≤ P := by
    rw [← Real.rpow_one R] at ⊢
    exact Real.rpow_le_rpow_of_exponent_le hR.le (by norm_num)
  have hlog : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR₀).trans (by linarith)
  have hterm : 2 + L₀ - Real.log (R ^ (-3 / 2 : ℝ)) ≤ (K + 4) * P := by
    rw [Real.log_rpow hR₀]
    change L₀ ≤ K * P at hL₀
    nlinarith only [hR, hP, hlog, hL₀]
  have hdiscard : q * L₁ ≤ R ^ (-3 / 2 : ℝ) * (K * P) :=
    (mul_le_mul_of_nonneg_right hq hL₁).trans (mul_le_mul_of_nonneg_left hL₁' (by positivity))
  have hpow : R ^ (-3 / 2 : ℝ) * P = R ^ (3 / 4 : ℝ) := by
    dsimp only [P]
    rw [← Real.rpow_add hR₀]
    norm_num
  calc
    _ ≤ R ^ (-3 / 2 : ℝ) * ((K + 4) * P) + g + Real.log 2 +
        R ^ (-3 / 2 : ℝ) * (K * P) := by
      have ht := mul_le_mul_of_nonneg_left hterm (Real.rpow_nonneg hR₀.le (-3 / 2))
      exact add_le_add (add_le_add (add_le_add ht (le_refl g)) (le_refl (Real.log 2))) hdiscard
    _ = ((2 * K + 4) * R ^ (-(1 / 4) : ℝ) + (g + Real.log 2) * R ^ (-1 : ℝ)) * R := by
      have h1 : R ^ (-(1 / 4) : ℝ) * R = R ^ (3 / 4 : ℝ) := calc
        _ = R ^ (-(1 / 4) : ℝ) * R ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hR₀]; norm_num
      have h2 : R ^ (-1 : ℝ) * R = 1 := by rw [Real.rpow_neg_one, inv_mul_cancel₀ hR₀.ne']
      calc
        _ = (2 * K + 4) * (R ^ (-3 / 2 : ℝ) * P) + (g + Real.log 2) := by ring
        _ = _ := by
          rw [hpow]
          conv_rhs => rw [add_mul, mul_assoc (2 * K + 4), mul_assoc (g + Real.log 2), h1, h2, mul_one]
    _ ≤ ε * R := mul_le_mul_of_nonneg_right hlarge.le hR₀.le

end Rates

section MeasuredLimit

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}

/-- The physical-to-averaged supplier and the checked fourth centered cell
budget give the complete-error exponent used by the cut entropy limit. -/
theorem eventually_measuredEntropy_clock_premise
    (hb : QG.Canonical.BareSource.Calibration B b) (d : Mesh)
    (M : Body.Assignment f p) (A : Canonical.BH.Occupation B) {η : ℝ}
    (hη : 0 ≤ η) (hη' : η < 3 / 16) :
    ∀ᶠ R : ℝ in atTop,
      ∀ (i : Bool) (h : R ≥ A.first) (C δ : ℝ) (Q : Plan M A i h d η C δ)
        (z : Q.Settings) (V : Run Q z) (X : Channel Letters Q.tape.H),
        Canonical.GuideOffset.Window Q.radiation η → offsetAverage V.inverse V.engine.dial X.pull →
        ErrorLE V.read.record.pull X.pull (R ^ (-17 / 8 + η)) →
        (∀ v : Letters.E, ‖v‖ = 1 → comparisonCellFourth Q.load v ≤ (R ^ η) ^ 2) →
        ErrorLE V.read.record.pull (V.inverse.read 0) (R ^ (-3 / 2 : ℝ)) := by
  filter_upwards [eventually_run_clock_error hb M A d hη (ε' := 3 / 8) (by linarith)] with R hR
  intro i h C δ Q z V X W hX hPhys hCell
  simpa only [show (-15 / 8 + 3 / 8 : ℝ) = -3 / 2 by norm_num] using
    (hR i h C δ Q z V X W hX hPhys hCell).1

/-- Uniform sublinear error on the actual measured cuts of one run. The
previous clock bound supplies the complete error, the Born event supplies
the retained mass, and `MeasuredBareGram` supplies the exact apparatus
identification on the central channel, including an optional small idle. -/
theorem eventually_run_measuredEntropy_retained (K g : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ R : ℝ in atTop,
      ∀ (hR : 0 < R) (h : R ≥ A.first) (ε C δ : ℝ) (Q : Plan M A i h d ε C δ)
        (r : Q.Settings) (V : Run Q r) (ρ : State Letters),
        ErrorLE V.read.record.pull (V.inverse.read 0) (R ^ (-3 / 2 : ℝ)) →
        ∀ (Y : Set ℝ) (last : ℕ),
        (∀ y ∈ Y, 120 ≤ y ∧ y ≤ V.read.last ∧ measuredPrefixLength Q.route y ≤ last) →
        last ≤ Q.timing.slots * Q.timing.rounds →
        ∀ {α : Type} [Fintype α] (τ : Path Q.timing)
          (X : Matrix (Fin (D d R Q.start)) α ℂ) (hX : (Xᴴ * X).trace = 1),
          MeasuredBareGram V ρ Y τ X hR hX g →
          ∀ (labels : ∀ y : ℝ, Finset (Canonical.BodyLaunch.CutString (Q.tape.through y))),
          (∀ y ∈ Y, V.occupiedLabels (Q.tape.through y) ⊆ labels y ∧
            Real.log (labels y).card ≤ K * R ^ (9 / 4 : ℝ)) →
          (∀ β, Reduced (V.inverse.read 0) ρ β → ∀ y ∈ Y,
            β.read (Canonical.BodyLaunch.occupiedEffect V.occupiedRead.coords (Q.tape.through y) (labels y)) = 1) →
          Real.log (Fintype.card (Σ e : Fin (Q.start + 1), Fin (D d R e.val))) ≤ K * R ^ (9 / 4 : ℝ) →
          (∀ m ≤ last, let W := selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m X
            1 - (Wᴴ * W).trace.re ≤ R ^ (-3 / 2 : ℝ)) →
          ∃ ν : State Q.tape.H, Reduced V.read.record.pull ρ ν ∧ ∀ y ∈ Y,
            let m := measuredPrefixLength Q.route y
            let W := selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m X
            ∃ hW : 0 < (Wᴴ * W).trace.re, ∃ H, V.read.d.size ν (Q.tape.through y) H ∧
              |H - thermalPeakRetainedEntropy Q.timing m τ r X hW| ≤ a * R := by
  filter_upwards [eventually_measuredEntropy_normalized_budget K g ha] with R hbudget
  intro hR h ε C δ Q r V ρ herror Y last hdates hlast α _ τ X hX hbare labels hlabels hsupport hbody hBorn
  have hq₁ : R ^ (-3 / 2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hbudget.1 (by norm_num)
  have hret (m : ℕ) (hm : m ≤ last) :
      0 < ((selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m X)ᴴ *
        selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m X).trace.re := by
    have hm' := hBorn m hm
    linarith only [hm', hq₁]
  obtain ⟨ν, hν, hcuts⟩ := run_measuredEntropy_retained V ρ hR hq₁.le herror hdates τ X hX labels
    (fun y hy => (hlabels y hy).1) hsupport hbare hret
  refine ⟨ν, hν, fun y hy => ?_⟩
  obtain ⟨H, hH, hcmp⟩ := hcuts y hy
  let m := measuredPrefixLength Q.route y
  let W := selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m X
  have hm := (hdates y hy).2.2
  have hq : 0 ≤ 1 - (Wᴴ * W).trace.re := by
    rw [retainedMeasuredEntropy_loss Q.timing hR r (hm.trans hlast) τ X hX]
    exact Finset.sum_nonneg fun π _ => matrixHistoryMass_nonneg Q.timing r π m _
      (Matrix.posSemidef_self_mul_conjTranspose X)
  have hbody₀ : 0 ≤ Real.log (Fintype.card (Σ e : Fin (Q.start + 1), Fin (D d R e.val))) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, ⟨0, dim_pos d R 0⟩⟩⟩))
  exact ⟨hret m hm, H, hH, hcmp.trans (hbudget.2 _ _ _ (hlabels y hy).2 hbody₀ hbody hq (hBorn m hm))⟩

end MeasuredLimit

end QG.Scalar.Records
