import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralCoherentEntropy
import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralCoherentRank
import QG.Scalar.BlackHoles.Records.Histories.TerminalProbability

/-! Measured entropy above a late prefix from the Born mass of body levels
that exceed a supplied cap. -/

noncomputable section
open Filter
open scoped Classical ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

section Bare

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)
variable {I : Type} [Fintype I]

private def tailBin (m cap : ℕ) {S : Finset (Path t)} (a : ↥S × I) : Fin 2 :=
  if cap < prior t a.1.val m then 1 else 0

/-- Born mass above the body level cap in the full bare prefix column. -/
def bareMeasuredTailMass (z : Draw t) (m cap : ℕ) (τ : Path t)
    (X : Matrix (Fin (D d R s₀)) I ℂ) : ℝ :=
  gramBinProbability (tailBin t m cap) 1
    (selectedHistoryColumn t z (fixedSuffixHistories t m τ) m X)

private def capRows (d : Mesh) (R : ℝ) (s₀ cap : ℕ) :
    Finset (Σ e : Fin (s₀ + 1), Fin (D d R e.val)) :=
  Finset.univ.filter fun a => a.1.val ≤ cap

private theorem capRows_pos (d : Mesh) (R : ℝ) (s₀ cap : ℕ) :
    0 < (capRows d R s₀ cap).card :=
  Finset.card_pos.mpr
    ⟨⟨0, 0, dim_pos d R 0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩

/-- The number of bare body coordinates at or below the level cap. -/
def bareMeasuredCapRank (d : Mesh) (R : ℝ) (s₀ cap : ℕ) : ℕ :=
  (capRows d R s₀ cap).card

/-- The capped body carrier injects into the direct sum through the cap. -/
theorem bareMeasuredCapRank_le (d : Mesh) (R : ℝ) (s₀ cap : ℕ) :
    bareMeasuredCapRank d R s₀ cap ≤ Fintype.card (Σ e : Fin (cap + 1), Fin (D d R e.val)) := by
  unfold bareMeasuredCapRank
  rw [← Fintype.card_coe]
  let emb (a : ↥(capRows d R s₀ cap)) : Σ e : Fin (cap + 1), Fin (D d R e.val) :=
    ⟨⟨a.val.1.val, Nat.lt_succ_of_le (Finset.mem_filter.mp a.property).2⟩, a.val.2⟩
  apply Fintype.card_le_of_injective emb
  intro a b hab
  apply Subtype.ext
  exact Sigma.ext
    (Fin.ext (congrArg (fun z : Σ e : Fin (cap + 1), Fin (D d R e.val) => z.1.val) hab))
    ((Sigma.ext_iff.mp hab).2)

/-- At a late cut the bare entropy pays one binary label entropy, the
log-rank of body levels at or below the cap, and the outlying Born mass
times the full body log-rank. -/
theorem bareMeasuredEntropy_tail_bound (hR : 0 < R) (z : Draw t) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (cap : ℕ) (τ : Path t)
    (X : Matrix (Fin (D d R s₀)) I ℂ) (hX : (Xᴴ * X).trace = 1) :
    let U := selectedHistoryColumn t z (fixedSuffixHistories t m τ) m X
    let hU : 0 < (Uᴴ * U).trace.re :=
      (bareMeasuredEntropy_weight t hR z hm τ X hX).symm ▸ zero_lt_one
    bareMeasuredEntropy t m τ z X hU ≤ Real.log 2 +
      Real.log (bareMeasuredCapRank d R s₀ cap) +
      bareMeasuredTailMass t z m cap τ X *
        Real.log (Fintype.card (Σ e : Fin (s₀ + 1), Fin (D d R e.val))) := by
  intro U hU
  let S := fixedSuffixHistories t m τ
  let label : (↥S × I) → Fin 2 := tailBin t m cap
  let W := gramBinColumn label 0 U
  let p := fun k => gramBinProbability label k U
  let σ := fun k => gramBinState label k U hU
  have htrace : (Uᴴ * U).trace.re = 1 := bareMeasuredEntropy_weight t hR z hm τ X hX
  have hp (k : Fin 2) : 0 ≤ p k :=
    div_nonneg (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1 hU.le
  have hsum : ∑ k, p k = 1 := by
    have h := congrArg (fun N : Matrix (↥S × I) (↥S × I) ℂ => N.trace.re)
      (gramBinColumn_gram_sum label U)
    simp only [pinchMatrix_trace, Matrix.trace_sum, Complex.re_sum, htrace] at h
    simpa only [p, gramBinProbability, htrace, div_one] using h
  have hl := entropy_le_log_card p hp hsum
  have hRk : (Wᴴ * W).rank ≤ (capRows d R s₀ cap).card := by
    refine (Matrix.rank_mul_le_right Wᴴ W).trans (Matrix.rank_le_card_of_support_subset W _ ?_)
    rw [Function.support_subset_iff']
    intro a ha
    funext b
    have habove : ¬ a.1.val ≤ cap := by simpa [capRows] using ha
    by_cases hb : label b = 0
    · have hbelow : prior t b.1.val m ≤ cap := by
        by_contra! h
        simp [label, tailBin, h] at hb
      have hne : prior t b.1.val m ≠ a.1.val := fun h => habove (h ▸ hbelow)
      simp [W, gramBinColumn, hb, U, selectedHistoryColumn, hne]
    · simp [W, gramBinColumn, hb]
  have he₀ : p 0 * entropy (σ 0) ≤ Real.log (capRows d R s₀ cap).card := by
    by_cases hw : 0 < (Wᴴ * W).trace.re
    · have hs : entropy (σ 0) ≤ Real.log (capRows d R s₀ cap).card := by
        dsimp only [σ, gramBinState]
        rw [dite_eq_left hw]
        refine (entropy_normalizedPSD_le_log_rank _ _ hw).trans ?_
        by_cases hpos : 0 < (Wᴴ * W).rank
        · exact Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hRk)
        · rw [Nat.eq_zero_of_not_pos hpos, Nat.cast_zero, Real.log_zero]
          exact Real.log_nonneg (Nat.one_le_cast.mpr (capRows_pos d R s₀ cap))
      have hmass : p 0 ≤ 1 := by
        rw [Fin.sum_univ_two] at hsum
        linarith only [hsum, hp 1]
      exact (mul_le_mul_of_nonneg_left hs (hp 0)).trans
        (mul_le_of_le_one_left (Real.log_nonneg (Nat.one_le_cast.mpr (capRows_pos d R s₀ cap))) hmass)
    · have hz : (Wᴴ * W).trace.re = 0 := le_antisymm (le_of_not_gt hw)
        (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self W).trace_nonneg).1
      have hzero : p 0 = 0 := by simp [p, gramBinProbability, W, hz]
      rw [hzero, zero_mul]
      exact Real.log_nonneg (Nat.one_le_cast.mpr (capRows_pos d R s₀ cap))
  have he₁ : entropy (σ 1) ≤ Real.log (Fintype.card (Σ e : Fin (s₀ + 1), Fin (D d R e.val))) := by
    unfold σ gramBinState
    split
    · exact (entropy_normalizedGram_le_log_cards _ ‹_›).trans (min_le_right _ _)
    · exact (entropy_normalizedGram_le_log_cards U hU).trans (min_le_right _ _)
  have hbin := (entropy_normalizedGram_binned (by decide : 0 < 2) label U hU).2
  change bareMeasuredEntropy t m τ z X hU ≤ _
  refine hbin.trans ?_
  change (∑ k, p k * entropy (σ k)) + ∑ k, entropyWeight (p k) ≤ _
  rw [Fin.sum_univ_two (fun k => p k * entropy (σ k))]
  change _ ≤ Real.log 2 + Real.log (capRows d R s₀ cap).card + p 1 * _
  have hmain := add_le_add (add_le_add he₀ (mul_le_mul_of_nonneg_left he₁ (hp 1))) hl
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hmain
  linarith only [hmain]

/-- The upper-level bin measures the original prefix Born weights. -/
theorem bareMeasuredTailMass_eq_prefix_sum (hR : 0 < R) (z : Draw t) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (cap : ℕ) (τ : Path t)
    (X : Matrix (Fin (D d R s₀)) I ℂ) (hX : (Xᴴ * X).trace = 1) :
    bareMeasuredTailMass t z m cap τ X =
      ∑ π ∈ (fixedSuffixHistories t m τ).filter (fun π => cap < prior t π m),
        matrixHistoryMass t z π m (X * Xᴴ) := by
  let S := fixedSuffixHistories t m τ
  let T := S.filter (fun π => cap < prior t π m)
  let f (a : Σ e : Fin (s₀ + 1), Fin (D d R e.val)) (π : Path t) (j : I) :=
    if he : prior t π m = a.1.val then
      (historyPrefixAtLevel t z π m he * X) a.2 j
    else 0
  let g (π : Path t) (j : I) := ∑ a, star (f a π j) * f a π j
  have hg (P : Finset (Path t)) (π : ↥P) (j : I) :
      ((selectedHistoryColumn t z P m X)ᴴ * selectedHistoryColumn t z P m X) (π, j) (π, j) =
        g π.val j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, selectedHistoryColumn, Matrix.of_apply, g, f]
  change _ = ∑ π ∈ T, matrixHistoryMass t z π m (X * Xᴴ)
  unfold bareMeasuredTailMass gramBinProbability
  rw [bareMeasuredEntropy_weight t hR z hm τ X hX, div_one,
    ← selectedHistoryColumn_born_trace t z T m X]
  apply congrArg Complex.re
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, gramBinColumn_gram_apply,
    and_self, hg]
  have hlabel (π : ↥S) (j : I) : tailBin t m cap (π, j) = 1 ↔ cap < prior t π.val m := by
    by_cases hp : cap < prior t π.val m <;> simp [tailBin, hp]
  have hsum (π : ↥S) : (∑ j, if cap < prior t π.val m then g π.val j else 0) =
      if cap < prior t π.val m then ∑ j, g π.val j else 0 := by
    by_cases h : cap < prior t π.val m <;> simp [h]
  simp_rw [hlabel, hsum]
  rw [Finset.sum_coe_sort S (fun π => if cap < prior t π m then ∑ j, g π j else 0),
    Finset.sum_coe_sort T (fun π => ∑ j, g π j)]
  dsimp only [T]
  rw [Finset.sum_filter]

private theorem matrixHistoryMass_columns (z : Draw t) (π : Path t) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (X : Matrix (Fin (D d R s₀)) I ℂ) :
    matrixHistoryMass t z π m (X * Xᴴ) =
      ∑ j, pathMass t z π m (inputColumn (fun a => X a j)) := by
  let N (j : I) := Matrix.vecMulVec (fun a => X a j) (fun a => conj (X a j))
  have hN : X * Xᴴ = ∑ j, N j := by
    ext a b
    simp [N, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec, Matrix.sum_apply]
  rw [hN]
  simp only [matrixHistoryMass, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => matrixHistoryMass_pure t z π hm (fun a => X a j)

private theorem matrixHistoryMass_sum_future (hR : 0 < R) (z : Draw t) (π : Path t) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (X : Matrix (Fin (D d R s₀)) I ℂ) :
    (∑ a : CentralTail t m, matrixHistoryMass t z (centralTailPath t m π a)
      (t.slots * t.rounds) (X * Xᴴ)) = matrixHistoryMass t z π m (X * Xᴴ) := by
  simp_rw [matrixHistoryMass_columns t z _ le_rfl X]
  rw [matrixHistoryMass_columns t z π hm X, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let v := inputColumn (fun a => X a j)
  have h := congrArg Complex.re (central_tail_pairing t hR z hm π π v v)
  simpa only [Complex.re_sum, centralLevelPair, ite_true, pathMass, pathPair, v] using h

/-- The prefix tail weight equals the full-history Born weight of exceeding
the cap at the prefix. Future letters are traced at their actual multiplicity. -/
theorem bareMeasuredTailMass_eq_terminalBornEvent (hR : 0 < R) (z : Draw t) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (cap : ℕ) (τ : Path t)
    (X : Matrix (Fin (D d R s₀)) I ℂ) (hX : (Xᴴ * X).trace = 1) :
    bareMeasuredTailMass t z m cap τ X =
      terminalBornEvent t z (X * Xᴴ) (fun π => cap < prior t π m) := by
  let g (π : Path t) := if cap < prior t π m then
    matrixHistoryMass t z π (t.slots * t.rounds) (X * Xᴴ) else 0
  have hg : terminalBornEvent t z (X * Xᴴ) (fun π => cap < prior t π m) =
      ∑ π : Path t, g π := by
    unfold terminalBornEvent
    exact Finset.sum_congr rfl fun π _ => by
      by_cases h : cap < prior t π m <;> simp [g, h]
  rw [bareMeasuredTailMass_eq_prefix_sum t hR z hm cap τ X hX, hg]
  rw [← (centralHistoryCoordinates t m τ).symm.sum_comp g, Fintype.sum_prod_type, Finset.sum_filter,
    ← Finset.sum_coe_sort (fixedSuffixHistories t m τ)
      (fun π => if cap < prior t π m then matrixHistoryMass t z π m (X * Xᴴ) else 0)]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hm' (a : CentralTail t m) : prior t (centralTailPath t m π.val a) m = prior t π.val m :=
    prior_eq_of_prefix_agrees t (fun u hu => dite_eq_right (Nat.not_le.mpr hu))
  change _ = ∑ a : CentralTail t m, g (centralTailPath t m π.val a)
  simp only [g, hm']
  by_cases hp : cap < prior t π.val m
  · simp only [hp, ite_true]
    exact (matrixHistoryMass_sum_future t hR z π.val hm X).symm
  · simp [hp]

/-- A one-time cap at an anchor controls every later prefix on the same
draw by pathwise antitonicity of the remaining level. -/
theorem bareMeasuredTailMass_le_anchor (hR : 0 < R) (z : Draw t) {k m : ℕ}
    (hkm : k ≤ m) (hm : m ≤ t.slots * t.rounds) (cap : ℕ) (τ : Path t)
    (X : Matrix (Fin (D d R s₀)) I ℂ) (hX : (Xᴴ * X).trace = 1) :
    bareMeasuredTailMass t z m cap τ X ≤
      terminalBornEvent t z (X * Xᴴ) (fun π => cap < prior t π k) := by
  rw [bareMeasuredTailMass_eq_terminalBornEvent t hR z hm cap τ X hX]
  unfold terminalBornEvent
  refine Finset.sum_le_sum fun π _ => ?_
  by_cases hp : cap < prior t π m
  · simp [hp, hp.trans_le (prior_antitone t π hkm)]
  · rw [ite_eq_right hp]
    split_ifs
    · exact matrixHistoryMass_nonneg t z π _ _ (Matrix.posSemidef_self_mul_conjTranspose _)
    · exact le_rfl

end Bare

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- The upper bound holds for every late cut of the supplied actual
density, so it also holds on the same density used for the live comparison. -/
theorem run_centralCoherentCutEntropy_tail_bound (V : Run Q r) (ρ : State Letters)
    (v : Fin 3 → Letters.E) (hv : ‖centralIdleVector v‖ = 1)
    (hρ : Reduced (idleSplit (Fin 3) (Fin 3)).left.pull (Density.pure (centralIdleVector v) hv) ρ)
    {ν : State Q.tape.H} (hν : Reduced V.read.record.pull ρ ν)
    {η : ℝ} (hR : 0 < R) (hη : η ≤ 1)
    (herror : ErrorLE V.read.record.pull (V.inverse.read 0) η) {y : ℝ} (hy : 120 ≤ y)
    (cap : ℕ) (τ : Path Q.timing) :
    let m := measuredPrefixLength Q.route y
    ∃ H, V.read.d.size ν (Q.tape.through y) H ∧
      H ≤ η * (2 + Real.log (Module.finrank ℂ (centralCoherentCut V y).E) - Real.log η) +
        Real.log 3 + Real.log 2 + Real.log (bareMeasuredCapRank d R Q.start cap) +
        bareMeasuredTailMass Q.timing r m cap τ (centralInputMatrix Q v) *
          Real.log (Fintype.card (Σ e : Fin (Q.start + 1), Fin (D d R e.val))) := by
  intro m
  have hcmp := herror
  obtain ⟨_, Z, hp, _⟩ := hcmp
  obtain ⟨β, hβ⟩ := channelState Z ρ
  have hβ' : Reduced (V.inverse.read 0) ρ β := fun T => by
    rw [(hp T).2]
    exact (hβ T).symm
  have hd := predual_of_error herror (Set.mem_univ ρ) hν hβ'
  let S := Q.tape.through y
  let K := V.occupiedRead.coords
  obtain ⟨H, G, hH, hG, hclock⟩ :=
    cut_entropy_common_support V.read.d S (centralCoherentCutIso V y)
      (centralCoherentCut_actual V y hν) (centralCoherentCut_ideal V hR hy hβ') hd hη
  let X := centralInputMatrix Q v
  have hX : (Xᴴ * X).trace = 1 := centralInputMatrix_trace Q v hv
  have hbare := run_centralMeasuredBareGram_of_purification V ρ hR v hv hρ (Set.Ici 120)
    (fun _ hy => hy) τ
  obtain ⟨w₀, I, L, J₀, q, u, hI, hw, hq, hu, hS, hg⟩ := hbare β hβ' y hy
  let : FiniteDimensional ℂ I.E := hI
  obtain ⟨G', hG', hidle⟩ := measuredEntropy_remove_idle K hw J₀ hq hu hS hg
  have he := measuredSize_unique V.read.d hG hG'
  subst G'
  have hbody := bareMeasuredEntropy_tail_bound Q.timing hR r
    (measuredPrefixLength_le_total Q.route y) cap τ X hX
  exact ⟨H, hH, by
    linarith only [(abs_le.mp hclock).2, (abs_le.mp hidle).2, hbody]⟩

private def bodyLevelLogConstant (d : Mesh) (μ : ℝ) : ℝ :=
  Real.log (μ / d.δ + 1) + 2

private theorem body_log_rank_sharp {d : Mesh} {R μ : ℝ} {s : ℕ}
    (hR : 1 ≤ R) (hμ : 0 ≤ μ) (hm : massLevel d R s / R ≤ μ) :
    let N := Fintype.card (Σ e : Fin (s + 1), Fin (D d R e.val))
    0 ≤ Real.log N ∧ Real.log N ≤ d.rate * μ ^ 2 * R ^ 2 + bodyLevelLogConstant d μ * R := by
  intro N
  have hR₀ := zero_lt_one.trans_le hR
  have hδ := d.positive.2.1
  have hr := d.positive.2.2.2.2.2.1
  have hN₀ : 0 < N := Fintype.card_pos_iff.mpr ⟨⟨0, ⟨0, dim_pos d R 0⟩⟩⟩
  have hN : N ≤ (s + 1) * D d R s := by
    dsimp only [N]
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Fin (s + 1), D d R s := Finset.sum_le_sum fun e _ => by
        simpa only [Fintype.card_fin] using dimension_mono d hR₀ (Nat.le_of_lt_succ e.isLt)
      _ = _ := by simp
  have hmass := (div_le_iff₀ hR₀).mp hm
  have hlevel : (s : ℝ) ≤ μ / d.δ * R ^ 2 := by
    have h := hmass
    unfold massLevel gap at h
    rw [← mul_div_assoc] at h
    have h := (div_le_iff₀ hR₀).mp h
    rw [show μ / d.δ * R ^ 2 = ((μ * R) * R) / d.δ by ring]
    exact (le_div_iff₀ hδ).mpr h
  have hcount : Real.log ((s : ℝ) + 1) ≤ bodyLevelLogConstant d μ * R := by
    have hR₂ : 1 ≤ R ^ 2 := one_le_pow₀ hR
    have hlog : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR₀).trans (by linarith)
    have hμlog : 0 ≤ Real.log (μ / d.δ + 1) :=
      Real.log_nonneg (le_add_of_nonneg_left (div_nonneg hμ hδ.le))
    calc
      _ ≤ Real.log ((μ / d.δ + 1) * R ^ 2) := by
        apply Real.log_le_log (by positivity)
        rw [add_mul, one_mul]
        exact add_le_add hlevel hR₂
      _ = Real.log (μ / d.δ + 1) + 2 * Real.log R := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        norm_num
      _ ≤ Real.log (μ / d.δ + 1) * R + 2 * R :=
        add_le_add (le_mul_of_one_le_right hμlog hR) (mul_le_mul_of_nonneg_left hlog (by norm_num))
      _ = _ := by
        unfold bodyLevelLogConstant
        ring
  have hD : Real.log (D d R s : ℝ) ≤ d.rate * μ ^ 2 * R ^ 2 := calc
    _ ≤ Real.log (Real.exp (d.rate * massLevel d R s ^ 2)) :=
      Real.log_le_log (Nat.cast_pos.mpr (dim_pos d R s)) (Nat.floor_le (Real.exp_nonneg _))
    _ = d.rate * massLevel d R s ^ 2 := Real.log_exp _
    _ ≤ d.rate * (μ * R) ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold massLevel gap; positivity) hmass 2) hr.le
    _ = _ := by ring
  refine ⟨Real.log_nonneg (Nat.one_le_cast.mpr hN₀), ?_⟩
  calc
    _ ≤ Real.log ((s + 1) * (D d R s : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr hN₀) (by exact_mod_cast hN)
    _ = Real.log ((s : ℝ) + 1) + Real.log (D d R s : ℝ) :=
      Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (dim_pos d R s).ne')
    _ ≤ bodyLevelLogConstant d μ * R + d.rate * μ ^ 2 * R ^ 2 := add_le_add hcount hD
    _ = _ := by ring

/-- On the same actual density, one Born cap event at an anchor supplies
an upper bound on the normalized entropy of every later physical cut. -/
theorem eventually_run_centralCoherentCutEntropy_postLive (U : Refinement)
    {M₀ μ q₀ tol : ℝ} (hM : 0 ≤ M₀) (hμ : 0 ≤ μ) (htol : 0 < tol) :
    ∀ᶠ R : ℝ in atTop,
      ∀ (h : R ≥ A.first) (ε C δ : ℝ) (Q : Plan M A i h d ε C δ),
        Q.uniform U → ε ≤ 1 / 8 → massLevel d R Q.start / R ≤ M₀ →
        ∀ (ρ : State Letters) (v : Fin 3 → Letters.E) (hv : ‖centralIdleVector v‖ = 1),
          Reduced (idleSplit (Fin 3) (Fin 3)).left.pull (Density.pure (centralIdleVector v) hv) ρ →
          ∀ (r : Q.Settings) (V : Run Q r), V.charge ε →
            ∀ (ν : State Q.tape.H), Reduced V.read.record.pull ρ ν →
            ∀ (k cap : ℕ),
              massLevel d R cap / R ≤ μ →
              terminalBornEvent Q.timing r ((centralInputMatrix Q v) * (centralInputMatrix Q v)ᴴ)
                (fun π => cap < prior Q.timing π k) ≤ q₀ →
              ∀ y ∈ Set.Icc 120 V.read.last, k ≤ measuredPrefixLength Q.route y →
                ∃ H, V.read.d.size ν (Q.tape.through y) H ∧
                  H / R ^ 2 ≤ d.rate * μ ^ 2 + q₀ * (d.rate * M₀ ^ 2) + tol := by
  let K := M₀ / d.δ * (Real.log (U.bound + 1) + 8 * U.bound) +
    max 0 (Canonical.BH.oldEntropy B.pair F i 120 + 1 / 8) + 3 * Real.log 2
  have hK : 0 ≤ K := by
    have hU₀ : 0 ≤ U.bound := by linarith [U.large]
    have hδ := d.positive.2.1
    have hlog : 0 ≤ Real.log (U.bound + 1) := Real.log_nonneg (by linarith)
    have hA : 0 ≤ max 0 (Canonical.BH.oldEntropy B.pair F i 120 + 1 / 8) := le_max_left _ _
    dsimp only [K]
    positivity
  let L := 1 + bodyLevelLogConstant d μ + q₀ * bodyLevelLogConstant d M₀
  filter_upwards [eventually_measuredEntropy_normalized_budget K (Real.log 3)
    (show (0 : ℝ) < 1 by norm_num), eventually_ge_atTop (L / tol)] with R hbudget hlarge
  intro h ε C δ Q hU hε hstart ρ v hv hρ r V hcharge ν hν k cap hcap hBorn y hy hyk
  let τ : Path Q.timing := fun _ => 0
  have hR : 0 < R := zero_lt_one.trans hbudget.1
  have hη₁ : R ^ (-3 / 2 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hbudget.1 (by norm_num)
  have herror : ErrorLE V.read.record.pull (V.inverse.read 0) (R ^ (-3 / 2 : ℝ)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hz, _⟩ := hcharge
    obtain ⟨E, F, hEF, he⟩ := hz
    exact ⟨E, F, hEF, he.trans
      (Real.rpow_le_rpow_of_exponent_le hbudget.1.le (by linarith))⟩
  obtain ⟨H, hH, htail⟩ := run_centralCoherentCutEntropy_tail_bound V ρ v hv hρ hν hR hη₁.le
    herror hy.1 cap τ
  have hcut := centralCoherentCut_log_rank V y U hU hcharge hbudget.1.le hε hM hstart
  have hclock := hbudget.2 _ 0 0 hcut le_rfl (by positivity : 0 ≤ K * R ^ (9 / 4 : ℝ))
    le_rfl (by positivity : 0 ≤ R ^ (-3 / 2 : ℝ))
  simp only [zero_mul, add_zero, one_mul] at hclock
  have hcapRank := (Real.log_le_log (Nat.cast_pos.mpr (capRows_pos d R Q.start cap))
      (Nat.cast_le.mpr (bareMeasuredCapRank_le d R Q.start cap))).trans
    (body_log_rank_sharp hbudget.1.le hμ hcap).2
  have hbody := body_log_rank_sharp hbudget.1.le hM hstart
  let m := measuredPrefixLength Q.route y
  let X := centralInputMatrix Q v
  have hX : (Xᴴ * X).trace = 1 := centralInputMatrix_trace Q v hv
  have hBorn' := (bareMeasuredTailMass_le_anchor Q.timing hR r hyk
    (measuredPrefixLength_le_total Q.route y) cap τ X hX).trans hBorn
  have hq₀ : 0 ≤ q₀ := (Finset.sum_nonneg (fun π _ => by
    split_ifs
    · exact matrixHistoryMass_nonneg Q.timing r π _ _ (Matrix.posSemidef_self_mul_conjTranspose X)
    · rfl)).trans hBorn
  have hdis := (mul_le_mul_of_nonneg_right hBorn' hbody.1).trans (mul_le_mul_of_nonneg_left hbody.2 hq₀)
  have hsmall : L * R ≤ tol * R ^ 2 := by
    have ht := (div_le_iff₀ htol).mp hlarge
    nlinarith only [mul_le_mul_of_nonneg_right ht hR.le]
  refine ⟨H, hH, (div_le_iff₀ (sq_pos_of_pos hR)).mpr ?_⟩
  calc
    H ≤ _ := htail
    _ ≤ R + (d.rate * μ ^ 2 * R ^ 2 + bodyLevelLogConstant d μ * R) +
        q₀ * (d.rate * M₀ ^ 2 * R ^ 2 + bodyLevelLogConstant d M₀ * R) :=
      add_le_add (add_le_add hclock hcapRank) hdis
    _ = (d.rate * μ ^ 2 + q₀ * (d.rate * M₀ ^ 2)) * R ^ 2 + L * R := by
      dsimp only [L]
      ring
    _ ≤ (d.rate * μ ^ 2 + q₀ * (d.rate * M₀ ^ 2)) * R ^ 2 + tol * R ^ 2 :=
      add_le_add le_rfl hsmall
    _ = _ := by ring

/-- A higher reading at another available date excludes a late cut
from the near-maximum set of this same actual state. -/
theorem centralPostLive_peak_excluded (V : Run Q r) (hR : 0 < R)
    {ν : State Q.tape.H} {y z H H₀ bound ξ : ℝ}
    (hz : z ∈ Set.Icc 0 V.read.last)
    (hH : V.read.d.size ν (Q.tape.through y) H)
    (hH₀ : V.read.d.size ν (Q.tape.through z) H₀)
    (htail : H / R ^ 2 ≤ bound) (hgap : bound * R ^ 2 + ξ * R < H₀) :
    ¬ ScalarModel.BH.Page.peak V.read.d ν V.read.last y (ξ * R) := by
  intro hp
  obtain ⟨m, hm, hmax⟩ := hp.2.2
  obtain ⟨n, hn, hne⟩ := hmax z hz
  rw [measuredSize_unique V.read.d hm hH, measuredSize_unique V.read.d hn hH₀] at hne
  exact (not_le_of_gt hgap) (hne.trans
    (add_le_add ((div_le_iff₀ (sq_pos_of_pos hR)).mp htail) le_rfl))

end QG.Scalar.Records
