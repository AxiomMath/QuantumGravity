import QG.Scalar.BlackHoles.Records.Histories.CenteredOldSubcut
import QG.Scalar.BlackHoles.Records.Memory.ArmedBlankEntropy
import QG.Scalar.BlackHoles.Records.Memory.SuffixBornTest

/-! Rank and outgoing-amplitude bounds on the literal join-only record. -/

noncomputable section
open Filter
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

/-- These old labels have no train-lattice address. Their cut is fixed for
all pre-admission dates. -/
def joinOnlyPart (Q : Plan M A i h d ε C δ) : Q.tape.Part :=
  Q.radiation.old \ Finset.univ.map (Q.oldList.fromLattice.trans
    (⟨Subtype.val, Subtype.val_injective⟩ : OldIndex Q.radiation ↪ Fin Q.tape.n))

/-- The exact state-independent rank budget uses the installed local labels
of the join cut, without the extra labels of the common comparison carrier. -/
theorem joinOnly_entropy_of_logRank (V : Run Q r) {ρ : State Letters} {ν : State Q.tape.H}
    (hν : Reduced V.read.record.pull ρ ν) :
    ∃ t, V.read.d.size ν (joinOnlyPart Q) t ∧
      t ≤ Real.log (V.occupiedLabels (joinOnlyPart Q)).card :=
  occupied_size V.occupiedRead.coords _ (run_occupied V hν (joinOnlyPart Q))

/-- A bound on the exact digit budget is sufficient without an occupation
estimate on the join. Each join direction contributes its own log digit count. -/
theorem joinOnly_entropy_of_digitBudget (V : Run Q r) {ρ : State Letters} {ν : State Q.tape.H}
    (hν : Reduced V.read.record.pull ρ ν) :
    ∃ t, V.read.d.size ν (joinOnlyPart Q) t ∧
      t ≤ ∑ j ∈ joinOnlyPart Q, Real.log (Q.tape.digits j : ℝ) := by
  let S := joinOnlyPart Q
  obtain ⟨t, ht, hbound⟩ := joinOnly_entropy_of_logRank V hν
  have hcard : (V.occupiedLabels S).card ≤ Fintype.card (CutString S) := Finset.card_le_univ _
  have heq : (Fintype.card (CutString S) : ℝ) = ∏ j : ↥S, (Q.tape.digits j.val : ℝ) := by
    simp only [CutString, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
  have hpos : 0 < Fintype.card (CutString S) :=
    Fintype.card_pos_iff.mpr ⟨fun j => ⟨0, Q.tape.positive j.val⟩⟩
  have hlog : Real.log (V.occupiedLabels S).card ≤ Real.log (Fintype.card (CutString S)) := by
    by_cases hz : (V.occupiedLabels S).card = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast hpos)
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast hcard)
  have hsum : Real.log (Fintype.card (CutString S)) =
      ∑ j ∈ S, Real.log (Q.tape.digits j : ℝ) := by
    rw [heq, Real.log_prod (fun j _ => Nat.cast_ne_zero.mpr (Q.tape.positive j.val).ne')]
    exact Finset.sum_coe_sort S (fun j : Fin Q.tape.n => Real.log (Q.tape.digits j : ℝ))
  exact ⟨t, ht, (hbound.trans hlog).trans_eq hsum⟩

/-- The zero string in the installed coordinates of a literal cut. -/
def mountedZeroVector (V : Run Q r) (S : Q.tape.Part) : (V.read.d.H S).E :=
  V.occupiedRead.coords.layout S (ket (cut S (zeroTapeString Q.tape)))

private theorem mountedZeroVector_norm (V : Run Q r) (S : Q.tape.Part) :
    ‖mountedZeroVector V S‖ = 1 := by
  unfold mountedZeroVector
  rw [LinearIsometryEquiv.norm_map]
  exact (EuclideanSpace.basisFun (CutString S) ℂ).norm_eq_one _

private theorem isometry_outer_mounted {H K : Hilbert} (I : Iso H K) (z : H.E) :
    isometry I (outer (I z) (I z)) = outer z z := by
  apply ContinuousLinearMap.ext
  intro v
  change I.toContinuousLinearMap.adjoint (outer (I z) (I z) (I v)) = _
  simp only [ScalarModel.outer, InnerProductSpace.rankOne_apply, I.inner_map_map, map_smul, adjointIso]

/-- A local zero-label test controls entropy on the actual record, keeping
the exact binary term and the compressed charged dimension. -/
theorem installedCut_entropy_of_zeroBorn (V : Run Q r) (S : Q.tape.Part)
    {ρ : State Letters} {ν : State Q.tape.H} (hν : Reduced V.read.record.pull ρ ν)
    {e : ℝ} (he : 0 < e) (hhalf : e ≤ 1 / 2)
    (hborn : 1 - e ≤ (ν.read (V.read.d.read S
      (outer (mountedZeroVector V S) (mountedZeroVector V S)))).re) :
    ∃ t, V.read.d.size ν S t ∧ t ≤ binaryEntropy e + e * Real.log (centralFinalCutLabels V S).card := by
  let L := centralFinalCutLabels V S
  let I := occupiedIso V.occupiedRead.coords L
  let a := cut S (zeroTapeString Q.tape)
  have ha : a ∈ L := by
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    simp [a, cutNumber, Canonical.BodyLaunch.cut, zeroTapeString]
  let j : ↥L := ⟨a, ha⟩
  let z : (Register ↥L).E := ket j
  have hz : ‖z‖ = 1 := (EuclideanSpace.basisFun ↥L ℂ).norm_eq_one j
  obtain ⟨σ, hσ⟩ := channelState (V.read.d.split S).left ν
  have hm : Reduced (V.read.d.read S) ν σ := fun T => (hσ T).symm
  obtain ⟨τ, hτ⟩ := occupied_compress V.occupiedRead.coords L (centralFinalCutLabels_actual V S hν) hm
  have hI : I z = mountedZeroVector V S := by
    change V.occupiedRead.coords.layout S (labelInclusion L (ket j)) = _
    rw [labelInclusion, labelIso_ket]
    rfl
  rw [← hI, ← hm, hτ, isometry_outer_mounted] at hborn
  have hleak := entropy_small_leak τ z hz he hhalf hborn
  change entropy τ ≤ binaryEntropy e + e * Real.log
    (Module.finrank ℂ (EuclideanSpace ℂ ↥L) : ℝ) at hleak
  rw [finrank_euclideanSpace, Fintype.card_coe] at hleak
  exact ⟨entropy τ, ⟨σ, hm, (EntropyRead_isometry I hτ _).mpr (finiteEntropy τ)⟩, hleak⟩

/-- A common small subspace may contain a nonzero prompt. Its centered bad
Born effect is transferred to the charged record before taking the entropy.
The good and total dimensions refer to the literal join-only cut. -/
theorem joinOnly_entropy_of_centered_rank (V : Run Q r) (hc : V.charge ε)
    {ρ : State Letters} {ν : State Q.tape.H} (hν : Reduced V.read.record.pull ρ ν)
    {budget : ℝ}
    (htest :
      let S := joinOnlyPart Q
      let L := centralFinalCutLabels V S
      let I := occupiedIso V.occupiedRead.coords L
      letI : DecidableEq ↥L := Classical.decEq _
      ∃ (basis : OrthonormalBasis ↥L ℂ (Register ↥L).E) (good : Finset ↥L) (e : ℝ),
        let bad : Op (Register ↥L) := ∑ j ∈ goodᶜ, outer (basis j) (basis j)
        let E := oneKraus I.toContinuousLinearMap.adjoint bad
        good.Nonempty ∧ ‖E‖ ≤ 1 ∧
        (ρ.read (V.inverse.read 0 (V.read.d.read S E))).re ≤ e ∧
        (Real.log 2 + Real.log (good.card : ℝ) +
          (e + R ^ (-15/8 + ε)) * Real.log (L.card : ℝ)) / R ^ 2 ≤ budget) :
    ∃ t, V.read.d.size ν (joinOnlyPart Q) t ∧ t / R ^ 2 ≤ budget := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  apply installedCut_entropy_upper_of_typical_effect V ρ ν hν (joinOnlyPart Q) hR
  obtain ⟨b, good, e, hgood, hnorm, hborn, hbudget⟩ := htest
  refine ⟨b, good, e + R ^ (-15/8 + ε), hgood, ?_, hbudget⟩
  exact read_test_le_of_complete_error (run_subcut_centered_error V hc (joinOnlyPart Q)) ρ _ hnorm hborn

/-- The centered outgoing amplitude outside the mounted zero label is an
operator on the three logical columns of the installed comparison. -/
def centeredCutLeakageColumn (V : Run Q r) (S : Q.tape.Part) : Between Letters V.inverse.Y :=
  (V.inverse.divide.left.pull (V.read.d.read S
    (1 - outer (mountedZeroVector V S) (mountedZeroVector V S)))).comp
      (V.inverse.transfer 0).toContinuousLinearMap

/-- The sum of the three squared outgoing amplitudes controls the whole
logical input. The column test can be computed on the installed comparison. -/
theorem centeredCutLeakage_norm_le_of_columns (V : Run Q r) (S : Q.tape.Part)
    {a : ℝ} (ha : 0 ≤ a)
    (hcols : (∑ j : Fin 3, ‖centeredCutLeakageColumn V S (ket j)‖ ^ 2) ≤ a ^ 2) :
    ‖centeredCutLeakageColumn V S‖ ≤ a := by
  let D := centeredCutLeakageColumn V S
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  apply D.opNorm_le_bound ha
  intro u
  have hrepr : D u = ∑ j, ⟪b j, u⟫_ℂ • D (b j) := by
    conv_lhs => rw [← b.sum_repr' u]
    simp only [map_sum, map_smul]
  have htriangle : ‖D u‖ ≤ ∑ j, ‖⟪b j, u⟫_ℂ‖ * ‖D (b j)‖ := by
    rw [hrepr]
    simpa only [norm_smul] using norm_sum_le Finset.univ (fun j => ⟪b j, u⟫_ℂ • D (b j))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => ‖⟪b j, u⟫_ℂ‖) (fun j => ‖D (b j)‖)
  rw [b.sum_sq_norm_inner_right] at hcs
  apply le_of_sq_le_sq _ (mul_nonneg ha (norm_nonneg _))
  calc
    _ ≤ (∑ j, ‖⟪b j, u⟫_ℂ‖ * ‖D (b j)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htriangle 2
    _ ≤ ‖u‖ ^ 2 * ∑ j, ‖D (b j)‖ ^ 2 := hcs
    _ ≤ ‖u‖ ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left hcols (sq_nonneg _)
    _ = _ := by ring

/-- An amplitude bound reads as its square for each normal input density. -/
theorem centeredCutLeakage_read (V : Run Q r) (S : Q.tape.Part) (ρ : State Letters)
    {a : ℝ} (ha : ‖centeredCutLeakageColumn V S‖ ≤ a) :
    (ρ.read (V.inverse.read 0 (V.read.d.read S
      (1 - outer (mountedZeroVector V S) (mountedZeroVector V S))))).re ≤ a ^ 2 := by
  let Z := outer (mountedZeroVector V S) (mountedZeroVector V S)
  let P := V.inverse.divide.left.pull (V.read.d.read S (1 - Z))
  have hZ : IsStarProjection Z :=
    InnerProductSpace.isStarProjection_rankOne_self (mountedZeroVector_norm V S)
  have hP : IsStarProjection P := split_left_projection V.inverse.divide
    (split_left_projection (V.read.d.split S) hZ.one_sub)
  let T := V.inverse.read 0 (V.read.d.read S (1 - Z))
  have hsum := (Complex.hasSum_re (readSum ρ T))
  suffices (ρ.read T).re ≤ a ^ 2 from this
  have htrace : HasSum (fun j => a ^ 2 * ‖ρ.vec j‖ ^ 2) (a ^ 2) := by
    simpa only [mul_one] using ρ.trace_one.mul_left (a ^ 2)
  refine hasSum_le (fun j => ?_) hsum htrace
  · change (ev (ρ.vec j) T).re ≤ a ^ 2 * ‖ρ.vec j‖ ^ 2
    have hproj : ev (ρ.vec j) T = ev (V.inverse.transfer 0 (ρ.vec j)) P :=
      sandwichEntry (V.inverse.transfer 0).toContinuousLinearMap P _ _
    rw [hproj, projectionEv hP, Complex.ofReal_re]
    have hcol : ‖P (V.inverse.transfer 0 (ρ.vec j))‖ ≤ a * ‖ρ.vec j‖ :=
      ((centeredCutLeakageColumn V S).le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hcol 2

/-- The same draw's centered amplitude controls the literal join-only
entropy after adding the charged centered error to the squared leakage. -/
theorem joinOnly_entropy_of_centered_amplitude (V : Run Q r) (hc : V.charge ε)
    {ρ : State Letters} {ν : State Q.tape.H} (hν : Reduced V.read.record.pull ρ ν)
    {a e : ℝ} (ha : ‖centeredCutLeakageColumn V (joinOnlyPart Q)‖ ≤ a)
    (he : a ^ 2 + R ^ (-15/8 + ε) ≤ e) (hhalf : e ≤ 1 / 2) :
    ∃ t, V.read.d.size ν (joinOnlyPart Q) t ∧
      t ≤ binaryEntropy e + e * Real.log (centralFinalCutLabels V (joinOnlyPart Q)).card := by
  let S := joinOnlyPart Q
  let Z := outer (mountedZeroVector V S) (mountedZeroVector V S)
  have hZ : IsStarProjection Z :=
    InnerProductSpace.isStarProjection_rankOne_self (mountedZeroVector_norm V S)
  have htest := read_test_le_of_complete_error (run_subcut_centered_error V hc S) ρ
    (1 - Z) hZ.one_sub.norm_le (centeredCutLeakage_read V S ρ ha)
  have htest' : (ν.read (V.read.d.read S (1 - Z))).re ≤ a ^ 2 + R ^ (-15/8 + ε) :=
    (congrArg Complex.re (hν _)).le.trans htest
  change (ν.read ((V.read.d.split S).left.pull (1 - Z))).re ≤ _ at htest'
  rw [map_sub, (V.read.d.split S).left.total] at htest'
  change ((readFunctional ν) (1 - V.read.d.read S Z)).re ≤ _ at htest'
  rw [map_sub, Complex.sub_re, show readFunctional ν 1 = 1 from readOne ν, Complex.one_re] at htest'
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  exact installedCut_entropy_of_zeroBorn V S hν
    ((add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.rpow_pos_of_pos hR _)).trans_le he) hhalf
    (by
      change 1 - e ≤ ((readFunctional ν) (V.read.d.read S Z)).re
      linarith only [htest', he])

/-- At fixed mesh, a uniform centered outgoing-amplitude bound of
`R^(-1/4)` makes the join-only entropy negligible on the `R²` scale.
The result is uniform over the original inputs, draws and admissible runs
once the refinement and starting mass budgets are fixed. -/
theorem eventually_joinOnly_entropy_of_centered_amplitude
    (U : Refinement) {M₀ η : ℝ} (hM : 0 ≤ M₀) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
      {r : Q.Settings} (V : Run Q r), Q.uniform U → V.charge ε → ε ≤ 1 / 8 →
      massLevel d R Q.start / R ≤ M₀ →
      ‖centeredCutLeakageColumn V (joinOnlyPart Q)‖ ≤ R ^ (-(1 / 4 : ℝ)) →
      ∀ (ρ : State Letters) (ν : State Q.tape.H), Reduced V.read.record.pull ρ ν →
        ∃ t, V.read.d.size ν (joinOnlyPart Q) t ∧ t / R ^ 2 ≤ η := by
  let K := (U.bound + M₀ / d.δ) * (Real.log (U.bound + 1) + 8 * U.bound) + 2 * Real.log 2
  let e (R : ℝ) := R ^ (-(1 / 2 : ℝ)) + R ^ (-(7 / 4 : ℝ))
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, add_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ))).add
        (tendsto_rpow_neg_atTop (by norm_num : 0 < (7 / 4 : ℝ)))
  have hbinary : Continuous binaryEntropy := by
    unfold binaryEntropy
    rw [show entropyWeight = Real.negMulLog from rfl]
    fun_prop
  have hb₀ : binaryEntropy 0 = 0 := by simp [binaryEntropy, entropyWeight]
  have hb : Tendsto (fun R => binaryEntropy (e R) / R ^ 2) atTop (𝓝 0) := by
    have hb' : Tendsto (fun R : ℝ => 1 / R ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have hb'' := hbinary.continuousAt.tendsto.comp he
    rw [hb₀] at hb''
    simpa only [mul_zero, one_div, div_eq_mul_inv, one_mul, Function.comp_apply] using hb''.mul hb'
  have hpow : Tendsto (fun R : ℝ => e R * (K * R ^ (9 / 4 : ℝ)) / R ^ 2) atTop (𝓝 0) := by
    have ht := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 4 : ℝ))).add
      (tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 2 : ℝ)))).const_mul K
    simp only [add_zero, mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hrs : R ^ (-(1 / 2 : ℝ)) * R ^ (9 / 4 : ℝ) / R ^ 2 = R ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hR, ← Real.rpow_natCast, ← Real.rpow_sub hR]
      norm_num
    have hrc : R ^ (-(7 / 4 : ℝ)) * R ^ (9 / 4 : ℝ) / R ^ 2 = R ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hR, ← Real.rpow_natCast, ← Real.rpow_sub hR]
      norm_num
    rw [← hrs, ← hrc]
    dsimp only [e]
    ring
  have htotal : Tendsto (fun R => (binaryEntropy (e R) +
      e R * (K * R ^ (9 / 4 : ℝ))) / R ^ 2) atTop (𝓝 0) := by
    simp only [add_div]
    simpa only [add_zero] using hb.add hpow
  filter_upwards [eventually_ge_atTop (1 : ℝ), he.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    htotal.eventually_lt_const hη] with R hR hhalf hsmall
  intro h ε C δ Q r V hU hc hε hstart ha ρ ν hν
  have hR₀ := zero_lt_one.trans_le hR
  have ha₂ : (R ^ (-(1 / 4 : ℝ))) ^ 2 = R ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR₀.le]
    norm_num
  have hclk : R ^ (-15 / 8 + ε) ≤ R ^ (-(7 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hε])
  have he' : (R ^ (-(1 / 4 : ℝ))) ^ 2 + R ^ (-15 / 8 + ε) ≤ e R := by
    rw [ha₂]
    exact add_le_add le_rfl hclk
  obtain ⟨t, ht, hbound⟩ := joinOnly_entropy_of_centered_amplitude V hc hν ha he' hhalf.le
  have hrank := centralFinalCutLabels_log_rank V (joinOnlyPart Q) U hU hc hR hε hM hstart
  have he₀ : 0 ≤ e R := by dsimp only [e]; positivity
  exact ⟨t, ht, ((div_le_div_of_nonneg_right
    (hbound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrank he₀)))
    (sq_nonneg R)).trans hsmall.le)⟩

end QG.Scalar.Records
