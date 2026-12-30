import QG.Canonical.BlackHoles.ClockReadings
import QG.Scalar.BlackHoles.Records.Memory.Coordinates

/-! Transfer the terminal entropy and calibrated late read through the
comparison of the entire sorted tape in the autonomous experiment. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.ScalarModel.RecordTape QG.Recognition QG.Witness
open QG.Canonical.BH.IdleLaw

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {R : ℝ}
  {A : QG.Canonical.BH.Occupation B} {i : Bool} {h : A.first ≤ R}
  {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {L : Chart D} {N : Link D L}
  {Z : Sorted N A i h}

/-- The actual full record has the input entropy up to the continuity
cost of the comparison with the padded isometry. The log dimension
includes the failure symbols and all clock registers. -/
theorem terminalEntropy_of_sort {δ : ℝ} (S : JointSort Z δ) (hδ : δ ≤ 1) :
    Page.finalEntropy Z.Y (δ * (2 + Real.log (Fintype.card Z.tape.String) - Real.log δ)) := by
  intro ρ
  obtain ⟨τ, hτ⟩ := channelState Z.Y.record ρ
  obtain ⟨σ, hσ⟩ := channelState (inclusionChannel S.sorted) ρ
  have hτ' : Reduced Z.Y.record.pull ρ τ := fun U => (hτ U).symm
  have hσ' : Reduced (isometry S.sorted) ρ σ := fun U => by
    rw [← Records.inclusion_pull]
    exact (hσ U).symm
  have hdist := Records.predual_of_error S.delivered (Set.mem_univ ρ) hτ' hσ'
  have he := Records.finiteEntropy ρ
  have heσ := (Records.EntropyRead_isometry S.sorted hσ' _).mpr he
  have heτ := Records.finiteEntropy τ
  have hb := Records.entropy_continuity heτ heσ hdist hδ
  change |entropy τ - entropy ρ| ≤
    δ * (2 + Real.log (Module.finrank ℂ (EuclideanSpace ℂ Z.tape.String)) - Real.log δ) at hb
  rw [finrank_euclideanSpace] at hb
  exact ⟨τ, _, _, hτ', he, heτ, (abs_sub_comm _ _).trans_le hb⟩

/-- A fixed polynomial bound on the log dimension spends only a fixed
extra power of radius in the required whole-tape comparison. -/
theorem terminalEntropy_rapid_of_sort (q C : ℝ) (hq : 0 < q) :
    ∀ᶠ R : ℝ in atTop, ∀ (h : A.first ≤ R) (Z : Sorted N A i h),
      Real.log (Fintype.card Z.tape.String) ≤ R ^ C →
      JointSort Z (R ^ (-(q + max C 1 + 1))) →
      Page.finalEntropy Z.Y (R ^ (-q)) := by
  let a := max C 1
  let u := q + a + 1
  have ha : 1 ≤ a := le_max_right _ _
  have hu : 0 < u := by dsimp [u]; linarith
  filter_upwards [eventually_ge_atTop (u + 3)] with R hR h Z hd S
  have hR₀ : 0 < R := by linarith
  have hR₁ : 1 ≤ R := by linarith
  let δ := R ^ (-u)
  have hδ : δ ≤ 1 := by
    rw [← Real.rpow_zero R]
    exact Real.rpow_le_rpow_of_exponent_le hR₁ (by linarith)
  have haR : R ≤ R ^ a := by
    nth_rw 1 [← Real.rpow_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR₁ ha
  have hdR := hd.trans (Real.rpow_le_rpow_of_exponent_le hR₁ (le_max_left C 1))
  have hlog := (Real.log_le_sub_one_of_pos hR₀).trans (show R - 1 ≤ R by linarith)
  have hlogδ : -Real.log δ = u * Real.log R := by
    rw [show δ = R ^ (-u) from rfl, Real.log_rpow hR₀, neg_mul, neg_neg]
  have hC : 2 + Real.log (Fintype.card Z.tape.String) - Real.log δ ≤ R ^ (a + 1) := calc
    _ ≤ (u + 3) * R ^ a := by
      rw [sub_eq_add_neg, hlogδ]
      have h₁ := mul_le_mul_of_nonneg_left (hlog.trans haR) hu.le
      have h₂ : 1 ≤ R ^ a := hR₁.trans haR
      linarith
    _ ≤ R * R ^ a := mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hR₀.le a)
    _ = _ := by rw [Real.rpow_add hR₀, Real.rpow_one, mul_comm]
  have hb := mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg hR₀.le (-u))
  have he : δ * R ^ (a + 1) = R ^ (-q) := by
    rw [show δ = R ^ (-u) from rfl, ← Real.rpow_add hR₀]
    congr 1
    dsimp [u]
    ring
  intro ρ
  obtain ⟨τ, s, t, hτ, hs, ht, hε⟩ := terminalEntropy_of_sort S hδ ρ
  exact ⟨τ, s, t, hτ, hs, ht, hε.trans (hb.trans_eq he)⟩

/-- A single sorted comparison readout supplies all ideal prefixes. Its
dates, prefix algebras and blank state are those of the physical readout. -/
def sortedReadout {δ : ℝ} (S : JointSort Z δ) : Page.Readout Z.tape :=
  { Z.Y with record := inclusionChannel S.sorted }

private theorem prefix_nonzero {K : Hilbert} (τ : State K) : ∃ j, τ.vec j ≠ 0 := by
  by_contra! h
  have ht := τ.trace_one.tsum_eq
  simp [h] at ht

/-- Every prefix carrier embeds linearly into the full tape by fixing a
nonzero vector of the complementary marginal. The argument applies to
the actual split supplied by the record, including the empty prefix. -/
theorem prefixEntropy_of_sort {δ : ℝ} (S : JointSort Z δ) (hδ : δ ≤ 1)
    {ρ : State Letters} {τ σ : State Z.tape.H}
    (hτ : Reduced Z.Y.record.pull ρ τ) (hσ : Reduced (sortedReadout S).record.pull ρ σ)
    (y : ℝ) {u : ℝ} (hu : Z.Y.d.size σ (Z.tape.through y) u) :
    ∃ v, Z.Y.d.size τ (Z.tape.through y) v ∧
      |v - u| ≤ δ * (2 + Real.log (Fintype.card Z.tape.String) - Real.log δ) := by
  let P := Z.tape.through y
  let D := Z.Y.d.split P
  obtain ⟨a, ha⟩ := channelState D.left τ
  obtain ⟨b, hb⟩ := channelState D.right τ
  obtain ⟨z, hz⟩ := prefix_nonzero b
  let L := (pairWith D (b.vec z)).toLinearMap
  have hL : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro v hv
    have hn : ‖D.pair v (b.vec z)‖ = 0 := by
      change ‖L v‖ = 0
      rw [hv, norm_zero]
    rw [pairNorm, mul_eq_zero] at hn
    exact norm_eq_zero.mp (hn.resolve_right (norm_ne_zero_iff.mpr hz))
  let : FiniteDimensional ℂ (Z.Y.d.H P).E := FiniteDimensional.of_injective L hL
  have hl : Module.finrank ℂ (Z.Y.d.H P).E ≤ Fintype.card Z.tape.String := by
    simpa only [finrank_euclideanSpace] using LinearMap.finrank_le_finrank_of_injective hL
  have hlog : Real.log (Module.finrank ℂ (Z.Y.d.H P).E) ≤
      Real.log (Fintype.card Z.tape.String) := by
    let : Nonempty Z.tape.String := ⟨fun k => ⟨0, Z.tape.positive k⟩⟩
    by_cases hzero : Module.finrank ℂ (Z.Y.d.H P).E = 0
    · rw [hzero, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hzero) (by exact_mod_cast hl)
  obtain ⟨d, hd, he⟩ := hu
  have ha' : Reduced (Z.Y.d.past y) τ a := fun U => (ha U).symm
  have hd' : Reduced (Z.Y.d.past y) σ d := hd
  have hdist := Records.predual_of_error (S.cuts y) (Set.mem_univ ρ)
    (fun U => (ha' U).trans (hτ _))
    (fun U => (hd' U).trans ((hσ _).trans (congrArg ρ.read (Records.inclusion_pull S.sorted _))))
  have hf := Records.finiteEntropy a
  refine ⟨entropy a, ⟨a, ha', hf⟩, (Records.entropy_continuity hf he hdist hδ).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (add_le_add_right hlog 2) _)
    ((predualPos a d).trans hdist)

/-- Transfer the Page curve on the sorted comparison to the literal
prefixes of one reached tape state. The same blank state enters both
comparisons, including the blank subtraction. -/
theorem allCuts_of_sort {δ ε : ℝ} (S : JointSort Z δ) (hδ : δ ≤ 1)
    (hideal : QG.Canonical.BH.Page.allCuts B.pair F i (sortedReadout S) R ε) :
    QG.Canonical.BH.Page.allCuts B.pair F i Z.Y R
      (ε + δ * (2 + Real.log (Fintype.card Z.tape.String) - Real.log δ) / R ^ 2) := by
  let b := δ * (2 + Real.log (Fintype.card Z.tape.String) - Real.log δ)
  have hb : 0 ≤ b := by
    have hε : 0 ≤ δ := by
      obtain ⟨C, D, _, h⟩ := S.delivered
      exact (Records.completeError_nonneg C D _).trans h
    let : Nonempty Z.tape.String := ⟨fun k => ⟨0, Z.tape.positive k⟩⟩
    have hn : 0 ≤ Real.log (Fintype.card Z.tape.String) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    exact mul_nonneg hε (by linarith [Real.log_nonpos hε hδ])
  refine ⟨hideal.1.trans (le_add_of_nonneg_right (div_nonneg hb (sq_nonneg R))), ?_⟩
  intro ρ
  obtain ⟨σ, hσ, hs⟩ := hideal.2 ρ
  obtain ⟨τ, hτ⟩ := channelState Z.Y.record ρ
  have hτ' : Reduced Z.Y.record.pull ρ τ := fun U => (hτ U).symm
  refine ⟨τ, hτ', fun y hy => ?_⟩
  obtain ⟨u, t, hu, ht, hcurve, hnet⟩ := hs y hy
  obtain ⟨v, hv, he⟩ := prefixEntropy_of_sort S hδ hτ' hσ y hu
  let e := QG.Canonical.BH.Page.curve B.pair F i y
  have herr : |(v-u)/R^2| ≤ b/R^2 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg R)]
    exact div_le_div_of_nonneg_right he (sq_nonneg R)
  refine ⟨v, t, hv, ht, ?_, ?_⟩
  · calc
      |v/R^2-e| = |(v-u)/R^2+(u/R^2-e)| := by rw [sub_div]; congr 1; ring
      _ ≤ |(v-u)/R^2| + |u/R^2-e| := abs_add_le _ _
      _ ≤ ε + b/R^2 := by linarith only [herr, hcurve]
  · calc
      |(v-t)/R^2-e| = |(v-u)/R^2+((u-t)/R^2-e)| := by simp only [sub_div]; congr 1; ring
      _ ≤ |(v-u)/R^2| + |(u-t)/R^2-e| := abs_add_le _ _
      _ ≤ ε + b/R^2 := by linarith only [herr, hnet]

/-- The qubit pull of the comparison uses the identical tape marginal
and the actual qubit insertion at every date. -/
def sortedBit {δ : ℝ} (S : JointSort Z δ) (y : ℝ) :=
  isometry Z.Y.qubit ∘ isometry S.sorted ∘ Z.Y.d.past y

theorem bitError_of_sort {δ : ℝ} (S : JointSort Z δ) (y : ℝ) :
    ErrorLE (Z.Y.bit y) (sortedBit S y) δ := by
  simpa only [Page.Readout.bit, sortedBit, Function.comp_assoc] using
    Records.ErrorLE_input Z.Y.qubit (S.cuts y)

/-- Keep the calibrated decoder and its output rotation from the ideal
experiment. The actual read pays the complete joint-tape error once. -/
theorem calibratedBit_of_sort {δ ε : ℝ} (S : JointSort Z δ) (y : ℝ)
    (hd : calibratesBit (sortedBit S y) Set.univ ε) :
    calibratesBit (Z.Y.bit y) Set.univ (δ + ε) := by
  obtain ⟨dec, U, haccess, hdec⟩ := hd
  refine ⟨dec, U, haccess, ?_⟩
  have he := Records.ErrorLE_post (Records.postChannel dec (rotation U)) (bitError_of_sort S y)
  have he' : ErrorLE (Z.Y.bit y ∘ dec.pull ∘ pullOp U)
      (sortedBit S y ∘ dec.pull ∘ pullOp U) δ := by
    have hp : ((Records.postChannel dec (rotation U)).pull : Pull _ _) = dec.pull ∘ pullOp U := by
      funext T
      rw [Records.postChannel_pull, rotationPull]
      rfl
    simpa only [hp] using he
  exact Records.ErrorLE_triangle he' hdec

end QG.Scalar.Evaporation
