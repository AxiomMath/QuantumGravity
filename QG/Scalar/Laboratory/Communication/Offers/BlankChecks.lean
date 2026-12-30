import QG.Scalar.Laboratory.Communication.Offers.PilotAddresses
import QG.Scalar.Laboratory.Controls.LabTerminalRead
import QG.Scalar.Laboratory.Controls.LabOpeningGauge
import QG.Scalar.BlackHoles.Records.Memory.BlockEntropy

/-! Literal occupation checks on the waited stock, from the ordinary
vacant columns and the common working gauge. -/

noncomputable section

open Set ContinuousLinearMap
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Recognition
open private rail_not_pilot writer_not_pilot from QG.Scalar.Laboratory.Communication.Offers.PilotAddresses
open private StagePlacement.origin_rail from QG.Scalar.Laboratory.Communication.Offers.StagePlacement

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}

private theorem occupationCheck_projection {ι : Type} {A : OscFrame w ι}
    {event : Set (ι → ℕ)} {P : Op x.H} (hP : A.check event P) : IsStarProjection P := by
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
  · apply onTotal (QG.Scalar.Laboratory.labColumnTotal A.toColumns)
    rintro ⟨a, v⟩
    change P (P (A.V a v)) = P (A.V a v)
    rw [hP a v]
    split_ifs with ha
    · exact (hP a v).trans (ite_eq_left ha)
    · exact map_zero P
  · apply onTotal (QG.Scalar.Laboratory.labColumnTotal A.toColumns)
    rintro ⟨b, v⟩
    apply eqByTotal (QG.Scalar.Laboratory.labColumnTotal A.toColumns)
    rintro ⟨a, u⟩
    change ⟪A.V a u, P.adjoint (A.V b v)⟫_ℂ = ⟪A.V a u, P (A.V b v)⟫_ℂ
    rw [adjoint_inner_right, hP a u, hP b v]
    by_cases hab : a = b
    · subst b
      split_ifs <;> simp
    · split_ifs <;> simp [A.orthogonal _ _ hab]

private theorem occupationCheck_fixes_gauged {ι : Type} [Fintype ι] {A : OscFrame w ι}
    (D : Ordinary A) {J : Unitary x.H x.H} (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    {axes : Set ι} {P : Op x.H} (hP : A.check {b | ∀ l ∈ axes, b l = 0} P)
    (u : x.H.E) (hZero : ∀ l ∈ axes, u ∈ zeroOccupation D.toColumns l) : P (J u) = J u := by
  obtain ⟨K, hK⟩ := QG.Scalar.Laboratory.labWorkingGauge_columns (D := D) hJ
  apply eqByTotal (QG.Scalar.Laboratory.labColumnTotal A.toColumns)
  rintro ⟨b, v⟩
  obtain ⟨z, rfl⟩ := K.surjective v
  change ⟪A.V b (K z), P (J u)⟫_ℂ = ⟪A.V b (K z), J u⟫_ℂ
  have hSelf := (occupationCheck_projection hP).isSelfAdjoint.adjoint_eq
  rw [← adjoint_inner_left, hSelf, hP]
  by_cases hb : ∀ l ∈ axes, b l = 0
  · simp only [Set.mem_ofPred_eq, ite_eq_left hb]
  · obtain ⟨l, hl, hbl⟩ : ∃ l ∈ axes, b l ≠ 0 := by push Not at hb; exact hb
    obtain ⟨u', hu'⟩ := (mem_zeroOccupation_iff D.toColumns l u).mp (hZero l hl)
    have hSum := ((innerSL ℂ (D.V b z)).hasSum hu').tsum_eq
    have hTerms (p : {p : ι → ℕ // p l = 0}) : ⟪D.V b z, D.V p.val (u' p)⟫_ℂ = 0 :=
      D.orthogonal _ _ (fun h => hbl (by rw [h]; exact p.property)) z (u' p)
    simp only [innerSL_apply_apply, hTerms, tsum_zero] at hSum
    simp only [Set.mem_ofPred_eq, ite_eq_right hb, inner_zero_left, ← hK, J.inner_map_map, ← hSum]

/-- Squared column error bounds the actual probability of failing the
vacancy check on any specified set of modes. -/
theorem blankCheck_of_gauged_columns {ι : Type} [Fintype ι] {A : OscFrame w ι}
    (D : Ordinary A) {J : Unitary x.H x.H} (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    {axes : Set ι} (σ : State x.H) (v : ℕ → x.H.E) {ε : ℝ} (hε : 0 ≤ ε)
    (hZero : ∀ i l, l ∈ axes → v i ∈ zeroOccupation D.toColumns l)
    (hError : (∑' i, ENNReal.ofReal (‖σ.vec i - J (v i)‖ ^ 2)) ≤ ENNReal.ofReal ε) :
    ∃ P, A.check {a | ∀ l ∈ axes, a l = 0} P ∧ 1 - probability σ P ≤ ε := by
  obtain ⟨P, hP⟩ := QG.Scalar.Laboratory.labOccupationCheck_exists A {a | ∀ l ∈ axes, a l = 0}
  have hProj := occupationCheck_projection hP
  let Q : Op x.H := 1 - P
  have hQ : IsStarProjection Q := hProj.one_sub
  have hFix (i : ℕ) : Q (J (v i)) = 0 := by
    change J (v i) - P (J (v i)) = 0
    rw [occupationCheck_fixes_gauged D hJ hP _ (hZero i), sub_self]
  have hNorm (i : ℕ) : ‖Q (σ.vec i)‖ ≤ ‖σ.vec i - J (v i)‖ := by
    have hh := Q.le_of_opNorm_le hQ.norm_le (σ.vec i - J (v i))
    simpa only [map_sub, hFix i, sub_zero, one_mul] using hh
  have hRead : (σ.read Q).re = 1 - probability σ P := by
    change (readFunctional σ (1 - P)).re = 1 - (σ.read P).re
    rw [map_sub]
    change (σ.read 1 - σ.read P).re = _
    rw [readOne, Complex.sub_re, Complex.one_re]
  have hSum := Complex.hasSum_re (readSum σ Q)
  change HasSum (fun i => (ev (σ.vec i) Q).re) (σ.read Q).re at hSum
  simp only [Records.projectionEv hQ, Complex.ofReal_re] at hSum
  refine ⟨P, hP, (ENNReal.ofReal_le_ofReal_iff hε).mp ?_⟩
  rw [← hRead, ← hSum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hSum.summable]
  exact (ENNReal.tsum_le_tsum (fun i =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hNorm i) 2))).trans hError

variable {n j : ℕ} {J : Unitary x.H x.H} {δ : ℝ}

/-- The original main opening's origin rails are among the vacant working modes. -/
theorem Equipment.mainBlank_of_gauged_columns {S : ℝ} (E : Equipment w S n)
    (D : Ordinary E.modes) (hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J)
    (install : Program → State x.H) (s : Program) (t : ℝ) (v : ℕ → x.H.E) (hδ : 0 ≤ δ)
    (hZero : ∀ i l, l ∉ StageLayout.pilotModes n → v i ∈ zeroOccupation D.toColumns l)
    (hError : (∑' i, ENNReal.ofReal (‖(E.opening install s t).supply.stock.vec i - J (v i)‖ ^ 2))
      ≤ ENNReal.ofReal (δ/2)) :
    ∃ P, E.modes.check {a | ∀ i k, a (StageLayout.origin s i k) = 0} P ∧
      1 - probability (E.opening install s t).supply.stock P ≤ δ/2 := by
  let axes := range (Function.uncurry (StageLayout.origin (n := n) s))
  obtain ⟨r, hr, _⟩ := StagePlacement.origin_rail (n := n) s
  have hAxes : ∀ l ∈ axes, l ∉ StageLayout.pilotModes n := by
    rintro _ ⟨⟨i, k⟩, rfl⟩
    change StageLayout.origin s i k ∉ StageLayout.pilotModes n
    rw [hr]
    exact rail_not_pilot r i k
  obtain ⟨P, hP, hCost⟩ := blankCheck_of_gauged_columns D hJ (axes := axes) _ v
    (div_nonneg hδ (by norm_num)) (fun i l hl => hZero i l (hAxes l hl)) hError
  refine ⟨P, ?_, hCost⟩
  convert hP using 1
  ext a
  constructor
  · rintro h _ ⟨⟨i, k⟩, rfl⟩
    exact h i k
  · intro h i k
    exact h _ ⟨(i, k), rfl⟩

namespace Equipment

variable (E : Equipment w (physicalS j) n) (install : Program → State x.H) (z : Check)
variable (D : Ordinary E.modes) (hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J)
variable (ρ : State x.H) (t : ℝ) (v : ℕ → x.H.E) (hδ : 0 ≤ δ)
variable (hZero : ∀ i l, l ∉ StageLayout.pilotModes n → v i ∈ zeroOccupation D.toColumns l)

include D hJ hδ hZero

/-- Vacancy at the actual standby entrance station. -/
theorem standbyBlank_of_gauged_columns (direct : Bool)
    (hError : (∑' i, ENNReal.ofReal
      (‖(E.standbyOffer install z direct ρ t).fresh.supply.stock.vec i - J (v i)‖ ^ 2))
      ≤ ENNReal.ofReal (δ/2)) :
    ∃ P, E.modes.check {a | ∀ l ∈ range (Function.uncurry
      ((E.apparatus install).station (if direct then 1 else 0))), a l = 0} P ∧
      1 - probability (E.standbyOffer install z direct ρ t).fresh.supply.stock P ≤ δ/2 := by
  refine blankCheck_of_gauged_columns D hJ _ v (div_nonneg hδ (by norm_num)) ?_ hError
  rintro i _ ⟨⟨b, k⟩, rfl⟩
  exact hZero i _ (rail_not_pilot _ b k)

/-- Vacancy at either entrance of the actual paired offer. -/
theorem pairedBlank_of_gauged_columns (direct : Bool)
    (hError : (∑' i, ENNReal.ofReal
      (‖(E.pairedOffer install z direct ρ t).fresh.supply.stock.vec i - J (v i)‖ ^ 2))
      ≤ ENNReal.ofReal (δ/2)) :
    ∃ P, E.modes.check {a | ∀ l ∈ range (Function.uncurry
      (if direct then (E.apparatus install).rails z.site .entry else StageLayout.side (z.site.trial == .sender))),
      a l = 0} P ∧ 1 - probability (E.pairedOffer install z direct ρ t).fresh.supply.stock P ≤ δ/2 := by
  refine blankCheck_of_gauged_columns D hJ _ v (div_nonneg hδ (by norm_num)) ?_ hError
  rintro i _ ⟨⟨b, k⟩, rfl⟩
  cases direct <;> exact hZero i _ (rail_not_pilot _ b k)

/-- Vacancy on the selected actual coherent memory rails. -/
theorem memoryBlank_of_gauged_columns (last : Bool)
    (hError : (∑' i, ENNReal.ofReal
      (‖(E.memoryOffer install z last ρ t).fresh.supply.stock.vec i - J (v i)‖ ^ 2))
      ≤ ENNReal.ofReal (δ/2)) :
    ∃ P, E.modes.check {a | ∀ l ∈ range (Function.uncurry
      ((E.apparatus install).rails z.site (if last then .second else .first))), a l = 0} P ∧
      1 - probability (E.memoryOffer install z last ρ t).fresh.supply.stock P ≤ δ/2 := by
  refine blankCheck_of_gauged_columns D hJ _ v (div_nonneg hδ (by norm_num)) ?_ hError
  rintro i _ ⟨⟨b, k⟩, rfl⟩
  exact hZero i _ (rail_not_pilot _ b k)

/-- Vacancy on the selected actual writer modes. -/
theorem recordBlank_of_gauged_columns (last : Bool)
    (hError : (∑' i, ENNReal.ofReal
      (‖(E.recordOffer install z last ρ t).fresh.supply.stock.vec i - J (v i)‖ ^ 2))
      ≤ ENNReal.ofReal (δ/2)) :
    ∃ P, E.modes.check {a | ∀ l ∈ recordAddresses ((E.apparatus install).write z.site) last, a l = 0} P ∧
      1 - probability (E.recordOffer install z last ρ t).fresh.supply.stock P ≤ δ/2 := by
  refine blankCheck_of_gauged_columns D hJ _ v (div_nonneg hδ (by norm_num)) ?_ hError
  rintro i _ ⟨⟨b, k⟩, rfl⟩
  exact hZero i _ (writer_not_pilot (z.site.trial == .sender) last b k)

end Equipment
end QG.Scalar.Measurements.Laboratory
