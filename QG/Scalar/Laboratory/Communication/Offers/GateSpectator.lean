import QG.Scalar.Laboratory.Controls.LabOrdinarySpectator
import QG.Scalar.Laboratory.Controls.LabGateInvolution
import QG.Scalar.Laboratory.Communication.Offers.StageActions

/-! Zero occupation of an untouched coordinate under complete and partial gates. -/

noncomputable section

open Filter Set
open scoped Classical Nat

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open private labExchange_spectator from QG.Scalar.Laboratory.Controls.LabOccupationGate
open private pointerWord pointerWord_spectator pointer_sum from QG.Scalar.Laboratory.Controls.LabPointer

variable {H : Hilbert} {ι : Type}

/-- The closed sum of all columns with occupation zero at one coordinate. -/
def zeroOccupation (T : Columns H (ι → ℕ)) (i : ι) : Submodule ℂ H.E :=
  (⨆ a : {a : ι → ℕ // a i = 0}, LinearMap.range (T.V a.val).toLinearMap).topologicalClosure

theorem column_mem_zeroOccupation (T : Columns H (ι → ℕ)) {i : ι} {a : ι → ℕ}
    (h : a i = 0) (z : T.rem.E) : T.V a z ∈ zeroOccupation T i :=
  Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem ⟨a, h⟩ ⟨z, rfl⟩)

private theorem zeroOccupation_closed (T : Columns H (ι → ℕ)) (i : ι) :
    IsClosed (zeroOccupation T i : Set H.E) :=
  Submodule.isClosed_topologicalClosure _

/-- The closed-subspace test gives exactly the convergent expansion used by
the reset-tail bound, with coefficients in the original spectator. -/
theorem mem_zeroOccupation_iff (T : Columns H (ι → ℕ)) (i : ι) (v : H.E) :
    v ∈ zeroOccupation T i ↔
      ∃ z : {a : ι → ℕ // a i = 0} → T.rem.E, HasSum (fun a => T.V a.val (z a)) v := by
  let V (a : {a : ι → ℕ // a i = 0}) := T.V a.val
  have hAll : OrthogonalFamily ℂ (fun _ => T.rem.E) T.V := T.orthogonal
  have hV : OrthogonalFamily ℂ (fun _ => T.rem.E) V := hAll.comp Subtype.val_injective
  constructor
  · intro hv
    change v ∈ (⨆ a, LinearMap.range (V a).toLinearMap).topologicalClosure at hv
    rw [← hV.range_linearIsometry] at hv
    obtain ⟨z, rfl⟩ := hv
    exact ⟨z, hV.hasSum_linearIsometry z⟩
  · rintro ⟨z, hz⟩
    exact (zeroOccupation_closed T i).mem_of_tendsto hz
      (Eventually.of_forall fun s => Submodule.sum_mem _ fun a _ =>
        column_mem_zeroOccupation T a.property (z a))

private theorem zeroOccupation_map_of_columns (T : Columns H (ι → ℕ)) (i : ι) (K : Op H)
    (h : ∀ a z, a i = 0 → K (T.V a z) ∈ zeroOccupation T i) :
    Set.MapsTo K (zeroOccupation T i) (zeroOccupation T i) := by
  have hComap : IsClosed ((zeroOccupation T i).comap K.toLinearMap : Set H.E) :=
    (zeroOccupation_closed T i).preimage K.continuous
  have hLe : (⨆ a : {a : ι → ℕ // a i = 0}, LinearMap.range (T.V a.val).toLinearMap) ≤
      (zeroOccupation T i).comap K.toLinearMap := by
    apply iSup_le
    intro a v hv
    obtain ⟨z, rfl⟩ := hv
    exact h a.val z a.property
  exact Submodule.topologicalClosure_minimal _ hLe hComap

/-- The original slots touched by a frozen transfer, detect, or copy. -/
def gateSlots : Step ι → Set ι
  | .transfer I J => ⋃ s, Set.range (I s) ∪ Set.range (J s)
  | .detect _ I J => ⋃ s, Set.range (I s) ∪ Set.range (J false s)
  | .copy J => ⋃ s, Set.range (J false s) ∪ Set.range (J true s)

variable {c : Constants} {x : Realized c} {w : Field x} {A : OscFrame w ι}

/-- The gate preserves zero occupation at an untouched coordinate on the
whole ordinary space of such columns. -/
theorem zeroOccupation_does (D : Ordinary A) {g : Step ι} {i : ι} (hi : i ∉ gateSlots g)
    {U : Unitary x.H x.H} (hU : Canonical.Timing.does D U g) :
    Set.MapsTo U (zeroOccupation D.toColumns i) (zeroOccupation D.toColumns i) := by
  let mapColumns (U' : Unitary x.H x.H) (h : ∀ a z, a i = 0 →
      U' (D.V a z) ∈ zeroOccupation D.toColumns i) :=
    zeroOccupation_map_of_columns D.toColumns i (unitaryOp U') h
  cases g with
  | transfer I J =>
    apply mapColumns U
    intro a z ha
    have hs (s : Bool) : i ∉ Set.range (I s) ∪ Set.range (J s) :=
      fun h => hi (Set.mem_iUnion.mpr ⟨s, h⟩)
    rw [show U (D.V a z) =
      D.V (exchangeOne (I true) (J true) (exchangeOne (I false) (J false) a)) z from hU a z]
    apply column_mem_zeroOccupation D.toColumns _ z
    rw [labExchange_spectator _ _ _ (hs true), labExchange_spectator _ _ _ (hs false), ha]
  | detect b I J =>
    obtain ⟨V, rfl, hV⟩ := hU
    have each (s : Bool) :
        Set.MapsTo (V s) (zeroOccupation D.toColumns i) (zeroOccupation D.toColumns i) := by
      apply mapColumns (V s)
      intro a z ha
      rw [hV, pointer_sum]
      exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ <|
        column_mem_zeroOccupation D.toColumns
          ((pointerWord_spectator _ _ _ _ _ fun h => hi (Set.mem_iUnion.mpr ⟨s, h⟩)).trans ha) z
    exact (each true).comp (each false)
  | copy J =>
    apply mapColumns U
    intro a z ha
    have hs (s : Bool) : i ∉ Set.range (J true s) :=
      fun h => hi (Set.mem_iUnion.mpr ⟨s, Set.mem_union_right _ h⟩)
    rw [show U (D.V a z) = D.V
      (Canonical.Timing.propagate (J false true) (J true true)
        (Canonical.Timing.propagate (J false false) (J true false) a)) z from hU a z]
    apply column_mem_zeroOccupation D.toColumns _ z
    rw [Canonical.Timing.propagate_spectator _ (hs true),
      Canonical.Timing.propagate_spectator _ (hs false), ha]

/-- The exponential of a bounded generator preserves the closed zero
occupation space whenever the generator does. -/
theorem zeroOccupation_exp (T : Columns H (ι → ℕ)) (i : ι) (K : Op H)
    (hK : Set.MapsTo K (zeroOccupation T i) (zeroOccupation T i)) :
    Set.MapsTo (fun v => NormedSpace.exp K v) (zeroOccupation T i) (zeroOccupation T i) := by
  intro v hv
  let P := zeroOccupation T i
  have hPow (k : ℕ) : (K ^ k) v ∈ P := by
    induction k with
    | zero => rw [pow_zero, one_apply_eq_self]; exact hv
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hK ih
  let ev : Op H →L[ℂ] H.E := ContinuousLinearMap.apply ℂ H.E v
  have hSum := ev.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) K)
  apply (zeroOccupation_closed T i).mem_of_tendsto hSum
  exact Eventually.of_forall fun s => P.sum_mem fun k _ => P.smul_mem _ (hPow k)

/-- A fractional action of the explicit involutive logarithm preserves
the same untouched zero occupation for every real gate parameter. -/
theorem zeroOccupation_partialGate (D : Ordinary A) {g : Step ι} {i : ι}
    (hi : i ∉ gateSlots g) {U : Unitary x.H x.H} (hU : Canonical.Timing.does D U g) (t : ℝ) :
    Set.MapsTo (fun v => NormedSpace.exp ((-Complex.I * t) •
      (((Real.pi / 2) • (1 - unitaryOp U)) : Op x.H)) v)
      (zeroOccupation D.toColumns i) (zeroOccupation D.toColumns i) := by
  apply zeroOccupation_exp
  intro v hv
  let P := zeroOccupation D.toColumns i
  have hUv := zeroOccupation_does D hi hU hv
  change (-Complex.I * t) • ((Real.pi / 2) • (v - U v)) ∈ P
  exact P.smul_mem _ (by rw [← Complex.coe_smul]; exact P.smul_mem _ (P.sub_mem hv hUv))

/-- Every separated step supplies one implementing involution and its
chosen logarithm, including preservation at all untouched coordinates. -/
theorem zeroOccupation_separatedGate [Fintype ι] (D : Ordinary A) (g : Step ι)
    (hSep : QG.Scalar.Laboratory.labStepSeparated g) :
    ∃ U : Unitary x.H x.H, Function.Involutive U ∧ Canonical.Timing.does D U g ∧
      Canonical.Timing.logGate D g ((Real.pi / 2) • (1 - unitaryOp U)) ∧
      ∀ i, i ∉ gateSlots g → ∀ t : ℝ,
        Set.MapsTo (fun v => NormedSpace.exp ((-Complex.I * t) •
      (((Real.pi / 2) • (1 - unitaryOp U)) : Op x.H)) v)
          (zeroOccupation D.toColumns i) (zeroOccupation D.toColumns i) := by
  obtain ⟨U, hInv, hU⟩ := QG.Scalar.Laboratory.labStep_involution D g hSep
  exact ⟨U, hInv, hU, QG.Scalar.Laboratory.labLog_of_involution D g U hInv hU,
    fun _ hi t => zeroOccupation_partialGate D hi hU t⟩

/-- A chronological list of full or partial gates preserves the same
zero occupation when every one of its actions preserves it. -/
theorem zeroOccupation_gateList (T : Columns H (ι → ℕ)) (i : ι)
    (gates : List (Op H)) (hGates : ∀ K ∈ gates,
      Set.MapsTo K (zeroOccupation T i) (zeroOccupation T i)) {v : H.E}
    (hv : v ∈ zeroOccupation T i) :
    gates.foldl (fun u K => K u) v ∈ zeroOccupation T i := by
  induction gates generalizing v with
  | nil => exact hv
  | cons K tail ih =>
    exact ih (fun L hL => hGates L (List.mem_cons_of_mem _ hL))
      (hGates K List.mem_cons_self hv)

end QG.Scalar.Measurements.Laboratory
