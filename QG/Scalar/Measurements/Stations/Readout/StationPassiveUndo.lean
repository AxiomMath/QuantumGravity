import QG.Scalar.Measurements.Stations.Readout.StationPassiveCreation
import QG.Scalar.Measurements.Stations.Readout.StationPassiveFactors
import QG.Scalar.Measurements.Stations.Recovery.StationReceiverAccess
import QG.Scalar.Measurements.Stations.Recovery.StationReceiverMemory

/-! The physical passive undo and its literal chronological memory access. -/

noncomputable section
open scoped Classical InnerProductSpace Matrix

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Recognition QG.Witness
open QG.Canonical QG.Canonical.StationRows QG.Canonical.Stations
open QG.Scalar.Integration (splitUnitary_pair)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {N : ℕ} {k : Scale N} {A : Layout k} {Q : Mask} {B : Hilbert}
  {ports : Columns B (RegisterIndex A)}

private theorem passiveOther_update_off (a b : A.Ports → ℕ) (y z : A.Keys → Bool)
    (j : A.Ports) (hj : ¬ A.inMask Q j) (hb : 0 < b j) :
    stationPassiveOther A Q b z = stationPassiveOther A Q (changeNumber a j (a j+1)) y ↔
      stationPassiveOther A Q (changeNumber b j (b j-1)) z = stationPassiveOther A Q a y := by
  rw [stationPassiveOther_eq, stationPassiveOther_eq]
  constructor <;> rintro ⟨h,hy⟩ <;> refine ⟨fun i hi => ?_, hy⟩
  · by_cases hji : i = j
    · subst i
      have he := h j hj
      simp only [changeNumber, Function.update_self] at he ⊢
      omega
    · simpa only [changeNumber, Function.update, dite_eq_right hji] using h i hi
  · by_cases hji : i = j
    · subst i
      have he := h j hj
      simp only [changeNumber, Function.update_self] at he ⊢
      omega
    · simpa only [changeNumber, Function.update, dite_eq_right hji] using h i hi

private theorem stationPassiveLift_undo (F : StationPassiveFactor (Q := Q) ports)
    (U : Unitary (StationPassiveNumber (StationPassivePorts A Q))
      (StationPassiveNumber (StationPassivePorts A Q)))
    (hVac : U (stationPassiveBasis 0) = stationPassiveBasis 0)
    (hRise : ∀ (j : StationPassivePorts A Q) (a b : StationPassivePorts A Q → ℕ),
      ⟪stationPassiveBasis b, U (Real.sqrt ((a j : ℝ)+1) •
        stationPassiveBasis (changeNumber a j (a j+1)))⟫_ℂ =
      ∑ i, (stationUnmixMatrix A Q i j : ℂ) * (Real.sqrt (b i) : ℂ) *
        ⟪stationPassiveBasis (changeNumber b i (b i-1)), U (stationPassiveBasis a)⟫_ℂ) :
    PassiveUndo A ports Q (stationPassiveLift F U) := by
  constructor
  · intro y v
    rw [← stationPassive_column F 0 y v, stationPassiveLift, splitUnitary_pair]
    exact congrArg (fun v' => F.split.pair v'
      (F.restSplit.pair (stationCountBasis _ (stationPassiveOther A Q 0 y)) v)) hVac
  · intro j a b y z u v
    rw [← Complex.coe_smul, map_smul, inner_smul_right, stationPassiveLift_entry]
    simp_rw [stationPassiveLift_entry F U]
    let a₀ := stationPassiveRestrict A Q a
    let b₀ := stationPassiveRestrict A Q b
    let term (i : A.Ports) : ℂ :=
      (A.unmixCoeff Q i j : ℂ) * (Real.sqrt (b i) : ℂ) *
        (⟪stationPassiveBasis (stationPassiveRestrict A Q (changeNumber b i (b i-1))),
          U (stationPassiveBasis a₀)⟫_ℂ *
        ((if stationPassiveOther A Q (changeNumber b i (b i-1)) z =
          stationPassiveOther A Q a y then 1 else 0) * ⟪v,u⟫_ℂ))
    change _ = ∑ i, term i
    by_cases hj : A.inMask Q j
    · let j₀ : StationPassivePorts A Q := ⟨j,hj⟩
      have hSum : (∑ i, term i) = ∑ i : StationPassivePorts A Q, term i.val := by
        trans ∑ i ∈ Finset.univ.filter (A.inMask Q), term i
        · symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
          have hOff : ¬ A.inMask Q i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hNe : i ≠ j := fun h => hOff (h.symm ▸ hj)
          simp [term, stationUnmixCoeff_unselected_row A Q i j hOff, hNe]
        · rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
      rw [hSum, stationPassiveRestrict_update A Q a j₀ (a j+1),
        stationPassiveOther_update A Q a y j₀ (a j+1), ← mul_assoc,
        ← inner_smul_right, ← map_smul, Complex.coe_smul, hRise j₀ a₀ b₀, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [term, stationUnmixMatrix]
      rw [stationPassiveRestrict_update A Q b i (b i.val-1),
        stationPassiveOther_update A Q b z i (b i.val-1), mul_assoc]
    · rw [Finset.sum_eq_single j]
      · dsimp only [term]
        rw [stationUnmixCoeff_unselected_col A Q j j hj, ite_eq_left rfl, Complex.ofReal_one, one_mul,
          stationPassiveRestrict_update_off A Q a j hj, stationPassiveRestrict_update_off A Q b j hj]
        by_cases hb : b j = 0
        · have hne : stationPassiveOther A Q b z ≠
              stationPassiveOther A Q (changeNumber a j (a j+1)) y := by
            intro he
            have he' := ((stationPassiveOther_eq A Q b _ z y).mp he).1 j hj
            simp [changeNumber, hb] at he'
          simp [hb, hne]
        · have hequiv := passiveOther_update_off a b y z j hj (Nat.pos_of_ne_zero hb)
          by_cases he : stationPassiveOther A Q b z =
              stationPassiveOther A Q (changeNumber a j (a j+1)) y
          · have hn := ((stationPassiveOther_eq A Q b _ z y).mp he).1 j hj
            simp only [changeNumber, Function.update_self] at hn
            rw [ite_eq_left he, ite_eq_left (hequiv.mp he), hn, Nat.cast_succ]
          · rw [ite_eq_right he, ite_eq_right (fun h => he (hequiv.mpr h))]
            simp
      · intro i _ hi
        simp [term, stationUnmixCoeff_unselected_col A Q i j hj, hi]
      · simp

private theorem stationPassiveLift_matrix (F : StationPassiveFactor (Q := Q) ports)
    (U : Unitary (StationPassiveNumber (StationPassivePorts A Q))
      (StationPassiveNumber (StationPassivePorts A Q))) :
    ∃ f : RegisterIndex A → RegisterIndex A → ℂ, ∀ a b y z u v,
      ⟪ports.V (a,y) u, unitaryOp (stationPassiveLift F U) (ports.V (b,z) v)⟫_ℂ =
        if receiverUntouched A Q a b y z then
          f (receiverTruncate A Q a, receiverFlags A Q y)
            (receiverTruncate A Q b, receiverFlags A Q z) * ⟪u,v⟫_ℂ
        else 0 := by
  let f (p q : RegisterIndex A) :=
    if p.2 = q.2 then
      ⟪stationPassiveBasis (stationPassiveRestrict A Q p.1),
        U (stationPassiveBasis (stationPassiveRestrict A Q q.1))⟫_ℂ
    else 0
  have hSel (a : A.Ports → ℕ) :
      stationPassiveRestrict A Q (receiverTruncate A Q a) = stationPassiveRestrict A Q a :=
    funext fun i => ite_eq_left i.property
  refine ⟨f, fun a b y z u v => ?_⟩
  change ⟪ports.V (a,y) u, stationPassiveLift F U (ports.V (b,z) v)⟫_ℂ = _
  rw [stationPassiveLift_entry]
  dsimp only [f, Prod.snd, Prod.fst]
  rw [hSel, hSel]
  by_cases h : receiverUntouched A Q a b y z
  · have hFlag : receiverFlags A Q y = receiverFlags A Q z ↔ y = z := by
      refine ⟨fun he => funext fun j => ?_, fun he => congrArg (receiverFlags A Q) he⟩
      by_cases hj : ∃ i ∈ Q, ∃ r, j.2 = some (i,r)
      · simpa only [receiverFlags, ite_eq_left hj] using congrFun he j
      · exact h.2 j (fun i hi r hr => hj ⟨i,hi,r,hr⟩)
    rw [ite_eq_left h]
    by_cases hEq : y = z
    · rw [ite_eq_left (hFlag.mpr hEq), ite_eq_left ((stationPassiveOther_eq A Q a b y z).mpr ⟨h.1,hEq⟩),
        one_mul]
    · rw [ite_eq_right (fun he => hEq (hFlag.mp he)),
        ite_eq_right (fun he => hEq ((stationPassiveOther_eq A Q a b y z).mp he).2)]
      simp
  · rw [ite_eq_right h, ite_eq_right (fun he => h (by
      obtain ⟨hn, hy⟩ := (stationPassiveOther_eq A Q a b y z).mp he
      exact ⟨hn, fun j _ => congrFun hy j⟩))]
    simp

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {χ : Test} {b C L : ℝ} {ℋ : Harmonics}
  {P : Prior e χ b ℋ} {S₀ : Slots P k} {T : PilotPlan w P N L C}

/-- Realize the selected transpose on the reader's actual equipment and
record split. Off-mask numbers, every flag, and the physical multiplicity
stay on their original legs. -/
theorem stationPassiveUndo_exists (D : Reader w S S₀ T) (Q : Mask) :
    ∃ U : Unitary D.lab.equipment D.lab.equipment,
      PassiveUndo S₀.layout D.ports Q U ∧
      D.record.right.pull (unitaryOp U) ∈ memoryAlgebra D Q ∧
      ∀ j X, Flag S₀.layout D.ports j X →
        Commute (D.record.right.pull X) (D.record.right.pull (unitaryOp U)) := by
  obtain ⟨F⟩ := stationColumnFactor_exists D.ports (stationPassiveIndex S₀.layout Q)
  obtain ⟨U, hVac, hRise⟩ := stationPassiveNumber_exists (stationUnmixMatrix S₀.layout Q)
    (stationUnmixMatrix_orthogonal S₀.layout Q)
  refine ⟨stationPassiveLift F U, stationPassiveLift_undo F U hVac hRise, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := stationPassiveLift_matrix F U
    refine fun Y hY => (hY _ (Or.inl (Or.inr ⟨_, ⟨f, ?_⟩, rfl⟩))).symm
    intro a b' y z u v
    rw [hf]
    by_cases h : receiverUntouched S₀.layout Q a b' y z
    · rw [ite_eq_left h]
      unfold receiverUntouched at h
      rw [ite_eq_left h]
      congr 1
    · rw [ite_eq_right h]
      unfold receiverUntouched at h
      rw [ite_eq_right h]
  · intro j X hX
    exact receiverSplit_right_commute D.record (stationPassiveLift_flag F U j X hX)

end QG.Scalar.Measurements.Stations
