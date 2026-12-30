import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixColumns

/-! The physical exchange acts on unused occupations and multiplicities
through the same column law for nominal and retuned stations. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Recognition QG.Spectral
open QG.Canonical.StationFlags

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι Key : Type} {lab : Apparatus x} {T : OscFrame w ι}
  {R : Columns lab.equipment (StationNumberLabel ι Key)}
  {I : Finset ι} {key : Key}

def StationSharpColumns (F : Unitary lab.H lab.H) : Prop :=
  ∃ ρ : (Key → Bool) → Unitary R.rem R.rem, ∀ a b y u v,
    F (lab.split.pair (T.V a u) (R.V (b,y) v)) =
      lab.split.pair (T.V (maskReplace a b I) u)
        (R.V (maskReplace b a I, Function.update y key (!y key)) (ρ y v))

theorem stationSharpColumns_of_sharp {F : Unitary lab.H lab.H}
    (hF : Sharp lab T R I key F) : StationSharpColumns (T := T) (R := R) (I := I) (key := key) F :=
  ⟨fun _ => LinearIsometryEquiv.refl ℂ _, hF⟩

def stationProgrammedSharp {L : ℝ} {B : Flag lab R key L}
    {F : Unitary lab.H lab.H} {cut program : Op lab.H}
    (P : ProgramFlip lab R B F cut program) : Unitary lab.H lab.H :=
  (P.tune.symm.trans F).trans P.tune

theorem stationProgrammedSharp_op {L : ℝ} {B : Flag lab R key L}
    {F : Unitary lab.H lab.H} {cut program : Op lab.H}
    (P : ProgramFlip lab R B F cut program) :
    unitaryOp (stationProgrammedSharp P) = P.sharpMap :=
  rfl

theorem stationSharpColumns_of_program {L : ℝ} {B : Flag lab R key L}
    {F : Unitary lab.H lab.H} {cut program : Op lab.H}
    (P : ProgramFlip lab R B F cut program) (hF : Sharp lab T R I key F) :
    StationSharpColumns (T := T) (R := R) (I := I) (key := key) (stationProgrammedSharp P) := by
  obtain ⟨U, hU⟩ := P.onColumns
  refine ⟨fun y => (U (y key)).symm.trans (U (!y key)), ?_⟩
  intro a b y u v
  have hInv : P.tune.symm (lab.split.pair (T.V a u) (R.V (b,y) v)) =
      lab.split.pair (T.V a u) (R.V (b,y) ((U (y key)).symm v)) := by
    apply P.tune.symm_apply_eq.mpr
    rw [hU, LinearIsometryEquiv.apply_symm_apply]
  simp only [stationProgrammedSharp, LinearIsometryEquiv.trans_apply, hInv]
  rw [hF a b y u ((U (y key)).symm v), hU, Function.update_self]

theorem stationSharpColumns_commutes_select {F : Unitary lab.H lab.H}
    (hF : StationSharpColumns (T := T) (R := R) (I := I) (key := key) F)
    {i : ι} (hi : i ∉ I) (cap : ℕ) :
    Commute (unitaryOp F) (lab.split.right.pull
      (stationColumnProjection R {a | a.1 i ≤ cap})) := by
  obtain ⟨ρ,hρ⟩ := hF
  apply onTotal (stationPairColumn_total lab.split T.toColumns R)
  rintro ⟨⟨a,b,y⟩,u,v⟩
  let P := stationColumnProjection R {z | z.1 i ≤ cap}
  change F (lab.split.right.pull P (lab.split.pair (T.V a u) (R.V (b,y) v))) =
    lab.split.right.pull P (F (lab.split.pair (T.V a u) (R.V (b,y) v)))
  rw [lab.split.second, hρ, lab.split.second, stationColumnProjection_apply,
    stationColumnProjection_apply]
  have hb : maskReplace b a I i = b i := by simp [maskReplace, hi]
  simp only [Set.mem_ofPred_eq, hb]
  split_ifs
  · exact hρ a b y u v
  · change F (pairWith (QG.Scalar.Records.swapLegs lab.split) (T.V a u) 0) =
      pairWith (QG.Scalar.Records.swapLegs lab.split) (T.V (maskReplace a b I) u) 0
    rw [map_zero, map_zero, map_zero]

private theorem stationMask_change_outside {i : ι} (hi : i ∉ I) (a b : ι → ℕ) (m : ℕ) :
    maskReplace a (changeNumber b i m) I = maskReplace a b I ∧
    maskReplace (changeNumber b i m) a I = changeNumber (maskReplace b a I) i m := by
  constructor <;> funext j <;> by_cases hj : j = i
  · subst j
    simp [maskReplace, hi]
  · simp [changeNumber, Function.update_of_ne hj, maskReplace]
  · subst j
    simp [changeNumber, maskReplace, hi]
  · simp [changeNumber, Function.update_of_ne hj, maskReplace]

theorem stationSharpColumns_commutes_numberMove {F : Unitary lab.H lab.H}
    (hF : StationSharpColumns (T := T) (R := R) (I := I) (key := key) F)
    {i : ι} (hi : i ∉ I) (n m : ℕ) :
    Commute (unitaryOp F) (lab.split.right.pull (stationNumberMove R i n m)) := by
  obtain ⟨ρ,hρ⟩ := hF
  apply onTotal (stationPairColumn_total lab.split T.toColumns R)
  rintro ⟨⟨a,b,y⟩,u,v⟩
  let P := stationNumberMove R i n m
  change F (lab.split.right.pull P (lab.split.pair (T.V a u) (R.V (b,y) v))) =
    lab.split.right.pull P (F (lab.split.pair (T.V a u) (R.V (b,y) v)))
  rw [lab.split.second, hρ, lab.split.second, stationNumberMove_apply, stationNumberMove_apply]
  have hb : maskReplace b a I i = b i := by simp [maskReplace, hi]
  rw [hb]
  split_ifs
  · rw [hρ, (stationMask_change_outside hi a b m).1, (stationMask_change_outside hi a b m).2]
  · change F (pairWith (QG.Scalar.Records.swapLegs lab.split) (T.V a u) 0) =
      pairWith (QG.Scalar.Records.swapLegs lab.split) (T.V (maskReplace a b I) u) 0
    rw [map_zero, map_zero, map_zero]

theorem stationSharpColumns_commutes_quadrature {F : Unitary lab.H lab.H}
    (hF : StationSharpColumns (T := T) (R := R) (I := I) (key := key) F)
    (cap : ℕ) (j : AxisIndex ι) (hj : j.1 ∉ I) :
    Commute (unitaryOp F) (lab.split.right.pull (stationBoundedQuadrature R cap j)) := by
  unfold stationBoundedQuadrature
  rw [map_sum]
  apply Commute.sum_right
  intro n _
  let up := Real.sqrt ((n : ℝ)+1) • stationNumberMove R j.1 n (n+1)
  let down := Real.sqrt (n : ℝ) • stationNumberMove R j.1 n (n-1)
  have hu : Commute (unitaryOp F) (lab.split.right.pull up) := by
    change Commute (unitaryOp F) (lab.split.right.toOperation.pull
      ((Real.sqrt ((n : ℝ)+1) : ℂ) • stationNumberMove R j.1 n (n+1)))
    rw [map_smul]
    exact (stationSharpColumns_commutes_numberMove hF hj n (n+1)).smul_right _
  have hd : Commute (unitaryOp F) (lab.split.right.pull down) := by
    change Commute (unitaryOp F) (lab.split.right.toOperation.pull
      ((Real.sqrt (n : ℝ) : ℂ) • stationNumberMove R j.1 n (n-1)))
    rw [map_smul]
    exact (stationSharpColumns_commutes_numberMove hF hj n (n-1)).smul_right _
  change Commute (unitaryOp F) (lab.split.right.toOperation.pull
    (if j.2 then Complex.I • (up-down) else up+down))
  split_ifs
  · rw [map_smul, map_sub]
    exact (hu.sub_right hd).smul_right _
  · rw [map_add]
    exact hu.add_right hd

end QG.Scalar.Measurements.Stations
