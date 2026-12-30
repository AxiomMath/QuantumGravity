import QG.Scalar.Measurements.Stations.Readout.StationSharpRows
import QG.Scalar.Measurements.Stations.Writing.StationSwitchCommand
import QG.Scalar.Measurements.Stations.Writing.StationJointProduct

/-! The exact local clock of the reader in the full ordinary evolution. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record groupAt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

local notation "Row" => StationRows.Group k A.layout.rows

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

variable (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)

abbrev calibrated := stationCalibratedReader D W sh sectors basis hx B.scale B.energy B.nonneg B.bound

/-- The summed generator used by the ordinary instrument, including masks and veto. -/
def readerDrive (mask : Mask) (r : Record) (s : ℝ) : Op Y :=
  ∑ j : Fin k.s, B.J₁.left.pull
    (∑ l, stationReaderCommand sh sectors basis hx (B.calibrated sh sectors basis hx)
      β B.scale r mask (j,l) s)

private theorem readerDrive_sum (mask : Mask) (r : Record) (s : ℝ) :
    B.readerDrive sh sectors basis hx mask r s = ∑ i : Row,
      B.J₁.left.pull (stationReaderCommand sh sectors basis hx
        (B.calibrated sh sectors basis hx) β B.scale r mask i s) := by
  simp only [readerDrive, Fintype.sum_prod_type, map_sum]

private theorem readerDrive_off (mask : Mask) (r : Record) (s : ℝ) (i : Row)
    (h : rowEnabled T D.date D.allow mask r i → s ∉ Ioo (D.date r i-D.σ) (D.date r i+D.σ)) :
    B.J₁.left.pull (stationReaderCommand sh sectors basis hx
      (B.calibrated sh sectors basis hx) β B.scale r mask i s) = 0 := by
  have hs : Function.support D.h ⊆ Ioo (-D.σ) D.σ := by
    rw [← interior_Icc]
    exact interior_maximal (subset_closure.trans D.pulseLaw.2.2.1) (D.pulseLaw.2.1 0).continuous.isOpen_support
  have hOff : rowEnabled T D.date D.allow mask r i → D.h (s-D.date r i) = 0 := by
    intro he
    by_contra hn
    have ht := hs (Function.mem_support.mpr hn)
    exact h he ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  unfold stationReaderCommand stationOrdinaryCommand
  split
  · rename_i hOn
    have hz := hOff hOn
    change B.J₁.left.pull ((-Complex.I * (D.h (s-D.date r i):ℂ)) • _) = 0
    rw [hz, Complex.ofReal_zero, mul_zero, zero_smul, map_zero]
  · exact map_zero _

variable (mask : Mask) (r : Record) (V : ℝ → Unitary Y Y)
    (hV : StationSolution (B.readerDrive sh sectors basis hx mask r) T.finish V)

include hV in
theorem readerIdle {a b₁ : ℝ} (hab : a ≤ b₁)
    (h : ∀ i, rowEnabled T D.date D.allow mask r i →
      b₁ ≤ D.date r i-D.σ ∨ D.date r i+D.σ ≤ a) : V b₁ = V a := by
  have hz (s : ℝ) (hs : s ∈ Icc a b₁) : B.readerDrive sh sectors basis hx mask r s = 0 := by
    rw [readerDrive_sum]
    refine Finset.sum_eq_zero fun i _ => B.readerDrive_off sh sectors basis hx mask r s i ?_
    intro he ht
    rcases h i he with h | h
    · exact ht.1.not_ge (hs.2.trans h)
    · exact ht.2.not_ge (h.trans hs.1)
  ext v
  have hd (s : ℝ) (hs : s ∈ Icc a b₁) :
      HasDerivWithinAt (fun u => V u v) 0 (Icc a b₁) s := by
    simpa only [hz s hs, zero_apply] using (hV.2 s v).hasDerivWithinAt
      (s := Icc a b₁)
  have hEq := (convex_Icc a b₁).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun _ _ => norm_zero.le) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hEq

/-- Restart at the left endpoint of the indicated pulse. -/
def readerLocal (D : Reader w S A T) (V : ℝ → Unitary Y Y) (r : Record) (i : Row)
    (s : ℝ) : Unitary Y Y :=
  (V (D.date r i-D.σ)).symm.trans (V (D.date r i+s))

include hV in
theorem readerLocal_derivative (hr : r ∈ T.records) (i : Row)
    (hi : rowEnabled T D.date D.allow mask r i) :
    let t := D.date r i
    let g := returnedGroup w S (P.z β.val) L t (D.frame r i) (A.layout.group i)
    let U := readerLocal D V r i
    ∃ S' : ∀ s, Return B.readLab (D.frame r i) (A.layout.group i) (fun _ => g s),
      (∀ v, U (-D.σ) v = v) ∧
      ∀ s ∈ Icc (-D.σ) D.σ, ∀ v, HasDerivAt (fun u => U u v)
        ((-Complex.I*(D.h s:ℂ)) • (U s v +
          stationWaitedCut B.J₁ (S' s) (B.readCut mask r i) L T.finish (t+s) (U s v))) s := by
  intro t g U
  let R := stationDateReturn sh sectors basis hx B.readLab S (P.z β.val) B.scale
    t (D.frame r i) (A.layout.group i)
  let S' (s : ℝ) : Return B.readLab (D.frame r i) (A.layout.group i) (fun _ => g s) :=
    { identify := (R (t+s)).identify
      equipment := (R (t+s)).equipment
      axes := by simpa only [g, R, add_sub_cancel_left] using (R (t+s)).axes }
  refine ⟨S',?_,?_⟩
  · intro v
    change V (t + -D.σ) ((V (t-D.σ)).symm v) = v
    rw [← sub_eq_add_neg, LinearIsometryEquiv.apply_symm_apply]
  intro s hs v
  have hsingle : B.readerDrive sh sectors basis hx mask r (t+s) =
      B.J₁.left.pull (stationReaderCommand sh sectors basis hx
        (B.calibrated sh sectors basis hx) β B.scale r mask i (t+s)) := by
    rw [readerDrive_sum]
    refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_
    intro j _ hji
    refine B.readerDrive_off sh sectors basis hx mask r (t+s) j ?_
    intro _ hj
    have hsep : 2*D.σ ≤ |D.date r j-t| := (D.place.2.2.2.2 r hr).2.2 hji
    exact hsep.not_gt (abs_lt.mpr ⟨by linarith only [hj.2,hs.1], by linarith only [hj.1,hs.2]⟩)
  have hAt := (hV.2 (t+s) ((V (t-D.σ)).symm v)).scomp s ((hasDerivAt_id' s).const_add t)
  rw [hsingle] at hAt
  have hcmd : stationReaderCommand sh sectors basis hx (B.calibrated sh sectors basis hx)
      β B.scale r mask i (t+s) = stationOrdinaryCommand B.readLab L T.finish t D.h
        (B.readCut mask r i) (fun u => (R u).identify) True (t+s) := by
    change stationOrdinaryCommand B.readLab L T.finish t D.h (B.readCut mask r i)
      (fun u => (R u).identify) (rowEnabled T D.date D.allow mask r i) (t+s) = _
    rw [propext (iff_true_intro hi)]
  rw [hcmd] at hAt
  simpa only [Function.comp_def, stationOrdinaryCommand, ite_true, add_sub_cancel_left,
    stationWaitedCut, S', map_smul, map_add, B.J₁.left.total, smul_apply, add_apply,
    one_apply_eq_self, one_smul] using! hAt

end StationSharpRows

end QG.Scalar.Measurements.Stations
