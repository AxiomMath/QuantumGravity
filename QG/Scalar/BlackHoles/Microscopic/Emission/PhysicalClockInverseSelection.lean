import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockPathSelection
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockSevenQueries

/-! The physical radial read and the clock budget for the same finite Haar
tuple used by the common stationary selection. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Microscopic.PhysicalClockInverseSelection

section Radial

open QG.Canonical.PolygonView (Chart Shapes)

variable {s : IdleLaw.Setting} {p : Packed s}
  {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}

private theorem pulse_norm_sq_integral (p : Packed s) (j : Fin p.bins) :
    (∫ ζ, ‖p.pulse j ζ‖ ^ 2) = 1 := by
  have hp := (p.middle j).1
  have h := hp.2
  rw [waveGram, ← integral_indicator measurableSet_Ioi] at h
  have hz : (Set.Ioi (0 : ℝ)).indicator (fun ζ => conj (p.pulse j ζ) * p.pulse j ζ) =
      fun ζ => ((‖p.pulse j ζ‖ ^ 2 : ℝ) : ℂ) := by
    funext ζ
    by_cases hζ : ζ ∈ Set.Ioi (0 : ℝ)
    · rw [indicator_of_mem hζ, Complex.conj_mul', Complex.ofReal_pow]
    · have hzero : p.pulse j ζ = 0 := by
        by_contra! hnonzero
        exact hζ (hp.1.2.2 (subset_tsupport _ hnonzero))
      simp [indicator_of_notMem hζ, hzero]
  rw [hz, integral_complex_ofReal] at h
  exact_mod_cast h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The signed live read extracts the exact arbitrary Hilbert-valued coefficient
of a retained digit. Disjoint shape supports suppress every other digit before
the two integrations. -/
theorem live_coefficient (M : Shapes A p) (a : Fin 2)
    (e : QG.Canonical.PartnerFrame.Signs) (j : Fin p.bins) (l : Fin (p.size j))
    (coeff : ∀ k, Fin (p.size k) → E) (read : ℝ → Shape41 → E)
    (hread : ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
      read ζ y = ∑ k, ∑ i, (p.pulse k ζ * M.live a e k i y) • coeff k i) :
    (∫ ζ, ∫ y, conj (p.pulse j ζ * M.live a e j l y) • read ζ y) = coeff j l := by
  have hzero (ζ : ℝ) (y : Shape41) (k : Fin p.bins) (i : Fin (p.size k))
      (hne : (⟨j, l⟩ : Σ t, Fin (p.size t)) ≠ ⟨k, i⟩) :
      conj (p.pulse j ζ * M.live a e j l y) •
        ((p.pulse k ζ * M.live a e k i y) • coeff k i) = 0 := by
    by_cases h : M.live a e j l y = 0
    · simp [h]
    · have hki : M.live a e k i y = 0 := by
        by_contra! hz
        exact Set.disjoint_left.mp ((M.liveLaw a e j l).2.2.2.2 k i hne)
          (subset_tsupport _ h) (subset_tsupport _ hz)
      simp [hki]
  calc
    _ = ∫ ζ, ((‖p.pulse j ζ‖ ^ 2 : ℝ) : ℂ) • coeff j l := by
      apply integral_congr_ae
      filter_upwards [hread] with ζ hζ
      calc
        _ = ∫ y, ((‖p.pulse j ζ‖ ^ 2 : ℝ) : ℂ) •
            (((‖M.live a e j l y‖ ^ 2 : ℝ) : ℂ) • coeff j l) := by
          apply integral_congr_ae
          filter_upwards [hζ] with y hy
          rw [hy, Finset.smul_sum, Finset.sum_eq_single j]
          · rw [Finset.smul_sum, Finset.sum_eq_single l]
            · rw [smul_smul, Complex.conj_mul', norm_mul, ← Complex.ofReal_pow,
                mul_pow, Complex.ofReal_mul, mul_smul]
            · intro i _ hi
              exact hzero ζ y j i (fun h => hi (Sigma.mk.inj_iff.mp h).2.eq.symm)
            · simp
          · intro k _ hk
            rw [Finset.smul_sum]
            exact Finset.sum_eq_zero fun i _ =>
              hzero ζ y k i (fun h => hk (congrArg Sigma.fst h).symm)
          · simp
        _ = _ := by
          rw [integral_smul, integral_smul_const, integral_complex_ofReal,
            (M.liveLaw a e j l).2.1]
          simp
    _ = _ := by
      rw [integral_smul_const, integral_complex_ofReal, pulse_norm_sq_integral p j]
      simp

end Radial

section RadialRead

open QG.Canonical.BH.IdleLaw (Table Placement Chart Link Live radialInverse)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {coupling : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f coupling F}
  {b : Radius} {price : Body.Calibration b} {Y : Body.Assignment f price}
  {T : Table B} {D : Placement Y T} {L : Chart D}

/-- The literal live inverse of `ClockRun` reads every retained coefficient
back into the corresponding restricted radial basis. -/
theorem live_radialInverse (N : Link D L) (key : Live B) (a : Fin 2) (amount marker : ℕ)
    (g : Mat3) (e : QG.Canonical.PartnerFrame.Signs) (k : Space3) (η : ℝ) (v : x.H.E)
    (coeff : ∀ j, Fin ((T.atKey key).packed.size j) → x.H.E)
    (hread : ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
      (N.image key).view (.resident a amount marker) v (g, k, ζ, y) =
        ∑ j, ∑ l, ((T.atKey key).packed.pulse j ζ *
          (T.atKey key).polygonShapes.live a e j l y) • coeff j l) :
    radialInverse N key (.resident a amount marker) g e k η v =
      ∑ j, ∑ l, (T.atKey key).packed.v j l η • coeff j l := by
  unfold radialInverse
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    congrArg (fun q : x.H.E => (T.atKey key).packed.v j l η • q)
      (live_coefficient (T.atKey key).polygonShapes a e j l coeff _ hread)

/-- For a one-digit live read, the error from replacing recovered energy by
the common bin centre is at most half the bin width. -/
theorem live_radialInverse_single_error (N : Link D L) (key : Live B)
    (a : Fin 2) (amount marker : ℕ) (g : Mat3) (e : QG.Canonical.PartnerFrame.Signs)
    (k : Space3) (v : x.H.E) (j : Fin (T.atKey key).packed.bins)
    (l : Fin ((T.atKey key).packed.size j)) (q : x.H.E)
    (hread : ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
      (N.image key).view (.resident a amount marker) v (g, k, ζ, y) =
        ((T.atKey key).packed.pulse j ζ * (T.atKey key).polygonShapes.live a e j l y) • q) :
    ∀ᵐ η ∂volume,
      let z := radialInverse N key (.resident a amount marker) g e k η v
      ‖((η - PhysicalClockPathSelection.binCenter (T.atKey key).packed j : ℝ) : ℂ) • z‖ ≤
        ((T.atKey key).packed.width / 2) * ‖z‖ := by
  classical
  let p := (T.atKey key).packed
  let coeff (k : Fin p.bins) (i : Fin (p.size k)) :=
    if (⟨k, i⟩ : Σ t, Fin (p.size t)) = ⟨j, l⟩ then q else 0
  have hcoeff (ζ : ℝ) (y : Shape41) :
      (∑ k, ∑ i, (p.pulse k ζ * (T.atKey key).polygonShapes.live a e k i y) • coeff k i) =
      (p.pulse j ζ * (T.atKey key).polygonShapes.live a e j l y) • q := by
    rw [Finset.sum_eq_single j]
    · simp [coeff]
    · intro k _ hk
      exact Finset.sum_eq_zero fun i _ => by
        have hn : (⟨k, i⟩ : Σ t, Fin (p.size t)) ≠ ⟨j, l⟩ :=
          fun h => hk (congrArg Sigma.fst h)
        simp only [coeff, ite_eq_right hn, smul_zero]
    · simp
  have hread' : ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
      (N.image key).view (.resident a amount marker) v (g, k, ζ, y) =
        ∑ k, ∑ i, (p.pulse k ζ * (T.atKey key).polygonShapes.live a e k i y) • coeff k i :=
    hread.mono fun ζ hζ => hζ.mono fun y hy => hy.trans (hcoeff ζ y).symm
  filter_upwards [PhysicalClockPathSelection.live_inverse_bin p j l q] with η hη
  have h := live_radialInverse N key a amount marker g e k η v coeff hread'
  have hsum : (∑ k, ∑ i, p.v k i η • coeff k i) = p.v j l η • q := by
    rw [Finset.sum_eq_single j]
    · simp [coeff]
    · intro k _ hk
      exact Finset.sum_eq_zero fun i _ => by
        have hn : (⟨k, i⟩ : Σ t, Fin (p.size t)) ≠ ⟨j, l⟩ :=
          fun h' => hk (congrArg Sigma.fst h')
        simp only [coeff, ite_eq_right hn, smul_zero]
    · simp
  change radialInverse N key (.resident a amount marker) g e k η v = _ at h
  dsimp only
  rw [h.trans hsum]
  exact hη

/-- The departure phase contributes no calibration error to a retained spent
digit with the original recovered coordinate. -/
theorem spent_radialInverse_error (N : Link D L) (key : Live B) (a : Fin 3)
    (date : Option ℕ) (g : Mat3) (e : QG.Canonical.PartnerFrame.Signs) (k : Space3)
    (η : ℝ) (v q target : x.H.E)
    (hread : ∀ᵐ y ∂volume,
      (N.image key).view (.departed a date) v (g, k, η, y) =
        (clockLeave (T.atKey key).d date η * (T.atKey key).polygonShapes.spent a e date y) • q) :
    ‖radialInverse N key (.departed a date) g e k η v - target‖ = ‖q - target‖ := by
  rw [PhysicalClockPathSelection.spent_radialInverse N key a date g e k η v q hread]

end RadialRead

section Selection

open QG.Canonical.BH.IdleLaw (terminalMeasure)
open QG.Scalar.Microscopic.PhysicalClockPathSelection (Comparison)

variable {s : IdleLaw.Setting} {d : Mesh s} {J : Finset ℕ}
  {frame : Measure Mat3} {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert}

/-- The whole product of right mixers in the stationary selection. -/
abbrev Draw (d : Mesh s) (J : Finset ℕ) := MixerTuple (fun j : J => dimension d j.val)

private abbrev haar (d : Mesh s) (J : Finset ℕ) :=
  mixerTupleHaar (fun j : J => dimension d j.val)

/-- One forward signed comparison and the exact identification of its full
actual column in the isometric physical output. -/
structure Forward (D : Allocation d) (F : Barrier) (C : QG.Scalar.Evaporation.ClockTests (Draw d J) frame fibre)
    (j : QG.Scalar.Evaporation.ClockTest) where
  comparison : Comparison D F C j
  input : Hilbert
  actual : Draw d J → input.E →ₗᵢ[ℂ] Lp (fibre j).E 2 (terminalMeasure frame)
  incident : Draw d J → input.E
  column : ∀ U, C.actual j U = actual U (incident U)

/-- The literal inverse reads the applied adjoint of the paired forward
isometry. The physical read may project the recovered input to a slot. -/
structure AppliedRead {D : Allocation d} {F : Barrier} {C : QG.Scalar.Evaporation.ClockTests (Draw d J) frame fibre}
    {j : QG.Scalar.Evaporation.ClockTest} (W : Forward D F C j) (k : QG.Scalar.Evaporation.ClockTest) where
  read : Draw d J → W.input.E →L[ℂ] Lp (fibre k).E 2 (terminalMeasure frame)
  contractive : ∀ U, ‖read U‖ ≤ 1
  column : ∀ U, C.actual k U = read U ((W.actual U).toContinuousLinearMap.adjoint (C.ideal j U))

namespace AppliedRead

variable {D : Allocation d} {F : Barrier} {C : QG.Scalar.Evaporation.ClockTests (Draw d J) frame fibre}
  {j k : QG.Scalar.Evaporation.ClockTest} {W : Forward D F C j} (R : AppliedRead W k)

/-- The norm error of the recovered incident label on this same draw. -/
def calibration (U : Draw d J) : ℝ := ‖R.read U (W.incident U) - C.ideal k U‖

/-- An exactly calibrated read pays only its paired whole forward loss. -/
theorem loss_le_exact
    (h : ∀ᵐ U ∂haar d J, R.read U (W.incident U) = C.ideal k U) :
    (∫⁻ U, ENNReal.ofReal (C.loss k U) ∂haar d J) ≤
      ∫⁻ U, ENNReal.ofReal (C.loss j U) ∂haar d J := by
  apply QG.Scalar.Evaporation.ClockTests.inverseLoss_le_of_forward
  filter_upwards [h] with U hU
  rw [R.column, ← hU, W.column]
  exact QG.Scalar.Evaporation.ClockTests.appliedInverse_le (W.actual U) (R.read U) (R.contractive U) _ _

/-- For a read with a separate calibration error, keep the exact mean of
that squared error on the original Haar tuple. -/
theorem loss_le_calibrated :
    (∫⁻ U, ENNReal.ofReal (C.loss k U) ∂haar d J) ≤
      2 * (∫⁻ U, ENNReal.ofReal (C.loss j U) ∂haar d J) +
      2 * (∫⁻ U, ENNReal.ofReal (R.calibration U ^ 2) ∂haar d J) := by
  let paired : QG.Scalar.Evaporation.ClockSevenQueries.AppliedComparison C j k :=
    ⟨W.input, W.actual, W.incident, R.read, R.contractive, W.column, R.column⟩
  exact paired.loss_le (haar d J) (g := R.calibration) (Filter.Eventually.of_forall fun _ => le_rfl)

end AppliedRead

/-- Three full forward columns and their exact inverse reads. The last-old
cell is a different read of the very same joint inverse. -/
structure SevenComparisons (D : Allocation d) (F : Barrier)
    (C : QG.Scalar.Evaporation.ClockTests (Draw d J) frame fibre) where
  old : Forward D F C .oldOutput
  fresh : Forward D F C .newOutput
  joint : Forward D F C .jointOutput
  oldInverse : AppliedRead old .oldInverse
  newInverse : AppliedRead fresh .newInverse
  jointInverse : AppliedRead joint .jointInverse
  lastOld : AppliedRead joint .lastOldInverse
  oldExact : ∀ᵐ U ∂haar d J, oldInverse.read U (old.incident U) = C.ideal .oldInverse U
  newExact : ∀ᵐ U ∂haar d J, newInverse.read U (fresh.incident U) = C.ideal .newInverse U
  jointExact : ∀ᵐ U ∂haar d J, jointInverse.read U (joint.incident U) = C.ideal .jointInverse U

namespace SevenComparisons

variable {D : Allocation d} {F : Barrier} {C : QG.Scalar.Evaporation.ClockTests (Draw d J) frame fibre}

private def forwardBudget {j : QG.Scalar.Evaporation.ClockTest} (W : Forward D F C j) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * W.comparison.paths.weightedError D F W.comparison.error +
    2 * W.comparison.omittedBudget)

variable (S : SevenComparisons D F C)

/-- A forward/inverse pair spends the same squared mean. The last-old-cell
read also pays its actual recovered-label calibration. -/
def budget : QG.Scalar.Evaporation.ClockTest → ℝ≥0∞
  | .oldOutput | .oldInverse => forwardBudget S.old
  | .newOutput | .newInverse => forwardBudget S.fresh
  | .jointOutput | .jointInverse => forwardBudget S.joint
  | .lastOldInverse => 2 * forwardBudget S.joint +
      2 * (∫⁻ U, ENNReal.ofReal (S.lastOld.calibration U ^ 2) ∂haar d J)

/-- Each original clock loss on the common draw is paid by a physical
forward comparison, with separate calibration for the last old cell. -/
theorem loss_le (j : QG.Scalar.Evaporation.ClockTest) :
    (∫⁻ U, ENNReal.ofReal (C.loss j U) ∂haar d J) ≤ S.budget j := by
  have hOld := S.old.comparison.loss_le D F
  have hNew := S.fresh.comparison.loss_le D F
  have hJoint := S.joint.comparison.loss_le D F
  cases j with
  | oldOutput => exact hOld
  | newOutput => exact hNew
  | jointOutput => exact hJoint
  | oldInverse => exact (S.oldInverse.loss_le_exact S.oldExact).trans hOld
  | newInverse => exact (S.newInverse.loss_le_exact S.newExact).trans hNew
  | jointInverse => exact (S.jointInverse.loss_le_exact S.jointExact).trans hJoint
  | lastOldInverse =>
    refine S.lastOld.loss_le_calibrated.trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left hJoint (by positivity)) le_rfl

/-- The literal sum over the seven original clock queries on one Haar tuple. -/
theorem sum_loss_le :
    (∫⁻ U, ∑ j : QG.Scalar.Evaporation.ClockTest, ENNReal.ofReal (C.loss j U) ∂haar d J) ≤ ∑ j, S.budget j := by
  rw [lintegral_finsetSum _ fun j _ => (C.measurable_loss j).ennreal_ofReal]
  exact Finset.sum_le_sum fun j _ => S.loss_le j

end SevenComparisons

/-- The original per-query hypothesis of the common stationary installer. -/
theorem menu_clock_loss_le (D : Allocation d) (F : Barrier) (P : RecordTape.Tape) (G : QG.Scalar.Evaporation.Grid)
    (clock : QG.Scalar.Evaporation.GridPoint P G → QG.Scalar.Evaporation.ClockTests (Draw d J) frame fibre)
    (clockInner : QG.Scalar.Evaporation.ClockTest → QG.Scalar.Evaporation.GridPoint P G → ℝ) (r : ℝ≥0∞) (b k : ℕ)
    (S : ∀ p, SevenComparisons D F (clock p))
    (hbudget : ∀ j p, (S p).budget j ≤
      ENNReal.ofReal ((clockInner j p) ^ 2) * QG.Scalar.Evaporation.selectionAllowance r (7 + b * (14 + G.order)) k) :
    ∀ j p, (∫⁻ U, ENNReal.ofReal ((clock p).loss j U) ∂haar d J) ≤
      ENNReal.ofReal ((clockInner j p) ^ 2) * QG.Scalar.Evaporation.selectionAllowance r (7 + b * (14 + G.order)) k :=
  fun j p => ((S p).loss_le j).trans (hbudget j p)

end Selection

end QG.Scalar.Microscopic.PhysicalClockInverseSelection
