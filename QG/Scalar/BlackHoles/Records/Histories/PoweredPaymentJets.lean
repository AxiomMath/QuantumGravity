import QG.Scalar.BlackHoles.Records.Histories.Payment
import QG.Scalar.BlackHoles.Records.Histories.PoweredGuideRegularity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! One diagonal comparison for each chronological payment statistic. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ComplexOrder InnerProductSpace ContDiff

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.RecordTape Witness Recognition
open ScalarModel.BH.Driven (Mesh Smooth Path price massLevel gap loadTime retTime)
open Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}
variable (V : Run Q r)

/-- The weighted diagonal price of a digit string on the actual tape. -/
def weightedTapePayment (Q : Plan M A i h d ε C δ) (g : Q.timing.Port → ℝ)
    (s : Q.tape.String) : ℝ :=
  ∑ l, g l * payment Q l s

/-- The clock is averaged at the installed draw. The draw itself stays fixed. -/
def clockHistoryPortPayment (Q : Plan M A i h d ε C δ) (r : Q.Settings)
    (l : Q.timing.Port) : ℝ :=
  (∫ ρ, historyPayment Q r l ρ ∂dialMeasure Q.dial).re

def weightedHistoryPayment (Q : Plan M A i h d ε C δ) (r : Q.Settings)
    (g : Q.timing.Port → ℝ) : ℝ :=
  ∑ l, g l * clockHistoryPortPayment Q r l

private theorem weightedTapePayment_read (D : Channel Letters Q.tape.H)
    (g : Q.timing.Port → ℝ) :
    ((stateAt (0 : Fin 3)).read
      (D.pull (tapeStatistic fun s => (weightedTapePayment Q g s : ℂ)))).re =
      ∑ l, g l * (∑ s : Q.tape.String,
        payment Q l s * ((stateAt (0 : Fin 3)).read (D.pull (diag s))).re) := by
  rw [read_tapeStatistic_re]
  simp only [weightedTapePayment, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Linearity identifies the whole comparison statistic at one fixed draw. -/
theorem weightedTapePayment_clock_read (W : Canonical.GuideOffset.Window Q.radiation ε)
    (D : Channel Letters Q.tape.H) (hD : offsetAverage V.inverse Q.dial D.pull)
    (g : Q.timing.Port → ℝ) :
    ((stateAt (0 : Fin 3)).read
      (D.pull (tapeStatistic fun s => (weightedTapePayment Q g s : ℂ)))).re =
      weightedHistoryPayment Q r g := by
  rw [weightedTapePayment_read]
  exact Finset.sum_congr rfl fun l _ => congrArg (g l * ·) (offsetAverage_payment V W D hD l)

private def windowPrice (Q : Plan M A i h d ε C δ) (g : Q.timing.Port → ℝ)
    (n : Q.timing.Port → ℕ) : ℝ :=
  ∑ l, g l * (price Q.timing l * (n l : ℝ))

private theorem price_abs_weight_le (hR : 0 < R) (g : Q.timing.Port → ℝ)
    {G : ℝ} (hG : ∀ l, |g l| ≤ G) (n : Q.timing.Port → ℕ) :
    |windowPrice Q g n| ≤ G * ∑ l, price Q.timing l * (n l : ℝ) := by
  unfold windowPrice
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have hp : 0 ≤ price Q.timing l :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg d.positive.2.1.le hR.le)
  have hpay := mul_nonneg hp (Nat.cast_nonneg (n l))
  rw [abs_mul, abs_of_nonneg hpay]
  exact mul_le_mul_of_nonneg_right (hG l) hpay

private theorem weighted_path_price_le (hR : 0 < R) (g : Q.timing.Port → ℝ)
    {G : ℝ} (hG₀ : 0 ≤ G) (hG : ∀ l, |g l| ≤ G) (π : Path Q.timing)
    (hπ : ScalarModel.BH.Driven.probability Q.timing π ≠ 0) :
    |windowPrice Q g (fun l => (π l).val)| ≤ G * massLevel d R Q.start := by
  have hbalance := prefixPayment_balance Q.timing π hπ
    (m := Q.timing.slots * Q.timing.rounds) le_rfl
  have hm : 0 ≤ massLevel d R (ScalarModel.BH.Driven.prior Q.timing π
      (Q.timing.slots * Q.timing.rounds)) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg d.positive.2.1.le hR.le)
  have hle : (∑ l, price Q.timing l * (↑(π l).val : ℝ)) ≤ massLevel d R Q.start := by
    simp only [prefixPayment, Fin.isLt, ite_true] at hbalance
    linarith
  exact (price_abs_weight_le hR g hG _).trans (mul_le_mul_of_nonneg_left hle hG₀)

private def paymentClip (cap x : ℝ) : ℝ := max (-cap) (min cap x)

private theorem paymentClip_abs_le {cap : ℝ} (hc : 0 ≤ cap) (x : ℝ) :
    |paymentClip cap x| ≤ cap := by
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem paymentClip_eq {cap x : ℝ} (hcap : |x| ≤ cap) : paymentClip cap x = x := by
  rw [paymentClip, min_eq_right (abs_le.mp hcap).2, max_eq_right (abs_le.mp hcap).1]

private theorem loadedPair_payment_zero (hR : 0 < R) (π : Path Q.timing)
    (hπ : ScalarModel.BH.Driven.probability Q.timing π = 0) (ρ : ℝ) :
    loadedPair Q.timing Q.load r π (ket (0 : Fin 3)) (ket (0 : Fin 3)) ρ = 0 := by
  unfold loadedPair
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun a _ => ?_
  rw [loaded_amplitude_eq_zero Q.timing Q.load hR r π hπ (ket (0 : Fin 3)) ρ j
    (Finset.mem_range.mp hj) a, zero_mul]

private theorem weightedTapePayment_clipped_clock_read
    (W : Canonical.GuideOffset.Window Q.radiation ε)
    (D : Channel Letters Q.tape.H) (hD : offsetAverage V.inverse Q.dial D.pull)
    (g : Q.timing.Port → ℝ) {G cap : ℝ} (hG₀ : 0 ≤ G) (hG : ∀ l, |g l| ≤ G)
    (hcap : G * massLevel d R Q.start ≤ cap) :
    ((stateAt (0 : Fin 3)).read (D.pull
      (tapeStatistic fun s => (paymentClip cap (weightedTapePayment Q g s) : ℂ)))).re =
      weightedHistoryPayment Q r g := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  rw [← weightedTapePayment_clock_read V W D hD g]
  let v : Letters.E := ket (0 : Fin 3)
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℂ).norm_eq_one 0
  simp only [show (stateAt (0 : Fin 3)).read = fun T => ⟪v, T v⟫_ℂ from
    funext fun T => pureRead v hv T, offsetAverage_dialEntry Q.load Q.radiation V.inverse Q.dial hD]
  congr 1
  apply integral_congr_ae
  filter_upwards [dialMeasure_ae_window Q.dial hR] with ρ hρ
  simp only [comparison_read_eq V.inverse W hρ]
  let γ (n : Q.timing.Port → ℕ) : ℂ := (windowPrice Q g n : ℂ)
  let γclip (n : Q.timing.Port → ℕ) : ℂ := (paymentClip cap (windowPrice Q g n) : ℂ)
  change ⟪v, (comparison Q.load Q.radiation V.inverse.oldInput W r).read ρ
      (tapeStatistic fun s => γclip (ScalarModel.BH.Driven.units Q.radiation s)) v⟫_ℂ =
    ⟪v, (comparison Q.load Q.radiation V.inverse.oldInput W r).read ρ
      (tapeStatistic fun s => γ (ScalarModel.BH.Driven.units Q.radiation s)) v⟫_ℂ
  rw [comparison_statistic Q.load V.inverse.oldInput W r γclip ρ v v,
    comparison_statistic Q.load V.inverse.oldInput W r γ ρ v v]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hπ : ScalarModel.BH.Driven.probability Q.timing π = 0
  · rw [loadedPair_payment_zero (r := r) hR π hπ ρ, mul_zero, mul_zero]
  · dsimp only [γclip, γ]
    rw [paymentClip_eq ((weighted_path_price_le hR g hG₀ hG π hπ).trans hcap)]

/-- The complete channel error is charged once for the weighted statistic.
For the reference side, the cap follows from exact energy on each supported
history. For the installed side, only strings with a nonzero diagonal read
need the cap. The clipping never changes either expectation. -/
theorem weightedPayment_history_error (W : Canonical.GuideOffset.Window Q.radiation ε)
    (D : Channel Letters Q.tape.H) (hD : offsetAverage V.inverse Q.dial D.pull)
    {e : ℝ} (he : ErrorLE V.read.record.pull D.pull e)
    (g : Q.timing.Port → ℝ) {G cap : ℝ} (hG₀ : 0 ≤ G) (hG : ∀ l, |g l| ≤ G)
    (hc : 0 < cap) (hreference : G * massLevel d R Q.start ≤ cap)
    (hinstalled : ∀ s : Q.tape.String,
      ((stateAt (0 : Fin 3)).read (V.read.record.pull (diag s))).re ≠ 0 →
      |weightedTapePayment Q g s| ≤ cap) :
    |(∑ l, g l * barePay V l) - weightedHistoryPayment Q r g| ≤ cap * e := by
  let clip (s : Q.tape.String) := paymentClip cap (weightedTapePayment Q g s)
  have hinstalled_read : (∑ l, g l * barePay V l) =
      ((stateAt (0 : Fin 3)).read (V.read.record.pull
        (tapeStatistic fun s => (clip s : ℂ)))).re := by
    rw [show (∑ l, g l * barePay V l) = ((stateAt (0 : Fin 3)).read
      (V.read.record.pull (tapeStatistic fun s => (weightedTapePayment Q g s : ℂ)))).re
      from (weightedTapePayment_read V.read.record g).symm]
    rw [read_tapeStatistic_re, read_tapeStatistic_re]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : ((stateAt (0 : Fin 3)).read (V.read.record.pull (diag s))).re = 0
    · rw [hs, mul_zero, mul_zero]
    · dsimp only [clip]
      rw [paymentClip_eq (hinstalled s hs)]
  rw [hinstalled_read, ← weightedTapePayment_clipped_clock_read V W D hD g hG₀ hG hreference,
    ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans
    (tapeStatistic_error he (stateAt (0 : Fin 3)) (fun s => (clip s : ℂ)) hc fun s => ?_)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using paymentClip_abs_le hc.le (weightedTapePayment Q g s)

private theorem occupied_full_cut_inj : Function.Injective
    (Canonical.BodyLaunch.cut (P := Q.tape) Finset.univ) := by
  intro s t hst
  funext j
  exact congrFun hst ⟨j, Finset.mem_univ _⟩

private theorem occupied_effect_diagonal : V.occupiedEffect Finset.univ =
    tapeStatistic (fun s => if Canonical.BodyLaunch.cut Finset.univ s ∈
      V.occupiedLabels Finset.univ then 1 else 0) := by
  apply onTotal (ket_total Q.tape.String)
  intro s
  apply eqByTotal (ket_total Q.tape.String)
  intro t
  rw [tapeStatistic_entry]
  unfold Run.occupiedEffect Canonical.BodyLaunch.occupiedEffect
  rw [V.occupiedRead.coords.action, Canonical.BodyLaunch.occupiedProjection_ket]
  have hid : identical Q.tape Finset.univᶜ t s := by simp [identical]
  rw [ite_eq_left hid, ket_inner]
  rcases eq_or_ne t s with hts | hts
  · subst s
    rw [ite_eq_left rfl, mul_one]
    split_ifs with ht
    · rw [ket_inner, ite_eq_left rfl]
    · exact inner_zero_right _
  · have hc : Canonical.BodyLaunch.cut Finset.univ t ≠ Canonical.BodyLaunch.cut Finset.univ s :=
      fun he => hts (occupied_full_cut_inj he)
    rw [ite_eq_right hts, mul_zero]
    split_ifs
    · rw [ket_inner, ite_eq_right hc]
    · exact inner_zero_right _

theorem installed_diagonal_read_nonneg (s : Q.tape.String) :
    0 ≤ ((stateAt (0 : Fin 3)).read (V.read.record.pull (diag s))).re := by
  let v : Letters.E := ket (0 : Fin 3)
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℂ).norm_eq_one 0
  have hread : (stateAt (0 : Fin 3)).read (V.read.record.pull (diag s)) =
      ⟪v,V.read.record.pull (diag s) v⟫_ℂ := pureRead v hv _
  rw [hread]
  have hdiag : MatrixPositive (fun _ _ : Fin 1 => diag s) := by
    intro u
    simp only [Fin.sum_univ_one, diag, mu, ScalarModel.outer, InnerProductSpace.rankOne_apply, inner_smul_right]
    rw [← inner_conj_symm (u 0) (ket s), mul_comm, RCLike.conj_mul, ← RCLike.ofReal_pow]
    exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)
  apply (Complex.nonneg_iff.mp ?_).1
  simpa only [Fin.sum_univ_one] using V.read.record.cp 1 (fun _ _ => diag s) hdiag (fun _ => v)

/-- The installed diagonal price only needs a bound on the full occupied
tape. The routing identity removes all other strings before clipping. -/
theorem installed_payment_in_occupied_labels (s : Q.tape.String)
    (hs : ((stateAt (0 : Fin 3)).read (V.read.record.pull (diag s))).re ≠ 0) :
    Canonical.BodyLaunch.cut Finset.univ s ∈ V.occupiedLabels Finset.univ := by
  let read (j : Q.tape.String) := ((stateAt (0 : Fin 3)).read (V.read.record.pull (diag j))).re
  let occupied (j : Q.tape.String) := Canonical.BodyLaunch.cut Finset.univ j ∈
    V.occupiedLabels Finset.univ
  have hunit : tapeStatistic (fun _ : Q.tape.String => 1) = (1 : Op Q.tape.H) := by
    apply ContinuousLinearMap.ext
    intro v
    simpa only [tapeStatistic, one_smul, diag, mu, ScalarModel.outer, ket, sum_apply,
      InnerProductSpace.rankOne_apply, one_apply_eq_self] using
      (EuclideanSpace.basisFun Q.tape.String ℂ).sum_repr' v
  have hone := read_tapeStatistic_re V.read.record (stateAt (0 : Fin 3))
    (fun _ : Q.tape.String => 1)
  simp only [Complex.ofReal_one, hunit, V.read.record.total, one_mul] at hone
  rw [readOne (H := Letters), Complex.one_re] at hone
  have hlabel := read_tapeStatistic_re V.read.record (stateAt (0 : Fin 3))
    (fun j => if occupied j then 1 else 0)
  have heq : tapeStatistic (fun j => ((if occupied j then 1 else 0 : ℝ) : ℂ)) =
      V.occupiedEffect Finset.univ := by
    rw [occupied_effect_diagonal V]
    congr 1
    funext j
    by_cases hj : occupied j <;> simp [occupied] at hj ⊢ <;> simp [hj]
  rw [heq, V.recordOccupied, readOne, Complex.one_re] at hlabel
  have hout : (∑ j, if occupied j then 0 else read j) = 0 := by
    calc
      _ = (∑ j, read j) - ∑ j, (if occupied j then 1 else 0) * read j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : occupied j <;> simp [hj]
      _ = 0 := by rw [← hone, ← hlabel, sub_self]
  by_contra hnot
  have hle := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => if occupied j then 0 else read j)
    (fun j _ => ite_nonneg le_rfl (installed_diagonal_read_nonneg V j)) (Finset.mem_univ s)
  rw [hout, ite_eq_right hnot] at hle
  exact hs (le_antisymm hle (installed_diagonal_read_nonneg V s))

private theorem total_tape_units_le_cuts (s : Q.tape.String) :
    (∑ l : Q.timing.Port, ScalarModel.BH.Driven.units Q.radiation s l) ≤
      Canonical.BodyLaunch.cutNumber Finset.univ (Canonical.BodyLaunch.cut Finset.univ s) := by
  classical
  let e (p : Q.timing.Port × Fin (⌈Real.log R⌉₊ + 1)) : Fin Q.tape.n :=
    Q.radiation.fresh p.1 p.2
  have he : Function.Injective e := Q.radiation.distinct
  calc
    _ = ∑ p : Q.timing.Port × Fin (⌈Real.log R⌉₊ + 1), (s (e p)).val := by
      rw [Fintype.sum_prod_type]
      rfl
    _ ≤ ∑ j, (s j).val := Finset.sum_le_sum_of_injOn e he.injOn (Finset.subset_univ _)
      (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      symm
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun j : Fin Q.tape.n => Finset.mem_univ j))
        (fun j => (s j.val).val) (fun j => (s j).val) (fun _ => rfl)

/-- Every ordinary occupied string is priced by the largest port price
times the total occupied count. Extra read flags need only their exact
total price bound on occupied strings. -/
theorem installed_total_payment_le (Pmax cap : ℝ) (hP₀ : 0 ≤ Pmax)
    (hP : ∀ l : Q.timing.Port, price Q.timing l ≤ Pmax)
    (hordinary : Pmax * (V.oldReceipt.cap + Q.start : ℕ) ≤ cap)
    (hflags : ∀ s : Q.tape.String, Canonical.BodyLaunch.cut Finset.univ s ∈
      V.occupiedLabels Finset.univ → Canonical.BodyLaunch.cut Finset.univ s ∈
        V.occupiedRead.flags Finset.univ → (∑ l, payment Q l s) ≤ cap)
    (s : Q.tape.String)
    (hs : ((stateAt (0 : Fin 3)).read (V.read.record.pull (diag s))).re ≠ 0) :
    (∑ l, payment Q l s) ≤ cap := by
  have hl := installed_payment_in_occupied_labels V s hs
  have hb := V.occupiedRead.budget Finset.univ hl
  rcases Finset.mem_union.mp hb with ho | hf
  · have hn := (total_tape_units_le_cuts (Q := Q) s).trans (Finset.mem_filter.mp ho).2
    have hN : (∑ l : Q.timing.Port, (ScalarModel.BH.Driven.units Q.radiation s l : ℝ)) ≤
        ((V.oldReceipt.cap + Q.start : ℕ) : ℝ) := by exact_mod_cast hn
    calc
      _ ≤ ∑ l, Pmax * (ScalarModel.BH.Driven.units Q.radiation s l : ℝ) :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hP l) (Nat.cast_nonneg _)
      _ ≤ cap := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hN hP₀).trans hordinary
  · exact hflags s hl hf

/-- A single energy ceiling can be shared by all dates and all derivative
orders. The statistic norm is that ceiling times the weight envelope. -/
theorem weightedPayment_history_error_of_total_price
    (W : Canonical.GuideOffset.Window Q.radiation ε)
    (D : Channel Letters Q.tape.H) (hD : offsetAverage V.inverse Q.dial D.pull)
    {e : ℝ} (he : ErrorLE V.read.record.pull D.pull e)
    {E G : ℝ} (hE : 0 < E) (hG : 0 < G) (hreference : massLevel d R Q.start ≤ E)
    (hinstalled : ∀ s : Q.tape.String,
      ((stateAt (0 : Fin 3)).read (V.read.record.pull (diag s))).re ≠ 0 →
      (∑ l, payment Q l s) ≤ E)
    (g : Q.timing.Port → ℝ) (hweight : ∀ l, |g l| ≤ G) :
    |(∑ l, g l * barePay V l) - weightedHistoryPayment Q r g| ≤ G * E * e := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  refine weightedPayment_history_error V W D hD he g hG.le hweight (mul_pos hG hE)
    (mul_le_mul_of_nonneg_left hreference hG.le) (fun s hs => ?_)
  exact (price_abs_weight_le hR g hweight (ScalarModel.BH.Driven.units Q.radiation s)).trans
    (mul_le_mul_of_nonneg_left (hinstalled s hs) hG.le)

variable (a : Smooth Q.route) {U : Canonical.BH.GeometryRead B i R} (k : Debit (d := d) U)

def clockHistoryStoredMass (Q : Plan M A i h d ε C δ) (r : Q.Settings)
    (a : Smooth Q.route) (u : ℝ) : ℝ :=
  massLevel d R Q.start - weightedHistoryPayment Q r (fun l => fraction (Q := Q) a l u)

def clockHistoryPoweredMass (Q : Plan M A i h d ε C δ) (r : Q.Settings)
    (a : Smooth Q.route) (k : Debit (d := d) U) (u : ℝ) : ℝ :=
  clockHistoryStoredMass Q r a u - debit d k (u - loadTime R)

/-- The actual guide pulse through the same compact window, translated to
its physical time on the schedule. -/
def shiftedPaymentKernel (Q : Plan M A i h d ε C δ) (a : Smooth Q.route)
    (l : Q.timing.Port) (u : ℝ) : ℝ :=
  K (Q := Q) a l (u - retTime Q.timing l)

def clockHistoryLatePower (Q : Plan M A i h d ε C δ) (r : Q.Settings)
    (a : Smooth Q.route) (u : ℝ) : ℝ :=
  weightedHistoryPayment Q r (fun l => shiftedPaymentKernel Q a l u)

def clockHistoryPoweredPower (Q : Plan M A i h d ε C δ) (r : Q.Settings)
    (a : Smooth Q.route) (k : Debit (d := d) U) (u : ℝ) : ℝ :=
  clockHistoryLatePower Q r a u + deriv (debit d k) (u - loadTime R)

private theorem fraction_abs_le_one (l : Q.timing.Port) (u : ℝ) :
    |fraction (Q := Q) a l u| ≤ 1 := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hf (q : ℝ) : 0 ≤ windowedGuide a l q :=
    mul_nonneg (sq_nonneg _) (a.edges.2.2.1 _).1
  let I := ∫ q, windowedGuide a l q
  have hI : 0 ≤ I := integral_nonneg hf
  have hz : fraction (Q := Q) a l u = (∫ q in Iic (u - retTime Q.timing l), windowedGuide a l q) / I := by
    change (∫ q in Iic (u - retTime Q.timing l), windowedGuide a l q / I) = _
    rw [integral_div]
  rw [hz, abs_of_nonneg (div_nonneg (setIntegral_nonneg measurableSet_Iic fun q _ => hf q) hI)]
  by_cases hI₀ : I = 0
  · rw [hI₀, div_zero]
    exact zero_le_one
  · apply (div_le_iff₀ (lt_of_le_of_ne hI (Ne.symm hI₀))).mpr
    rw [one_mul]
    exact setIntegral_le_integral (windowedGuide_integrable a l hR) (ae_of_all _ hf)

section Transfer

variable (W : Canonical.GuideOffset.Window Q.radiation ε)
variable (D : Channel Letters Q.tape.H) (hD : offsetAverage V.inverse Q.dial D.pull)
variable {e E : ℝ} (he : ErrorLE V.read.record.pull D.pull e)
variable (hE : 0 < E) (hreference : massLevel d R Q.start ≤ E)
variable (hinstalled : ∀ s : Q.tape.String,
  ((stateAt (0 : Fin 3)).read (V.read.record.pull (diag s))).re ≠ 0 →
  (∑ l, payment Q l s) ≤ E)

include W D hD he hE hreference hinstalled in
/-- The weighted smoothed debit and both retained mass readings have the
same single channel charge. The physical debit term cancels exactly. -/
theorem smoothedPayment_mass_history_error (u : ℝ) :
    |(∑ l, fraction (Q := Q) a l u * barePay V l) -
      weightedHistoryPayment Q r (fun l => fraction (Q := Q) a l u)| ≤ E * e ∧
    |storedMass V a u - clockHistoryStoredMass Q r a u| ≤ E * e ∧
    |poweredMass V a k u - clockHistoryPoweredMass Q r a k u| ≤ E * e := by
  have hp := weightedPayment_history_error_of_total_price V W D hD he hE zero_lt_one
    hreference hinstalled (fun l => fraction (Q := Q) a l u) (fun l => fraction_abs_le_one a l u)
  rw [one_mul] at hp
  have hm : |storedMass V a u - clockHistoryStoredMass Q r a u| ≤ E * e := by
    unfold storedMass clockHistoryStoredMass
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    simpa only [mul_comm] using hp
  exact ⟨hp, hm, by rw [poweredMass, clockHistoryPoweredMass, sub_sub_sub_cancel_right]; exact hm⟩

private theorem shiftedPaymentKernel_contDiff (n : ℕ) (l : Q.timing.Port) :
    ContDiff ℝ n (shiftedPaymentKernel Q a l) := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hkernel : ContDiff ℝ n (Canonical.BH.Driven.K (Q := Q) a l) := by
    unfold Canonical.BH.Driven.K
    exact ((guideKernel_contDiff Q.route l hR n).mul
      ((a.edges.2.1 n).comp (contDiff_id.div_const _))).div_const _
  exact hkernel.comp (contDiff_id.sub contDiff_const)

private theorem iteratedDeriv_payment_sum (n : ℕ) (pay : Q.timing.Port → ℝ) (u : ℝ) :
    iteratedDeriv n (fun v => ∑ l, shiftedPaymentKernel Q a l v * pay l) u =
      ∑ l, iteratedDeriv n (shiftedPaymentKernel Q a l) u * pay l := by
  rw [show (fun v => ∑ l, shiftedPaymentKernel Q a l v * pay l) =
    ∑ l, (fun v => shiftedPaymentKernel Q a l v * pay l) from by funext v; simp only [Finset.sum_apply]]
  rw [iteratedDeriv_sum (fun l _ =>
    ((shiftedPaymentKernel_contDiff a n l).mul contDiff_const).contDiffAt)]
  exact Finset.sum_congr rfl fun l _ => iteratedDeriv_mul_const_field _ _

private theorem latePower_as_payment_sum :
    latePower V a = fun v => ∑ l, shiftedPaymentKernel Q a l v * barePay V l := by
  funext v
  simp only [latePower, powerAt, shiftedPaymentKernel, mul_comm]

private theorem historyPower_as_payment_sum :
    clockHistoryLatePower Q r a = fun v => ∑ l,
      shiftedPaymentKernel Q a l v * clockHistoryPortPayment Q r l := rfl

include W D hD he hE hreference hinstalled in
/-- The same fixed-draw comparison controls late power and each time
derivative. The orders zero, one and two use their respective kernel
envelopes and each incurs exactly one diagonal-statistic error. -/
theorem latePower_jet_history_error (n : ℕ) (u : ℝ) {G : ℝ} (hG : 0 < G)
    (hweight : ∀ l, |iteratedDeriv n (shiftedPaymentKernel Q a l) u| ≤ G) :
    |iteratedDeriv n (latePower V a) u - iteratedDeriv n (clockHistoryLatePower Q r a) u| ≤
      G * E * e := by
  rw [latePower_as_payment_sum V a, historyPower_as_payment_sum (r := r) a,
    iteratedDeriv_payment_sum a, iteratedDeriv_payment_sum a]
  exact weightedPayment_history_error_of_total_price V W D hD he hE hG hreference hinstalled _ hweight

include W D hD he hE hreference hinstalled in
/-- Adding the same smooth physical debit derivative preserves the
late-power jet bound at every order, including through the join. -/
theorem poweredPower_jet_history_error (n : ℕ) (u : ℝ) {G : ℝ} (hG : 0 < G)
    (hweight : ∀ l, |iteratedDeriv n (shiftedPaymentKernel Q a l) u| ≤ G) :
    |iteratedDeriv n (poweredPower V a k) u -
      iteratedDeriv n (clockHistoryPoweredPower Q r a k) u| ≤ G * E * e := by
  have hderiv : deriv (poweredMass V a k) = fun v => -poweredPower V a k v :=
    funext fun v => (poweredMass_hasDerivAt V a k v).deriv
  have hM : ContDiff ℝ ((n : ℕ∞ω) + 1) (poweredMass V a k) := by
    simpa only [Nat.cast_add, Nat.cast_one] using poweredMass_contDiff_order V a k (n + 1)
  have hpower := hM.deriv'
  rw [hderiv] at hpower
  have hpow : ContDiff ℝ n (poweredPower V a k) := by
    simpa only [neg_neg] using hpower.neg
  have hlate : ContDiff ℝ n (latePower V a) := by
    rw [latePower_as_payment_sum V a]
    exact ContDiff.sum fun l _ => (shiftedPaymentKernel_contDiff a n l).mul contDiff_const
  have hhistory : ContDiff ℝ n (clockHistoryLatePower Q r a) := by
    rw [historyPower_as_payment_sum (r := r) a]
    exact ContDiff.sum fun l _ => (shiftedPaymentKernel_contDiff a n l).mul contDiff_const
  have hdebit : ContDiff ℝ n (fun v => deriv (debit d k) (v - loadTime R)) := by
    convert hpow.sub hlate using 1
    funext v
    simp only [poweredPower, add_sub_cancel_left]
  change |iteratedDeriv n (latePower V a + (fun v => deriv (debit d k) (v - loadTime R))) u -
    iteratedDeriv n (clockHistoryLatePower Q r a + (fun v => deriv (debit d k) (v - loadTime R))) u| ≤ _
  rw [iteratedDeriv_add hlate.contDiffAt hdebit.contDiffAt,
    iteratedDeriv_add hhistory.contDiffAt hdebit.contDiffAt, add_sub_add_right_eq_sub]
  exact latePower_jet_history_error V a W D hD he hE hreference hinstalled n u hG hweight

end Transfer

end QG.Scalar.Records
