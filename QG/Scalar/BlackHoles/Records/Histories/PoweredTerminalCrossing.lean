import QG.Scalar.BlackHoles.Records.Histories.Payment
import QG.Scalar.BlackHoles.Records.Histories.TerminalMassWindow
import QG.Scalar.BlackHoles.Records.Histories.ThermalScheduleBounds
import QG.Scalar.BlackHoles.Barriers.Apertures.Rates

/-! The material threshold time on the same powered tape and schedule. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ComplexOrder InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.RecordTape Witness
open ScalarModel.BH.Driven (Mesh Smooth Schedule loadTime Lw τ₀ retTime portTime massLevel gap
  meanEnergy Path prior)
open Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}
variable (V : Run Q r) (a : Smooth Q.route)
variable {U : Canonical.BH.GeometryRead B i R} (k : Debit (d := d) U)

private theorem powered_radius_pos (hfirst : R ≥ A.first) : 0 < R :=
  (zero_lt_one.trans A.floor).trans_le hfirst

private theorem powered_period_pos (d : Mesh) : 0 < τ₀ d := by
  have hδ := d.positive.2.1
  have hv := d.positive.2.2.2.2.1.1
  unfold τ₀
  positivity

private theorem positive_diagonal_read {H : Hilbert} {ι : Type} [Fintype ι]
    (D : Channel H (Register ι)) (s : ι) (v : H.E) : 0 ≤ ⟪v, D.pull (diag s) v⟫_ℂ := by
  have hdiag : MatrixPositive (fun _ _ : Fin 1 => diag s) := by
    intro u
    simp only [Fin.sum_univ_one, diag, mu, ScalarModel.outer, InnerProductSpace.rankOne_apply, inner_smul_right]
    rw [← inner_conj_symm (u 0) (ket s), mul_comm, RCLike.conj_mul, ← RCLike.ofReal_pow]
    exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)
  simpa only [Fin.sum_univ_one] using D.cp 1 (fun _ _ => diag s) hdiag (fun _ => v)

/-- Each measured tape payment is nonnegative, by complete positivity of the
installed record channel and nonnegativity of the recorded occupation. -/
theorem powered_barePay_nonneg (l : Q.timing.Port) : 0 ≤ barePay V l := by
  have hR := powered_radius_pos h
  have hprice : 0 ≤ ScalarModel.BH.Driven.price Q.timing l :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg d.positive.2.1.le hR.le)
  unfold barePay
  refine Finset.sum_nonneg fun s _ => mul_nonneg (mul_nonneg hprice (Nat.cast_nonneg _)) ?_
  let v : Letters.E := ket (0 : Fin 3)
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℂ).norm_eq_one 0
  have he : (stateAt (0 : Fin 3)).read (V.read.record.pull (diag s)) =
      ⟪v, V.read.record.pull (diag s) v⟫_ℂ := pureRead v hv _
  rw [he]
  exact (Complex.nonneg_iff.mp (positive_diagonal_read V.read.record s v)).1

private theorem powered_kernel_nonneg (l : Q.timing.Port) (v : ℝ) :
    0 ≤ K (Q := Q) a l v := by
  have hf (s : ℝ) : 0 ≤ windowedGuide a l s :=
    mul_nonneg (sq_nonneg _) (a.edges.2.2.1 _).1
  exact div_nonneg (hf v) (integral_nonneg hf)

private theorem powered_kernel_integrable (l : Q.timing.Port) : Integrable (K (Q := Q) a l) := by
  have hR := powered_radius_pos h
  exact (windowedGuide_integrable a l hR).div_const _

private theorem powered_fraction_mono (l : Q.timing.Port) : Monotone (fraction (Q := Q) a l) := by
  intro u v huv
  apply setIntegral_mono_set (powered_kernel_integrable a l).integrableOn
    (ae_of_all _ (powered_kernel_nonneg a l))
  exact ae_of_all _ (Iic_subset_Iic.mpr (sub_le_sub_right huv _))

private theorem powered_fraction_one (l : Q.timing.Port)
    (hnorm : 0 < ∫ s, windowedGuide a l s) {u : ℝ}
    (hu : retTime Q.timing l + Lw d R ≤ u) : fraction (Q := Q) a l u = 1 := by
  have hR := powered_radius_pos h
  have hz (s : ℝ) (hs : s ∉ Iic (u - retTime Q.timing l)) : K (Q := Q) a l s = 0 := by
    have hz' : windowedGuide a l s = 0 := by
      by_contra hne
      exact hs ((windowedGuide_tsupport a l hR (subset_closure hne)).2.trans (by linarith))
    change windowedGuide a l s / (∫ v, windowedGuide a l v) = 0
    rw [hz', zero_div]
  rw [fraction, setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  change (∫ s, windowedGuide a l s / (∫ v, windowedGuide a l v)) = 1
  rw [integral_div, div_self hnorm.ne']

/-- The thermal ports finish by the full schedule date plus the four-guide
length delay, and both debit ramps finish by the other entry of the maximum. -/
def poweredLastSupportDate {s₀ : ℕ} (t : Schedule F d R s₀) : ℝ :=
  max (loadTime R + R ^ 2) ((t.endDate + t.duration) * R ^ 3 + 3 + 4 * Lw d R)

private theorem powered_port_support_le (l : Q.timing.Port) :
    retTime Q.timing l + Lw d R ≤ poweredLastSupportDate Q.timing := by
  have hR := powered_radius_pos h
  have hslots : (0 : ℝ) < Q.timing.slots := Nat.cast_pos.mpr Q.timing.nonempty
  have hl : (l.val : ℝ) + 1 ≤ (Q.timing.slots : ℝ) * Q.timing.rounds := by
    exact_mod_cast (show l.val + 1 ≤ Q.timing.slots * Q.timing.rounds from l.isLt)
  have hdate : Q.timing.date l ≤ (Q.timing.endDate + Q.timing.duration) * R ^ 3 + 3 := by
    have hprod := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (powered_period_pos d).le) hR.le)
      hslots.le
    unfold Schedule.date Schedule.duration loadTime
    refine (add_le_add_right hprod _).trans_eq ?_
    field_simp [hR.ne', hslots.ne']
    ring
  unfold retTime portTime poweredLastSupportDate
  exact (show Q.timing.date l + 4 * Lw d R - Lw d R + Lw d R ≤
    (Q.timing.endDate + Q.timing.duration) * R ^ 3 + 3 + 4 * Lw d R by linarith).trans
      (le_max_right _ _)

/-- After the debit has returned, powered mass is nonincreasing even inside
the smoothed pulses, without imposing monotonicity on the initial debit ramp. -/
theorem poweredMass_antitone_after_return (hseparation : 6 * Lw d R ≤ R ^ 2) :
    AntitoneOn (poweredMass V a k) (Ici (loadTime R + R ^ 2)) := by
  have hR := powered_radius_pos h
  intro u hu v hv huv
  have hdu := debit_after_return k hR hseparation (s := u - loadTime R) (by linarith [hu.out])
  have hdv := debit_after_return k hR hseparation (s := v - loadTime R) (by linarith [hv.out])
  rw [poweredMass, poweredMass, hdu, hdv, sub_zero, sub_zero]
  refine sub_le_sub_left (Finset.sum_le_sum fun l _ => ?_) _
  exact mul_le_mul_of_nonneg_left (powered_fraction_mono a l huv) (powered_barePay_nonneg V l)

/-- The actual powered terminal mass is exactly the rounded initial mass
less the sum of all installed tape payments. -/
theorem poweredMass_eq_terminal (hseparation : 6 * Lw d R ≤ R ^ 2)
    (hnorm : ∀ l : Q.timing.Port, 0 < ∫ s, windowedGuide a l s) {u : ℝ}
    (hu : poweredLastSupportDate Q.timing ≤ u) :
    poweredMass V a k u = massLevel d R Q.start - ∑ l, barePay V l := by
  have hR := powered_radius_pos h
  have hreturn := (le_max_left (loadTime R + R ^ 2) _).trans hu
  have hd := debit_after_return k hR hseparation (s := u - loadTime R) (by linarith)
  have hf (l : Q.timing.Port) : fraction (Q := Q) a l u = 1 :=
    powered_fraction_one a l (hnorm l) ((powered_port_support_le l).trans hu)
  simp only [poweredMass, storedMass, hd, hf, mul_one, sub_zero]

/-- The upper date retains the schedule's extra rounds and physical smoothing
delay. The debit return contributes its own scaled time. -/
theorem poweredLastSupportDate_rescaled {s₀ : ℕ} (t : Schedule F d R s₀) (hR : 0 < R) :
    poweredLastSupportDate t / R ^ 3 =
      max (120 + 1 / R) (t.endDate + t.duration + (3 + 4 * Lw d R) / R ^ 3) := by
  rw [poweredLastSupportDate, ← max_div_div_right (by positivity : 0 ≤ R ^ 3), loadTime]
  congr 1
  all_goals field_simp [hR.ne']
  all_goals ring

private theorem canonical_z_antitone (j : ℝ) (pair : Canonical.BH.Pair j) (F : Barrier) (i : Bool) :
    Antitone (Canonical.BH.Page.z pair F i) := by
  intro u v huv
  unfold Canonical.BH.Page.z
  apply Real.rpow_le_rpow (le_max_right _ _) _ (by norm_num)
  exact max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left huv
    (by positivity [QG.Scalar.Barriers.alpha_pos F])) _) le_rfl

private theorem poweredMass_level_between {lo hi level : ℝ} (hdates : lo ≤ hi)
    (hlo : level < poweredMass V a k lo) (hhi : poweredMass V a k hi < level) :
    ∃ u ∈ Ioo lo hi, poweredMass V a k u = level := by
  obtain ⟨u, hu, hMu⟩ := intermediate_value_Icc' hdates
    (poweredMass_contDiff V a k).continuous.continuousOn
    (show level ∈ Icc (poweredMass V a k hi) (poweredMass V a k lo) from ⟨hhi.le, hlo.le⟩)
  refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, hMu⟩
  · intro hEq
    rw [hEq] at hlo
    exact hlo.ne hMu.symm
  · intro hEq
    rw [← hEq] at hhi
    exact hhi.ne hMu

/-- A preterminal margin at the debit return puts a crossing on the
nonincreasing branch, with both endpoint inequalities strict. -/
theorem poweredMass_threshold_crossing_after_return (j : ScalarModel.BH.Late.Shell b)
    (hseparation : 6 * Lw d R ≤ R ^ 2)
    (hnorm : ∀ l : Q.timing.Port, 0 < ∫ s, windowedGuide a l s)
    (hterminal : massLevel d R Q.start - (∑ l, barePay V l) < ScalarModel.BH.Late.threshold j)
    {tol massError : ℝ}
    (hdate : (loadTime R + R ^ 2) / R ^ 3 ≤ Canonical.BH.extinction B.pair F i - tol)
    (hgap : ScalarModel.BH.Late.threshold j / R + massError <
      Canonical.BH.Page.z B.pair F i (Canonical.BH.extinction B.pair F i - tol))
    (hpreterminal : ∀ u ≥ loadTime R,
      u / R ^ 3 ≤ Canonical.BH.extinction B.pair F i - tol →
      |poweredMass V a k u / R - Canonical.BH.Page.z B.pair F i (u / R ^ 3)| ≤ massError) :
    ∃ u ∈ Ioo (loadTime R + R ^ 2) (poweredLastSupportDate Q.timing),
      poweredMass V a k u = ScalarModel.BH.Late.threshold j := by
  have hR := powered_radius_pos h
  have he := (abs_le.mp (hpreterminal (loadTime R + R ^ 2)
    (le_add_of_nonneg_right (sq_nonneg R)) hdate)).1
  have hz := canonical_z_antitone J B.pair F i hdate
  have hlo : ScalarModel.BH.Late.threshold j < poweredMass V a k (loadTime R + R ^ 2) :=
    (div_lt_div_iff_of_pos_right hR).mp (by linarith only [he, hz, hgap])
  have hhi : poweredMass V a k (poweredLastSupportDate Q.timing) < ScalarModel.BH.Late.threshold j := by
    rwa [poweredMass_eq_terminal V a k hseparation hnorm le_rfl]
  exact poweredMass_level_between V a k (le_max_left _ _) hlo hhi

/-- The actual powered mass crosses the material threshold, and every
threshold-level date after loading lies in the extinction window. The lower
date uses a uniform installed preterminal mass estimate. The upper date
uses the explicit schedule, smoothing and debit cutoff. -/
theorem poweredMass_threshold_crossing (j : ScalarModel.BH.Late.Shell b)
    (hseparation : 6 * Lw d R ≤ R ^ 2)
    (hnorm : ∀ l : Q.timing.Port, 0 < ∫ s, windowedGuide a l s)
    (hinitial : ScalarModel.BH.Late.threshold j < U.ret (loadTime R))
    (hterminal : massLevel d R Q.start - (∑ l, barePay V l) < ScalarModel.BH.Late.threshold j)
    {tol massError : ℝ}
    (hcalendar : max (120 + 1 / R)
      (Q.timing.endDate + Q.timing.duration + (3 + 4 * Lw d R) / R ^ 3) ≤
        Canonical.BH.extinction B.pair F i + tol)
    (hgap : ScalarModel.BH.Late.threshold j / R + massError <
      Canonical.BH.Page.z B.pair F i (Canonical.BH.extinction B.pair F i - tol))
    (hpreterminal : ∀ u ≥ loadTime R,
      u / R ^ 3 ≤ Canonical.BH.extinction B.pair F i - tol →
      |poweredMass V a k u / R - Canonical.BH.Page.z B.pair F i (u / R ^ 3)| ≤ massError) :
    (∃ u > loadTime R, poweredMass V a k u = ScalarModel.BH.Late.threshold j) ∧
    ∀ u ≥ loadTime R, poweredMass V a k u = ScalarModel.BH.Late.threshold j →
      |u / R ^ 3 - Canonical.BH.extinction B.pair F i| ≤ tol := by
  have hR := powered_radius_pos h
  let last := poweredLastSupportDate Q.timing
  have hload : loadTime R ≤ last :=
    (le_add_of_nonneg_right (sq_nonneg R)).trans (le_max_left _ _)
  have hstart : ScalarModel.BH.Late.threshold j < poweredMass V a k (loadTime R) := by
    rwa [(poweredMass_join V a k).1]
  have hend : poweredMass V a k last < ScalarModel.BH.Late.threshold j := by
    rwa [poweredMass_eq_terminal V a k hseparation hnorm le_rfl]
  constructor
  · obtain ⟨u, hu, hMu⟩ := poweredMass_level_between V a k hload hstart hend
    exact ⟨u, hu.1, hMu⟩
  · intro u hu hMu
    have hulast : u < last := by
      by_contra! hh
      exact hterminal.ne ((poweredMass_eq_terminal V a k hseparation hnorm hh).symm.trans hMu)
    have hupper := (div_le_div_of_nonneg_right hulast.le (pow_nonneg hR.le 3)).trans
      ((poweredLastSupportDate_rescaled Q.timing hR).trans_le hcalendar)
    have hlower : Canonical.BH.extinction B.pair F i - tol ≤ u / R ^ 3 := by
      by_contra! htooearly
      have he := (abs_le.mp (hpreterminal u hu htooearly.le)).1
      have hz := canonical_z_antitone J B.pair F i htooearly.le
      rw [hMu] at he
      linarith only [he, hz, hgap]
    exact abs_le.mpr ⟨by linarith only [hlower], by linarith only [hupper]⟩

private theorem powered_all_ports_through {u : ℝ} (hu : poweredLastSupportDate Q.timing ≤ u)
    (l : Q.timing.Port) : Q.timing.date l ≤ u := by
  have hR := powered_radius_pos h
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hp := (powered_port_support_le l).trans hu
  unfold retTime portTime at hp
  linarith

private theorem terminal_payments_error {u : ℝ}
    (hu : poweredLastSupportDate Q.timing ≤ u) :
    |(massLevel d R Q.start - ∑ l, barePay V l) - meanEnergy Q.timing u| ≤ ∑ l,
      |barePay V l - ∑ π : Path Q.timing, ScalarModel.BH.Driven.probability Q.timing π *
        (ScalarModel.BH.Driven.price Q.timing l * ((π l).val : ℝ))| := by
  have hR := powered_radius_pos h
  have hp := meanEnergy_payment Q.timing hR u
  simp only [powered_all_ports_through hu, ite_true, Finset.mul_sum] at hp
  rw [Finset.sum_comm] at hp
  rw [← hp, add_sub_assoc,
    add_sub_cancel_left, abs_sub_comm, ← Finset.sum_sub_distrib]
  apply Finset.abs_sum_le_sum_abs

/-- With all guide supports finished, the installed mass error is bounded
by the total error in the tape's payments. The reference payments use the
full path law of this same finite schedule. -/
theorem poweredMass_terminal_payment_error (hseparation : 6 * Lw d R ≤ R ^ 2)
    (hnorm : ∀ l : Q.timing.Port, 0 < ∫ s, windowedGuide a l s) {u : ℝ}
    (hu : poweredLastSupportDate Q.timing ≤ u) :
    |poweredMass V a k u - meanEnergy Q.timing u| ≤ ∑ l,
      |barePay V l - ∑ π : Path Q.timing, ScalarModel.BH.Driven.probability Q.timing π *
        (ScalarModel.BH.Driven.price Q.timing l * ((π l).val : ℝ))| := by
  rw [poweredMass_eq_terminal V a k hseparation hnorm hu]
  exact terminal_payments_error V hu

/-- The clock-averaged physical comparison pays the channel error. The
deviation of its fixed draw from the full path payment law is a separate
input, and the bound preserves the sum of both errors. -/
theorem poweredMass_terminal_error_of_tape (hseparation : 6 * Lw d R ≤ R ^ 2)
    (hnorm : ∀ l : Q.timing.Port, 0 < ∫ s, windowedGuide a l s)
    (W : Canonical.GuideOffset.Window Q.radiation ε) (D : Channel Letters Q.tape.H)
    (hD : offsetAverage V.inverse Q.dial D.pull)
    {e : ℝ} (he : ErrorLE V.read.record.pull D.pull e)
    (cap drawError : Q.timing.Port → ℝ) (hcap : ∀ l, 0 < cap l)
    (hpay : ∀ l s, |payment Q l s| ≤ cap l)
    (hdraw : ∀ l, |(∫ ρ, historyPayment Q r l ρ ∂dialMeasure Q.dial).re -
        ∑ π : Path Q.timing, ScalarModel.BH.Driven.probability Q.timing π *
          (ScalarModel.BH.Driven.price Q.timing l * ((π l).val : ℝ))| ≤ drawError l)
    {u : ℝ} (hu : poweredLastSupportDate Q.timing ≤ u) :
    |poweredMass V a k u - meanEnergy Q.timing u| ≤ ∑ l, (cap l * e + drawError l) := by
  refine (poweredMass_terminal_payment_error V a k hseparation hnorm hu).trans
    (Finset.sum_le_sum fun l _ => ?_)
  let P := (∫ ρ, historyPayment Q r l ρ ∂dialMeasure Q.dial).re
  let H := ∑ π : Path Q.timing, ScalarModel.BH.Driven.probability Q.timing π *
    (ScalarModel.BH.Driven.price Q.timing l * ((π l).val : ℝ))
  change |barePay V l - H| ≤ _
  rw [show barePay V l - H = (barePay V l - P) + (P - H) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    (barePay_history_error V W D hD he (hcap l) l (hpay l)) (hdraw l))

private theorem powered_path_mass_antitone {s₀ : ℕ}
    (t : Schedule F d R s₀) (hR : 0 < R) (π : Path t) :
    Antitone fun m => massLevel d R (prior t π m) :=
  fun _ _ hkl => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (prior_antitone t π hkl))
    (div_nonneg d.positive.2.1.le hR.le)

/-- A path-mass cap outside a small exceptional event at any earlier prefix
controls the mean at every later date. In particular the mass-window event
from `TerminalMassWindow` gives this bound with cap `massRef + massTolerance`.
A cap below the material threshold requires the actual low-mass completion. -/
theorem meanEnergy_le_of_prefix_mass_cap {s₀ : ℕ} (t : Schedule F d R s₀)
    (hR : 0 < R) (u : ℝ) {horizon : ℕ}
    (hh : horizon ≤ (Finset.univ.filter (fun l : t.Port => t.date l ≤ u)).card)
    {cap badWeight : ℝ} (hcap₀ : 0 ≤ cap) (bad : Path t → Prop)
    (hcap : ∀ π, ¬bad π → massLevel d R (prior t π horizon) ≤ cap)
    (hbad : pathEventWeight t bad ≤ badWeight) :
    meanEnergy t u ≤ cap + massLevel d R s₀ * badWeight := by
  let m := (Finset.univ.filter (fun l : t.Port => t.date l ≤ u)).card
  have hstart : 0 ≤ massLevel d R s₀ :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg d.positive.2.1.le hR.le)
  have hterm (π : Path t) : massLevel d R (prior t π m) ≤
      cap + (if bad π then massLevel d R s₀ else 0) := by
    by_cases hb : bad π
    · rw [ite_eq_left hb]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
        (div_nonneg d.positive.2.1.le hR.le)).trans (le_add_of_nonneg_left hcap₀)
    · rw [ite_eq_right hb, add_zero]
      exact (powered_path_mass_antitone t hR π hh).trans (hcap π hb)
  unfold meanEnergy
  refine (Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hterm π)
    (path_probability_nonneg t hR π)).trans ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, path_probability_sum t hR, one_mul]
  have he : (∑ π : Path t, ScalarModel.BH.Driven.probability t π *
      (if bad π then massLevel d R s₀ else 0)) = massLevel d R s₀ * pathEventWeight t bad := by
    rw [pathEventWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hb : bad π <;> simp [hb, mul_comm]
  rw [he]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hbad hstart) _

/-- The Gaussian mass-window probability is an admissible bad weight in
the terminal mean bound, with the window's upper endpoint as mass cap. -/
theorem meanEnergy_le_of_terminalMassWindow {s₀ : ℕ} (t : Schedule F d R s₀)
    (hR : 0 < R) (u : ℝ) {floor horizon : ℕ}
    (hh : horizon ≤ (Finset.univ.filter (fun l : t.Port => t.date l ≤ u)).card)
    {massRef massTolerance badWeight : ℝ} (hcap₀ : 0 ≤ massRef + massTolerance)
    (hbad : pathEventWeight t (fun π => prior t π horizon < floor ∨
      massTolerance < |massLevel d R (prior t π horizon) - massRef|) ≤ badWeight) :
    meanEnergy t u ≤ massRef + massTolerance + massLevel d R s₀ * badWeight := by
  refine meanEnergy_le_of_prefix_mass_cap t hR u hh hcap₀ _ (fun π hgood => ?_) hbad
  have hwindow : |massLevel d R (prior t π horizon) - massRef| ≤ massTolerance :=
    le_of_not_gt fun hv => hgood (Or.inr hv)
  linarith only [(abs_le.mp hwindow).2]

/-- A completed path cap and the installed tape's payment margin give a
strictly subthreshold late mass. The path cap can be supplied at an earlier
prefix because the remaining energy cannot increase. -/
theorem poweredMass_terminal_lt_threshold_of_path_cap (j : ScalarModel.BH.Late.Shell b)
    {horizon : ℕ} (hh : horizon ≤ Q.timing.slots * Q.timing.rounds)
    {cap badWeight paymentError : ℝ} (hcap₀ : 0 ≤ cap) (bad : Path Q.timing → Prop)
    (hcap : ∀ π, ¬bad π → massLevel d R (prior Q.timing π horizon) ≤ cap)
    (hbad : pathEventWeight Q.timing bad ≤ badWeight)
    (hpay : (∑ l, |barePay V l - ∑ π : Path Q.timing, ScalarModel.BH.Driven.probability Q.timing π *
      (ScalarModel.BH.Driven.price Q.timing l * ((π l).val : ℝ))|) ≤ paymentError)
    (hgap : cap + massLevel d R Q.start * badWeight + paymentError < ScalarModel.BH.Late.threshold j) :
    massLevel d R Q.start - (∑ l, barePay V l) < ScalarModel.BH.Late.threshold j := by
  let u := poweredLastSupportDate Q.timing
  have hR := powered_radius_pos h
  have hdate (l : Q.timing.Port) : Q.timing.date l ≤ u := powered_all_ports_through le_rfl l
  have hh' : horizon ≤ (Finset.univ.filter (fun l : Q.timing.Port => Q.timing.date l ≤ u)).card := by
    rw [Finset.filter_true_of_mem (fun l _ => hdate l), Finset.card_univ]
    change horizon ≤ Fintype.card (Fin (Q.timing.slots * Q.timing.rounds))
    simpa only [Fintype.card_fin] using hh
  have hE := meanEnergy_le_of_prefix_mass_cap Q.timing hR u hh' hcap₀ bad hcap hbad
  have hP := (terminal_payments_error V (u := u) le_rfl).trans hpay
  linarith only [hE, (abs_le.mp hP).2, hgap]

end QG.Scalar.Records
