import QG.Scalar.BlackHoles.Records.Outgoing.DialTails
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! Spectral spill of a Hilbert-valued clock column and first clock graph estimate. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven

/-- Counting-measure (L^2) norm of a square-summable coefficient family. -/
def clockCoefficientNorm {I H : Type*} [Norm H] (a : I → H) : ℝ :=
  Real.sqrt (∑' i, ‖a i‖ ^ 2)

private theorem clockCoefficientNorm_nonneg {I H : Type*} [Norm H] (a : I → H) :
    0 ≤ clockCoefficientNorm a := Real.sqrt_nonneg _

private theorem clockCoefficientNorm_sq {I H : Type*} [Norm H] (a : I → H) :
    clockCoefficientNorm a ^ 2 = ∑' i, ‖a i‖ ^ 2 :=
  Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))

private theorem lp_norm_eq_clockCoefficientNorm {I H : Type*} [NormedAddCommGroup H]
    (a : lp (fun _ : I => H) 2) :
    ‖a‖ = clockCoefficientNorm (a : I → H) := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) a
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (clockCoefficientNorm_nonneg _)).mp
  rw [clockCoefficientNorm_sq]
  simpa only [Real.rpow_two] using h

private theorem coefficientNorm_add_le {I H : Type*} [NormedAddCommGroup H]
    (a b : I → H) (ha : Summable (fun i => ‖a i‖ ^ 2)) (hb : Summable (fun i => ‖b i‖ ^ 2)) :
    clockCoefficientNorm (fun i => a i + b i) ≤ clockCoefficientNorm a + clockCoefficientNorm b := by
  let u : lp (fun _ : I => H) 2 := ⟨a, memℓp_gen (by simpa [Real.rpow_two] using ha)⟩
  let v : lp (fun _ : I => H) 2 := ⟨b, memℓp_gen (by simpa [Real.rpow_two] using hb)⟩
  have h := norm_add_le u v
  simp only [lp_norm_eq_clockCoefficientNorm, lp.coeFn_add] at h
  exact h

private theorem coefficientNorm_smul {I H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (c : ℝ) (hc : 0 ≤ c) (a : I → H) :
    clockCoefficientNorm (fun i => c • a i) = c * clockCoefficientNorm a := by
  unfold clockCoefficientNorm
  simp_rw [norm_smul, Real.norm_of_nonneg hc, mul_pow]
  rw [tsum_mul_left, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private theorem norm_sq_frequency_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : ℝ) (k : ℕ) (u : H) : ‖x ^ k • u‖ ^ 2 = (x ^ 2) ^ k * ‖u‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← pow_mul, Nat.mul_comm k, pow_mul]

/-- The summable squared norm of an order-(k) clock-centered Fourier derivative. -/
def clockCoefficientMoment {H : Type*} [Norm H] (T : ℝ) (a : ℤ → H) (k : ℕ) (M : ℝ) : Prop :=
  HasSum (fun n => (dialCenteredFreq T n ^ 2) ^ k * ‖a n‖ ^ 2) M

private theorem clockBand_cutoff {R : ℝ} (hR : 0 < R) (lower : ℝ)
    (n : dialOmittedModes (resonantDialMode R lower)) :
    central R ≤ |dialCenteredFreq (resonantDial R lower hR).T (n : ℤ)| := by
  let m := resonantDialMode R lower
  let T := resonantDialPeriod R m
  have hm : 0 < m := by unfold m resonantDialMode; omega
  have hT := resonantDialPeriod_pos hR hm
  have hfac : 0 < 2 * Real.pi / T := div_pos (by positivity) hT
  have hi : (m : ℤ) ≤ |(n : ℤ)| := by
    by_contra! h
    exact n.property ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
  have hcast : (m : ℝ) ≤ |((n : ℤ) : ℝ)| := by exact_mod_cast hi
  change central R ≤ |dialCenteredFreq T (n : ℤ)|
  have hfreq : dialCenteredFreq T (n : ℤ) = (2 * Real.pi / T) * ((n : ℤ) : ℝ) := by
    unfold dialCenteredFreq
    ring
  rw [hfreq, abs_mul, abs_of_pos hfac, ← resonantDialPeriod_middle_price hR hm]
  simpa only [modePrice, div_mul_eq_mul_div] using mul_le_mul_of_nonneg_left hcast hfac.le

/-- The absolute clock frequency on the full lattice. On the retained modes
this equals the corresponding finite dial diagonal entry. -/
def clockPhysicalFrequency (R T : ℝ) (n : ℤ) : ℝ := central R + dialCenteredFreq T n

theorem clockSpillIndices_eq {R : ℝ} (hR : 0 < R) (lower : ℝ) :
    dialOmittedModes (resonantDialMode R lower) =
      (Set.range (fun j : Fin (dimension R (resonantDial R lower hR).T) =>
        (j.val : ℤ) - resonantDialMode R lower))ᶜ := by
  change dialOmittedModes (resonantDialMode R lower) =
    (Set.range (fun j : Fin (dimension R (resonantDialPeriod R (resonantDialMode R lower))) =>
      (j.val : ℤ) - resonantDialMode R lower))ᶜ
  rw [resonantDial_centered_index_range hR]
  rfl

theorem clockPhysicalFrequency_on_band {R : ℝ} (hR : 0 < R) (lower : ℝ)
    (j : Fin (dimension R (resonantDial R lower hR).T)) :
    clockPhysicalFrequency R (resonantDial R lower hR).T ((j.val : ℤ) - resonantDialMode R lower) =
      modePrice (resonantDial R lower hR).T j.val := by
  have hm : 0 < resonantDialMode R lower := by unfold resonantDialMode; omega
  change central R + dialCenteredFreq (resonantDialPeriod R (resonantDialMode R lower))
    ((j.val : ℤ) - resonantDialMode R lower) = _
  rw [← resonantDial_centered_modePrice hR hm]
  change central R + (modePrice (resonantDialPeriod R (resonantDialMode R lower)) j.val - central R) =
    modePrice (resonantDialPeriod R (resonantDialMode R lower)) j.val
  ring

private theorem clockCutoffMoment {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {R : ℝ} (hR : 0 < R) (lower : ℝ) (a : ℤ → H) (j k : ℕ) {M : ℝ}
    (hM : 0 ≤ M)
    (hmom : clockCoefficientMoment (resonantDial R lower hR).T a (j + k) (M ^ 2))
    (hsmall : Summable (fun n => (dialCenteredFreq (resonantDial R lower hR).T n ^ 2) ^ j * ‖a n‖ ^ 2)) :
    clockCoefficientNorm (fun n : dialOmittedModes (resonantDialMode R lower) =>
      (dialCenteredFreq (resonantDial R lower hR).T n) ^ j • a n) ≤ M / central R ^ k := by
  let T := (resonantDial R lower hR).T
  let O := dialOmittedModes (resonantDialMode R lower)
  let F (l : ℕ) (n : ℤ) := (dialCenteredFreq T n ^ 2) ^ l * ‖a n‖ ^ 2
  have hc : 0 < central R := Real.rpow_pos_of_pos hR _
  have hsub (n : O) : (central R ^ 2) ^ k * F j n ≤ F (j + k) n := by
    have hf := clockBand_cutoff hR lower n
    have hsq : central R ^ 2 ≤ dialCenteredFreq T n ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hc])
    have hp := pow_le_pow_left₀ (sq_nonneg (central R)) hsq k
    refine (mul_le_mul_of_nonneg_right hp (by dsimp [F]; positivity)).trans_eq ?_
    dsimp [F]
    rw [pow_add]
    ring
  have hs : Summable (fun n : O => F j n) := hsmall.comp_injective Subtype.val_injective
  have hl : Summable (fun n : O => F (j + k) n) := hmom.summable.comp_injective Subtype.val_injective
  have hbound := (hs.mul_left ((central R ^ 2) ^ k)).tsum_le_tsum hsub hl
  rw [tsum_mul_left] at hbound
  have htot : (∑' n : O, F (j + k) n) ≤ M ^ 2 := by
    have hmom : HasSum (F (j + k)) (M ^ 2) := hmom
    rw [← hmom.tsum_eq]
    exact hmom.summable.tsum_subtype_le _ O (fun _ => by dsimp [F]; positivity)
  have hdiv := (le_div_iff₀ (pow_pos (sq_pos_of_pos hc) k)).mpr (by
    simpa only [mul_comm _ ((central R ^ 2) ^ k)] using hbound.trans htot)
  apply (sq_le_sq₀ (clockCoefficientNorm_nonneg _) (div_nonneg hM (pow_nonneg hc.le _))).mp
  rw [clockCoefficientNorm_sq, div_pow, ← pow_mul, Nat.mul_comm k, pow_mul]
  simpa only [norm_sq_frequency_smul] using hdiv

private theorem cutoffMoment_no_gain {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {R : ℝ} (hR : 0 < R) (lower : ℝ) (a : ℤ → H) (j : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hmom : clockCoefficientMoment (resonantDial R lower hR).T a j (M ^ 2)) :
    clockCoefficientNorm (fun n : dialOmittedModes (resonantDialMode R lower) =>
      (dialCenteredFreq (resonantDial R lower hR).T n) ^ j • a n) ≤ M := by
  apply (sq_le_sq₀ (clockCoefficientNorm_nonneg _) hM).mp
  rw [clockCoefficientNorm_sq]
  simp_rw [norm_sq_frequency_smul]
  have hmom : HasSum (fun n => (dialCenteredFreq (resonantDial R lower hR).T n ^ 2) ^ j *
      ‖a n‖ ^ 2) (M ^ 2) := hmom
  rw [← hmom.tsum_eq]
  exact hmom.summable.tsum_subtype_le _ _ (fun _ => by positivity)

private theorem coefficient_sq_add {I H : Type*} [NormedAddCommGroup H] (a b : I → H)
    (ha : Summable (fun i => ‖a i‖ ^ 2)) (hb : Summable (fun i => ‖b i‖ ^ 2)) :
    Summable (fun i => ‖a i + b i‖ ^ 2) := by
  have ha' : Memℓp a (2 : ℝ≥0∞) := memℓp_gen (by simpa [Real.rpow_two] using ha)
  have hb' : Memℓp b (2 : ℝ≥0∞) := memℓp_gen (by simpa [Real.rpow_two] using hb)
  have hp := (memℓp_gen_iff (p := (2 : ℝ≥0∞)) (by norm_num)).mp (ha'.add hb')
  simpa [Real.rpow_two] using hp

/-- Spill norm on the complement of the exact retained finite clock modes. -/
def clockSpillNorm {H : Type*} [Norm H] (R lower : ℝ) (a : ℤ → H) : ℝ :=
  clockCoefficientNorm (fun n : dialOmittedModes (resonantDialMode R lower) => a n)

/-- The norm of the spilled column after one application of the physical clock generator. -/
def clockSpillPhysicalNorm {H : Type*} [Norm H] [SMul ℝ H] (R : ℝ) (hR : 0 < R)
    (lower : ℝ) (a : ℤ → H) : ℝ :=
  clockCoefficientNorm (fun n : dialOmittedModes (resonantDialMode R lower) =>
    clockPhysicalFrequency R (resonantDial R lower hR).T n • a n)

/-- For a coefficient family split into a smooth continuation and a mismatch,
the cutoff gains (k) powers on the continuation. The mismatch only needs
its norm and one centered clock derivative. The second conclusion inserts
the physical clock generator on the spilled column. -/
theorem clockSpill_of_moments {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {R : ℝ} (hR : 0 < R) (lower : ℝ) (a b : ℤ → H) (k : ℕ) {S S' B B' : ℝ}
    (hS : 0 ≤ S) (hS' : 0 ≤ S') (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (ha : ∀ j : ℕ, Summable (fun n =>
      (dialCenteredFreq (resonantDial R lower hR).T n ^ 2) ^ j * ‖a n‖ ^ 2))
    (hs : clockCoefficientMoment (resonantDial R lower hR).T a k (S ^ 2))
    (hs' : clockCoefficientMoment (resonantDial R lower hR).T a (k + 1) (S' ^ 2))
    (hb : clockCoefficientMoment (resonantDial R lower hR).T b 0 (B ^ 2))
    (hb' : clockCoefficientMoment (resonantDial R lower hR).T b 1 (B' ^ 2)) :
    clockSpillNorm R lower (fun n => a n + b n) ≤ S / central R ^ k + B ∧
    clockSpillPhysicalNorm R hR lower (fun n => a n + b n) ≤
      2 * (S' / central R ^ k) + central R * B + B' := by
  let T := (resonantDial R lower hR).T
  let O := dialOmittedModes (resonantDialMode R lower)
  let c := central R
  let f (n : O) := dialCenteredFreq T n
  let u (n : O) := a n
  let v (n : O) := b n
  have hc : 0 < c := Real.rpow_pos_of_pos hR _
  have ha0 : Summable (fun n : O => ‖u n‖ ^ 2) := by
    have ha' : Summable (fun n : ℤ => ‖a n‖ ^ 2) := by simpa only [pow_zero, one_mul] using ha 0
    exact ha'.comp_injective Subtype.val_injective
  have ha1 : Summable (fun n : O => ‖f n • u n‖ ^ 2) := by
    simp only [show ∀ n : O, ‖f n • u n‖ ^ 2 = (f n ^ 2) ^ 1 * ‖u n‖ ^ 2 by
      intro n; simpa only [pow_one] using norm_sq_frequency_smul (f n) 1 (u n)]
    exact (ha 1).comp_injective Subtype.val_injective
  have hb0 : Summable (fun n : O => ‖v n‖ ^ 2) := by
    have hb' : Summable (fun n : ℤ => ‖b n‖ ^ 2) := by simpa only [pow_zero, one_mul] using hb.summable
    exact hb'.comp_injective Subtype.val_injective
  have hb1 : Summable (fun n : O => ‖f n • v n‖ ^ 2) := by
    simp only [show ∀ n : O, ‖f n • v n‖ ^ 2 = (f n ^ 2) ^ 1 * ‖v n‖ ^ 2 by
      intro n; simpa only [pow_one] using norm_sq_frequency_smul (f n) 1 (v n)]
    exact hb'.summable.comp_injective Subtype.val_injective
  have hs0 : clockCoefficientNorm u ≤ S / c ^ k := by
    simpa only [pow_zero, one_smul] using
      clockCutoffMoment hR lower a 0 k hS (by simpa only [zero_add] using hs) (ha 0)
  have hs0' : clockCoefficientNorm u ≤ S' / c ^ (k + 1) := by
    simpa only [pow_zero, one_smul] using
      clockCutoffMoment hR lower a 0 (k + 1) hS' (by simpa only [zero_add] using hs') (ha 0)
  have hs1 : clockCoefficientNorm (fun n => f n • u n) ≤ S' / c ^ k := by
    simpa only [pow_one] using
      clockCutoffMoment hR lower a 1 k hS' (by simpa only [Nat.add_comm 1 k] using hs') (ha 1)
  have hb0' : clockCoefficientNorm v ≤ B := by
    simpa only [pow_zero, one_smul] using cutoffMoment_no_gain hR lower b 0 hB hb
  have hb1' : clockCoefficientNorm (fun n => f n • v n) ≤ B' := by
    simpa only [pow_one] using cutoffMoment_no_gain hR lower b 1 hB' hb'
  have hsum0 := coefficientNorm_add_le u v ha0 hb0
  have hsum1 := coefficientNorm_add_le _ _ ha1 hb1
  have hc_sum0 : Summable (fun n : O => ‖c • (u n + v n)‖ ^ 2) := by
    simp only [norm_smul, mul_pow]
    exact (coefficient_sq_add u v ha0 hb0).mul_left _
  have hsum1' : Summable (fun n : O => ‖f n • (u n + v n)‖ ^ 2) := by
    simpa only [smul_add] using coefficient_sq_add _ _ ha1 hb1
  have hgraph : clockCoefficientNorm (fun n : O => (c + f n) • (u n + v n)) ≤
      c * clockCoefficientNorm (fun n : O => u n + v n) +
        clockCoefficientNorm (fun n : O => f n • (u n + v n)) := by
    simpa only [add_smul, coefficientNorm_smul c hc.le] using
      coefficientNorm_add_le _ _ hc_sum0 hsum1'
  rw [show (fun n : O => f n • (u n + v n)) = (fun n : O => f n • u n + f n • v n) from
    funext (fun _ => smul_add _ _ _)] at hgraph
  constructor
  · exact hsum0.trans (add_le_add hs0 hb0')
  · change clockCoefficientNorm (fun n : O => (c + f n) • (u n + v n)) ≤ _
    calc
      _ ≤ c * (clockCoefficientNorm u + clockCoefficientNorm v) +
          (clockCoefficientNorm (fun n => f n • u n) + clockCoefficientNorm (fun n => f n • v n)) := by
        exact hgraph.trans (add_le_add (mul_le_mul_of_nonneg_left hsum0 hc.le) hsum1)
      _ ≤ c * (S' / c ^ (k + 1) + B) + (S' / c ^ k + B') :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add hs0' hb0') hc.le) (add_le_add hs1 hb1')
      _ = _ := by
        change c * (S' / c ^ (k + 1) + B) + (S' / c ^ k + B') =
          2 * (S' / c ^ k) + c * B + B'
        rw [pow_succ]
        field_simp
        ring

private theorem clockPeriod_endpoints {T : ℝ} (hT : 0 < T) : -T / 2 < T / 2 := by linarith

/-- Fourier coefficients of the demodulated clock column, in the
Lebesgue-normalized basis on a period of length (T). The bump envelope
belongs to the column before this coefficient is formed. -/
def clockColumnCoefficient {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] (T : ℝ) (hT : 0 < T) (u : ℝ → H) (n : ℤ) : H :=
  Real.sqrt T • fourierCoeffOn (clockPeriod_endpoints hT) u n

/-- The precise Hilbert-valued Parseval/derivative premise for a coefficient
family. The time-circle measure is Lebesgue on a single period. -/
def clockColumnParseval {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] (T : ℝ) (hT : 0 < T) (u d : ℝ → H) (k : ℕ) : Prop :=
  clockCoefficientMoment T (clockColumnCoefficient T hT u) k
    (∫ x in -T / 2..T / 2, ‖d x‖ ^ 2)

private theorem clockColumnCoefficient_add {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] {T : ℝ} (hT : 0 < T) {u v : ℝ → H}
    (hu : IntervalIntegrable u volume (-T / 2) (T / 2))
    (hv : IntervalIntegrable v volume (-T / 2) (T / 2)) (n : ℤ) :
    clockColumnCoefficient T hT (fun x => u x + v x) n =
      clockColumnCoefficient T hT u n + clockColumnCoefficient T hT v n := by
  let a := -T / 2
  let b := T / 2
  let χ (x : ℝ) := fourier (-n) (x : AddCircle (b - a))
  have hnorm (x : ℝ) : ‖χ x‖ = 1 := by
    rw [show χ x = fourier (-n) (x : AddCircle (b - a)) from rfl, fourier_apply]
    exact Circle.norm_coe _
  have hcont : Continuous χ := (map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)
  have hbounded : ∀ᵐ x ∂volume, ‖χ x‖ ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall (fun x => (hnorm x).le)
  have hχu : IntervalIntegrable (fun x => χ x • u x) volume a b := by
    rw [intervalIntegrable_iff] at hu ⊢
    exact hu.bdd_smul 1 hcont.aestronglyMeasurable (ae_restrict_of_ae hbounded)
  have hχv : IntervalIntegrable (fun x => χ x • v x) volume a b := by
    rw [intervalIntegrable_iff] at hv ⊢
    exact hv.bdd_smul 1 hcont.aestronglyMeasurable (ae_restrict_of_ae hbounded)
  unfold clockColumnCoefficient
  simp only [fourierCoeffOn_eq_integral, smul_add]
  rw [intervalIntegral.integral_add hχu hχv, smul_add, smul_add]

/-- Hilbert-valued version for a smooth continuation and a mismatch. The
continuation supplies the derivative Parseval identities. The mismatch
supplies only its order-zero identity and the identity for its first weak
or strong clock derivative (d). Its budgets may be taken after multiplying
by the common compact clock envelope. -/
theorem clockColumn_spill_of_parseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : ℝ} (hR : 0 < R) (lower : ℝ) (u v d : ℝ → H) (k : ℕ)
    {A : ℝ}
    (huv : let ξ := resonantDial R lower hR
      IntervalIntegrable u volume (-ξ.T / 2) (ξ.T / 2) ∧
      IntervalIntegrable v volume (-ξ.T / 2) (ξ.T / 2))
    (hu : let ξ := resonantDial R lower hR
      ∀ j : ℕ, clockColumnParseval ξ.T ξ.pos u (iteratedDeriv j u) j)
    (hv : let ξ := resonantDial R lower hR
      clockColumnParseval ξ.T ξ.pos v v 0 ∧ clockColumnParseval ξ.T ξ.pos v d 1)
    (hbudget : let ξ := resonantDial R lower hR
      Real.sqrt (∫ x in -ξ.T / 2..ξ.T / 2, ‖v x‖ ^ 2) ≤ width R * A ∧
      Real.sqrt (∫ x in -ξ.T / 2..ξ.T / 2, ‖d x‖ ^ 2) ≤ A) :
    let ξ := resonantDial R lower hR
    let a := clockColumnCoefficient ξ.T ξ.pos (fun x => u x + v x)
    clockSpillNorm R lower a ≤
      Real.sqrt (∫ x in -ξ.T / 2..ξ.T / 2, ‖iteratedDeriv k u x‖ ^ 2) / central R ^ k + width R * A ∧
    clockSpillPhysicalNorm R hR lower a ≤
      2 * (Real.sqrt (∫ x in -ξ.T / 2..ξ.T / 2, ‖iteratedDeriv (k + 1) u x‖ ^ 2) /
        central R ^ k) + (1 + central R * width R) * A := by
  let ξ := resonantDial R lower hR
  let L (f : ℝ → H) := Real.sqrt (∫ x in -ξ.T / 2..ξ.T / 2, ‖f x‖ ^ 2)
  have hL (f : ℝ → H) : 0 ≤ L f := Real.sqrt_nonneg _
  have hLsq (f : ℝ → H) : L f ^ 2 = ∫ x in -ξ.T / 2..ξ.T / 2, ‖f x‖ ^ 2 := by
    apply Real.sq_sqrt
    apply intervalIntegral.integral_nonneg (by linarith [ξ.pos])
    exact fun _ _ => sq_nonneg _
  have hu' : ∀ j : ℕ, clockCoefficientMoment ξ.T (clockColumnCoefficient ξ.T ξ.pos u)
      j ((L (iteratedDeriv j u)) ^ 2) := by
    intro j
    rw [hLsq]
    exact hu j
  have hv₀ : clockCoefficientMoment ξ.T (clockColumnCoefficient ξ.T ξ.pos v) 0 (L v ^ 2) := by
    rw [hLsq]
    exact hv.1
  have hv₁ : clockCoefficientMoment ξ.T (clockColumnCoefficient ξ.T ξ.pos v) 1 (L d ^ 2) := by
    rw [hLsq]
    exact hv.2
  have hs := clockSpill_of_moments hR lower _ _ k (hL _) (hL _) (hL v) (hL d)
    (fun j => (hu' j).summable) (hu' k) (hu' (k + 1)) hv₀ hv₁
  have heq : clockColumnCoefficient ξ.T ξ.pos (fun x => u x + v x) =
      fun n => clockColumnCoefficient ξ.T ξ.pos u n + clockColumnCoefficient ξ.T ξ.pos v n :=
    funext (clockColumnCoefficient_add ξ.pos huv.1 huv.2)
  dsimp only
  rw [heq]
  refine ⟨hs.1.trans (add_le_add le_rfl hbudget.1), hs.2.trans ?_⟩
  have hc : 0 ≤ central R := (Real.rpow_pos_of_pos hR _).le
  calc
    _ ≤ 2 * (L (iteratedDeriv (k + 1) u) / central R ^ k) +
        central R * (width R * A) + A :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbudget.1 hc)) hbudget.2
    _ = _ := by dsimp only [L]; ring

private theorem clockSpill_radial_factors {R : ℝ} (hR : 1 ≤ R) (N : ℕ) :
    let k := 32 * N + 30
    R ^ (N : ℝ) ≤ width R ^ k * central R ^ k ∧
    width R ^ (k + 1) * central R ^ k = R ^ (N : ℝ) := by
  let k := 32 * N + 30
  have hR' := zero_lt_one.trans_le hR
  have hw : 0 < width R := Real.rpow_pos_of_pos hR' _
  have hc : 0 < central R := Real.rpow_pos_of_pos hR' _
  have hprod : width R * central R = R ^ (1 / 32 : ℝ) := by
    unfold width central
    rw [← Real.rpow_add hR']
    norm_num
  have hhigh : width R ^ (k + 1) * central R ^ k = R ^ (N : ℝ) := by
    rw [pow_succ', mul_assoc, ← mul_pow, hprod, width, ← Real.rpow_natCast,
      ← Real.rpow_mul hR'.le, ← Real.rpow_add hR']
    congr 1
    dsimp [k]
    push_cast
    ring
  have hw_le : width R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
  refine ⟨?_, hhigh⟩
  rw [← hhigh, pow_succ', mul_assoc]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hw_le
    (mul_nonneg (pow_nonneg hw.le k) (pow_nonneg hc.le k))

/-- With the width-scaled continuation derivative budgets, the smooth spill
is (O(R^{-N})) at every prescribed order. The two mismatch terms match the
ones in the clock-spill estimate for the exceptional interval. -/
theorem clockColumn_spill_rapid_of_parseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : ℝ} (hR : 1 ≤ R) (lower : ℝ) (u v d : ℝ → H) (N : ℕ)
    {A K : ℝ} (hK : 0 ≤ K)
    (huv : let ξ := resonantDial R lower (zero_lt_one.trans_le hR)
      IntervalIntegrable u volume (-ξ.T / 2) (ξ.T / 2) ∧
      IntervalIntegrable v volume (-ξ.T / 2) (ξ.T / 2))
    (hu : let ξ := resonantDial R lower (zero_lt_one.trans_le hR)
      ∀ j : ℕ, clockColumnParseval ξ.T ξ.pos u (iteratedDeriv j u) j)
    (hv : let ξ := resonantDial R lower (zero_lt_one.trans_le hR)
      clockColumnParseval ξ.T ξ.pos v v 0 ∧ clockColumnParseval ξ.T ξ.pos v d 1)
    (hbudget : let ξ := resonantDial R lower (zero_lt_one.trans_le hR)
      Real.sqrt (∫ x in -ξ.T / 2..ξ.T / 2, ‖v x‖ ^ 2) ≤ width R * A ∧
      Real.sqrt (∫ x in -ξ.T / 2..ξ.T / 2, ‖d x‖ ^ 2) ≤ A)
    (hderiv : let ξ := resonantDial R lower (zero_lt_one.trans_le hR)
      let k := 32 * N + 30
      Real.sqrt (∫ x in -ξ.T / 2..ξ.T / 2, ‖iteratedDeriv k u x‖ ^ 2) ≤ K / width R ^ k ∧
      Real.sqrt (∫ x in -ξ.T / 2..ξ.T / 2, ‖iteratedDeriv (k + 1) u x‖ ^ 2) ≤
        K / width R ^ (k + 1)) :
    let ξ := resonantDial R lower (zero_lt_one.trans_le hR)
    let a := clockColumnCoefficient ξ.T ξ.pos (fun x => u x + v x)
    clockSpillNorm R lower a ≤ K * R ^ (-(N : ℝ)) + width R * A ∧
    clockSpillPhysicalNorm R (zero_lt_one.trans_le hR) lower a ≤
      2 * (K * R ^ (-(N : ℝ))) + (1 + central R * width R) * A := by
  have hR' := zero_lt_one.trans_le hR
  let ξ := resonantDial R lower hR'
  let k := 32 * N + 30
  let L (f : ℝ → H) := Real.sqrt (∫ x in -ξ.T / 2..ξ.T / 2, ‖f x‖ ^ 2)
  have hc : 0 < central R := Real.rpow_pos_of_pos hR' _
  have hp : 0 < R ^ (N : ℝ) := Real.rpow_pos_of_pos hR' _
  obtain ⟨hlow, hhigh⟩ := clockSpill_radial_factors hR N
  have hrad0 : L (iteratedDeriv k u) / central R ^ k ≤ K * R ^ (-(N : ℝ)) := by
    calc
      _ ≤ (K / width R ^ k) / central R ^ k := div_le_div_of_nonneg_right hderiv.1 (pow_nonneg hc.le _)
      _ = K / (width R ^ k * central R ^ k) := div_div _ _ _
      _ ≤ K / R ^ (N : ℝ) := div_le_div_of_nonneg_left hK hp hlow
      _ = _ := by rw [Real.rpow_neg hR'.le, div_eq_mul_inv]
  have hrad1 : L (iteratedDeriv (k + 1) u) / central R ^ k ≤ K * R ^ (-(N : ℝ)) := by
    calc
      _ ≤ (K / width R ^ (k + 1)) / central R ^ k :=
        div_le_div_of_nonneg_right hderiv.2 (pow_nonneg hc.le _)
      _ = K / (width R ^ (k + 1) * central R ^ k) := div_div _ _ _
      _ = _ := by rw [hhigh, Real.rpow_neg hR'.le, div_eq_mul_inv]
  have h := clockColumn_spill_of_parseval hR' lower u v d k huv hu hv hbudget
  exact ⟨h.1.trans (add_le_add hrad0 le_rfl),
    h.2.trans (add_le_add (mul_le_mul_of_nonneg_left hrad1 (by norm_num)) le_rfl)⟩

end QG.Scalar.Records
