import QG.Scalar.BlackHoles.Microscopic.Emission.MainPrefixTail

/-! Stopped scalar Euler comparison and its deviation mass on the full
original stationary word paths. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Evaporation.TerminalWalkScore QG.Scalar.Evaporation.AutonomousMomentTransport
open QG.Scalar.Evaporation.AutonomousScoreTransport
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.MainPrefix

open MainMassDrift MainMassTruncation MainMassFlight MainMassReference
open private levelAt_cons_tail from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousScoreTransport
open private mass_mono from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

private def accumulated (kick : ℕ → IdleLaw.Word → ℝ) :
    (n i m : ℕ) → WordPath n → ℝ
  | 0, _, _, _ => 0
  | _ + 1, 0, _, _ => 0
  | n + 1, i + 1, m, w => kick m (w 0) + accumulated kick n i (m - index (w 0)) (Fin.tail w)

private theorem accumulated_zero (kick : ℕ → IdleLaw.Word → ℝ) {n m : ℕ} (w : WordPath n) :
    accumulated kick n 0 m w = 0 := by
  cases n <;> rfl

private theorem accumulated_succ_sub (kick : ℕ → IdleLaw.Word → ℝ)
    {n i m : ℕ} (h : i < n) (w : WordPath n) :
    accumulated kick n (i + 1) m w - accumulated kick n i m w =
      kick (levelAt m h.le w) (w ⟨i, h⟩) := by
  induction i generalizing n m with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [accumulated, accumulated_zero, add_zero, sub_zero]
    rfl
  | succ i ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hi : i < n := by omega
    rw [levelAt_cons_tail hi.le]
    simp only [accumulated, add_sub_add_left_eq_sub]
    exact ih hi (Fin.tail w)

private theorem accumulated_lt_of_not_hit (kick : ℕ → IdleLaw.Word → ℝ)
    (ε : ℝ) {n m : ℕ} {y : ℝ} (w : WordPath n) (h : ¬ innovationHit kick ε n m y w)
    {i : ℕ} (hi : i ≤ n) : y + accumulated kick n i m w < ε := by
  induction n generalizing i m y with
  | zero => simpa [innovationHit, accumulated] using h
  | succ n ih =>
    rw [innovationHit, not_or] at h
    cases i with
    | zero => simpa [accumulated_zero] using h.1
    | succ i =>
      rw [accumulated, ← add_assoc]
      exact ih (Fin.tail w) h.2 (by omega)

private theorem accumulated_neg (kick : ℕ → IdleLaw.Word → ℝ) (n i m : ℕ) (w : WordPath n) :
    accumulated (fun l a => -kick l a) n i m w = -accumulated kick n i m w := by
  induction n generalizing i m with
  | zero => simp [accumulated]
  | succ n ih =>
    cases i with
    | zero => simp [accumulated]
    | succ i => simp only [accumulated, ih, neg_add]

private theorem not_rejected_at (reject : ℕ → IdleLaw.Word → Prop) {n i m : ℕ}
    (w : WordPath n) (h : ¬ rejected reject n m w) (hi : i < n) :
    ¬ reject (levelAt m hi.le w) (w ⟨i, hi⟩) := by
  induction i generalizing n m with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [rejected, not_or] at h
    exact h.1
  | succ i ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [rejected, not_or] at h
    have hi' : i < n := by omega
    rw [levelAt_cons_tail hi'.le]
    exact ih (Fin.tail w) h.2 hi'

private theorem levelAt_le_start {n i m : ℕ} (w : WordPath n) (hi : i ≤ n) :
    levelAt m hi w ≤ m := by
  induction i generalizing n m with
  | zero => exact le_rfl
  | succ i ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hi' : i ≤ n := by omega
    rw [levelAt_cons_tail hi']
    exact (ih (Fin.tail w) hi').trans (Nat.sub_le _ _)

/-- The finite Euler error including the initial mismatch. The mean and
reference defects are expressed per contact in normalized units. -/
def eulerError (n : ℕ) (step slope noise bias initial : ℝ) : ℝ :=
  (initial + (n : ℝ) * (step * slope * noise + bias)) *
      Real.exp ((n : ℝ) * (step * slope)) + noise

private theorem eulerError_mono {i n : ℕ} (hi : i ≤ n)
    {step slope noise bias initial : ℝ} (hstep : 0 ≤ step) (hslope : 0 ≤ slope)
    (hnoise : 0 ≤ noise) (hbias : 0 ≤ bias) (hinitial : 0 ≤ initial) :
    eulerError i step slope noise bias initial ≤ eulerError n step slope noise bias initial := by
  unfold eulerError
  refine add_le_add ?_ le_rfl
  apply mul_le_mul
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity))
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity))
  · positivity
  · positivity

/-- The stopped Euler argument on a single positive original path. The
interior margin excludes the first below-main source as well, because
the update into that visit uses its still-main parent. -/
theorem path_deviation_le (g : Gates F d) (n m : ℕ) (w : WordPath n)
    (hw : 0 < pathWeight g n m w) (reference : ℕ → ℝ) (drift : ℝ → ℝ)
    (hs : 0 ≤ spacing s) (hM : 0 < s.2.1) {C slope ε bmean bref error : ℝ}
    (hslope : 0 ≤ slope) (hε : 0 ≤ ε) (hbmean : 0 ≤ bmean) (hbref : 0 ≤ bref)
    (hentry : IdleLaw.mass s m ≤ 2 * s.2.1)
    (hclip : ¬ rejected (mainReject d C) n m w)
    (hplus : ¬ innovationHit (mainKick g C) ε n m 0 w)
    (hminus : ¬ innovationHit (fun l a => -mainKick g C l a) ε n m 0 w)
    (hmeans : ∀ l, main d l →
      |-clippedMean g l s.2.1 C / s.2.1^2 -
        physicalStep s * drift (IdleLaw.mass s l / s.2.1)| ≤ bmean)
    (href : ∀ i < n, |reference (i + 1) - reference i - physicalStep s * drift (reference i)| ≤ bref)
    (hlip : ∀ i < n, ∀ l, main d l →
      |drift (IdleLaw.mass s l / s.2.1) - drift (reference i)| ≤
        slope * |IdleLaw.mass s l / s.2.1 - reference i|)
    (herror : eulerError n (physicalStep s) slope (ε / s.2.1^2) (bmean + bref)
      |IdleLaw.mass s m / s.2.1 - reference 0| ≤ error)
    (hmargin : ∀ i ≤ n, d.x₀ + error ≤ reference i) :
    ∀ i (hi : i ≤ n), |IdleLaw.mass s (levelAt m hi w) / s.2.1 - reference i| ≤ error := by
  let M := s.2.1
  let step := physicalStep s
  let price (i : ℕ) : ℝ := if h : i ≤ n then IdleLaw.mass s (levelAt m h w) / M else 0
  let centered (i : ℕ) : ℝ := accumulated (mainKick g C) n i m w / M^2
  let mean (i : ℕ) : ℝ := if h : i ≤ n then -clippedMean g (levelAt m h w) M C / M^2 else 0
  let defect (i : ℕ) : ℝ :=
    mean i - step * drift (price i) - (reference (i+1) - reference i - step * drift (reference i))
  have hprice (i : ℕ) (hi : i ≤ n) : price i = IdleLaw.mass s (levelAt m hi w) / M :=
    dite_eq_left hi
  have hprice0 : price 0 = IdleLaw.mass s m / M := hprice 0 (Nat.zero_le n)
  have hstep : 0 ≤ step := by unfold step physicalStep; exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnoise (i : ℕ) (hi : i ≤ n) : |centered i| ≤ ε / M^2 := by
    have hp := accumulated_lt_of_not_hit _ ε w hplus hi
    have hm := accumulated_lt_of_not_hit _ ε w hminus hi
    rw [zero_add] at hp hm
    rw [accumulated_neg] at hm
    dsimp only [centered]
    rw [abs_div, abs_of_nonneg (sq_nonneg M)]
    exact div_le_div_of_nonneg_right ((abs_le.mpr ⟨by linarith only [hm], hp.le⟩)) (sq_nonneg M)
  have hz : centered 0 = 0 := by simp [centered, accumulated_zero]
  have hdef (i : ℕ) (hi : i < n) (hmain : main d (levelAt m hi.le w)) : |defect i| ≤ bmean + bref := by
    have hleft : |mean i - step * drift (price i)| ≤ bmean := by
      rw [hprice i hi.le]
      simpa only [mean, dite_eq_left hi.le] using hmeans _ hmain
    exact (abs_sub _ _).trans (add_le_add hleft (href i hi))
  have hupdate (i : ℕ) (hi : i < n) (hmain : main d (levelAt m hi.le w)) :
      price (i+1) - reference (i+1) = price i - reference i +
        step * (drift (price i) - drift (reference i)) +
        (centered (i+1) - centered i) + defect i := by
    have hcontact := prefix_contact_step g (m := m) hi w
    have hcharge := (stationaryTransition_charge (hcontact.2.2 hw)).1
    have hcut : scaledDebit s M (w ⟨i, hi⟩) ≤ C :=
      le_of_not_gt (fun hh => not_rejected_at _ w hclip hi ⟨hmain, hh⟩)
    have hkick : mainKick g C (levelAt m hi.le w) (w ⟨i, hi⟩) =
        clippedMean g (levelAt m hi.le w) M C - scaledDebit s M (w ⟨i, hi⟩) := by
      rw [mainKick, ite_eq_left hmain, centeredClippedDebit, clippedDebit, min_eq_right hcut]
    have hinc : centered (i+1) - centered i =
        (clippedMean g (levelAt m hi.le w) M C - scaledDebit s M (w ⟨i, hi⟩)) / M^2 := by
      rw [show centered (i+1) - centered i =
          (accumulated (mainKick g C) n (i+1) m w - accumulated (mainKick g C) n i m w) / M^2 by
        simp only [centered, sub_div]]
      rw [accumulated_succ_sub _ hi w, hkick]
    have hdebit : price (i+1) - price i = -scaledDebit s M (w ⟨i, hi⟩) / M^2 := by
      rw [hprice _ (Nat.succ_le_of_lt hi), hprice _ hi.le, hcontact.1]
      simp only [scaledDebit, IdleLaw.mass, Nat.cast_sub hcharge]
      field_simp
      ring
    dsimp only [defect]
    rw [hinc, show mean i = -clippedMean g (levelAt m hi.le w) M C / M^2 from dite_eq_left hi.le]
    linear_combination hdebit
  have htrack (j : ℕ) (hj : j ≤ n) (hmain : ∀ i (hi : i < j), main d (levelAt m (hi.le.trans hj) w)) :
      |price j - reference j| ≤ error := by
    have he := massEuler_error_le_of_cumulative j price reference centered defect drift hstep hslope
      (div_nonneg hε (sq_nonneg M)) (add_nonneg hbmean hbref) hz (fun i hi => hnoise i (hi.trans hj))
      (fun i hi => hdef i (hi.trans_le hj) (hmain i hi))
      (fun i hi => by rw [hprice i (hi.le.trans hj)]; exact hlip i (hi.trans_le hj) _ (hmain i hi))
      (fun i hi => hupdate i (hi.trans_le hj) (hmain i hi)) j le_rfl
    rw [hprice0] at he
    exact he.trans ((eulerError_mono hj hstep hslope (div_nonneg hε (sq_nonneg M))
      (add_nonneg hbmean hbref) (abs_nonneg _)).trans herror)
  have hinside (i : ℕ) (hi : i ≤ n) :
      main d (levelAt m hi w) ∧ |price i - reference i| ≤ error := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have he := htrack i hi (fun j hj => (ih j hj (hj.le.trans hi)).1)
      refine ⟨⟨?_, (mass_mono hs (levelAt_le_start w hi)).trans hentry⟩, he⟩
      apply (le_div_iff₀ hM).mp
      have hlow := (abs_le.mp he).1
      rw [hprice i hi] at hlow
      linarith only [hlow, hmargin i hi]
  intro i hi
  rw [← hprice i hi]
  exact (hinside i hi).2

/-- Original mass of paths that deviate from the reference at any one
of the completed visits. -/
def deviationEvent (s : IdleLaw.Setting) (n m : ℕ) (reference : ℕ → ℝ) (error : ℝ)
    (w : WordPath n) : Prop :=
  ∃ i, ∃ hi : i ≤ n, error < |IdleLaw.mass s (levelAt m hi w) / s.2.1 - reference i|

/-- The compact-interior deviation probability on the full original path
law, including zero words and all paths that enter the low list. -/
theorem deviationMass_le (g : Gates F d) (n m : ℕ) (reference : ℕ → ℝ) (drift : ℝ → ℝ)
    (hs : 0 ≤ spacing s) (hM : 0 < s.2.1) {C slope ε bmean bref error θ η : ℝ}
    (hC : 0 ≤ C) (hslope : 0 ≤ slope) (hε : 0 < ε) (hbmean : 0 ≤ bmean) (hbref : 0 ≤ bref)
    (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hentry : IdleLaw.mass s m ≤ 2 * s.2.1)
    (hclip : ∀ l, main d l → upperDebitProbability g l s.2.1 C ≤ ENNReal.ofReal η)
    (hmeans : ∀ l, main d l →
      |-clippedMean g l s.2.1 C / s.2.1^2 -
        physicalStep s * drift (IdleLaw.mass s l / s.2.1)| ≤ bmean)
    (href : ∀ i < n, |reference (i + 1) - reference i - physicalStep s * drift (reference i)| ≤ bref)
    (hlip : ∀ i < n, ∀ l, main d l →
      |drift (IdleLaw.mass s l / s.2.1) - drift (reference i)| ≤
        slope * |IdleLaw.mass s l / s.2.1 - reference i|)
    (herror : eulerError n (physicalStep s) slope (ε / s.2.1^2) (bmean + bref)
      |IdleLaw.mass s m / s.2.1 - reference 0| ≤ error)
    (hmargin : ∀ i ≤ n, d.x₀ + error ≤ reference i) :
    eventMass g n m (deviationEvent s n m reference error) ≤
      ENNReal.ofReal ((n : ℝ) * η + 2 * Real.exp ((n : ℝ) * ((C / 2)^2 * θ^2 / 2) - θ * ε)) := by
  let bad := rejected (mainReject d C) n m
  let up := innovationHit (mainKick g C) ε n m 0
  let down := innovationHit (fun l a => -mainKick g C l a) ε n m 0
  have hcover : ∀ w, 0 < pathWeight g n m w →
      deviationEvent s n m reference error w → bad w ∨ (up w ∨ down w) := by
    intro w hw h
    by_contra! hgood
    obtain ⟨i, hi, hdev⟩ := h
    exact hdev.not_ge (path_deviation_le g n m w hw reference drift hs hM hslope hε.le hbmean hbref
      hentry hgood.1 hgood.2.1 hgood.2.2 hmeans href hlip herror hmargin i hi)
  have hb := eventMass_rejected_le g (mainReject d C) (mainReject_row_le g C hclip) n m
  have hu := eventMass_innovationHit_le g (mainKick g C) (κ := (C / 2)^2 * θ^2 / 2) hθ (by positivity)
    (fun l => mainKick_mgf_le g hs hM.le hC l θ) n m 0 hε
  have hd := eventMass_innovationHit_le g (fun l a => -mainKick g C l a) (κ := (C / 2)^2 * θ^2 / 2) hθ (by positivity)
    (fun l => by
      simpa only [mul_neg, neg_mul, neg_sq] using mainKick_mgf_le g hs hM.le hC l (-θ)) n m 0 hε
  rw [zero_sub, mul_neg, ← sub_eq_add_neg] at hu hd
  calc
    _ ≤ eventMass g n m (fun w => bad w ∨ (up w ∨ down w)) := eventMass_le g n m hcover
    _ ≤ eventMass g n m bad + (eventMass g n m up + eventMass g n m down) :=
      (eventMass_or g n m bad _).trans (add_le_add le_rfl (eventMass_or g n m up down))
    _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal η + (_ + _) := add_le_add hb (add_le_add hu hd)
    _ = _ := by
      rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
        ← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),
        ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hη) (by positivity), two_mul]

/-- At the terminal index of the same original word path there is no
difference between its full prefix and the word itself. -/
theorem terminalDeviation_le (g : Gates F d) (n m : ℕ) (reference : ℕ → ℝ) (error : ℝ) :
    (∑' w : WordPath n,
      if error < |IdleLaw.mass s (terminalLevel n m w) / s.2.1 - reference n| then
        ENNReal.ofReal (pathWeight g n m w) else 0) ≤
      eventMass g n m (deviationEvent s n m reference error) := by
  refine eventMass_le g n m (fun w _ h => ⟨n, le_rfl, ?_⟩)
  exact h

end QG.Scalar.Microscopic.MainPrefix
