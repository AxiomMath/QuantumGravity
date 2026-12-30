import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerCodeSeparation
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSettingCode

/-! Control the rounding error of the paired code windows in the
physical frequency norm on each setting's stationary mesh. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.PartnerPorts
open scoped Classical Topology

namespace QG.Scalar.Microscopic

open private PortRole roleBand roleBand_injective roleBand_range digitBand digitTotal anchor roleLine
  bandScale_nonneg partnerPortDigitScale_nonneg partnerPortDigitScale_mul_sqrt
  partnerPortDigitScale_le_bandScale
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPortLayout

variable {s : IdleLaw.Setting} {pairs code : ℕ}

private def realAnchor (s : IdleLaw.Setting) (b : ℕ) : ℝ := 2 * (b : ℝ) * bandScale s

private def codeDigit (s : IdleLaw.Setting) (code j : ℕ) : ℕ := (code / codeBase s ^ j) % codeBase s

private def idealOffset (s : IdleLaw.Setting) (code : ℕ) : PortRole pairs → ℝ
  | .inl _ => 0
  | .inr (j,true) => (codeDigit s code j.val : ℝ) * partnerPortDigitScale s
  | .inr (j,false) => bandScale s - (codeDigit s code j.val : ℝ) * partnerPortDigitScale s

private def idealCenter (s : IdleLaw.Setting) (code : ℕ) (a : PortRole pairs) : ℝ :=
  realAnchor s (roleBand a) + idealOffset s code a

private theorem codeDigit_lt (hr : 4 ≤ r s.1) (code j : ℕ) : codeDigit s code j < codeBase s := by
  unfold codeDigit
  apply Nat.mod_lt
  unfold codeBase
  apply (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr
  exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; linarith)

private theorem idealOffset_bounds (hr : 4 ≤ r s.1) (code : ℕ) (a : PortRole pairs) :
    idealOffset s code a ∈ Set.Icc 0 (bandScale s) := by
  have hr₀ : 0 < r s.1 := by linarith
  have hK : 0 ≤ bandScale s := by unfold bandScale; positivity
  rcases a with a | ⟨j,b⟩
  · exact ⟨le_rfl,hK⟩
  · have hd : (codeDigit s code j.val : ℝ) ≤ Real.sqrt (r s.1) :=
      (Nat.cast_le.mpr (codeDigit_lt hr code j.val).le).trans (Nat.floor_le (Real.sqrt_nonneg _))
    have hscale : 0 < partnerPortDigitScale s := by unfold partnerPortDigitScale; positivity
    have hmul := mul_le_mul_of_nonneg_right hd hscale.le
    rw [mul_comm (Real.sqrt (r s.1)), partnerPortDigitScale_mul_sqrt hr₀] at hmul
    have hnonneg : 0 ≤ (codeDigit s code j.val : ℝ) * partnerPortDigitScale s :=
      mul_nonneg (Nat.cast_nonneg _) hscale.le
    cases b
    · exact ⟨sub_nonneg.mpr hmul, sub_le_self _ hnonneg⟩
    · exact ⟨hnonneg,hmul⟩

private theorem mass_floor_error (hs : 0 < spacing s) {X : ℝ} (hX : 0 ≤ X) :
    |mass s ⌊X / spacing s⌋₊ - X| < spacing s := by
  have hUpper := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hX hs.le))
  have hLower := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (X / spacing s))
  rw [add_mul, one_mul] at hLower
  change |(⌊X / spacing s⌋₊ : ℝ) * spacing s - X| < spacing s
  exact abs_lt.mpr ⟨by linarith [hLower],by linarith [hUpper]⟩

private theorem mass_anchor (g : PartnerPortIntegers s) (b : ℕ) :
    mass s (anchor g.band b) = (2 * (b : ℝ)) * mass s g.band := by
  unfold anchor IdleLaw.mass
  push_cast
  ring

private theorem mass_first (g : PartnerPortIntegers s) (hp : 0 < pairs)
    (hc : code < codeBase s ^ pairs) (j : Fin pairs) :
    mass s ((partnerPortLayout g hp hc).first j) = 2 * (digitBand j true : ℝ) * mass s g.band +
      (codeDigit s code j.val : ℝ) * mass s g.step := by
  change mass s (anchor g.band (digitBand j true) + g.step * codeDigit s code j.val) = _
  rw [show mass s (_ + _) = mass s (anchor g.band (digitBand j true)) +
    mass s (g.step * codeDigit s code j.val) by unfold IdleLaw.mass; push_cast; ring, mass_anchor]
  unfold IdleLaw.mass
  push_cast
  ring

private theorem mass_second (g : PartnerPortIntegers s) (hp : 0 < pairs)
    (hc : code < codeBase s ^ pairs) (j : Fin pairs) :
    mass s ((partnerPortLayout g hp hc).second j) = (2 * (digitBand j false : ℝ)+1) * mass s g.band -
      (codeDigit s code j.val : ℝ) * mass s g.step := by
  have h := congrArg (mass s) (partnerPortLayout_pair_sum g hp hc j)
  change mass s ((partnerPortLayout g hp hc).first j +
    (partnerPortLayout g hp hc).second j) =
    mass s (anchor g.band (digitBand j true) + (anchor g.band (digitBand j false) + g.band)) at h
  have ha (a b : ℕ) : mass s (a+b) = mass s a + mass s b := by
    unfold IdleLaw.mass
    push_cast
    ring
  simp_rw [ha, mass_anchor] at h
  linarith only [h, mass_first g hp hc j]

private abbrev roundingCoeff (s : IdleLaw.Setting) (pairs : ℕ) : ℝ :=
  partnerPortWindowConstant pairs + (codeBase s : ℝ)

private theorem rounded_grid_margin {pairs : ℕ} (hr : 4 ≤ r s.1) (hs : 0 < spacing s)
    (hgrid : spacing s ≤ partnerPortDigitScale s / 2)
    (hp : 0 < pairs) (hc : code < codeBase s ^ pairs) (a : PortRole pairs) :
    |mass s (roleLine (roundedPartnerPortIntegers hr hs hgrid) hp hc a) - idealCenter s code a| ≤
      roundingCoeff s pairs * spacing s := by
  let G := roundedPartnerPortIntegers hr hs hgrid
  let K := bandScale s
  let Δ := partnerPortDigitScale s
  have hBand : |mass s G.band - K| ≤ spacing s :=
    (mass_floor_error hs (bandScale_nonneg s)).le
  have hDigit : |mass s G.step - Δ| ≤ spacing s :=
    (mass_floor_error hs (partnerPortDigitScale_nonneg s)).le
  have hR := (roleBand_range a).2
  have hR' : (roleBand a : ℝ) ≤ 15 + 2 * (pairs : ℝ) := by exact_mod_cast hR
  have hB : 0 ≤ (codeBase s : ℝ) := Nat.cast_nonneg _
  let e := mass s G.band - K
  let f := mass s G.step - Δ
  have hlin {b k : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ k)
      (hb' : b ≤ partnerPortWindowConstant pairs) (hk' : k ≤ ↑(codeBase s)) :
      |b * e + k * f| ≤ roundingCoeff s pairs * spacing s ∧
        |b * e - k * f| ≤ roundingCoeff s pairs * spacing s := by
    have hnorm₁ : |b * e| ≤ partnerPortWindowConstant pairs * spacing s := by
      rw [abs_mul, abs_of_nonneg hb]
      exact mul_le_mul hb' hBand (abs_nonneg _) (hb.trans hb')
    have hnorm₂ : |k * f| ≤ (codeBase s : ℝ) * spacing s := by
      rw [abs_mul, abs_of_nonneg hk]
      exact mul_le_mul hk' hDigit (abs_nonneg _) hB
    rw [add_mul]
    exact ⟨(abs_add_le _ _).trans (add_le_add hnorm₁ hnorm₂),
      (abs_sub _ _).trans (add_le_add hnorm₁ hnorm₂)⟩
  rcases a with a | ⟨j,b⟩
  · change |mass s (anchor G.band (roleBand (.inl a : PortRole pairs))) -
      (realAnchor s (roleBand (.inl a : PortRole pairs)) + 0)| ≤ _
    rw [mass_anchor]
    unfold realAnchor
    have h := (hlin (b := 2 * ↑(roleBand (.inl a : PortRole pairs))) (k := 0)
      (by positivity) le_rfl (by unfold partnerPortWindowConstant; linarith only [hR']) hB).1
    have he : 2 * (roleBand (.inl a : PortRole pairs) : ℝ) * e + 0 * f =
        2 * (roleBand (.inl a : PortRole pairs) : ℝ) * mass s G.band -
          (2 * (roleBand (.inl a : PortRole pairs) : ℝ) * K + 0) := by
      dsimp only [e]
      ring
    rwa [← he]
  · have hj : (codeDigit s code j.val : ℝ) ≤ codeBase s := Nat.cast_le.mpr (codeDigit_lt hr code _).le
    cases b
    · change (digitBand j false : ℝ) ≤ _ at hR'
      change |mass s ((partnerPortLayout G hp hc).second j) -
        (realAnchor s (digitBand j false) + (K - ↑(codeDigit s code j.val)*Δ))| ≤ _
      rw [mass_second]
      have h := (hlin (b := 2 * ↑(digitBand j false) + 1) (k := ↑(codeDigit s code j.val))
        (by positivity) (Nat.cast_nonneg _) (by unfold partnerPortWindowConstant; linarith only [hR']) hj).2
      have he : (2 * (digitBand j false : ℝ) + 1) * e - ↑(codeDigit s code j.val) * f =
          (2 * (digitBand j false : ℝ) + 1) * mass s G.band -
              ↑(codeDigit s code j.val) * mass s G.step -
            (realAnchor s (digitBand j false) + (K - ↑(codeDigit s code j.val) * Δ)) := by
        dsimp only [realAnchor, e, f, K]
        ring
      rwa [← he]
    · change (digitBand j true : ℝ) ≤ _ at hR'
      change |mass s ((partnerPortLayout G hp hc).first j) -
        (realAnchor s (digitBand j true) + (codeDigit s code j.val : ℝ)*Δ)| ≤ _
      rw [mass_first]
      have h := (hlin (b := 2 * ↑(digitBand j true)) (k := ↑(codeDigit s code j.val))
        (by positivity) (Nat.cast_nonneg _) (by unfold partnerPortWindowConstant; linarith only [hR']) hj).1
      have he : 2 * (digitBand j true : ℝ) * e + ↑(codeDigit s code j.val) * f =
          2 * (digitBand j true : ℝ) * mass s G.band +
              ↑(codeDigit s code j.val) * mass s G.step -
            (realAnchor s (digitBand j true) + ↑(codeDigit s code j.val) * Δ) := by
        dsimp only [realAnchor, e, f, K]
        ring
      rwa [← he]

def roundingBudget (s : IdleLaw.Setting) (pairs : ℕ) : ℝ :=
  (roundingCoeff s pairs + 1 / 2) * spacing s

private theorem rounded_band_near_center (d : Mesh s)
    (hr : 4 ≤ r s.1) (hs : 0 < spacing s)
    (hgrid : spacing s ≤ partnerPortDigitScale s / 2)
    (hp : 0 < pairs) (hc : code < codeBase s ^ pairs) (a : PortRole pairs) {z : ℝ}
    (hz : z ∈ portBand d (roleLine (roundedPartnerPortIntegers hr hs hgrid) hp hc a)) :
    |z - idealCenter s code a| ≤ roundingBudget s pairs := by
  rw [partnerPortBand_eq_cell d hs] at hz
  have he := rounded_grid_margin hr hs hgrid hp hc a
  have hh : |z - mass s (roleLine (roundedPartnerPortIntegers hr hs hgrid) hp hc a)| ≤
      spacing s / 2 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  refine (abs_sub_le z (mass s (roleLine (roundedPartnerPortIntegers hr hs hgrid) hp hc a))
    (idealCenter s code a)).trans ?_
  unfold roundingBudget
  rw [add_mul]
  linarith only [hh, he]

private def roleInterval (s : IdleLaw.Setting) (a : PortRole pairs) : Set ℝ :=
  Set.Icc (realAnchor s (roleBand a) - bandScale s / 8)
    (realAnchor s (roleBand a) + bandScale s + bandScale s / 8)

private def digitInterval (s : IdleLaw.Setting) (j : Fin pairs) (n : ℕ) : Set ℝ :=
  Set.Icc (realAnchor s (digitBand j true) + (n : ℝ) * partnerPortDigitScale s -
      partnerPortDigitScale s / 8)
    (realAnchor s (digitBand j true) + (n : ℝ) * partnerPortDigitScale s +
      partnerPortDigitScale s / 8)

private theorem separated_intervals {α : Type*} {b : α → ℕ} (hinj : Function.Injective b)
    {scale factor lo hi : ℝ} (hs : 0 < scale) (hf : 0 ≤ factor) (hg : hi - lo < factor) :
    Pairwise fun a a' => Disjoint
      (Set.Icc (factor * b a * scale + lo * scale) (factor * b a * scale + hi * scale))
      (Set.Icc (factor * b a' * scale + lo * scale) (factor * b a' * scale + hi * scale)) := by
  have gap {a a' : α} (h : b a < b a') (hf : 0 ≤ factor) :
      factor * b a * scale + hi * scale < factor * b a' * scale + lo * scale := by
    have hN : (b a : ℝ) + 1 ≤ b a' := by exact_mod_cast h
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hf) hs.le
    have hh' := mul_lt_mul_of_pos_right hg hs
    linarith only [show factor * ((b a : ℝ) + 1) * scale =
      factor * b a * scale + factor * scale by ring, hh,
      show (hi - lo) * scale = hi * scale - lo * scale by ring, hh']
  intro a a' hne
  rcases lt_or_gt_of_ne (fun h => hne (hinj h)) with h | h
  · exact Set.disjoint_left.mpr (fun _ hz hz' => (gap h hf).not_ge (hz'.1.trans hz.2))
  · exact Set.disjoint_left.mpr (fun _ hz hz' => (gap h hf).not_ge (hz.1.trans hz'.2))

private theorem roleInterval_pairwise (h : 0 < bandScale s) :
    Pairwise fun a b : PortRole pairs => Disjoint (roleInterval s a) (roleInterval s b) := by
  intro a b hab
  have h₁ := separated_intervals (roleBand_injective pairs) h (by norm_num : (0 : ℝ) ≤ 2)
    (show (9 / 8 : ℝ) - (-1 / 8) < 2 by norm_num) hab
  have hset (q : PortRole pairs) : roleInterval s q =
      Set.Icc (2 * (roleBand q : ℝ) * bandScale s + (-1 / 8) * bandScale s)
        (2 * (roleBand q : ℝ) * bandScale s + (9 / 8) * bandScale s) := by
    unfold roleInterval realAnchor
    congr 1 <;> ring
  rw [hset, hset]
  exact h₁

private theorem digitInterval_pairwise (h : 0 < partnerPortDigitScale s) (j : Fin pairs) :
    Pairwise fun k l => Disjoint (digitInterval s j k) (digitInterval s j l) := by
  intro k l hne
  have hsep := separated_intervals (show Function.Injective (id : ℕ → ℕ) from fun _ _ h => h) h
    (by norm_num : (0 : ℝ) ≤ 1)
    (show (1 / 8 : ℝ) - (-1 / 8) < 1 by norm_num) hne
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hmem (n : ℕ) (hx : z ∈ digitInterval s j n) :
      z - realAnchor s (digitBand j true) ∈
        Set.Icc (1 * (n : ℝ) * partnerPortDigitScale s + (-1/8) * partnerPortDigitScale s)
          (1 * (n : ℝ) * partnerPortDigitScale s + (1/8) * partnerPortDigitScale s) := by
    change realAnchor s (digitBand j true) + ↑n * partnerPortDigitScale s -
      partnerPortDigitScale s / 8 ≤ z ∧ z ≤ realAnchor s (digitBand j true) +
      ↑n * partnerPortDigitScale s + partnerPortDigitScale s / 8 at hx
    constructor <;> linarith [hx.1, hx.2]
  exact Set.disjoint_left.mp hsep (hmem k hz) (hmem l hz')

/-- Rounded ports on any two physical meshes of a common dyad have
disjoint unordered frequency profiles when their packed codes differ. -/
theorem roundedPartnerProfiles_disjoint {t : IdleLaw.Setting} (d : Mesh s) (d' : Mesh t)
    {code' : ℕ} (hp : 0 < pairs) (hc : code < codeBase s ^ pairs)
    (hc' : code' < codeBase t ^ pairs) (hdyad : s.1 = t.1) (hne : code ≠ code')
    (hr : 4 ≤ r s.1) (hr' : 4 ≤ r t.1)
    (hs : 0 < spacing s) (ht : 0 < spacing t)
    (hgrid : spacing s ≤ partnerPortDigitScale s / 2)
    (hgrid' : spacing t ≤ partnerPortDigitScale t / 2)
    (hsmall : roundingBudget s pairs ≤ partnerPortDigitScale s / 8)
    (hsmall' : roundingBudget t pairs ≤ partnerPortDigitScale t / 8) (n : ℕ) :
    Disjoint {ω : Fin n → ℝ | ∃ a, PartnerCode.Profile d
      ((partnerPortLayout (roundedPartnerPortIntegers hr hs hgrid) hp hc).lineList a) ω}
      {ω : Fin n → ℝ | ∃ a, PartnerCode.Profile d'
      ((partnerPortLayout (roundedPartnerPortIntegers hr' ht hgrid') hp hc').lineList a) ω} := by
  have hK : 0 < bandScale s := by unfold bandScale; positivity
  have hΔ : 0 < partnerPortDigitScale s := by unfold partnerPortDigitScale; positivity
  have he : bandScale s = bandScale t := congrArg (fun j => (r j) ^ (2/5 : ℝ)) hdyad
  have he' : partnerPortDigitScale s = partnerPortDigitScale t :=
    congrArg (fun j => (r j) ^ (-1/10 : ℝ)) hdyad
  have han (b : ℕ) : realAnchor s b = realAnchor t b := by unfold realAnchor; rw [he]
  have hbase : codeBase s = codeBase t := congrArg (fun j => ⌊Real.sqrt (r j)⌋₊) hdyad
  have hrole {u : IdleLaw.Setting} (e : Mesh u) {c : ℕ} (hu : 4 ≤ r u.1) (hsu : 0 < spacing u)
      (hgu : spacing u ≤ partnerPortDigitScale u / 2)
      (hcu : c < codeBase u ^ pairs)
      (hbu : roundingBudget u pairs ≤ partnerPortDigitScale u / 8) (a : PortRole pairs) :
      portBand e (roleLine (roundedPartnerPortIntegers hu hsu hgu) hp hcu a) ⊆ roleInterval u a := by
    intro z hz
    have hb := partnerPortDigitScale_le_bandScale (s := u) (by linarith : 1 ≤ r u.1)
    have hf := (rounded_band_near_center e hu hsu hgu hp hcu a hz).trans hbu
    obtain ⟨hl,hu'⟩ := abs_le.mp hf
    obtain ⟨ho,ho'⟩ := idealOffset_bounds hu c a
    change 0 ≤ idealOffset u c a at ho
    change idealOffset u c a ≤ bandScale u at ho'
    unfold idealCenter at hl hu'
    change realAnchor u (roleBand a) - bandScale u / 8 ≤ z ∧
      z ≤ realAnchor u (roleBand a) + bandScale u + bandScale u / 8
    exact ⟨by linarith, by linarith⟩
  have hdigit {u : IdleLaw.Setting} (e : Mesh u) {c : ℕ} (hu : 4 ≤ r u.1) (hsu : 0 < spacing u)
      (hgu : spacing u ≤ partnerPortDigitScale u / 2) (hcu : c < codeBase u ^ pairs)
      (hbu : roundingBudget u pairs ≤ partnerPortDigitScale u / 8) (j : Fin pairs) :
      portBand e ((partnerPortLayout (roundedPartnerPortIntegers hu hsu hgu) hp hcu).first j) ⊆
        digitInterval u j (codeDigit u c j.val) := by
    intro z hz
    have hf := (rounded_band_near_center e hu hsu hgu hp hcu (.inr (j,true)) hz).trans hbu
    change |z - (realAnchor u (digitBand j true) + ↑(codeDigit u c j.val) *
      partnerPortDigitScale u)| ≤ _ at hf
    obtain ⟨hl,hu'⟩ := abs_le.mp hf
    change realAnchor u (digitBand j true) + (codeDigit u c j.val : ℝ) *
        partnerPortDigitScale u - partnerPortDigitScale u / 8 ≤ z ∧
      z ≤ realAnchor u (digitBand j true) + (codeDigit u c j.val : ℝ) *
        partnerPortDigitScale u + partnerPortDigitScale u / 8
    exact ⟨by linarith, by linarith⟩
  apply partnerProfiles_disjoint_of_role_bands _ _ hp hc hc' hbase hne
    (roleInterval s) (digitInterval s) (roleInterval_pairwise hK) (digitInterval_pairwise hΔ)
  · exact hrole d hr hs hgrid hc hsmall
  · simpa only [roleInterval, han, he] using hrole d' hr' ht hgrid' hc' hsmall'
  · exact hdigit d hr hs hgrid hc hsmall
  · simpa only [digitInterval, han, he', codeDigit] using hdigit d' hr' ht hgrid' hc' hsmall'

private def topFactor (pairs : ℕ) : ℝ := 2 * (14 + 2 * ((pairs - 1 : ℕ) : ℝ) + 1)

private theorem topRole_anchor (hp : 0 < pairs) :
    realAnchor s (digitBand (⟨pairs - 1, by omega⟩ : Fin pairs) true) =
      topFactor pairs * bandScale s := by
  unfold realAnchor topFactor
  simp only [digitBand, ite_true]
  push_cast
  ring

private theorem separated_next_dyad {s t : IdleLaw.Setting} (h : s.1 < t.1) :
    (9/8 : ℝ) * bandScale s ≤ bandScale t := by
  have hpow : (2 : ℝ) * r s.1 ≤ r t.1 := by
    unfold r
    rw [mul_comm (2 : ℝ), ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt h)
  have hr : 0 < r s.1 := by unfold r; positivity
  have hroot : (9/8 : ℝ) ≤ (2 : ℝ) ^ (2/5 : ℝ) := by
    let x : ℝ := (2 : ℝ) ^ (2/5 : ℝ)
    have hx : 0 ≤ x := by dsimp only [x]; positivity
    have hx₅ : x^5 = 4 := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hp := (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 9/8) hx
      (by decide : (5 : ℕ) ≠ 0)).mp
    exact hp (by rw [hx₅]; norm_num)
  calc
    (9/8 : ℝ) * bandScale s ≤ (2 : ℝ) ^ (2/5 : ℝ) * bandScale s :=
      mul_le_mul_of_nonneg_right hroot (bandScale_nonneg s)
    _ = ((2 : ℝ) * r s.1) ^ (2/5 : ℝ) := (Real.mul_rpow (by norm_num) hr.le).symm
    _ ≤ bandScale t := Real.rpow_le_rpow (by positivity) hpow (by norm_num)

/-- The highest occupied port lies in separated physical intervals
on every pair of distinct dyads, uniformly in the encoded digits. -/
theorem roundedPartnerTopBands_disjoint {t : IdleLaw.Setting} (d : Mesh s) (d' : Mesh t)
    {code' : ℕ} (hp : 0 < pairs) (hc : code < codeBase s ^ pairs)
    (hc' : code' < codeBase t ^ pairs) (hdyad : s.1 ≠ t.1)
    (hr : 4 ≤ r s.1) (hr' : 4 ≤ r t.1)
    (hs : 0 < spacing s) (ht : 0 < spacing t)
    (hgrid : spacing s ≤ partnerPortDigitScale s / 2)
    (hgrid' : spacing t ≤ partnerPortDigitScale t / 2)
    (hsmall : roundingBudget s pairs ≤ partnerPortDigitScale s / 8)
    (hsmall' : roundingBudget t pairs ≤ partnerPortDigitScale t / 8) :
    Disjoint (portBand d (partnerPortLayout (roundedPartnerPortIntegers hr hs hgrid) hp hc).topLine)
      (portBand d' (partnerPortLayout (roundedPartnerPortIntegers hr' ht hgrid') hp hc').topLine) := by
  have hb (u : IdleLaw.Setting) (e : Mesh u) {c : ℕ} (hu : 4 ≤ r u.1) (hsu : 0 < spacing u)
      (hgu : spacing u ≤ partnerPortDigitScale u / 2) (hcu : c < codeBase u ^ pairs)
      (hbu : roundingBudget u pairs ≤ partnerPortDigitScale u / 8) :
      portBand e (partnerPortLayout (roundedPartnerPortIntegers hu hsu hgu) hp hcu).topLine ⊆
      Set.Icc ((topFactor pairs - 1/8) * bandScale u) ((topFactor pairs + 9/8) * bandScale u) := by
    let a : PortRole pairs := .inr (⟨pairs - 1, by omega⟩,true)
    intro z hz
    have he := (rounded_band_near_center e hu hsu hgu hp hcu a hz).trans hbu
    have hk := partnerPortDigitScale_le_bandScale (s := u) (by linarith : 1 ≤ r u.1)
    obtain ⟨h₁,h₂⟩ := abs_le.mp he
    obtain ⟨h₃,h₄⟩ := idealOffset_bounds hu c a
    change 0 ≤ idealOffset u c a at h₃
    change idealOffset u c a ≤ bandScale u at h₄
    have ha : realAnchor u (roleBand a) = topFactor pairs * bandScale u :=
      topRole_anchor hp
    rw [idealCenter, ha] at h₁ h₂
    change (topFactor pairs - 1/8) * bandScale u ≤ z ∧ z ≤
      (topFactor pairs + 9/8) * bandScale u
    constructor <;> linarith only [h₁,h₂,h₃,h₄,hk,
      show (topFactor pairs - 1/8) * bandScale u = topFactor pairs * bandScale u - bandScale u/8 by ring,
      show (topFactor pairs + 9/8) * bandScale u = topFactor pairs * bandScale u + 9*bandScale u/8 by ring]
  have hFactor : (30 : ℝ) ≤ topFactor pairs := by
    unfold topFactor
    linarith [Nat.cast_nonneg (α := ℝ) (pairs - 1)]
  have horder {u v : IdleLaw.Setting} (h : u.1 < v.1) :
      (topFactor pairs + 9/8) * bandScale u < (topFactor pairs - 1/8) * bandScale v := by
    have hu : 0 < bandScale u := by unfold bandScale r; positivity
    calc
      _ < (topFactor pairs - 1/8) * ((9/8 : ℝ) * bandScale u) := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right (by linarith) hu
      _ ≤ _ := mul_le_mul_of_nonneg_left (separated_next_dyad h) (by linarith only [hFactor])
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hu := hb s d hr hs hgrid hc hsmall hz
  have hv := hb t d' hr' ht hgrid' hc' hsmall' hz'
  rcases lt_or_gt_of_ne hdyad with h | h
  · exact (horder h).not_ge (hv.1.trans hu.2)
  · exact (horder h).not_ge (hu.1.trans hv.2)

private theorem roundingBudget_le_digit (hr : 4096 ≤ r s.1) (hR : r s.1 / 3 ≤ s.2.1)
    (hK : 192 * (partnerPortWindowConstant pairs + 3/2) ≤ bandScale s) :
    roundingBudget s pairs ≤ partnerPortDigitScale s / 8 := by
  have hr₀ : 0 < r s.1 := by linarith
  have hR₀ : 0 < s.2.1 := by linarith
  have hlog : 1 ≤ Real.log s.2.1 := (Real.le_log_iff_exp_le hR₀).mpr
    (by linarith [Real.exp_one_lt_d9])
  have hlen : 1 ≤ length₂ s := by
    unfold length₂
    nlinarith [sq_nonneg (Real.log s.2.1 - 1)]
  have hden : r s.1 / 3 ≤ s.2.1 * length₂ s := hR.trans
    (le_mul_of_one_le_right hR₀.le hlen)
  have hspace : spacing s * r s.1 ≤ 24 := by
    have hden₀ : 0 < s.2.1 * length₂ s := mul_pos hR₀ (by linarith)
    apply (le_div_iff₀ hr₀).mp
    calc
      spacing s = 2 * Real.pi / (s.2.1 * length₂ s) := rfl
      _ ≤ 8 / (s.2.1 * length₂ s) :=
        div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hden₀.le
      _ ≤ 8 / (r s.1 / 3) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      _ = 24 / r s.1 := by ring
  let q := Real.sqrt (r s.1)
  let C := partnerPortWindowConstant pairs
  have hq : 1 ≤ q := (Real.le_sqrt (by norm_num) hr₀.le).mpr (by norm_num; linarith)
  have hqSq : q * q = r s.1 := Real.mul_self_sqrt hr₀.le
  have hdq : partnerPortDigitScale s * q = bandScale s := partnerPortDigitScale_mul_sqrt hr₀
  have hcast : (codeBase s : ℝ) ≤ q := Nat.floor_le (Real.sqrt_nonneg _)
  have hC : 1 < C := partnerPortWindowConstant_gt_one pairs
  have hcoeff : C + (codeBase s : ℝ) + 1/2 ≤ (C + 3/2) * q := by
    nlinarith only [hcast, mul_nonneg (show 0 ≤ C + 1/2 by linarith)
      (show 0 ≤ q - 1 by linarith)]
  have hcoeff₀ : 0 ≤ C + (codeBase s : ℝ) + 1/2 := by
    linarith only [hC, Nat.cast_nonneg (α := ℝ) (codeBase s)]
  apply le_of_mul_le_mul_right ?_ hr₀
  calc
    roundingBudget s pairs * r s.1 =
        (C + (codeBase s : ℝ) + 1/2) * (spacing s * r s.1) := by unfold roundingBudget C; ring
    _ ≤ 24 * ((C + 3/2) * q) := by
      rw [mul_comm]
      exact mul_le_mul hspace hcoeff hcoeff₀ (by norm_num)
    _ = (192 * (C + 3/2)) * q / 8 := by ring
    _ ≤ bandScale s * q / 8 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by linarith)) (by norm_num)
    _ = partnerPortDigitScale s / 8 * r s.1 := by rw [← hdq, ← hqSq]; ring

/-- The rounding radius is at most one eighth of a digit step, uniformly
over all setting meshes in each sufficiently large dyad. -/
theorem eventually_partnerRoundingBudget (pairs : ℕ) :
    ∀ᶠ j in atTop, ∀ s : IdleLaw.Setting, s.1 = j → r j / 3 ≤ s.2.1 →
      4 ≤ r s.1 ∧ 0 < spacing s ∧
        spacing s ≤ partnerPortDigitScale s / 2 ∧
        roundingBudget s pairs ≤ partnerPortDigitScale s / 8 := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hScale := (tendsto_rpow_atTop (show (0 : ℝ) < 2/5 by norm_num)).comp hr
  filter_upwards [hr.eventually_ge_atTop (4096 : ℝ),
    hScale.eventually_ge_atTop (192 * (partnerPortWindowConstant pairs + 3/2))] with j hj hK s hdyad hR
  subst j
  obtain ⟨hs, hg⟩ := partnerPort_mesh_spacing_margin hj hR
  exact ⟨by linarith, hs, hg, roundingBudget_le_digit hj hR hK⟩

/-- The fixed six-pair layout chosen from the actual setting code. -/
structure LivePartnerLayout (S : Schedule) (s : IdleLaw.Setting) where
  radius : 4 ≤ r s.1
  spacingPositive : 0 < spacing s
  grid : spacing s ≤ partnerPortDigitScale s / 2
  resolved : roundingBudget s 6 ≤ partnerPortDigitScale s / 8
  codeBound : partnerSettingCode S s < codeBase s ^ 6

def LivePartnerLayout.layout {S : Schedule} {s : IdleLaw.Setting}
    (L : LivePartnerLayout S s) : PartnerPorts.Layout s 6 :=
  partnerPortLayout (roundedPartnerPortIntegers L.radius L.spacingPositive L.grid)
    (by decide) L.codeBound

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {w : Field x} {f : Factors x} {J : ℝ}
variable {B : QG.Canonical.BH.System w f J F}

/-- The physical widths and actual schedule coordinates choose layouts
on every active setting of a common tail of dyads. -/
theorem eventually_livePartnerLayouts (hS : mesh B.clock.s) :
    ∀ᶠ j in atTop,
      (∀ s : IdleLaw.Setting, QG.Canonical.BH.IdleLaw.activeKey B s → s.1 = j →
        Nonempty (LivePartnerLayout B.clock.s s)) ∧
      Set.InjOn (partnerSettingCode B.clock.s) {s : IdleLaw.Setting |
        QG.Canonical.BH.IdleLaw.activeKey B s ∧ s.1 = j} := by
  filter_upwards [eventually_partnerSettingCodes hS, eventually_partnerRoundingBudget 6]
    with j ⟨hcode,hinj⟩ hgrid
  refine ⟨?_,hinj⟩
  intro s hs hdyad
  have hR : r j / 3 ≤ s.2.1 := by
    rw [← hdyad]
    linarith only [hs.2.1.1, show 0 ≤ r s.1 by unfold r; positivity]
  obtain ⟨hr,hpos,hwidth,hsml⟩ := hgrid s hdyad hR
  exact ⟨⟨hr,hpos,hwidth,hsml,hcode s hs hdyad⟩⟩

/-- Ports installed with the chosen layouts inherit both physical
spectral separation laws from the common schedule. -/
theorem LivePartnerLayout.distinct {t : IdleLaw.Setting} {d : Mesh s} {d' : Mesh t}
    {μ μ' : Measure Mat3} {D : PartnerFrame.Data s μ} {D' : PartnerFrame.Data t μ'}
    (P : PartnerPorts.Data x H F d D) (P' : PartnerPorts.Data x H F d' D')
    (L : LivePartnerLayout B.clock.s s) (L' : LivePartnerLayout B.clock.s t)
    (he : P.topLine = L.layout.topLine ∧ P.layout.code = L.layout.code ∧
      P.layout.lineList = L.layout.lineList)
    (he' : P'.topLine = L'.layout.topLine ∧ P'.layout.code = L'.layout.code ∧
      P'.layout.lineList = L'.layout.lineList)
    (hne : s.1 = t.1 → partnerSettingCode B.clock.s s ≠ partnerSettingCode B.clock.s t) :
    PartnerCode.Distinct P P' where
  topBand h := by
    unfold PartnerPorts.Data.topBand
    rw [he.1,he'.1]
    exact roundedPartnerTopBands_disjoint d d' (by decide) L.codeBound L'.codeBound h
      L.radius L'.radius L.spacingPositive L'.spacingPositive L.grid L'.grid L.resolved L'.resolved
  code h := by
    rw [he.2.1,he'.2.1]
    exact hne h
  profiles h n := by
    unfold PartnerCode.packetProfiles
    simp only [he.2.2, he'.2.2]
    exact roundedPartnerProfiles_disjoint d d' (by decide) L.codeBound L'.codeBound h (hne h)
      L.radius L'.radius L.spacingPositive L'.spacingPositive L.grid L'.grid L.resolved L'.resolved n

end QG.Scalar.Microscopic
