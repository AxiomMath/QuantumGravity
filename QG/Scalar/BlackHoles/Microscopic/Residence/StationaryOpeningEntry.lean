import QG.Canonical.BlackHoles.ClockChart
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryOpeningMargins
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached
import QG.Scalar.BlackHoles.Records.Histories.Mesh

/-! The entry regime of the stationary walk on the exact stopped price. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Topology

namespace QG.Scalar.Microscopic

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- For each sufficiently large dyad, the exact rounded entry of every
live key is in the main range and strictly above the crossing. The
mass threshold depends only on the upper bound for the partner mesh
constant and the lower bound for the main-range fraction. -/
theorem eventually_stationaryOpeningEntry_uniform (C a : ℝ) (ha : 0 < a) :
    ∀ᶠ j in atTop, ∀ {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
        (B : QG.Canonical.BH.System w f J F), ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
    ∀ d : Mesh l.val, d.C ≤ C → a ≤ d.x₀ →
      (0 < spacing l.val ∧ 0 ≤ l.val.2.1 - QG.Canonical.BH.IdleLaw.stopped B l.val -
        d.partner - reserve l.val) ∧
      main d (QG.Canonical.BH.IdleLaw.entry d B) ∧
      threshold l.val < mass l.val (QG.Canonical.BH.IdleLaw.entry d B) ∧
      threshold l.val < d.x₀ * l.val.2.1 := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hp (p : ℝ) (h : 0 < p) := (tendsto_rpow_atTop h).comp hr
  filter_upwards [hr.eventually_ge_atTop (3 * Real.exp 256),
    (hp (3/5) (by norm_num)).eventually_ge_atTop (48 * C),
    (hp (1/10) (by norm_num)).eventually_ge_atTop (max 6 (4 / a))] with
    j hj hpartner hthreshold w f J F B l hs d hCd had
  let s := l.val
  let M := s.2.1
  let p := M - QG.Canonical.BH.IdleLaw.stopped B s - d.partner - reserve s
  change s.1 = j at hs
  have hR : 0 < r j := by unfold r; positivity
  have hm : r j / 3 ≤ M := by
    have h := l.property.2.1.1
    change 0.45 * r s.1 ≤ M at h
    rw [hs] at h
    linarith only [h, hR]
  have hmass : Real.exp 256 ≤ M := by linarith only [hj, hm]
  have hM : 0 < M := (Real.exp_pos _).trans_le hmass
  have hlog : 256 ≤ Real.log M := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hmass
  have hlog₂ : (256 : ℝ)^2 ≤ length₂ s := pow_le_pow_left₀ (by norm_num) hlog 2
  have hs₀ : 0 < spacing s := div_pos (by positivity) (mul_pos hM (by linarith))
  have hstopped : QG.Canonical.BH.IdleLaw.stopped B s ∈ Ico 0 (M / 4) :=
    l.property.2.2.2.1
  obtain ⟨_, _, _, hx, _, _, _, _, hpos, hb⟩ := d.allowed
  have hpartner_le : d.partner ≤ M / 16 := by
    change 48 * C ≤ r j ^ (3/5:ℝ) at hpartner
    have htwo : 0 ≤ r j ^ (2/5:ℝ) := Real.rpow_nonneg hR.le _
    change d.partner ≤ d.C * r s.1 ^ (2/5:ℝ) at hb
    rw [hs] at hb
    have hb' := hb.trans (mul_le_mul_of_nonneg_right hCd htwo)
    have hprod := mul_le_mul_of_nonneg_right hpartner htwo
    rw [← Real.rpow_add hR, show (3/5:ℝ) + 2/5 = 1 by norm_num, Real.rpow_one] at hprod
    linarith only [hb', hprod, hm]
  have hreserve : reserve s ≤ M / 16 := by
    have hsqrt : (16 : ℝ) ≤ Real.sqrt (Real.log M) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
      exact Real.sqrt_le_sqrt (by norm_num; exact hlog)
    exact div_le_div_of_nonneg_left hM.le (by norm_num) hsqrt
  have hreserve₀ : 0 ≤ reserve s := div_nonneg hM.le (Real.sqrt_nonneg _)
  have hM₁ : 1 ≤ M := (Real.one_le_exp (by norm_num)).trans hmass
  have hspacing : spacing s / 2 ≤ M / 16 := by
    have hden : (256 : ℝ)^2 ≤ M * length₂ s :=
      hlog₂.trans (le_mul_of_one_le_left (by linarith) hM₁)
    have hle : spacing s ≤ (2 * Real.pi) / (256 : ℝ)^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    linarith only [hle, hM₁, Real.pi_lt_four]
  have hp₀ : 0 ≤ p := by dsimp [p]; linarith only [hM, hstopped.2, hpartner_le, hreserve]
  have hround : |mass s (QG.Canonical.BH.IdleLaw.entry d B) - p| ≤ spacing s / 2 := by
    change |mass s (Driven.nearest (p / spacing s)) - p| ≤ spacing s / 2
    have h := QG.Scalar.Records.nearest (p / spacing s) (div_nonneg hp₀ hs₀.le)
    have he : mass s (Driven.nearest (p / spacing s)) - p =
        ((Driven.nearest (p / spacing s) : ℝ) - p / spacing s) * spacing s := by
      rw [sub_mul, div_mul_cancel₀ _ hs₀.ne']
      rfl
    rw [he, abs_mul, abs_of_pos hs₀]
    linarith only [mul_le_mul_of_nonneg_right h hs₀.le]
  have hhalf : 9 * M / 16 ≤ mass s (QG.Canonical.BH.IdleLaw.entry d B) := by
    have hh := (abs_le.mp hround).1
    dsimp [p] at hh
    linarith only [hh, hspacing, hstopped.2, hpartner_le, hreserve]
  have hupper : mass s (QG.Canonical.BH.IdleLaw.entry d B) ≤ 2 * M := by
    have hh := (abs_le.mp hround).2
    dsimp [p] at hh
    linarith only [hh, hspacing, hM, hstopped.1, hpos, hreserve₀]
  have htprod : threshold s * r j ^ (1/10:ℝ) = r j := by
    unfold threshold
    rw [hs, ← Real.rpow_add hR]
    norm_num
  have htpos : 0 < threshold s := by
    unfold threshold
    rw [hs]
    positivity
  change max 6 (4 / a) ≤ r j ^ (1/10:ℝ) at hthreshold
  have ht : threshold s < mass s (QG.Canonical.BH.IdleLaw.entry d B) := by
    have hh := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hthreshold) htpos.le
    rw [htprod] at hh
    linarith only [hh, hm, hhalf, hR]
  have ht' : threshold s < d.x₀ * M := by
    have hh := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hthreshold) htpos.le
    rw [htprod, mul_comm (threshold s), div_mul_eq_mul_div] at hh
    have hsmall := (div_le_iff₀ ha).mp hh
    have hh' := mul_le_mul_of_nonneg_right hm ha.le
    have hlast := mul_le_mul_of_nonneg_right had hM.le
    linarith only [hsmall, hh', hlast, htpos]
  refine ⟨⟨hs₀, hp₀⟩, ⟨?_, hupper⟩, ht, ht'⟩
  exact (mul_le_mul_of_nonneg_right hx.2.le hM.le).trans (by linarith only [hhalf, hM])

/-- Entry readiness on the given field and system. -/
theorem eventually_stationaryOpeningEntry (C a : ℝ) (ha : 0 < a) :
    ∀ᶠ j in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
    ∀ d : Mesh l.val, d.C ≤ C → a ≤ d.x₀ →
      (0 < spacing l.val ∧ 0 ≤ l.val.2.1 - QG.Canonical.BH.IdleLaw.stopped B l.val -
        d.partner - reserve l.val) ∧
      main d (QG.Canonical.BH.IdleLaw.entry d B) ∧
      threshold l.val < mass l.val (QG.Canonical.BH.IdleLaw.entry d B) ∧
      threshold l.val < d.x₀ * l.val.2.1 :=
  (eventually_stationaryOpeningEntry_uniform (x := x) C a ha).mono fun _ h => h B

section Entry

open QG.ScalarModel.Null QG.Canonical MeasureTheory
open QG.Canonical.BH.IdleLaw (entry stopped)
open scoped Classical

variable {s : IdleLaw.Setting} {d : Mesh s} (B)

/-- The price of the actual rounded entry differs from the supplied
nonnegative price by at most half a grid spacing. -/
theorem stationaryEntry_rounding (hs : 0 < spacing s)
    (hp : 0 ≤ s.2.1 - stopped B s - d.partner - reserve s) :
    |IdleLaw.mass s (entry d B) - (s.2.1 - stopped B s - d.partner - reserve s)| ≤ spacing s/2 := by
  let p := s.2.1 - stopped B s - d.partner - reserve s
  have hround := QG.Scalar.Records.nearest (p/spacing s) (div_nonneg hp hs.le)
  have he : IdleLaw.mass s (entry d B) - p =
      ((Driven.nearest (p/spacing s) : ℝ) - p/spacing s) * spacing s := by
    rw [sub_mul, div_mul_cancel₀ _ hs.ne']
    rfl
  change |IdleLaw.mass s (entry d B) - p| ≤ spacing s/2
  rw [he, abs_mul, abs_of_pos hs]
  simpa only [one_div, one_mul, div_eq_mul_inv, mul_comm] using
    mul_le_mul_of_nonneg_right hround hs.le

/-- Apply descent and fallback exclusion at the actual rounded entry
of the literal stationary gate. The entry bracket is explicit. -/
theorem stationaryEntry_reached (G : StationaryContactData d) (D : Allocation d)
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hentry : IdleLaw.mass s (entry d B) ∈ Icc (d.x₀ * s.2.1) (2 * s.2.1))
    {m : ℕ} (hm : PartnerCode.Reached (stationaryGates G D F) (entry d B) m) :
    m ≤ entry d B ∧ m ∈ stationaryUsed d :=
  stationaryReached_used G.spacing_pos G.total_pos.le hsep (Or.inr (Or.inl hentry)) hm

variable {μ : Measure Mat3} {frame : PartnerFrame.Data s μ}

/-- Assemble the finite `PartnerCode.Valid` clauses on the canonical
stationary gate at the actual entry. Used-set containment and the
physical packet-profile theorem are supplied by the transport. -/
theorem stationaryEntry_partnerCode (G : StationaryContactData d) (D : Allocation d)
    {Y : Walk x B.H (stationaryGates G D F)} {P : PartnerPorts.Data x B.H F d frame}
    (W : PartnerWalk.Data Y P) (hL : 0 < length₂ s)
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hentry : IdleLaw.mass s (entry d B) ∈ Icc (d.x₀ * s.2.1) (2 * s.2.1))
    (hentryHigh : threshold s < IdleLaw.mass s (entry d B))
    (hmargin : StationaryPortMargins d)
    (hpartner : PartnerCode.cutoff s < PartnerPorts.bandScale s/P.C)
    (hused : stationaryUsed d ⊆ W.used)
    (hpacket : ∀ slot j n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (P.packet slot j) k σ ≠ 0 →
      (∀ l, σ l = sc) ∧
        PartnerCode.Profile d (P.layout.lineList j.2) (fun l => frequency c (k l))) :
    PartnerCode.Valid W (entry d B) := by
  refine ⟨hentryHigh, ?_, ?_, stationaryPartnerBands_above_cutoff P hpartner, hpacket⟩
  · intro m hm
    exact hused (stationaryEntry_reached B G D hsep hentry hm).2
  · intro m hm ν h i hi
    exact stationaryUsed_ordinary_ports P G.total_pos hL hmargin hpartner
      (stationaryEntry_reached B G D hsep hentry hm).2 h hi

end Entry

end QG.Scalar.Microscopic
