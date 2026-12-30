import QG.Scalar.Scattering.Shifts.SoftShiftProduct
import QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticDifference

/-! The hard pair estimate and the three surviving terms of the soft
row at the actual flight dates, on the registered lower product. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialRegistration

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {w : Field x} {z : Residues p f w} {U V : Set (Shell 2)}

private theorem softShift_pair_error {a ε : ℝ} (ha : 0 < a) {Z Y T : ℂ}
    (hz : ‖Z - Y‖ < ε/2*a^2) (hy : ‖Y / ((a^2 : ℝ) : ℂ) - T‖ < ε/2) :
    ‖Z - ((a^2 : ℝ) : ℂ)*T‖ < ε*a^2 := by
  have h : 0 < a^2 := pow_pos ha _
  have hn := Complex.ofReal_ne_zero.mpr h.ne'
  rw [← mul_div_cancel_left₀ T hn,← sub_div,norm_div,Complex.norm_real,
    Real.norm_of_nonneg h.le,div_lt_iff₀ h] at hy
  have he := add_lt_add hz hy
  rw [← add_mul,add_halves] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ Y _).trans_lt he

/-- The full ordered hard unit ball, and the soft output ball before
evaluating the two mixed insertions. No regularity of either output
packet is required beyond the supported sector conditions. -/
theorem RadialRegistration.Calibrated.soft_unmarked (h : Calibrated p A f W start)
    (he : x.energyMap = f.particle.symm.trans f.radial)
    (P : RadialProduct.Data p A f) (hp : LowerClockPrescription P.low)
    (hgain : LowerGainOrdinaryRows p A)
    (hc : ∃ C ≥ (0 : ℝ), ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ C * y * (1 + |Real.log y|))
    (m : Ends z) (hUV : Hard U V) {F} (hF : SmoothPackets c F U)
    {r R : ℝ} (hr : 0 < r)
    {a : ℕ → ℝ} {t : ℕ → Dates} (ht : fastDates a t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ F,
      (∀ y, supported V y → normSector (cartesian c y) ≤ 1 →
        hardError m none none u y (a n) (some (t n)) < ε * a n ^ 2) ∧
      ∀ v, supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
        normSector (cartesian c v) ≤ 1 →
        let X := p.trial (a n) u
        let Y := p.inject 3 (softPacket (a n) v)
        let H := datedInsertion P.low.insert (t n)
        let J := delayFreeConjugate x (hardShiftGatedRaising P.low.shifts.small.1 hp.half)
        let T := delayFreeConjugate x (hardShiftGatedRaising P.low.shifts.small.1 hp.half).adjoint
        let Z := transition m none none (rescalePacket (a n) u) (softPacket (a n) v) (some (t n))
        ‖Z / ((a n ^ 3 : ℝ) : ℂ) -
          (H X Y + (H (J (t n).incoming X) Y - H X (T (t n).outgoing Y))) /
            ((a n ^ 3 : ℝ) : ℂ)‖ < ε := by
  obtain ⟨D,hD,M,hM,hin⟩ := softShift_inputs p hUV hF hr R
  obtain ⟨δ,hδ,hprod⟩ := softShift_product m P hp h he hgain hUV hD hM (half_pos hε)
  have hpair := softQuartic_difference P.low hc hUV (softQuartic_compact p hUV hF) ht (half_pos hε)
  filter_upwards [ht.1.eventually self_mem_nhdsWithin,ht.1.eventually (hin δ hδ),
    ht.1.eventually hprod,hpair] with n hn hin' hprod' hpair' u hu
  have ha : 0 < a n := hn
  have hx := hin'.1 u hu
  constructor
  · intro y hy hy₁
    have hf := (hprod' (u := rescalePacket (a n) u) (v := rescalePacket (a n) y) hx
      (hin'.2.1 y hy hy₁) (t n)).1 rfl
    have ho := (hard_cartesian c hUV (hF.1 u hu).1 hy).2
    have hq := hpair' (hF.1 u hu).1 hy (mem_image_of_mem _ hu)
      ((inject_norm_le_normSector p ho).trans hy₁)
    exact softShift_pair_error ha hf hq
  intro v hv hv₁ X Y H J T Z
  have hs := (hprod' (u := rescalePacket (a n) u) hx (hin'.2.2 v hv hv₁) (t n)).2 rfl
  have h₃ := pow_pos ha 3
  rw [← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg h₃.le,div_lt_iff₀ h₃]
  exact hs.trans (mul_lt_mul_of_pos_right (half_lt_self hε) h₃)

end QG.Scalar.Scattering
