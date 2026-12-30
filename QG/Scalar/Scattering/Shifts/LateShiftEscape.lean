import QG.Scalar.Scattering.LateTime.Waves.LateTrialRaise
import QG.Scalar.Scattering.LateTime.Waves.LateFirstVariation
import QG.Scalar.Scattering.Shifts.FastFlowEntry
import QG.Scalar.Scattering.Trees.Expansion.DatedPathEnd

/-! Eliminate the full shift, including all its higher iterates, before
expanding the insertion. The two physical dates are independent. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}

/-- The translated insertion left after removal of the hard shift. -/
def lateInsert (L : LowerClock.Data p A ϑ d B) (t : ℝ) : Op x.H :=
  delayFreeConjugate x (unitaryOp (L.insert.run 1)) t

theorem lateInsert_norm (L : LowerClock.Data p A ϑ d B) (t : ℝ) (u : x.H.E) :
    ‖lateInsert L t u‖ = ‖u‖ := by
  change ‖x.F.free (-t) (L.insert.run 1 (x.F.free t u))‖ = _
  rw [free_norm, (L.insert.run 1).norm_map, free_norm]

theorem late_shift_escape (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    {r : ℕ} {P : Set (Shell r)} {F : Set (Sector r)}
    (hr : 2 ≤ r) (hP : IsCompact P) {δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ p ∈ P, ∀ j, δ ≤ ‖p j‖) (hF : SmoothPackets c F P) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ t : ℝ, t ≠ 0 →
      ‖datedLower L t (p.trial a u) - lateInsert L t (p.trial a u)‖ ≤
        C / (a^113 * |t/c.hbar|) := by
  obtain ⟨C,hC,h⟩ := late_trial_raise p L.shifts.small.1 hp.half hr hP hδ hl hF
  refine ⟨C,hC,?_⟩
  filter_upwards [h, late_trial_miss p hr hP hδ hl] with a hR hM
  intro u hu t ht
  let U := p.trial a u
  let J := delayFreeConjugate x (unitaryOp (L.shift.run 1)) t
  have hdisp := fastFlow_displacement L.shift t U (late_shift_derivative L hp _)
  have hmiss := hM u (hF.1 u hu).1 (hF.1 u hu).2.1 L.shifts.small.1 hp.half t
  change ‖lateInsert L t (J U) - lateInsert L t U‖ ≤ _
  rw [← map_sub, lateInsert_norm]
  refine hdisp.trans ?_
  change ‖hardShiftGatedRaising L.shifts.small.1 hp.half (x.F.free t U) -
    (hardShiftGatedRaising L.shifts.small.1 hp.half).adjoint (x.F.free t U)‖ ≤ _
  rw [hmiss, sub_zero]
  exact hR u hu t ht

namespace RadialRegistration.Calibrated

variable {f : Factors x} {w : Field x} {z : Residues p f w}
    {W : RadialDelay.Windows} {start : ℝ}

/-- The measured identity reading at the two physical dates agrees with
the insertion-only pairing up to any prescribed power. -/
theorem late_shift_pair (h : Calibrated p A f W start) (M : Ends z)
    (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (hmap : x.energyMap = f.particle.symm.trans f.radial)
    {r s : ℕ} {P : Set (Shell r)} {Q : Set (Shell s)} {F : Set (Sector r)} {G : Set (Sector s)}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hard : Hard P Q)
    (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ H : ℝ, 3*((k : ℝ)+113)+1 ≤ H →
      ∀ t : Dates, a^(-H) ≤ t.length → ∀ u ∈ F, ∀ v ∈ G,
        ‖tested M none none (rescalePacket a u) (rescalePacket a v) (some t) -
          ⟪lateInsert R.low t.outgoing (p.trial a v),
           lateInsert R.low t.incoming (p.trial a u)⟫_ℂ‖ ≤ C * a^k := by
  obtain ⟨δ,hδ,hP,hQ,_⟩ := hard.2.2
  obtain ⟨K,hK,hI⟩ := late_shift_escape R.low hp hr hard.1 hδ (fun q hq => (hP q hq).1) hF
  obtain ⟨L,hL,hO⟩ := late_shift_escape R.low hp hs hard.2.1 hδ (fun q hq => (hQ q hq).1) hG
  obtain ⟨D,hD,C,hC,hwin⟩ := fastTrial_window p hard hF hG
  refine ⟨C * (K + L),by positivity,?_⟩
  have hB : 0 < c.mass * R.M.B := R.low.shifts.small.1
  filter_upwards [hI, hO, late_date_power c k 113, Ioo_mem_nhdsGT (div_pos (lt_min one_pos hB) hD)]
    with a hi ho hdate ha
  intro H hH t ht u hu v hv
  obtain ⟨N,hN,h₁,h₂,hpow⟩ := hdate H (by simpa using hH) t ht
  have hcap := (lt_div_iff₀ hD).mp ha.2
  obtain ⟨hE,hE',hU,hV⟩ := hwin a ha.1 u hu v hv
  have hle : a*D ≤ 1 := hcap.le.trans (min_le_left _ _)
  have hedge := hcap.trans_le (min_le_right _ _)
  let U := p.trial a u
  let V := p.trial a v
  let Y := datedLower R.low
  let X := lateInsert R.low
  have hin : datedEnergyColumn M none t.incoming (rescalePacket a u) = Y t.incoming U :=
    datedFlight_free M R h hmap t.incoming (rescalePacket a u) hle hedge hE
  have hout : datedEnergyColumn M none t.outgoing (rescalePacket a v) = Y t.outgoing V :=
    datedFlight_free M R h hmap t.outgoing (rescalePacket a v) hle hedge hE'
  have hN₃ : N ≤ N^3 := le_self_pow₀ hN (by decide)
  have hden : 0 < a^113 * N := mul_pos (pow_pos ha.1 _) (one_pos.trans_le hN)
  have h₃ : ‖Y t.incoming U - X t.incoming U‖ ≤ K * a^k := by
    refine (hi u hu _ t.order.1.ne).trans ?_
    rw [← hpow]
    exact div_le_div_of_nonneg_left hK hden
      (mul_le_mul_of_nonneg_left (hN₃.trans h₁) (pow_pos ha.1 _).le)
  have h₄ : ‖Y t.outgoing V - X t.outgoing V‖ ≤ L * a^k := by
    refine (ho v hv _ t.order.2.ne').trans ?_
    rw [← hpow]
    exact div_le_div_of_nonneg_left hL hden
      (mul_le_mul_of_nonneg_left (hN₃.trans h₂) (pow_pos ha.1 _).le)
  rw [tested_datedEnergyColumn, hout, hin]
  change ‖⟪Y t.outgoing V,Y t.incoming U⟫_ℂ - ⟪X t.outgoing V,X t.incoming U⟫_ℂ‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪Y t.outgoing V,X t.incoming U⟫_ℂ _).trans ?_
  rw [← inner_sub_right, ← inner_sub_left]
  have hV' : ‖Y t.outgoing V‖ ≤ C := (datedLower_norm _ _ _).trans_le hV
  have hU' : ‖X t.incoming U‖ ≤ C := (lateInsert_norm _ _ _).trans_le hU
  exact (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul hV' h₃ (norm_nonneg _) hC.le))
    ((norm_inner_le_norm _ _).trans (mul_le_mul h₄ hU' (norm_nonneg _)
      (mul_nonneg hL (pow_pos ha.1 _).le)))).trans_eq (by ring)

end RadialRegistration.Calibrated

end QG.Scalar.Scattering
