import QG.Scalar.Scattering.SoftLimits.Packets.SoftTripleAction
import QG.Scalar.Scattering.Radial.SoftPoleImage
import QG.Scalar.Scattering.SoftLimits.Packets.SoftTesting

/-! The ordered, conserving physical entry in the moving observation chart. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.RadialForms
open private softLeg softLeg_pos softDilation softDilation_apply
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation

variable {c : Constants} {x : Realized c} {a C M : ℝ} {u : Sector 2}
  {v : Sector 3} {P : Set (Shell 2)} {Q : Set (Shell 3)} {B : KernelRS 2 3}

private theorem softTriple_scaled (ha : 0 < a) {k : Shell 3}
    (h : total (firstTwo k) ∈ futureCone) (j : Spins 3) (θ : Angle) :
    ((Real.sqrt 3 * a^5 : ℝ) : ℂ) *
      softTripleSum B (rescalePacket a u) (a • softRecoilShell a k) j θ =
        softAngularSum (softScaledBlock B a) a u k j θ := by
  simp only [softTripleSum,softAngularSum,softPolePair,softScaledBlock,
    total_smul a ha.le,boostedRestPair_smul ha _ (softRecoilShell_future h a),
    rescalePacket, inv_smul_smul₀ ha.ne', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  push_cast
  field_simp

private theorem softTriple_scaled_bound (ha : 0 < a) (hC : 0 ≤ C)
    (hB : SoftAngularBound P Q C a (softScaledBlock B a)) (hu : SoftAngularInput P M u)
    {k : Shell 3} (hk : k ∈ Q) (h : total (firstTwo k) ∈ futureCone)
    (j : Spins 3) (θ : Angle) :
    ‖softTripleSum B (rescalePacket a u) (a • softRecoilShell a k) j θ‖ ≤
      Fintype.card (Spins 2) * (C*M) / (Real.sqrt 3 * a^5) := by
  have hpos : 0 < Real.sqrt 3 * a ^ 5 := by positivity
  have hb := hB.sum_le hC hu hk j θ
  rw [← softTriple_scaled ha h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le] at hb
  exact (le_div_iff₀ hpos).mpr ((mul_comm _ _).trans_le hb)

/-- All three legs of the dilated output are nonzero and the full total
is timelike, even if the new null momentum points along a hard leg. -/
theorem softTriple_massShell (ha : 0 < a) {k : Shell 3}
    (h : total (firstTwo k) ∈ futureCone) (hleg : ∀ b, k b ≠ 0) :
    massShell ![a • k 0,a • k 1,a^6 • k 2] := by
  constructor
  · rw [← softDilation_apply ha]
    exact fun i => smul_ne_zero (softLeg_pos ha i).ne' (hleg i)
  rw [← softRecoilShell_scale, total_smul a ha.le, invariantMass_smul a ha.le]
  exact mul_pos ha (invariantMass_pos_of_future _ (softRecoilShell_future h a))

private theorem softTriple_scaled_read (ha : 0 < a) (h : ∀ k ∈ Q, total (firstTwo k) ∈ futureCone)
    (hv : supported Q v) (B : KernelRS 2 3) (u : Sector 2) :
    softRead (softPacket a v) (softTripleImage B (rescalePacket a u)) / ((a^3 : ℝ) : ℂ) =
      softRead v (softAngularImage (softScaledBlock B a) a u) := by
  rw [softRead,softPacket_test ha,mul_div_right_comm,← Complex.ofReal_div,
    show Real.sqrt 3 * a ^ 8 / a ^ 3 = Real.sqrt 3 * a ^ 5 by field_simp,
    ← integral_const_mul,softRead]
  apply integral_congr_ae
  filter_upwards [hv.2] with k hk
  by_cases hm : k ∈ Q
  · rw [← softRecoilShell_scale, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm,softTripleImage,← integral_const_mul,softAngularImage]
    congr 1
    exact integral_congr_ae (ae_of_all _ (softTriple_scaled ha (h k hm) j))
  · simp [hk hm]

theorem softDilation_compact (ha : 0 < a) (hQ : IsCompact Q) :
    IsCompact ((fun k : Shell 3 => ![a • k 0,a • k 1,a^6 • k 2]) '' Q) := by
  let E (k : Shell 3) : Shell 3 := ![a • k 0,a • k 1,a^6 • k 2]
  change IsCompact (E '' Q)
  apply hQ.image
  apply continuous_pi
  intro i
  simp_rw [show E = (softDilation ha : Shell 3 → Shell 3) from
    funext fun k => (softDilation_apply ha k).symm]
  exact (continuous_apply i).const_smul (softLeg a i)

/-- For every measurable block with a bounded on-shell angular action,
the physical entry exists and its exact divided value is the ordered
Cartesian-band reading of that action. -/
theorem softAngular_entry (p : Packets x) (ha : 0 < a) (hQ : IsCompact Q)
    (h : ∀ k ∈ Q, total (firstTwo k) ∈ futureCone) (hleg : ∀ k ∈ Q, ∀ b, k b ≠ 0)
    (hB : ∀ i j, Measurable (fun z : Shell 2 × Shell 3 => B z.1 z.2 i j))
    (hC : 0 ≤ C) (hb : SoftAngularBound P Q C a (softScaledBlock B a))
    (hu : SoftAngularInput P M u) (hv : supported Q v) :
    readable p B (rescalePacket a u) (softPacket a v) ∧
    entry p B (rescalePacket a u) (softPacket a v) / ((a^3 : ℝ) : ℂ) =
      softRead v (softAngularImage (softScaledBlock B a) a u) := by
  let E (k : Shell 3) : Shell 3 := ![a • k 0,a • k 1,a^6 • k 2]
  have hE : IsCompact (E '' Q) := softDilation_compact ha hQ
  have hm : ∀ q ∈ E '' Q, massShell q := by
    rintro _ ⟨k,hk,rfl⟩
    exact softTriple_massShell ha (h k hk) (hleg k hk)
  have hui : ∀ i, Measurable (fun q => rescalePacket a u q i) := fun i =>
    measurable_const.mul ((hu.1 i).comp (measurable_const_smul _))
  obtain ⟨hi,he⟩ := softTriple_action p hE hm (supported_softPacket hv ha) hB hui
    (C := Fintype.card (Spins 2) * (C*M) / (Real.sqrt 3 * a^5)) (by
      rintro _ ⟨k,hk,rfl⟩ j θ
      unfold E
      rw [← softRecoilShell_scale]
      exact softTriple_scaled_bound ha hC hb hu hk (h k hk) j θ)
  exact ⟨hi, by rw [he,softTriple_scaled_read ha h hv]⟩

end QG.Scalar.Scattering
