import QG.Canonical.RadialForms
import QG.Scalar.Scattering.SoftLimits.Packets.HardLift
import QG.Scalar.Scattering.SoftLimits.Packets.HardScale
import QG.ScalarModel.Waves

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical

/-- The prescribed physical generator entry on dilated hard trials equals
the corresponding zero-spectator lift. -/
theorem late_physical_graph {c : Constants} {x : Realized c} {p : Packets x}
    {A : CollisionData} (g : GeneratorLaw p A true) {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q)
    {u : Sector r} {v : Sector s} (hu : supported P u) (hv : supported Q v)
    {a : ℝ} (ha : 0 < a) :
    ∃ y, Graph x.K.operator (p.trial a u) y ∧
      ⟪p.trial a v,y⟫_ℂ = RadialForms.lifted x (RadialForms.entry p (prescribedBlock A c true r s))
        0 (p.trial a u) (p.trial a v) := by
  have hScaled := hard_dilate h ha
  have huScaled := supported_rescale hu ha
  have hvScaled := supported_rescale hv ha
  obtain ⟨y, hy, hEntry⟩ := generator_hard g hr hs hScaled huScaled hvScaled
  obtain ⟨hOrdU, hOrdV⟩ := hard_cartesian c hScaled huScaled hvScaled
  have hLift := lifted_no_spectators p (prescribedBlock A c true) hr hs hOrdU hOrdV
  simp only [ScalarModel.lifted, ite_eq_left (And.intro hr hs)] at hLift
  exact ⟨y, hy, hEntry.trans hLift.symm⟩

/-- A sufficiently late pair of dates admits a single cubic threshold
whose reciprocal converts the scale loss into the desired power. -/
theorem late_date_power (c : Constants) (d k : ℕ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ P : ℝ, 3*((d : ℝ)+k)+1 ≤ P → ∀ t : Dates,
      a^(-P) ≤ t.length → ∃ N : ℝ, 1 ≤ N ∧ N^3 ≤ |t.incoming/c.hbar| ∧
        N^3 ≤ |t.outgoing/c.hbar| ∧ ∀ C : ℝ, C / (a^k * N) = C * a^d := by
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (inv_pos.mpr c.quantum))]
    with a ha P hP t ht
  have ha₀ : 0 < a := ha.1
  have ha₁ : a ≤ 1 := ha.2.le.trans (min_le_left _ _)
  have hScale : c.hbar * a ≤ 1 := by
    have h := ha.2.le.trans (min_le_right (1 : ℝ) c.hbar⁻¹)
    rw [mul_comm]
    exact (le_div_iff₀ c.quantum).mp (by simpa only [one_div] using h)
  have hHbar : c.hbar ≤ a⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ ha₀).mpr hScale
  let N := (a^(d+k))⁻¹
  have hN : 1 ≤ N := by
    dsimp only [N]
    rw [← one_div]
    exact (le_div_iff₀ (pow_pos ha₀ _)).mpr (by
      simpa only [one_mul] using pow_le_one₀ ha₀.le ha₁)
  have hPower : (a^(3*(d+k)+1))⁻¹ ≤ a^(-P) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg ha₀.le]
    apply Real.rpow_le_rpow_of_exponent_ge ha₀ ha₁
    push_cast
    linarith only [hP]
  have hCubic : N^3 * c.hbar ≤ a^(-P) := by
    calc
      _ ≤ N^3 * a⁻¹ := mul_le_mul_of_nonneg_left hHbar (pow_nonneg (zero_le_one.trans hN) _)
      _ = (a^(3*(d+k)+1))⁻¹ := by
        dsimp only [N]
        simp only [← inv_pow]
        rw [← pow_mul, ← pow_succ, Nat.mul_comm (d+k) 3]
      _ ≤ _ := hPower
  refine ⟨N, hN, ?_, ?_, ?_⟩
  · rw [abs_of_neg (div_neg_of_neg_of_pos t.order.1 c.quantum), ← neg_div]
    exact (le_div_iff₀ c.quantum).mpr (hCubic.trans (ht.trans (min_le_left _ _)))
  · rw [abs_of_pos (div_pos t.order.2 c.quantum)]
    exact (le_div_iff₀ c.quantum).mpr (hCubic.trans (ht.trans (min_le_right _ _)))
  · intro C
    have hDenom : a^k * N = (a^d)⁻¹ := by
      dsimp only [N]
      rw [pow_add, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha₀.ne'), one_mul]
    rw [hDenom, div_inv_eq_mul]

end QG.Scalar.Scattering
