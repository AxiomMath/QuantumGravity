import QG.Scalar.Scattering.LateTime.Waves.LateInsertTaylor

/-! The two-date identity reading on a common shrinking gate. The dates
are independent and have no upper bound. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering.RadialRegistration.Calibrated
open ScalarModel Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {w : Field x} {z : Residues p f w}
    {W : RadialDelay.Windows} {start : ℝ}

/-- For the measured hard pairing, it suffices to evaluate two finite
polynomials of bounded angular compressions. Any sufficiently large fixed
multiple of the energy scale works at both ends. The waiting exponent
only depends on the requested absolute accuracy. -/
theorem late_taylor_pair (h : Calibrated p A f W start) (M : Ends z)
    (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (hmap : x.energyMap = f.particle.symm.trans f.radial)
    (hgain : LowerGainOrdinaryRows p A) (hprice : LateOrdinaryRows p A)
    {r s : ℕ} {P : Set (Shell r)} {Q : Set (Shell s)} {F : Set (Sector r)} {G : Set (Sector s)}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hard : Hard P Q)
    (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q) (k : ℕ) :
    ∃ ρ₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ρ ≥ ρ₀, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      let Gate := LowerClockGatedOperator p A R.ϑ R.bands (a*ρ)
      Nonempty Gate ∧ ∀ T : Gate, ∀ H : ℝ, 3*((k : ℝ)+113)+1 ≤ H →
        ∀ t : Dates, a^(-H) ≤ t.length → ∀ u ∈ F, ∀ v ∈ G,
        ‖tested M none none (rescalePacket a u) (rescalePacket a v) (some t) -
          ⟪lateTaylor T (r+s) k t.outgoing (p.trial a v),
           lateTaylor T (r+s) k t.incoming (p.trial a u)⟫_ℂ‖ ≤ C * a^k := by
  obtain ⟨J,hJ,hshift⟩ := h.late_shift_pair M R hp hmap hr hs hard hF hG k
  obtain ⟨D,hD,C,hC,hwin⟩ := fastTrial_window p hard hF hG
  obtain ⟨Y,hY,happrox⟩ := late_insert_taylor R.low hp h.core h.generator hgain hprice (r+s) k
  obtain ⟨E,hE,hgate⟩ := exists_lowerClockGatedOperator p A R.ϑ R.bands
    h.core.ratio_eq h.core.mark_radius hp.rows
  let ρ₀ := 2 * (Real.exp 1)^k * D
  have hρ₀ : 0 < ρ₀ := by dsimp only [ρ₀]; positivity
  let K := Y * D^k * C
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨ρ₀,hρ₀,J + C*K + K*(C+K),by positivity,?_⟩
  intro ρ hlo
  have hρ := hρ₀.trans_le hlo
  filter_upwards [hshift,eventually_nhdsGT_zero_mul_left hD happrox,
    Ioo_mem_nhdsGT (div_pos hE hρ), Ioo_mem_nhdsGT one_pos] with a hj hy he ha
  intro Gate
  have hb : (Real.exp 1)^k * (D*a) < a*ρ := by
    have hz : 0 < (Real.exp 1)^k * (D*a) := by positivity [ha.1]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hlo ha.1.le)
    unfold ρ₀
    linarith only [hz]
  refine ⟨hgate (a*ρ) ⟨mul_pos ha.1 hρ,((lt_div_iff₀ hρ).mp he.2).le⟩,?_⟩
  intro T H hH t ht u hu v hv
  let U := p.trial a u
  let V := p.trial a v
  let X := lateInsert R.low
  let Y₀ := lateTaylor T (r+s) k
  have hcolumn (w : x.H.E) (hw : boundedEnergy x (a*D) w) (hn : finiteCount x (r+s) w)
      (hm : ‖w‖ ≤ C) (q : ℝ) : ‖X q w - Y₀ q w‖ ≤ K * a^k := by
    rw [mul_comm a D] at hw
    refine (hy hb T w hw hn q).trans ?_
    exact (mul_le_mul_of_nonneg_left hm (by positivity [ha.1] : 0 ≤ Y*(D*a)^k)).trans_eq
      (by rw [mul_pow]; unfold K; ring)
  obtain ⟨hU,hV,hu',hv'⟩ := hwin a ha.1 u hu v hv
  have hin := hcolumn U hU (finiteCount_mono (Nat.le_add_right r s)
    (inject_finiteCount p (ordered_rescale c a ha.1 u (hF.1 u hu).2.1))) hu' t.incoming
  have hout := hcolumn V hV (finiteCount_mono (Nat.le_add_left s r)
    (inject_finiteCount p (ordered_rescale c a ha.1 v (hG.1 v hv).2.1))) hv' t.outgoing
  have hX : ‖X t.outgoing V‖ ≤ C := (lateInsert_norm _ _ _).trans_le hv'
  have hY' : ‖Y₀ t.incoming U‖ ≤ C+K := by
    have hsub := norm_sub_norm_le (Y₀ t.incoming U) (X t.incoming U)
    rw [norm_sub_rev,show ‖X t.incoming U‖ = ‖U‖ from lateInsert_norm _ _ _] at hsub
    have hle := hin.trans (mul_le_of_le_one_right hK (pow_le_one₀ ha.1.le ha.2.le))
    change ‖U‖ ≤ C at hu'
    linarith only [hsub,hle,hu']
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ⟪X t.outgoing V,X t.incoming U⟫_ℂ _).trans ?_
  refine (add_le_add (hj H hH t ht u hu v hv) (norm_sub_le_norm_sub_add_norm_sub _
    ⟪X t.outgoing V,Y₀ t.incoming U⟫_ℂ _)).trans ?_
  rw [← inner_sub_right,← inner_sub_left]
  exact (add_le_add le_rfl (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul hX hin (norm_nonneg _) hC.le))
    ((norm_inner_le_norm _ _).trans (mul_le_mul hout hY' (norm_nonneg _)
      (mul_nonneg hK (pow_nonneg ha.1.le _)))))).trans_eq (by ring)

end QG.Scalar.Scattering.RadialRegistration.Calibrated
