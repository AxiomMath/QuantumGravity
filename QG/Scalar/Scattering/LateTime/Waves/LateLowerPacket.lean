import QG.Scalar.Scattering.LateTime.Waves.LatePacketFlight
import QG.Scalar.Scattering.LateTime.Waves.LateLowerPolynomial
import QG.Scalar.Scattering.Products.FieldGroupFlight

/-! Pass from the actual marked correction to a fixed bounded
polynomial on one higher-occupation flight. The polynomial order
and all cutoffs precede the compact supports. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical RadialRegistration

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {T : Op x.H}
    {p : Packets x} {f : Factors x} {w : Field x} {z : Residues p f w} {M : Ends z}
    {A : CollisionData} {R : RadialProduct.Data p A f} {n k : ℕ}

def LateLowerPacket (M : Ends z) (S : Sectors x.H) (n N k : ℕ) (Y : Op x.H) : Prop :=
  ∃ l m : ℕ, ∀ {P : Set (Shell n)} {F : Set (Sector n)},
    IsCompact P → SmoothPackets c F P → ∀ {δ : ℝ}, 0 < δ →
    (∀ q ∈ P, ∀ i, δ ≤ ‖q i‖) →
    ∃ C ≥ (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ j : EndKind n,
      ∃ v : ℝ → x.H.E, LateSplitFlight x S n N (r^9) ((r^3)^2/32) (r^l)
          (r^(m+k)) (c.hbar*r) (C/r^m) v ∧
        ∀ t, 1 ≤ |t| * (r^(m+k))^24 →
          let U := markedEnergyCorrection M j t (rescalePacket (r^8) u)
          ‖U‖ ≤ C ∧ ‖U - x.F.free (-t) (Y (v t))‖ ≤ C*r^k

private theorem late_lower_annulus {P : Set (Shell n)} (c : Constants) (hP : IsCompact P)
    {δ : ℝ} (hδ : 0 < δ) (hl : ∀ q ∈ P, ∀ i, δ ≤ ‖q i‖) :
    ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∀ q ∈ P, ∀ i, ‖q i‖ ∈ Icc (c.hbar*d) (c.hbar*b) := by
  obtain ⟨B,hB⟩ := hP.exists_bound_of_continuousOn continuousOn_id
  refine ⟨δ/c.hbar,div_pos hδ c.quantum,(max 1 B)/c.hbar,
    div_pos (zero_lt_one.trans_le (le_max_left _ _)) c.quantum,?_⟩
  intro q hq i
  rw [mul_div_cancel₀ _ c.quantum.ne',mul_div_cancel₀ _ c.quantum.ne']
  exact ⟨hl _ hq i,(norm_le_pi_norm q i).trans ((hB q hq).trans (le_max_right _ _))⟩

set_option maxHeartbeats 1000000 in
theorem LatePacketFlight.polynomial (h : LatePacketFlight M R S n k)
    (hm : OrderedColumns S T M) (hF : x.F = S.fock c.hbar)
    (hp : LowerClockPrescription R.low) (core : FullCollisionCoreBounds p A)
    (g : GeneratorLaw p A true) (hgain : LowerGainOrdinaryRows p A)
    (hprice : LateOrdinaryRows p A) :
    ∃ N : ℕ, ∀ {b : ℝ}, 0 < b → ∀ G : LowerClockGatedOperator p A R.ϑ R.bands b,
      LateLowerPacket M S n N k (lateLowerPolynomial hp G N k) := by
  obtain ⟨N,l,m,h⟩ := h
  obtain ⟨B,hB,hBound⟩ := hm.late_sum_correction R n
  refine ⟨N,?_⟩
  intro b hb G
  obtain ⟨K,hK,hY⟩ := late_lower_polynomial hp core g hgain hprice N k hb G
  refine ⟨l,m,?_⟩
  intro P F hP hSmooth δ hδ hl
  obtain ⟨d,hd,b₀,hb₀,hann⟩ := late_lower_annulus c hP hδ hl
  obtain ⟨D,hD,hv⟩ := h hP hSmooth hd hb₀ hann
  obtain ⟨A₀,hA₀,hu⟩ := datedFlight_trial hP hSmooth hd hann
  let C := D+B*A₀+K*(D+B*A₀)
  have hDC : D ≤ C := (le_add_of_nonneg_right (by positivity : 0 ≤ B*A₀)).trans
    (le_add_of_nonneg_right (by positivity))
  refine ⟨C,hD.trans hDC,?_⟩
  filter_upwards [hv,hY,Ioc_mem_nhdsGT one_pos] with r hr hy h₁ u hU j
  obtain ⟨v,hv,he⟩ := hr u hU j
  have hr₀ := h₁.1
  refine ⟨v,hv.mono le_rfl (div_le_div_of_nonneg_right hDC (by positivity)),?_⟩
  intro t ht U
  obtain ⟨hO,hsize,_⟩ := hu (r^8) (by positivity) u hU
  have hcolumn : ‖U‖ ≤ B*A₀ := by
    have hz := hBound (Fin 0) 0 0 (fun i => Fin.elim0 i) j t _ hO 0 0
      (fun i => Fin.elim0 i)
    simp only [Finset.univ_eq_empty,Finset.sum_empty,map_zero,sub_zero,zero_mul,add_zero] at hz
    exact hz.trans (mul_le_mul_of_nonneg_left hsize hB)
  have hlow := he t ht
  let V := datedLower R.low t (x.F.free (-t) (v t))
  have hvsize : ‖v t‖ ≤ D+B*A₀ := by
    have hn : ‖V‖ = ‖v t‖ := by unfold V; rw [datedLower_norm,free_norm]
    rw [← hn]
    exact (norm_le_norm_sub_add V U).trans (add_le_add
      ((norm_sub_rev V U).trans_le (hlow.trans
        (mul_le_of_le_one_right hD (pow_le_one₀ hr₀.le h₁.2)))) hcolumn)
  have hterm := hy _ (hv.energy t) ((field_count_iff S hF).mp (hv.low t)) t
  refine ⟨hcolumn.trans ((le_add_of_nonneg_left hD).trans (le_add_of_nonneg_right
    (by positivity))),?_⟩
  calc
    _ ≤ D*r^k + K*r^k*(D+B*A₀) :=
      (norm_sub_le_norm_sub_add_norm_sub U V _).trans
        (add_le_add hlow (hterm.trans (mul_le_mul_of_nonneg_left hvsize (by positivity))))
    _ ≤ (D+B*A₀)*r^k + K*r^k*(D+B*A₀) := by gcongr; exact le_add_of_nonneg_right (by positivity)
    _ = _ := by unfold C; ring

end QG.Scalar.Scattering
