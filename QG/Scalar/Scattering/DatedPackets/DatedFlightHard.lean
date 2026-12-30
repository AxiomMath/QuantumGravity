import QG.Scalar.Scattering.DatedPackets.DatedFlightApproximation
import QG.Scalar.Scattering.DatedPackets.DatedFlightTrial

/-! Uniform small error at the physical hard scale, before choosing the dates. -/

noncomputable section

open Filter MeasureTheory Set Finset
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    {n : ℕ} {j : Fin n → MarkKind}
variable {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H} {σ : Shear c} {A : CollisionData}

/-- A loss shared by the d+1 insertions still leaves half a power
after division by the target scale. -/
theorem datedFlight_power (d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ (K : ℝ) {r ε : ℝ}, 0 < r → 0 < ε →
      ∀ᶠ a in 𝓝[>] (0 : ℝ), K * (((a*r)⁻¹ ^ (-1+η))^(d+1)) < ε * a^d := by
  let η := (1/2 : ℝ) / ((d : ℝ)+1)
  have h₀ : 0 < (d : ℝ)+1 := by positivity
  refine ⟨η, by unfold η; positivity, (div_lt_iff₀ h₀).mpr (by linarith), ?_⟩
  intro K r ε hr hε
  have hL : Tendsto (fun a : ℝ => (a*r)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [mul_inv] using tendsto_inv_nhdsGT_zero.atTop_mul_const (inv_pos.mpr hr)
  have he : (-1+η) * ((d+1 : ℕ) : ℝ) = -(1/2 : ℝ) + -(d : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, div_mul_cancel₀ _ h₀.ne']
    ring
  have hh : Tendsto (fun a : ℝ => (K*r^d)*((a*r)⁻¹ ^ (-(1/2 : ℝ)))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/2 by norm_num)).comp hL).const_mul (K*r^d)
  filter_upwards [eventually_mem_nhdsWithin, hh.eventually (gt_mem_nhds hε)] with a ha h
  change 0 < a at ha
  have hx := inv_pos.mpr (mul_pos ha hr)
  rw [← Real.rpow_mul_natCast hx.le, he, Real.rpow_add hx, Real.rpow_neg hx.le (d : ℝ),
    Real.rpow_natCast, ← inv_pow, inv_inv, mul_pow]
  convert mul_lt_mul_of_pos_right h (pow_pos ha d) using 1
  ring

namespace DatedFlightColumns

/-- Both protected cuts and the two chronological colour remainders
are handled uniformly in the packet and the real date. -/
theorem hard (D : DatedFlightColumns z S T j)
    (hm : OrderedColumns S T M) (hT : OrderedVertex S σ T)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (h : DatedRotation x S Z Γ)
    (R : RadialProduct.Data p A f) (ha : Assigned x f)
    {Q : Unitary x.H x.H} (hreg : f.regular = Z.trans Q)
    {d : ℕ} (hd : n ≤ d) {E : ℝ} (hE : 0 < E) (hEdge : E < c.mass * R.M.B)
    (hfix : ∀ U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → finiteCount x (n+d) v → U v = v)
    {P : Set (Shell n)} {F : Set (Sector n)}
    (hP : IsCompact P) (hF' : SmoothPackets c F P) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hp : ∀ p ∈ P, ∀ i, ‖p i‖ ∈ Icc (c.hbar * δ) (c.hbar * r))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ t, ∀ u ∈ F,
      ‖datedEnergyColumn M (some j) t (rescalePacket a u) -
        datedLower R.low t (D.comoving Γ d t (rescalePacket a u))‖ < ε * a^d := by
  obtain ⟨η,hη,hη',hsmall⟩ := datedFlight_power d
  obtain ⟨K,hK,happ⟩ := D.approximation hm hT B hF h R ha hreg hd hη
  obtain ⟨C,_,hu⟩ := datedFlight_trial hP hF' hδ hp
  have hL : Tendsto (fun a : ℝ => (a*r)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [mul_inv] using tendsto_inv_nhdsGT_zero.atTop_mul_const (inv_pos.mpr hr)
  have he : Tendsto (fun L : ℝ => c.hbar * L ^ (-1+η)) atTop (𝓝 0) := by
    simpa only [show -(1-η) = -1+η by ring, mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hη')).const_mul c.hbar
  filter_upwards [eventually_mem_nhdsWithin, hL.eventually happ,
    hL.eventually (he.eventually (gt_mem_nhds hE)),hsmall (K*C) hr hε] with a hpos hL' hcap hcost
  intro t u hmem
  change 0 < a at hpos
  obtain ⟨ho,hn,hs⟩ := hu a hpos u hmem
  have hb := hL' E hcap.le hEdge hfix t _ ho (ae_of_all _ fun k hk i => by
    rw [one_div, inv_inv]
    exact (hs k hk i).2)
  refine lt_of_le_of_lt (hb.trans ?_) hcost
  rw [mul_right_comm K C, ← mul_assoc K]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

end DatedFlightColumns
end QG.Scalar.Scattering
