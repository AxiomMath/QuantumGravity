import QG.Scalar.Scattering.DatedPackets.DatedExpansion
import QG.Scalar.Scattering.DatedPackets.DatedFlightEnds

/-! Resolve a marked column at either date into terms indexed by total
weight, retaining the actual comoving lower product in every term. -/

noncomputable section

open Filter MeasureTheory Finset
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    {n : ℕ} {j : Fin n → MarkKind}
variable {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H} {σ : Shear c} {A : CollisionData}

variable {L r : ℝ}

open RadialRegistration

theorem datedLower_norm {ϑ : LogMass.Cutoff} {b : ActiveBands.Data} {B : ℝ}
    (Y : LowerClock.Data p A ϑ b B) (t : ℝ) (v : x.H.E) :
    ‖datedLower Y t v‖ = ‖v‖ := by
  have hn (U : Unitary x.H x.H) (u : x.H.E) :
      ‖delayFreeConjugate x (unitaryOp U) t u‖ = ‖u‖ := by
    change ‖x.F.free (-t) (U (x.F.free t u))‖ = _
    rw [free_norm, U.norm_map, free_norm]
  rw [datedLower, mul_apply_eq_comp, hn, hn]

namespace DatedFlightColumns

/-- The actual lower product acts on every surviving coefficient after
the two-colour expansion. -/
def lowerCoefficient (D : DatedFlightColumns z S T j) (Γ : Fin 2 → Spectrum x.H)
    (R : RadialProduct.Data p A f) (P : DatedResidueMaps z j L r)
    (t : ℝ) (u : Sector n) (k : ℕ) : x.H.E :=
  datedLower R.low t (D.coefficient Γ P t u k)

theorem expansion (D : DatedFlightColumns z S T j)
    (hm : OrderedColumns S T M) (hT : OrderedVertex S σ T)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (h : DatedRotation x S Z Γ)
    (R : RadialProduct.Data p A f) (ha : Assigned x f)
    {W : RadialDelay.Windows} {start : ℝ} (hcal : Calibrated p A f W start)
    {Q : Unitary x.H x.H} (hreg : f.regular = Z.trans Q)
    {d : ℕ} (hd : n ≤ d) {E : ℝ} (hE : 0 < E)
    (hfix : ∀ U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → finiteCount x (n+d) v → U v = v)
    {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ (P : DatedResidueMaps z j L (L ^ (-1+η))),
      ∀ t u, Ordered (cartesian c u) →
      (∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ i, ‖q i‖ ≤ 1/L) →
        DatedExpansion d (L ^ (-1+η)) (K * normSector (cartesian c u))
          (datedEnergyColumn M (some j) t u) (datedEnergyColumn M none t u)
          (D.lowerCoefficient Γ R P t u) := by
  let E' := min E (c.mass * R.M.B / 2)
  have hB := R.low.shifts.small.1
  have hpos : 0 < E' := lt_min hE (half_pos hB)
  have hedge : E' < c.mass * R.M.B := (min_le_right _ _).trans_lt (half_lt_self hB)
  have hsmall : Tendsto (fun L : ℝ => c.hbar * L ^ (-1+η)) atTop (𝓝 0) := by
    simpa only [show -(1-η) = -1+η by ring, mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hη')).const_mul c.hbar
  obtain ⟨K,hK,h₁⟩ := D.approximation hm hT B hF h R ha hreg hd hη
  obtain ⟨C,hC,h₂⟩ := D.truncate hT B hF h hd hη hη'
  obtain ⟨_,_,h₃⟩ := D.path_price hT B hF h hd hη
  refine ⟨K+C,by positivity,?_⟩
  filter_upwards [h₁,h₂,h₃,hsmall.eventually (ge_mem_nhds hpos),
    hsmall.eventually (ge_mem_nhds one_pos),eventually_gt_atTop (0 : ℝ)]
    with L happ htail hprice hcap hunit hL P t u hu hs
  have hbase : DatedPath.base n ∈ DatedPath.paths n d :=
    (DatedPath.mem hd _).mpr ⟨Nat.zero_le _,Nat.zero_le _⟩
  have he := (hprice P _ hbase t u hu hs).2.1
  rw [DatedPath.base_column D Γ P hF t hu] at he
  have hnone : datedEnergyColumn M none t u = datedLower R.low t (p.inject n u) :=
    datedFlight_free M R hcal ha.1 t u hunit (hcap.trans_lt hedge) he
  obtain ⟨hterm,herr⟩ := htail P t u hu hs
  have hN : 0 ≤ normSector (cartesian c u) := Real.sqrt_nonneg _
  refine ⟨?_,?_,?_⟩
  · rw [lowerCoefficient, D.coefficient_zero Γ P hF t hu, hnone]
  · intro k hk
    rw [lowerCoefficient, datedLower_norm]
    exact (hterm k hk).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) hN) (by positivity))
  · have hrot := happ E' hcap hedge
      (fun U hU v hv => hfix U hU v (boundedEnergy_mono (min_le_left _ _) hv)) t u hu hs
    simp only [lowerCoefficient, ← map_sum]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (datedLower R.low t (D.comoving Γ d t u)) _).trans ?_
    rw [← map_sub, datedLower_norm]
    exact (add_le_add hrot herr).trans_eq (by ring)

end DatedFlightColumns
end QG.Scalar.Scattering
