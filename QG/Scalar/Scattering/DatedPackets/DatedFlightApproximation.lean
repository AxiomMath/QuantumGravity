import QG.Scalar.Scattering.DatedPackets.DatedFlightRotation

/-! Apply the full polynomial through both protected cuts to the
actual marked end and both lower signed generators. -/

noncomputable section

open Filter MeasureTheory Set Finset
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    {n : ℕ} {j : Fin n → MarkKind}
variable {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H} {σ : Shear c} {A : CollisionData}

namespace DatedFlightColumns

/-- Approximation before the two lower factors. -/
def comoving (D : DatedFlightColumns z S T j) (Γ : Fin 2 → Spectrum x.H)
    (d : ℕ) (t : ℝ) (u : Sector n) : x.H.E :=
  ∑ i ∈ range (n+1), D.rotated Γ d i t u

set_option maxHeartbeats 800000 in
theorem approximation (D : DatedFlightColumns z S T j)
    (hm : OrderedColumns S T M) (hT : OrderedVertex S σ T)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (h : DatedRotation x S Z Γ)
    (R : RadialProduct.Data p A f) (ha : Assigned x f)
    {Q : Unitary x.H x.H} (hreg : f.regular = Z.trans Q)
    {d : ℕ} (hd : n ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ E, c.hbar * L ^ (-1+ε) ≤ E →
      E < c.mass * R.M.B →
      (∀ U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
        ∀ v, boundedEnergy x E v → finiteCount x (n+d) v → U v = v) →
      ∀ t u, Ordered (cartesian c u) →
      (∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ b, ‖q b‖ ≤ 1/L) →
        ‖datedEnergyColumn M (some j) t u - datedLower R.low t (D.comoving Γ d t u)‖ ≤
          K * ((L ^ (-1+ε))^(d+1) * normSector (cartesian c u)) := by
  obtain ⟨K,hK,hrot⟩ := D.rotation hT B hF h hd hε
  refine ⟨((n : ℝ)+1)*K,by positivity,?_⟩
  filter_upwards [hrot] with L hL E hE hEdge hfix t u hu hs
  let y := fun i => D.rotated Γ d i t u
  let a := fun i => x.F.energy.P (Iic E) (D.C i t u)
  have hrow (i : ℕ) (hi : i ≤ n) := hL i hi t u hu hs
  have hcut (i : ℕ) (hi : i ≤ n) : a i = D.C i t u :=
    boundedEnergy_mono hE (hrow i hi).1
  have hy (i : ℕ) (hi : i ≤ n) : boundedEnergy x E (y i) ∧ finiteCount x (n+d) (y i) :=
    ⟨boundedEnergy_mono hE (hrow i hi).2.1,(hrow i hi).2.2.1⟩
  rw [comoving, map_sum]
  refine (D.expand hm hF R ha Z Q hreg (by omega : 2*n ≤ n+d) hEdge hfix t hu y hy).trans ?_
  let b := (L ^ (-1+ε))^(d+1) * normSector (cartesian c u)
  calc
    _ ≤ ∑ _i ∈ range (n+1), K * b := by
      refine sum_le_sum fun i hi => ?_
      have hin := Nat.le_of_lt_succ (mem_range.mp hi)
      change ‖D.C i t u - a i‖ + ‖x.F.free (-t) (Z (a i)) - y i‖ ≤ _
      rw [hcut i hin, sub_self, norm_zero, zero_add]
      exact (hrow i hin).2.2.2
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one, mul_assoc]

end DatedFlightColumns
end QG.Scalar.Scattering
