import QG.Scalar.Scattering.Trees.Expansion.DatedPath
import QG.Scalar.Scattering.DatedPackets.DatedColourDistribute
import QG.Scalar.Scattering.DatedPackets.DatedFlightApproximation

/-! The joint expansion of the shear, two colours and slot residues. -/

noncomputable section

open Filter MeasureTheory Finset
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    {n : ℕ} {j : Fin n → MarkKind}
variable {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H} {σ : Shear c} {A : CollisionData}

namespace DatedFlightColumns

/-- On the low ball, resolve the exact triangular approximant by paths.
The domain check for both generators uses the support of each piece. -/
theorem decompose (D : DatedFlightColumns z S T j) (hT : OrderedVertex S σ T)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (h : DatedRotation x S Z Γ)
    (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {r : ℝ} (P : DatedResidueMaps z j L r) t u,
      Ordered (cartesian c u) →
      (∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ i, ‖q i‖ ≤ 1/L) →
      D.comoving Γ d t u = ∑ e ∈ DatedPath.paths n d, e.column D Γ P t u := by
  have hhalf : (0 : ℝ) < 1/2 := by norm_num
  obtain ⟨_,_,hc⟩ := D.bounds hT B hF hhalf
  filter_upwards [hc, (tendsto_rpow_atTop hhalf).eventually
    ((eventually_all_finset (range (n+1))).mpr fun k _ =>
      (eventually_all_finset (range (d-k+1))).mpr fun b _ =>
        (eventually_all_finset (range (d-k-b+1))).mpr fun a _ =>
          h.distribute (n+k) b a), eventually_gt_atTop (0 : ℝ)]
    with L hbound hsum hL r P t u hu hs
  rw [DatedPath.sum, comoving]
  refine sum_congr rfl fun k hk => ?_
  let v (J : Finset (Fin n)) := (P.piece J).act u
  have hv (J) : Ordered (cartesian c (v J)) := (P.piece J).ordered _ hu
  have hb (J) := hbound k (Nat.le_of_lt_succ (mem_range.mp hk))
    t (v J) (hv J) (P.support J u hu hs)
  rw [rotated, D.sum k t hu v hv (P.partition u hu hs), datedColourSum, map_sum]
  refine sum_congr rfl fun b hb' => ?_
  rw [map_sum]
  refine sum_congr rfl fun a ha => ?_
  have he (J) : boundedEnergy x (c.hbar * (1/L^(1/2 : ℝ))) (D.C k t (v J)) := by
    rw [one_div, ← Real.rpow_neg hL.le, show -(1/2 : ℝ) = -1+1/2 by norm_num]
    exact (hb J).2.1
  rw [hsum k hk b hb' a ha _ (fun J => (hb J).1.low) he, map_sum]
  rfl

/-- Each marked cubic costs one power and each residue correction two,
on general ordered packets with the same uniformity in the date. -/
theorem path_price (D : DatedFlightColumns z S T j) (hT : OrderedVertex S σ T)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (h : DatedRotation x S Z Γ)
    {d : ℕ} (hd : n ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ (P : DatedResidueMaps z j L (L ^ (-1+ε))),
      ∀ e ∈ DatedPath.paths n d, ∀ t u, Ordered (cartesian c u) →
      (∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ i, ‖q i‖ ≤ 1/L) →
        let y := e.column D Γ P t u
        DatedDegree S n e.cubics y ∧ boundedEnergy x (c.hbar * L ^ (-1+ε)) y ∧
        ‖y‖ ≤ (L ^ (-1+ε))^e.weight * (K * normSector (cartesian c u)) := by
  obtain ⟨K,hK,hrow⟩ := D.rows hT B hF h d hε
  refine ⟨K * 2^n, by positivity, ?_⟩
  filter_upwards [hrow, eventually_gt_atTop (0 : ℝ)] with L hb hL P e he t u hu hs
  obtain ⟨hk,hd'⟩ := (DatedPath.mem hd e).mp he
  unfold DatedPath.cubics at hd'
  obtain ⟨hN,hE,hcost⟩ := hb e.shear hk e.first (by omega) e.second (by omega) t _
    ((P.piece e.slots).ordered u hu) (P.support e.slots u hu hs)
  refine ⟨hN,hE,hcost.trans ?_⟩
  rw [DatedPath.weight, pow_add _ e.cubics, DatedPath.cubics]
  have hpiece := (P.piece e.slots).bound u hu
  calc
    _ ≤ (L ^ (-1+ε))^(e.shear+e.first+e.second) *
        (K * (2^n * (L ^ (-1+ε))^(2*e.slots.card) * normSector (cartesian c u))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpiece hK) (by positivity)
    _ = _ := by ring

end DatedFlightColumns
end QG.Scalar.Scattering
