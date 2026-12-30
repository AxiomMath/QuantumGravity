import QG.Scalar.Scattering.DatedPackets.DatedRotationCut
import QG.Scalar.Scattering.DatedPackets.DatedFlightBound

/-! Combine both physical colours with the marked polynomial. The
degree counts the shear and both colours together. -/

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

/-- The comoving approximation for a fixed shear degree i. -/
def rotated (D : DatedFlightColumns z S T j) (Γ : Fin 2 → Spectrum x.H)
    (d i : ℕ) (t : ℝ) (u : Sector n) : x.H.E :=
  x.F.free (-t) (datedColourSum c Γ (d-i) (D.C i t u))

theorem rotation (D : DatedFlightColumns z S T j) (hT : OrderedVertex S σ T)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (h : DatedRotation x S Z Γ)
    {d : ℕ} (hd : n ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ i ≤ n, ∀ t u, Ordered (cartesian c u) →
      (∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ b, ‖q b‖ ≤ 1/L) →
        let y := D.rotated Γ d i t u
        boundedEnergy x (c.hbar * L ^ (-1+ε)) (D.C i t u) ∧
        boundedEnergy x (c.hbar * L ^ (-1+ε)) y ∧ finiteCount x (n+d) y ∧
        ‖x.F.free (-t) (Z (D.C i t u)) - y‖ ≤
          K * ((L ^ (-1+ε))^(d+1) * normSector (cartesian c u)) := by
  obtain ⟨η,hη,hpos,hr⟩ := datedScale_pair hε
  obtain ⟨K,hK,hb⟩ := D.bounds hT B hF hη
  refine ⟨((d : ℝ)+2)*K, by positivity, ?_⟩
  filter_upwards [hb,(tendsto_rpow_atTop hpos).eventually
    ((eventually_all_finset (range (n+1))).mpr (fun i _ => h.cut n i (d-i) hF hη)),
    eventually_ge_atTop (1 : ℝ)] with L hb' hc hL i hi t u hu hs
  have hL' := zero_lt_one.trans_le hL
  have hdi := hi.trans hd
  obtain ⟨he,hb₁,hb₂⟩ := hr L hL
  obtain ⟨hdeg,he',hn⟩ := hb' i hi t u hu hs
  rw [he] at hc
  obtain ⟨hey,hny,hy⟩ := hc i (mem_range.mpr (Nat.lt_succ_of_le hi)) _ hdeg he' t
  rw [show n+i+(d-i) = n+d by omega] at hny
  refine ⟨boundedEnergy_mono (mul_le_mul_of_nonneg_left hb₁ c.quantum.le) he',
    boundedEnergy_mono (mul_le_mul_of_nonneg_left hb₂ c.quantum.le) hey,hny,hy.trans ?_⟩
  have hR : 0 ≤ normSector (cartesian c u) := Real.sqrt_nonneg _
  let a := L ^ (-1+ε)
  have ha : 0 ≤ a := Real.rpow_nonneg hL'.le _
  have hcost : ‖D.C i t u‖ ≤ a^i * (K * normSector (cartesian c u)) :=
    hn.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb₁ i)
      (mul_nonneg hK hR))
  calc
    _ ≤ ((d : ℝ)+2) * (a^(d-i+1) * (a^i * (K * normSector (cartesian c u)))) := by
      apply mul_le_mul (by gcongr; exact Nat.sub_le _ _) _ (by positivity) (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hb₂ _) hcost (norm_nonneg _)
        (pow_nonneg ha _)
    _ = _ := by
      rw [← mul_assoc (a^(d-i+1)), ← pow_add, show d-i+1+i = d+1 by omega]
      dsimp only [a]
      ring

end DatedFlightColumns
end QG.Scalar.Scattering
