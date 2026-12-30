import QG.Scalar.Scattering.DatedPackets.DatedFlightBound
import QG.Scalar.Scattering.DatedPackets.DatedRotationPair
import QG.Scalar.Scattering.DatedPackets.DatedRotationCut

/-! A single comoving coefficient with a separate degree for each colour. -/

noncomputable section

open Filter MeasureTheory Finset
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical
open private lowerClock_free_boundedEnergy from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {n : ℕ} {j : Fin n → MarkKind}
variable {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H} {σ : Shear c}

namespace DatedFlightColumns

/-- The individual shear and colour coefficient after inverse free flight. -/
def row (D : DatedFlightColumns z S T j) (Γ : Fin 2 → Spectrum x.H)
    (k b a : ℕ) (t : ℝ) (u : Sector n) : x.H.E :=
  x.F.free (-t) (datedColourPair c Γ b a (D.C k t u))

/-- The occupation degree and norm powers add across the three factors.
A single threshold and constant work for every indicated degree and date. -/
theorem rows (D : DatedFlightColumns z S T j) (hT : OrderedVertex S σ T)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (h : DatedRotation x S Z Γ)
    (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ k ≤ n, ∀ b ≤ d, ∀ a ≤ d, ∀ t u,
      Ordered (cartesian c u) →
      (∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ i, ‖q i‖ ≤ 1/L) →
        let y := D.row Γ k b a t u
        DatedDegree S n (k+b+a) y ∧
        boundedEnergy x (c.hbar * L ^ (-1+ε)) y ∧
        ‖y‖ ≤ (L ^ (-1+ε))^(k+b+a) * (K * normSector (cartesian c u)) := by
  obtain ⟨η, hη, hη', hScale⟩ := datedScale_pair hε
  obtain ⟨K, hK, hBounds⟩ := D.bounds hT B hF hη
  refine ⟨K, hK, ?_⟩
  filter_upwards [hBounds,
    (tendsto_rpow_atTop hη').eventually
      ((eventually_all_finset (range (n+1))).mpr fun k _ =>
        (eventually_all_finset (range (d+1))).mpr fun b _ =>
          (eventually_all_finset (range (d+1))).mpr fun a _ => h.pair n k b a hη),
    eventually_ge_atTop (1 : ℝ)] with L hCol hPair hL k hk b hb a ha t u hu hs
  obtain ⟨hInput, hFirst, hSecond⟩ := hScale L hL
  obtain ⟨hColDegree, hColEnergy, hColNorm⟩ := hCol k hk t u hu hs
  have hRotate := hPair k (mem_range.mpr (Nat.lt_succ_of_le hk))
    b (mem_range.mpr (Nat.lt_succ_of_le hb)) a (mem_range.mpr (Nat.lt_succ_of_le ha))
  rw [hInput] at hRotate
  obtain ⟨hDegree, hEnergy, hNorm⟩ := hRotate _ hColDegree hColEnergy
  dsimp only [row]
  refine ⟨hDegree.free hF (-t), lowerClock_free_boundedEnergy (-t)
    (boundedEnergy_mono (mul_le_mul_of_nonneg_left hSecond c.quantum.le) hEnergy), ?_⟩
  rw [free_norm]
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  let r := L ^ (-1+ε)
  have hr : 0 ≤ r := Real.rpow_nonneg hL₀ _
  have hCost : ‖D.C k t u‖ ≤ r^k * (K * normSector (cartesian c u)) :=
    hColNorm.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.rpow_nonneg hL₀ _) hFirst k)
      (mul_nonneg hK (Real.sqrt_nonneg _)))
  calc
    _ ≤ ((L ^ (1-η)) ^ (-1+η))^(b+a) * ‖D.C k t u‖ := hNorm
    _ ≤ r^(b+a) * (r^k * (K * normSector (cartesian c u))) :=
      mul_le_mul (pow_le_pow_left₀ (Real.rpow_nonneg (Real.rpow_nonneg hL₀ _) _) hSecond _)
        hCost (norm_nonneg _) (pow_nonneg hr _)
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.add_comm (b+a) k, ← Nat.add_assoc]

end DatedFlightColumns

end QG.Scalar.Scattering
