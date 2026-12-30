import QG.Scalar.Scattering.Clustering.DatedFirstColumn
import QG.Scalar.Scattering.DatedPackets.DatedOrders
import QG.Scalar.Scattering.LowerClock.LowerClockGate

/-! The Bose normalization, the two slot orders and the times in the
first column. There is one spectator on both sides of the comparison. -/

noncomputable section

open Filter MeasureTheory Finset
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T B : Op x.H}
    {n : ℕ} {j : Fin n → MarkKind} {Γ : Fin 2 → Spectrum x.H}
    {cut : ShearCut} {D : RareGapCut} {b : ℕ} {E r R L M ρ : ℝ}

open private wave_sum from QG.Scalar.Scattering.LowerClock.LowerClockGate

/-- Inverse input factorial, split multiplicity and output symmetrization. -/
def datedBoseFactor (n m : ℕ) : ℂ :=
  (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) * (Real.sqrt ((m+1).choose m : ℝ) : ℂ) /
    ((m+1).factorial : ℂ)

/-- One spectator survives the inverse free flight. -/
def datedSlot (τ : ℝ) {m : ℕ} (A : Sector m) (g : Amp) : Sector (m+1) :=
  addSlot (fun k s => cis (τ * ∑ i, ‖k i‖) * A k s : Sector m) (oneBody g)

private theorem datedFirst_sum (p : Packets x) (hF : x.F = S.fock c.hbar)
    (hL : 0 < L) (n m : ℕ) (t : ℝ) {ι : Type} [Fintype ι]
    (v : ι → x.H.E) (g : ι → Amp) (hg : ∀ i, Amplitude (g i)) (A : ι → Sector m)
    (hA : ∀ i, x.F.wave m ((L : ℂ) • (S.scaling L).symm (v i)) =ᵐ[volume] A i) :
    let d := (Real.sqrt (n.factorial : ℝ))⁻¹
    let f := fun i => (orderedSplit S m 1).adjoint
      (orderedPure (v i) (p.single (freeFlight t (dilate L (g i)))))
    ∀ᵐ k ∂volume, ∀ s,
      x.F.wave (m+1) ((L : ℂ) • (S.scaling L).symm (x.F.free (-t) ((d : ℂ) • ∑ i, f i))) k s =
        ∑ i, ∑ π : Equiv.Perm (Fin (m+1)), datedBoseFactor n m *
          datedSlot (L⁻¹*t) (A i) (g i) (k ∘ π) (s ∘ π) := by
  intro d f
  let u := fun i => (L : ℂ) • (S.scaling L).symm (x.F.free (-t) (f i))
  have he : (L : ℂ) • (S.scaling L).symm (x.F.free (-t) ((d : ℂ) • ∑ i, f i)) =
      (d : ℂ) • ∑ i, u i := by
    rw [map_smul, map_smul, smul_comm, map_sum, map_sum, smul_sum]
  have hw : x.F.wave (m+1) ((d : ℂ) • ∑ i, u i) =ᵐ[volume]
      (d : ℂ) • ∑ i, x.F.wave (m+1) (u i) := by
    refine EventuallyEq.trans ?_ ((wave_sum x univ u (m+1)).const_smul (d : ℂ))
    rw [hF]
    exact S.wave_smul _ _ _
  have hi (i : ι) := datedComoving_wave p hF hL t m (v i) (hg i) (hA i)
  rw [he]
  filter_upwards [hw, ae_all_iff.mpr hi] with k hk hki s
  rw [hk, Pi.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi' : x.F.wave (m+1) (u i) k = Real.sqrt ((m+1).choose m : ℝ) •
      symmetrize (datedSlot (L⁻¹*t) (A i) (g i)) k := hki i
  rw [hi', Pi.smul_apply, Complex.real_smul, symmetrize, ← mul_sum]
  dsimp only [d, datedBoseFactor]
  ring

private theorem datedActive_packet (h : DatedActive p S T B cut D E r R L)
    (hn : n ≤ 3) (g : Fin n → Amp) (hg : ∀ i, Amplitude (g i))
    (hb : ∀ i, inBand r R (g i)) :
    boundedEnergy x E (p.inject n (invariant c (productLabel fun i => dilate L (g i)))) :=
  boundedEnergy_mono (h.energy n hn) (datedGap_product_band p
    (fun i => dilate_valid h.pos (hg i)) (a := fun _ => r/L)
    (fun i => datedBand_dilation h.pos (hb i)))

end QG.Scalar.Scattering
