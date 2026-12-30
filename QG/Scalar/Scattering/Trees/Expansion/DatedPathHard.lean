import QG.Scalar.Scattering.Trees.Expansion.DatedPathEnd

/-! One expansion on a compact family, at every date and for every mark.
All choices of ordered representatives of the residue products work. -/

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

abbrev DatedResidueFamily (z : Residues p f w) (n : ℕ) (L r : ℝ) :=
  ∀ j : Fin n → MarkKind, DatedResidueMaps z j L r

theorem datedResidue_family (z : Residues p f w) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, Nonempty (DatedResidueFamily z n L (L ^ (-1+η))) := by
  let _ : Fintype MarkKind :=
    Fintype.ofList [.real,.imaginary,.both] (by intro i; cases i <;> simp)
  filter_upwards [eventually_all.mpr fun j : Fin n → MarkKind => datedResidue_maps z j hη]
    with L h
  exact ⟨fun j => Classical.choice (h j)⟩

namespace DatedFlightColumns

def endCoefficient (D : ∀ j : Fin n → MarkKind, DatedFlightColumns z S T j)
    (Γ : Fin 2 → Spectrum x.H) (R : RadialProduct.Data p A f) (M : Ends z)
    (P : DatedResidueFamily z n L r) (i : EndKind n) (t : ℝ) (u : Sector n) : ℕ → x.H.E :=
  match i with
  | some j => (D j).lowerCoefficient Γ R (P j) t u
  | none => fun k => if k = 0 then datedEnergyColumn M none t u else 0

theorem hard_expansion (D : ∀ j : Fin n → MarkKind, DatedFlightColumns z S T j)
    (hm : OrderedColumns S T M) (hT : OrderedVertex S σ T)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (h : DatedRotation x S Z Γ)
    (R : RadialProduct.Data p A f) (ha : Assigned x f)
    {W : RadialDelay.Windows} {start : ℝ} (hcal : Calibrated p A f W start)
    {Q : Unitary x.H x.H} (hreg : f.regular = Z.trans Q)
    {d : ℕ} (hd : n ≤ d) {E : ℝ} (hE : 0 < E)
    (hfix : ∀ U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → finiteCount x (n+d) v → U v = v)
    {P : Set (Shell n)} {F : Set (Sector n)}
    (hP : IsCompact P) (hF' : SmoothPackets c F P) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hp : ∀ p ∈ P, ∀ i, ‖p i‖ ∈ Set.Icc (c.hbar * δ) (c.hbar * ρ))
    {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      let L := (a*ρ)⁻¹
      let r := L ^ (-1+η)
      Nonempty (DatedResidueFamily z n L r) ∧
      ∀ Y : DatedResidueFamily z n L r, ∀ t, ∀ u ∈ F, ∀ i : EndKind n,
        let U := rescalePacket a u
        DatedExpansion d r K (datedEnergyColumn M i t U) (datedEnergyColumn M none t U)
          (endCoefficient D Γ R M Y i t U) := by
  let _ : Fintype MarkKind :=
    Fintype.ofList [.real,.imaginary,.both] (by intro i; cases i <;> simp)
  choose K hK hbound using
    fun j => (D j).expansion hm hT B hF h R ha hcal hreg hd hE hfix hη hη'
  obtain ⟨C,hC,htrial⟩ := datedFlight_trial hP hF' hδ hp
  let total := ∑ j, K j
  have ht : 0 ≤ total := sum_nonneg (fun j _ => hK j)
  refine ⟨(1+total) * C,by positivity,?_⟩
  have hL : Tendsto (fun a : ℝ => (a*ρ)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [mul_inv] using tendsto_inv_nhdsGT_zero.atTop_mul_const (inv_pos.mpr hρ)
  filter_upwards [eventually_mem_nhdsWithin,hL.eventually (datedResidue_family z n hη),
    hL.eventually (eventually_all.mpr hbound)] with a hpos hmaps hest
  change 0 < a at hpos
  refine ⟨hmaps,?_⟩
  intro Y t u hu i
  let U := rescalePacket a u
  obtain ⟨ho,hn,hs⟩ := htrial a hpos u hu
  have hr : 0 ≤ (a*ρ)⁻¹ ^ (-1+η) := by positivity
  cases i with
  | none =>
    apply DatedExpansion.constant d hr
    have he : ‖datedEnergyColumn M none t U‖ ≤ normSector (cartesian c U) := by
      simpa only [datedEnergyColumn, Ends.column, free_norm, x.energyMap.norm_map] using
        inject_norm_le_normSector p ho
    exact (he.trans hn).trans (le_mul_of_one_le_left hC (le_add_of_nonneg_right ht))
  | some j =>
    have hb := hest j (Y j) t _ ho (ae_of_all _ fun k hk i => by
      rw [one_div, inv_inv]
      exact (hs k hk i).2)
    have hk : K j ≤ total := single_le_sum (f := K) (fun a _ => hK a) (mem_univ j)
    exact hb.mono hr (mul_le_mul (hk.trans (le_add_of_nonneg_left zero_le_one))
      hn (Real.sqrt_nonneg _) (by positivity))

end DatedFlightColumns
end QG.Scalar.Scattering
