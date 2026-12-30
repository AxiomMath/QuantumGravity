import QG.Scalar.Scattering.Trees.Expansion.DatedPathHard

/-! At two independent dates, subtract the unmarked measurement exactly
and retain only positive weights up to d across both columns. -/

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

namespace DatedFlightColumns

variable {m : ℕ}

/-- Full overlap estimate before using any channel or phase cancellations.
The loss is chosen before the error tolerance and the dates. -/
theorem hard_pair (D : ∀ i : Fin n → MarkKind, DatedFlightColumns z S T i)
    (B : ∀ j : Fin m → MarkKind, DatedFlightColumns z S T j)
    (hm : OrderedColumns S T M) (hT : OrderedVertex S σ T)
    (white : WhiteBasis) (hF : x.F = S.fock c.hbar) (h : DatedRotation x S Z Γ)
    (R : RadialProduct.Data p A f) (ha : Assigned x f)
    {W : RadialDelay.Windows} {start : ℝ} (hcal : Calibrated p A f W start)
    {Q : Unitary x.H x.H} (hreg : f.regular = Z.trans Q)
    {d : ℕ} (hn : n ≤ d) (hm' : m ≤ d) {E : ℝ} (hE : 0 < E)
    (hfix : ∀ U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → finiteCount x (max n m+d) v → U v = v)
    {P : Set (Shell n)} {V : Set (Shell m)} {F : Set (Sector n)} {G : Set (Sector m)}
    (hard : Hard P V) (hF' : SmoothPackets c F P) (hG : SmoothPackets c G V)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hp : ∀ p ∈ P, ∀ i, ‖p i‖ ∈ Set.Icc (c.hbar * δ) (c.hbar * ρ))
    (hv : ∀ v ∈ V, ∀ i, ‖v i‖ ∈ Set.Icc (c.hbar * δ) (c.hbar * ρ)) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      let L := (a*ρ)⁻¹
      let r := L ^ (-1+η)
      Nonempty (DatedResidueFamily z n L r) ∧ Nonempty (DatedResidueFamily z m L r) ∧
      ∀ (Y : DatedResidueFamily z n L r) (Z' : DatedResidueFamily z m L r),
      ∀ s t, ∀ u ∈ F, ∀ v ∈ G, ∀ i j,
        let U := rescalePacket a u
        let X := rescalePacket a v
        ‖(⟪datedEnergyColumn M j t X, datedEnergyColumn M i s U⟫_ℂ -
          ⟪datedEnergyColumn M none t X, datedEnergyColumn M none s U⟫_ℂ) -
          DatedExpansion.correction d (endCoefficient D Γ R M Y i s U)
            (endCoefficient B Γ R M Z' j t X)‖ < ε * a^d := by
  obtain ⟨η,hη,hη',hsmall⟩ := datedFlight_power d
  obtain ⟨K,_,h₁⟩ := hard_expansion D hm hT white hF h R ha hcal hreg hn hE
    (fun U hU x hx hx' => hfix U hU x hx (finiteCount_mono (by omega) hx'))
    hard.1 hF' hδ hρ hp hη hη'
  obtain ⟨C,_,h₂⟩ := hard_expansion B hm hT white hF h R ha hcal hreg hm' hE
    (fun U hU x hx hx' => hfix U hU x hx (finiteCount_mono (by omega) hx'))
    hard.2.1 hG hδ hρ hv hη hη'
  refine ⟨η,⟨hη,hη'⟩,?_⟩
  intro ε hε
  have hL : Tendsto (fun a : ℝ => (a*ρ)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [mul_inv] using tendsto_inv_nhdsGT_zero.atTop_mul_const (inv_pos.mpr hρ)
  filter_upwards [h₁,h₂,hsmall (((d : ℝ)+2)^2 * K * C) hρ hε,hL.eventually_ge_atTop 1]
    with a hU hV he hA
  have hr := Real.rpow_nonneg (zero_le_one.trans hA) (-1+η)
  have hr' : (a*ρ)⁻¹ ^ (-1+η) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith)
  refine ⟨hU.1,hV.1,?_⟩
  intro Y Z' s t u hu v hv' i j
  exact ((hU.2 Y s u hu i).pair (hV.2 Z' t v hv' j) hr hr').trans_lt he

end DatedFlightColumns
end QG.Scalar.Scattering
