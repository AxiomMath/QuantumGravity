import QG.Scalar.Scattering.Trees.Expansion.DatedPathHard

/-! The dated expansion uses an upper frequency bound. In particular
it applies on the full ordered unit ball and on anisotropic packets
whose last frequency can have size a⁶. -/

noncomputable section

open Filter MeasureTheory Finset
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical RadialRegistration

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H} {σ : Shear c} {A : CollisionData}
    {W : RadialDelay.Windows} {start : ℝ} {Q : Unitary x.H x.H} {E : ℝ}
    {n m d : ℕ}

/-- The Cartesian support condition is imposed before symmetrization. -/
def DatedTest (c : Constants) (b C : ℝ) (u : Sector n) : Prop :=
  Ordered (cartesian c u) ∧ normSector (cartesian c u) ≤ C ∧
    ∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ i, ‖q i‖ ≤ b

namespace DatedFlightColumns

theorem test_expansion (D : ∀ j : Fin n → MarkKind, DatedFlightColumns z S T j)
    (hm : OrderedColumns S T M) (hT : OrderedVertex S σ T)
    (white : WhiteBasis) (hF : x.F = S.fock c.hbar) (h : DatedRotation x S Z Γ)
    (R : RadialProduct.Data p A f) (ha : Assigned x f) (hcal : Calibrated p A f W start)
    (hreg : f.regular = Z.trans Q) (hd : n ≤ d) (hE : 0 < E)
    (hfix : ∀ U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → finiteCount x (n+d) v → U v = v)
    {η C : ℝ} (hη : 0 < η) (hη' : η < 1) (hC : 0 ≤ C) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      let r := L ^ (-1+η)
      Nonempty (DatedResidueFamily z n L r) ∧
      ∀ Y : DatedResidueFamily z n L r, ∀ t u, DatedTest c (1/L) C u → ∀ i : EndKind n,
        DatedExpansion d r K (datedEnergyColumn M i t u) (datedEnergyColumn M none t u)
          (endCoefficient D Γ R M Y i t u) := by
  let _ : Fintype MarkKind :=
    Fintype.ofList [.real,.imaginary,.both] (by intro i; cases i <;> simp)
  choose K hK hbound using
    fun j => (D j).expansion hm hT white hF h R ha hcal hreg hd hE hfix hη hη'
  let total := ∑ j, K j
  have ht : 0 ≤ total := sum_nonneg (fun j _ => hK j)
  refine ⟨(1+total)*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),datedResidue_family z n hη,
    eventually_all.mpr hbound] with L hL hmaps hest
  refine ⟨hmaps,?_⟩
  intro Y t u hu i
  have hr := Real.rpow_nonneg hL (-1+η)
  obtain ⟨ho,hn,hs⟩ := hu
  cases i with
  | none =>
    apply DatedExpansion.constant d hr
    have he : ‖datedEnergyColumn M none t u‖ ≤ normSector (cartesian c u) := by
      simpa only [datedEnergyColumn, Ends.column, free_norm, x.energyMap.norm_map] using
        inject_norm_le_normSector p ho
    exact (he.trans hn).trans (le_mul_of_one_le_left hC (le_add_of_nonneg_right ht))
  | some j =>
    have hk : K j ≤ total := single_le_sum (f := K) (fun a _ => hK a) (mem_univ j)
    exact (hest j (Y j) t u ho hs).mono hr (mul_le_mul
      (hk.trans (le_add_of_nonneg_left zero_le_one)) hn (Real.sqrt_nonneg _) (by positivity))

set_option maxHeartbeats 1000000 in
/-- The whole finite-date marked difference, for arbitrary ordered
tests in the two scaled balls. The triangular sum retains the two
physical lower factors and every admissible residue representative. -/
theorem test_pair (D : ∀ i : Fin n → MarkKind, DatedFlightColumns z S T i)
    (B : ∀ j : Fin m → MarkKind, DatedFlightColumns z S T j)
    (hm : OrderedColumns S T M) (hT : OrderedVertex S σ T)
    (white : WhiteBasis) (hF : x.F = S.fock c.hbar) (h : DatedRotation x S Z Γ)
    (R : RadialProduct.Data p A f) (ha : Assigned x f) (hcal : Calibrated p A f W start)
    (hreg : f.regular = Z.trans Q) (hn : n ≤ d) (hm' : m ≤ d) (hE : 0 < E)
    (hfix : ∀ U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → finiteCount x (max n m+d) v → U v = v) :
    ∃ η ∈ Set.Ioo (0:ℝ) 1, ∀ {ρ C H ε : ℝ}, 0 < ρ → 0 ≤ C → 0 ≤ H → 0 < ε →
      ∀ᶠ a in 𝓝[>] (0:ℝ),
        let L := (a*ρ)⁻¹
        let r := L ^ (-1+η)
        Nonempty (DatedResidueFamily z n L r) ∧ Nonempty (DatedResidueFamily z m L r) ∧
        ∀ (Y : DatedResidueFamily z n L r) (Y' : DatedResidueFamily z m L r)
          (t : Dates) (u : Sector n) (v : Sector m),
          DatedTest c (a*ρ) C u → DatedTest c (a*ρ) H v → ∀ i j,
          ‖(tested M i j u v (some t) - tested M none none u v (some t)) -
            DatedExpansion.correction d (endCoefficient D Γ R M Y i t.incoming u)
              (endCoefficient B Γ R M Y' j t.outgoing v)‖ < ε * a^d := by
  obtain ⟨η,hη,hη',hsmall⟩ := datedFlight_power d
  refine ⟨η,⟨hη,hη'⟩,?_⟩
  intro ρ C H ε hρ hC hH hε
  obtain ⟨K,_,h₁⟩ := test_expansion D hm hT white hF h R ha hcal hreg hn hE
    (fun U hU x hx hx' => hfix U hU x hx (finiteCount_mono (by omega) hx')) hη hη' hC
  obtain ⟨K',_,h₂⟩ := test_expansion B hm hT white hF h R ha hcal hreg hm' hE
    (fun U hU x hx hx' => hfix U hU x hx (finiteCount_mono (by omega) hx')) hη hη' hH
  have hL : Tendsto (fun a : ℝ => (a*ρ)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [mul_inv] using tendsto_inv_nhdsGT_zero.atTop_mul_const (inv_pos.mpr hρ)
  filter_upwards [hL.eventually h₁,hL.eventually h₂,
    hsmall (((d:ℝ)+2)^2 * K * K') hρ hε,hL.eventually_ge_atTop 1] with a hU hV he hA
  have hr := Real.rpow_nonneg (zero_le_one.trans hA) (-1+η)
  have hr' : (a*ρ)⁻¹ ^ (-1+η) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith)
  refine ⟨hU.1,hV.1,?_⟩
  intro Y Y' t u v hu hv i j
  rw [tested_datedEnergyColumn,tested_datedEnergyColumn]
  have hb : 1 / (a*ρ)⁻¹ = a*ρ := by rw [one_div, inv_inv]
  rw [← hb] at hu hv
  exact ((hU.2 Y t.incoming u hu i).pair (hV.2 Y' t.outgoing v hv j) hr hr').trans_lt he

end DatedFlightColumns

end QG.Scalar.Scattering
