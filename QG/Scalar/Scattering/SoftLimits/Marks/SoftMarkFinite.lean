import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkFloor
import QG.Scalar.Scattering.Trees.Expansion.FastTreeFinite

/-! Finite colour prefixes for cubic ends on ordered annular packets. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition QG.Scalar.Integration.RegisteredSplitting

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {A : Shear c}
    {n : ℕ} {j : Fin n → MarkKind}
variable {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {clock : Fin 2 → ℕ → Op x.H}

private theorem DatedPath.annular_prefix (e : DatedPath n) (he : e.shear ≤ n) {K : ℕ}
    (hk : n + e.cubics ≤ K)
    (D : DatedFlightColumns z S T j) (hT : OrderedVertex S A T) (white : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hs : Scheduled W j₀ windows)
    (hΓ : DatedRotation x S Z Γ)
    (hU : ∀ i, windows.DatedWindow C (ramp c) (profile c) S (clock i))
    (hl : ∀ i, windows.DatedLimit x S i (clock i) (Γ i))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ M : ℕ in atTop, ∀ {r : ℝ}
      (Y : DatedResidueMaps z j (a*ρ)⁻¹ r), ∀ t u, Ordered (cartesian c u) →
      (∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ i, ‖q i‖ ∈ Icc δ (a*ρ)) →
      e.column D Γ Y t u =
        e.finiteColumn D K (fastTreePrefix windows S clock M) t ((Y.piece e.slots).act u) := by
  obtain ⟨E,hE,heq⟩ := fastTreeColour_pair p hs hF hU hl hΓ.step (n+e.shear) e.first
    e.second K (by unfold DatedPath.cubics at hk; omega)
  obtain ⟨_,_,hbound⟩ := D.bounds hT white hF (ε := 1/2) (by norm_num)
  have hscale : Tendsto (fun a : ℝ => (a*ρ)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [mul_inv] using tendsto_inv_nhdsGT_zero.atTop_mul_const (inv_pos.mpr hρ)
  have hdecay : Tendsto (fun L : ℝ => L ^ (-1+(1/2 : ℝ))) atTop (𝓝 0) := by
    rw [show (-1+1/2 : ℝ) = -(1/2 : ℝ) by norm_num]
    exact tendsto_rpow_neg_atTop (by norm_num)
  have hcap : Tendsto (fun L : ℝ => c.hbar * L ^ (-1+(1/2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdecay.const_mul c.hbar
  filter_upwards [hscale.eventually hbound,hscale.eventually (hcap.eventually_le_const hE)]
    with a hb hcap'
  intro δ hδ
  obtain ⟨L,hL,hgap,hpiece⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((hdecay.eventually_lt_const hδ).and
      (D.piece_annular_floor hT hF (ε := 1/2) (by norm_num)))).exists
  filter_upwards [heq (1/L) (one_div_pos.mpr (zero_lt_one.trans_le hL))]
    with M hM r Y t u hu hann
  have hball : ∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ i, ‖q i‖ ≤ 1/(a*ρ)⁻¹ := by
    filter_upwards [hann] with q hq hn i
    simpa only [one_div,inv_inv] using (hq hn i).2
  obtain ⟨hd,henergy,_⟩ := hb e.shear he t _ ((Y.piece e.slots).ordered u hu)
    (Y.support e.slots u hu hball)
  have hfix := hpiece hgap Y e.slots u hu hann t e.shear
  exact congrArg (x.F.free (-t)) (hM _ hd.low (boundedEnergy_mono hcap' henergy) hfix)

namespace DatedFlightColumns

/-- For a given positive inner radius, a common finite prefix gives every cubic
coefficient through degree d on the ordered annulus. -/
theorem cubicEnd_annular {d K : ℕ} (hk : n+d ≤ K)
    (D : ∀ j : Fin n → MarkKind, DatedFlightColumns z S T j) (i : EndKind n)
    (hT : OrderedVertex S A T) (white : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hs : Scheduled W j₀ windows)
    (hΓ : DatedRotation x S Z Γ)
    (hU : ∀ i, windows.DatedWindow C (ramp c) (profile c) S (clock i))
    (hl : ∀ i, windows.DatedLimit x S i (clock i) (Γ i))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ M : ℕ in atTop, ∀ {r : ℝ}
      (Y : DatedResidueFamily z n (a*ρ)⁻¹ r), ∀ t u, Ordered (cartesian c u) →
      (∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ i, ‖q i‖ ∈ Icc δ (a*ρ)) →
      ∀ k ≤ d, cubicEnd D Γ Y i t u k =
        finiteEnd D K (fastTreePrefix windows S clock M) Y i t u k := by
  cases i with
  | none =>
    exact Eventually.of_forall fun _ _ _ => Eventually.of_forall fun _ _ _ _ _ _ _ _ _ => rfl
  | some l =>
    let I := (Finset.range (d+1)).sigma (DatedPath.layer n)
    have hall := (eventually_all_finset I).mpr fun ek hek => by
      obtain ⟨hk',he⟩ := Finset.mem_sigma.mp hek
      obtain ⟨h₁,h₂⟩ := (DatedPath.mem_layer ek.2).mp he
      have hb : n + ek.2.cubics ≤ K := by
        unfold DatedPath.weight at h₂
        have := Finset.mem_range.mp hk'
        omega
      exact ek.2.annular_prefix h₁ hb (D l) hT white hF hs hΓ hU hl hρ
    filter_upwards [hall] with a ha
    intro δ hδ
    filter_upwards [(eventually_all_finset I).mpr fun e he => ha e he δ hδ]
      with M hM r Y t u hu hann k hkd
    simp only [cubicEnd,cubic,finiteEnd]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨hem,hslot⟩ := Finset.mem_filter.mp he
    have heI : (⟨k,e⟩ : Σ _ : ℕ, DatedPath n) ∈ I :=
      Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkd),hem⟩
    exact (hM _ heI (Y l) t u hu hann).trans (by dsimp only; rw [hslot]; rfl)

end DatedFlightColumns

end QG.Scalar.Scattering
