import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkFloor
import QG.Scalar.Scattering.Trees.Expansion.DatedBareEnd

/-! The hard-leg floor for each bare coefficient of an ordered annular packet. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields Recognition RadialRegistration

open private floor_scales floor_atTop from QG.Scalar.Scattering.Trees.Expansion.DatedPathFloor

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {n : ℕ} {j : Fin n → MarkKind} {σ : Shear c}
variable {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}
    {ramp : WickShellRamp} {profile : ℝ → ℝ} {clock : Fin 2 → ℕ → Op x.H}

private theorem DatedPath.annular_floor (e : DatedPath n) (he : e.shear ≤ n)
    (D : DatedFlightColumns z S T j)
    (hT : OrderedVertex S σ T) (white : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (hΓ : DatedRotation x S Z Γ)
    (hU : ∀ l, windows.DatedWindow C ramp profile S (clock l))
    (hl : ∀ l, windows.DatedLimit x S l (clock l) (Γ l))
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ {r : ℝ} (Y : DatedResidueMaps z j (a*ρ)⁻¹ r),
      ∀ t u, Ordered (cartesian c u) →
      (∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ k, ‖q k‖ ∈ Icc (a*δ) (a*ρ)) →
      let v := e.column D Γ Y t u
      datedLegFloor S (a^4) v = v := by
  obtain ⟨E,hE,hpair⟩ := hΓ.pair_floor hU hl n e.shear e.first e.second
    (ε := 1/4) (by norm_num)
  obtain ⟨_,_,hbound⟩ := D.bounds hT white hF (ε := 1/2) (by norm_num)
  have hL : Tendsto (fun a : ℝ => (a*ρ)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [mul_inv] using tendsto_inv_nhdsGT_zero.atTop_mul_const (inv_pos.mpr hρ)
  have hcap : Tendsto (fun L : ℝ => c.hbar * L ^ (-1+(1/2 : ℝ))) atTop (𝓝 0) := by
    simpa only [show (-1+1/2 : ℝ) = -(1/2 : ℝ) by norm_num,mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).const_mul c.hbar
  filter_upwards [(floor_atTop (by decide : (4:ℕ) ≠ 0)).eventually hpair,
    (floor_atTop (by decide : (3:ℕ) ≠ 0)).eventually
      (D.piece_annular_floor hT hF (ε := 1/3) (by norm_num)),
    hL.eventually hbound,hL.eventually (hcap.eventually_le_const hE),
    eventually_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)]
    with a hpair' hpiece hb hcap' ha had r Y t u hu hs
  change 0 < a at ha
  have hball : ∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ k, ‖q k‖ ≤ 1/(a*ρ)⁻¹ := by
    filter_upwards [hs] with q hq hn k
    simpa only [one_div,inv_inv] using (hq hn k).2
  obtain ⟨hd,henergy,_⟩ := hb e.shear he t _ ((Y.piece e.slots).ordered u hu)
    (Y.support e.slots u hu hball)
  have hgap : (a^3)⁻¹ ^ (-1+1/3 : ℝ) < a*δ := by
    rw [(floor_scales ha).1,pow_two]
    exact mul_lt_mul_of_pos_left had ha
  have hfix := hpiece hgap Y e.slots u hu hs t e.shear
  rw [one_div,inv_inv] at hfix
  rw [(floor_scales ha).2,one_div,inv_inv] at hpair'
  exact datedLegFloor_free hF (hpair' _ hd (boundedEnergy_mono hcap' henergy) hfix) (-t)

/-- Every bare coefficient through degree d is fixed by the dated leg floor. -/
theorem DatedFlightColumns.bare_annular_floor
    (D : ∀ j : Fin n → MarkKind, DatedFlightColumns z S T j)
    (i : EndKind n)
    (hT : OrderedVertex S σ T) (white : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (hΓ : DatedRotation x S Z Γ)
    (hU : ∀ l, windows.DatedWindow C ramp profile S (clock l))
    (hl : ∀ l, windows.DatedLimit x S l (clock l) (Γ l))
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (d : ℕ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ {r : ℝ} (Y : DatedResidueFamily z n (a*ρ)⁻¹ r),
      ∀ t u, Ordered (cartesian c u) →
      (∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ k, ‖q k‖ ∈ Icc (a*δ) (a*ρ)) →
      ∀ k ≤ d, let v := bareCoefficient D Γ Y i t u k
      datedLegFloor S (a^4) v = v := by
  let j := i.getD (fun _ => .both)
  filter_upwards [(eventually_all_finset (Finset.range (d+1))).mpr fun k _ =>
    (eventually_all_finset (DatedPath.layer n k)).mpr fun e he =>
      e.annular_floor ((DatedPath.mem_layer e).mp he).1
        (D j) hT white hF hΓ hU hl hδ hρ]
    with a ha r Y t u hu hs k hk
  have hfixed : datedLegFloor S (a^4) ((D j).coefficient Γ (Y j) t u k) =
      (D j).coefficient Γ (Y j) t u k := by
    simp only [coefficient,map_sum]
    exact Finset.sum_congr rfl fun e he =>
      ha k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) e he (Y j) t u hu hs
  cases i with
  | some j' => exact hfixed
  | none =>
    by_cases hk₀ : k = 0
    · subst k
      rw [bare_zero D Γ Y none t hF hu, ← (D j).coefficient_zero Γ (Y j) hF t hu]
      exact hfixed
    · simp only [bareCoefficient,ite_eq_right hk₀]
      exact map_zero _

end QG.Scalar.Scattering
