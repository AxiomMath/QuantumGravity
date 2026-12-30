import QG.Scalar.Scattering.DatedPackets.DatedShearFloor
import QG.Scalar.Scattering.DatedPackets.DatedColourPairFloor
import QG.Scalar.Scattering.Trees.Expansion.DatedPathLayer
import QG.Scalar.Scattering.DatedPackets.DatedFlightTrial
import QG.Scalar.Fields.Returns.Closing.RareReturnColumn

/-! Every hard path at fixed weight misses the closed ball of radius
a⁴. Use a³ as the intermediate radius between the shear and both
colours. All tests are uniform in the flight date. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {A : Shear c}
    {n : ℕ} {j : Fin n → MarkKind}
variable {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}
    {ramp : WickShellRamp} {profile : ℝ → ℝ} {clock : Fin 2 → ℕ → Op x.H}

open private free_wave from QG.Scalar.Fields.Returns.Closing.RareReturnColumn

theorem datedLegFloor_free (hF : x.F = S.fock c.hbar) {r : ℝ} {u : x.H.E}
    (hu : datedLegFloor S r u = u) (t : ℝ) :
    datedLegFloor S r (x.F.free t u) = x.F.free t u := by
  rw [hF]
  apply datedLegFloor_iff.mpr
  intro m
  filter_upwards [free_wave S c.hbar t m u,datedLegFloor_iff.mp hu m] with k hk h hn
  exact h (fun hz => hn (by rw [hk,hz,smul_zero]))

private theorem floor_scales {a : ℝ} (ha : 0 < a) :
    (a^3)⁻¹ ^ (-1+1/3 : ℝ) = a^2 ∧ (a^4)⁻¹ ^ (-1+1/4 : ℝ) = a^3 := by
  constructor <;> rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast_mul ha.le] <;> norm_num

private theorem floor_atTop {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun a : ℝ => (a^n)⁻¹) (𝓝[>] 0) atTop := by
  simp only [← inv_pow]
  exact (tendsto_pow_atTop hn).comp tendsto_inv_nhdsGT_zero

theorem DatedPath.hard_floor (e : DatedPath n) (he : e.shear ≤ n)
    (D : DatedFlightColumns z S T j)
    (hT : OrderedVertex S A T) (white : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (hΓ : DatedRotation x S Z Γ)
    (hU : ∀ i, windows.DatedWindow C ramp profile S (clock i))
    (hl : ∀ i, windows.DatedLimit x S i (clock i) (Γ i))
    {P : Set (Shell n)} {F : Set (Sector n)} (hP : IsCompact P)
    (hF' : SmoothPackets c F P) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hp : ∀ q ∈ P, ∀ i, ‖q i‖ ∈ Icc (c.hbar*δ) (c.hbar*ρ))
    (tensor : Bool) (ht : ∀ u ∈ F, ∀ q s, u q s ≠ 0 →
      ∀ i, if tensor then s i ≠ sc else s i = sc) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ {r : ℝ} (Y : DatedResidueMaps z j (a*ρ)⁻¹ r),
      ∀ t, ∀ u ∈ F,
      let v := e.column D Γ Y t (rescalePacket a u)
      datedLegFloor S (a^4) v = v := by
  obtain ⟨E,hE,hpair⟩ := hΓ.pair_floor hU hl n e.shear e.first e.second
    (ε := 1/4) (by norm_num)
  obtain ⟨_,_,hbound⟩ := D.bounds hT white hF (ε := 1/2) (by norm_num)
  obtain ⟨_,_,htrial⟩ := datedFlight_trial hP hF' hδ hp
  have hL : Tendsto (fun a : ℝ => (a*ρ)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [mul_inv] using tendsto_inv_nhdsGT_zero.atTop_mul_const (inv_pos.mpr hρ)
  have hcap : Tendsto (fun L : ℝ => c.hbar * L ^ (-1+(1/2 : ℝ))) atTop (𝓝 0) := by
    simpa only [show (-1+1/2 : ℝ) = -(1/2 : ℝ) by norm_num,mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).const_mul c.hbar
  filter_upwards [(floor_atTop (by decide : (4:ℕ) ≠ 0)).eventually hpair,
    (floor_atTop (by decide : (3:ℕ) ≠ 0)).eventually
      (D.piece_floor hT hF (ε := 1/3) (by norm_num)),
    hL.eventually hbound,hL.eventually (hcap.eventually_le_const hE),
    eventually_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)]
    with a h₁ h₂ hb hcap' ha had r Y t u hu
  change 0 < a at ha
  let v := rescalePacket a u
  have hv : Ordered (cartesian c v) := (htrial a ha u hu).1
  have hv' := (htrial a ha u hu).2.2
  have hball : ∀ᵐ k ∂volume, cartesian c v k ≠ 0 → ∀ i, ‖k i‖ ≤ 1/(a*ρ)⁻¹ :=
    Eventually.of_forall fun k hk i => by simpa only [one_div,inv_inv] using (hv' k hk i).2
  have hs : ∀ᵐ k ∂volume, ∀ s, cartesian c v k s ≠ 0 →
      ∀ i, if tensor then s i ≠ sc else s i = sc := by
    refine Eventually.of_forall fun k s hk => ht _ hu (a⁻¹ • (c.hbar • k)) s ?_
    intro hz
    apply hk
    simp only [cartesian,v,rescalePacket,hz,mul_zero,zero_div]
  obtain ⟨hd,henergy,_⟩ := hb e.shear he t _ ((Y.piece e.slots).ordered v hv)
    (Y.support e.slots v hv hball)
  have hgap : (a^3)⁻¹ ^ (-1+1/3 : ℝ) < a*δ := by
    rw [(floor_scales ha).1,pow_two]
    exact mul_lt_mul_of_pos_left had ha
  have hfix := h₂ hgap Y e.slots tensor v hv
    (R := a*ρ) (Eventually.of_forall hv') hs t e.shear
  rw [one_div,inv_inv] at hfix
  rw [(floor_scales ha).2,one_div,inv_inv] at h₁
  exact datedLegFloor_free hF (h₁ _ hd (boundedEnergy_mono hcap' henergy) hfix) (-t)

theorem DatedFlightColumns.hard_floor (D : DatedFlightColumns z S T j)
    (hT : OrderedVertex S A T) (white : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (hΓ : DatedRotation x S Z Γ)
    (hU : ∀ i, windows.DatedWindow C ramp profile S (clock i))
    (hl : ∀ i, windows.DatedLimit x S i (clock i) (Γ i))
    {P : Set (Shell n)} {F : Set (Sector n)} (hP : IsCompact P)
    (hF' : SmoothPackets c F P) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hp : ∀ q ∈ P, ∀ i, ‖q i‖ ∈ Icc (c.hbar*δ) (c.hbar*ρ))
    (tensor : Bool) (ht : ∀ u ∈ F, ∀ q s, u q s ≠ 0 →
      ∀ i, if tensor then s i ≠ sc else s i = sc) (d : ℕ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ {r : ℝ} (Y : DatedResidueMaps z j (a*ρ)⁻¹ r),
      ∀ t, ∀ u ∈ F, ∀ k ≤ d,
      let v := D.coefficient Γ Y t (rescalePacket a u) k
      datedLegFloor S (a^4) v = v := by
  filter_upwards [(eventually_all_finset (Finset.range (d+1))).mpr fun k _ =>
    (eventually_all_finset (DatedPath.layer n k)).mpr fun e he =>
      e.hard_floor ((DatedPath.mem_layer e).mp he).1 D hT white hF hΓ hU hl hP hF' hδ hρ hp tensor ht]
    with a ha r Y t u hu k hk
  dsimp only [coefficient]
  rw [map_sum]
  exact Finset.sum_congr rfl fun e he =>
    ha k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) e he Y t u hu

end QG.Scalar.Scattering
