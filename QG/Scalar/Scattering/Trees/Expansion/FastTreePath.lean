import QG.Scalar.Scattering.Trees.Expansion.FastTreeColour
import QG.Scalar.Scattering.Trees.Expansion.DatedPathFloor

/-! Fixed physical prefixes suffice on each hard path. In particular
one can remove both infinite chronological sums before expanding the
actual third-order scalar versus tensor pairing. -/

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

def fastTreePrefix (windows : SplittingWindows N c) (S : Sectors x.H)
    (clock : Fin 2 → ℕ → Op x.H) (M : ℕ) (i : Fin 2) : Op x.H :=
  ∑ l ∈ wickVertexDyadic_colourBlockPrefix windows.d i M, windows.datedShell S (clock i) l

def DatedPath.finiteColumn (e : DatedPath n) (D : DatedFlightColumns z S T j)
    (K : ℕ) (B : Fin 2 → Op x.H) (t : ℝ) (u : Sector n) : x.H.E :=
  x.F.free (-t) (fastTreeColourTerm c S K e.second (B 1)
    (fastTreeColourTerm c S K e.first (B 0) (D.C e.shear t u)))

/-- The length of the prefix can be chosen after the packet scale and
before the marks' inverse residue maps, the times and the trial data. -/
theorem DatedPath.finite_prefix (e : DatedPath n) (he : e.shear ≤ n) {K : ℕ}
    (hk : n + e.cubics ≤ K)
    (D : DatedFlightColumns z S T j) (hT : OrderedVertex S A T) (white : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hs : Scheduled W j₀ windows)
    (hΓ : DatedRotation x S Z Γ)
    (hU : ∀ i, windows.DatedWindow C (ramp c) (profile c) S (clock i))
    (hl : ∀ i, windows.DatedLimit x S i (clock i) (Γ i))
    {P : Set (Shell n)} {F : Set (Sector n)} (hP : IsCompact P)
    (hF' : SmoothPackets c F P) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hp : ∀ q ∈ P, ∀ i, ‖q i‖ ∈ Icc (c.hbar*δ) (c.hbar*ρ))
    (tensor : Bool) (ht : ∀ u ∈ F, ∀ q s, u q s ≠ 0 →
      ∀ i, if tensor then s i ≠ sc else s i = sc) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ M : ℕ in atTop, ∀ {r : ℝ}
      (Y : DatedResidueMaps z j (a*ρ)⁻¹ r), ∀ t, ∀ u ∈ F,
      e.column D Γ Y t (rescalePacket a u) =
        e.finiteColumn D K (fastTreePrefix windows S clock M) t
          ((Y.piece e.slots).act (rescalePacket a u)) := by
  obtain ⟨E,hE,heq⟩ := fastTreeColour_pair p hs hF hU hl hΓ.step (n+e.shear) e.first
    e.second K (by unfold DatedPath.cubics at hk; omega)
  obtain ⟨_,_,hbound⟩ := D.bounds hT white hF (ε := 1/2) (by norm_num)
  obtain ⟨_,_,htrial⟩ := datedFlight_trial hP hF' hδ hp
  have hL : Tendsto (fun a : ℝ => (a*ρ)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [mul_inv] using tendsto_inv_nhdsGT_zero.atTop_mul_const (inv_pos.mpr hρ)
  have hcap : Tendsto (fun L : ℝ => c.hbar * L ^ (-1+(1/2 : ℝ))) atTop (𝓝 0) := by
    simpa only [show (-1+1/2 : ℝ) = -(1/2 : ℝ) by norm_num,mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).const_mul c.hbar
  let e₀ : DatedPath n := ⟨e.shear,0,0,e.slots⟩
  filter_upwards [e₀.hard_floor he D hT white hF hΓ hU hl hP hF' hδ hρ hp tensor ht,
    hL.eventually hbound,hL.eventually (hcap.eventually_le_const hE),eventually_mem_nhdsWithin]
    with a hfloor hb hcap' ha
  change 0 < a at ha
  filter_upwards [heq (a^4) (by positivity)] with M hM r Y t u hu
  let v := rescalePacket a u
  have hv : Ordered (cartesian c v) := (htrial a ha u hu).1
  have hv' := (htrial a ha u hu).2.2
  have hball : ∀ᵐ k ∂volume, cartesian c v k ≠ 0 → ∀ i, ‖k i‖ ≤ 1/(a*ρ)⁻¹ :=
    Eventually.of_forall fun k hk i => by simpa only [one_div,inv_inv] using (hv' k hk i).2
  obtain ⟨hd,henergy,_⟩ := hb e.shear he t _ ((Y.piece e.slots).ordered v hv)
    (Y.support e.slots v hv hball)
  have hfix := datedLegFloor_free hF (hfloor Y t u hu) t
  simp only [e₀,column,DatedFlightColumns.row,datedColourPair,datedColourTerm_zero,
    delay_free_cancel] at hfix
  exact congrArg (x.F.free (-t)) (hM _ hd.low (boundedEnergy_mono hcap' henergy) hfix)

end QG.Scalar.Scattering
