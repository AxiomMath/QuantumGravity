import QG.Scalar.Scattering.Trees.Expansion.DatedPathLayer
import QG.Scalar.Scattering.DatedPackets.DatedFlightTrial
import QG.Scalar.Scattering.DatedPackets.DatedOutsideLimit

/-! The auxiliary loss in the norm estimate for an inverse residue can be
chosen again when estimating a physical coefficient. Its action on the
input ball is already fixed by the one-body slot maps. -/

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

open private orderedLabels orderedLabelWave orderedLabelWave_norm
  from QG.Scalar.Scattering.Products.OrderedDense
open private datedPacket_wave_eq datedPacket_ordered datedPacket_vanish datedPacket_wave_linear
  from QG.Scalar.Scattering.DatedPackets.DatedPacketPartition

set_option maxHeartbeats 700000 in
theorem DatedPacketMap.agree {s : Fin n → Amp → Amp} {B C R : ℝ}
    (F : DatedPacketMap c s B) (G : DatedPacketMap c s C)
    {u : Sector n} (hu : Ordered (cartesian c u))
    (hs : ∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ i, ‖q i‖ ≤ R) :
    cartesian c (F.act u) =ᵐ[volume] cartesian c (G.act u) := by
  let W := orderedLabelWave c n
  let U : orderedLabels c n := ⟨u,hu⟩
  let H (v : orderedLabels c n) := W (datedPacket_ordered F v) - W (datedPacket_ordered G v)
  have hz : H U = 0 := by
    apply datedPacket_vanish H (B := B+C) (R := R) _ _ _ _ hs
    · intro v
      refine (norm_sub_le _ _).trans ?_
      rw [add_mul, orderedLabelWave_norm, orderedLabelWave_norm, orderedLabelWave_norm]
      exact add_le_add (F.bound _ v.property) (G.bound _ v.property)
    · intro v w a
      unfold H W
      rw [datedPacket_wave_linear F, datedPacket_wave_linear G, smul_sub]
      exact add_sub_add_comm _ _ _ _
    · intro g hg _
      let v : orderedLabels c n := ⟨invariant c (productLabel g),ordered_productPacket c hg⟩
      have he : W (datedPacket_ordered F v) = W (datedPacket_ordered G v) :=
        datedPacket_wave_eq.mpr ((F.product g hg).trans (G.product g hg).symm)
      exact sub_eq_zero.mpr he
  exact datedPacket_wave_eq.mp (sub_eq_zero.mp hz)

namespace DatedFlightColumns

theorem coefficient_agree (C : DatedFlightColumns z S T j) (Γ : Fin 2 → Spectrum x.H)
    {s : ℝ} (P : DatedResidueMaps z j L r) (Q : DatedResidueMaps z j L s)
    (t : ℝ) {u : Sector n} (hu : Ordered (cartesian c u))
    (hs : ∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ i, ‖q i‖ ≤ 1/L) (k : ℕ) :
    C.coefficient Γ P t u k = C.coefficient Γ Q t u k := by
  unfold coefficient
  refine sum_congr rfl fun e _ => ?_
  unfold DatedPath.column row
  rw [C.congr e.shear t ((P.piece e.slots).ordered _ hu) ((Q.piece e.slots).ordered _ hu)
    ((P.piece e.slots).agree (Q.piece e.slots) hu hs)]

private theorem layer_degree {d k : ℕ} (hd : n ≤ d) (hk : k ≤ d)
    (U : DatedPath n → x.H.E) {E : ℝ}
    (h : ∀ e ∈ DatedPath.paths n d, DatedDegree S n e.cubics (U e) ∧ boundedEnergy x E (U e)) :
    DatedDegree S n k (∑ e ∈ DatedPath.layer n k, U e) ∧
    boundedEnergy x E (∑ e ∈ DatedPath.layer n k, U e) := by
  have hmem (e) (he : e ∈ DatedPath.layer n k) : e ∈ DatedPath.paths n d := by
    obtain ⟨h₁,h₂⟩ := (DatedPath.mem_layer e).mp he
    exact (DatedPath.mem hd e).mpr ⟨h₁, (Nat.le_add_right _ _).trans (h₂.le.trans hk)⟩
  constructor
  · intro m hne
    rw [map_sum] at hne
    obtain ⟨e,he,hn⟩ := exists_ne_zero_of_sum_ne_zero hne
    have hv := (h e (hmem e he)).1 m hn
    have hw := ((DatedPath.mem_layer e).mp he).2
    unfold DatedPath.weight at hw
    exact ⟨hv.1,by omega,by omega,by omega⟩
  · unfold boundedEnergy
    rw [map_sum]
    exact sum_congr rfl fun e he => (h e (hmem e he)).2

/-- Every fixed layer on a hard packet has the prescribed parity and
occupation range. Its norm gains a full budget factor for each unit
of weight, simultaneously at all dates and for any residue presentation. -/
theorem hard_budget (C : DatedFlightColumns z S T j) (hT : OrderedVertex S σ T)
    (white : WhiteBasis) (hF : x.F = S.fock c.hbar) (h : DatedRotation x S Z Γ)
    {d : ℕ} (hd : n ≤ d) {P : Set (Shell n)} {F : Set (Sector n)}
    (hP : IsCompact P) (hF' : SmoothPackets c F P) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hp : ∀ p ∈ P, ∀ i, ‖p i‖ ∈ Set.Icc (c.hbar * δ) (c.hbar * ρ)) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ {r : ℝ} (Y : DatedResidueMaps z j (a*ρ)⁻¹ r),
      ∀ t, ∀ u ∈ F, ∀ k ≤ d, let v := C.coefficient Γ Y t (rescalePacket a u) k
        DatedDegree S n k v ∧ boundedEnergy x (datedBudget a ^ 5) v ∧
        ‖v‖ ≤ (datedBudget a ^ 5)^k * K := by
  have hη : (0:ℝ) < 1/50 := by norm_num
  obtain ⟨B,hB,hU⟩ := datedFlight_trial hP hF' hδ hp
  obtain ⟨K,hK,hTr⟩ := C.truncate hT white hF h hd hη (by norm_num)
  obtain ⟨_,_,hPrice⟩ := C.path_price hT white hF h hd hη
  have hL : Tendsto (fun a : ℝ => (a*ρ)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [mul_inv] using tendsto_inv_nhdsGT_zero.atTop_mul_const (inv_pos.mpr hρ)
  refine ⟨K*B,by positivity,?_⟩
  filter_upwards [hL.eventually hTr,hL.eventually hPrice,hL.eventually (datedResidue_maps z j hη),
    datedBudget_dominates 1 hρ,datedBudget_dominates c.hbar hρ,eventually_mem_nhdsWithin]
    with a htail hpath hmaps h₁ h₂ ha
  change 0 < a at ha
  obtain ⟨Z'⟩ := hmaps
  intro r Y t u hu k hk
  dsimp only
  obtain ⟨ho,hn,hp'⟩ := hU a ha u hu
  have hball : ∀ᵐ q ∂volume, cartesian c (rescalePacket a u) q ≠ 0 →
      ∀ i, ‖q i‖ ≤ 1/(a*ρ)⁻¹ :=
    Eventually.of_forall fun q hq i => by simpa only [one_div,inv_inv] using (hp' q hq i).2
  rw [C.coefficient_agree Γ Y Z' t ho hball k]
  have hcols := layer_degree hd hk (fun e => e.column C Γ Z' t (rescalePacket a u))
    (S := S) (E := datedBudget a ^ 5) (fun e he =>
      let hv := hpath Z' e he t _ ho hball
      ⟨hv.1,boundedEnergy_mono h₂.2 hv.2.1⟩)
  refine ⟨hcols.1,hcols.2, ((htail Z' t _ ho hball).1 k hk).trans ?_⟩
  have hB' : (a*ρ)⁻¹ ^ (-1+1/50 : ℝ) ≤ datedBudget a ^ 5 := by simpa only [one_mul] using h₁.2
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hB' k)
    (mul_le_mul_of_nonneg_left hn hK) (mul_nonneg hK (Real.sqrt_nonneg _)) (by
      unfold datedBudget
      positivity)

end DatedFlightColumns

end QG.Scalar.Scattering
