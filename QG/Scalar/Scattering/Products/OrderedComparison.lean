import QG.Scalar.Scattering.Products.OrderedAnnular
import QG.Scalar.Scattering.Products.OrderedIncidentLimit
import QG.Scalar.Scattering.Products.OrderedPacketLinear
import QG.Scalar.Scattering.Products.OrderedStability
import QG.Scalar.Scattering.Products.OrderedFree

/-! Strong comparison with the free input on products of shrinking annular legs.
The dates may vary arbitrarily along the shrinking sequence. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
  {w : Field x} {z : Residues p f w} {M : Ends z} {n : ℕ}
  {S : Sectors x.H} {T : Op x.H} {A : Shear c}

/-- Identification of the unsheared coefficient with the physical injection.
The count is arbitrary, including the empty list. -/
theorem ordered_free_identify (p : Packets x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {g : Fin n → Amp} (hg : ∀ i, Amplitude (g i))
    (t : ℝ) {d : x.H.E}
    (hd : ∀ r : realFrameSpace, ⟪S.expVec (configuration r), d⟫_ℂ =
      ∏ i, ⟪orderedPower S 1 r, p.single (freeFlight t (g i))⟫_ℂ) :
    d = Real.sqrt (n.factorial : ℝ) • x.F.free t (p.inject n (invariant c (productLabel g))) := by
  rw [ordered_free_product p S hF hg t]
  apply eqByTotal (config_total S)
  intro r
  rw [hd, ordered_product_pair p S hF (fun i => freeFlight_valid t (hg i))]
  exact Finset.prod_congr rfl fun i _ =>
    orderedPower_single_pair p S hF r (freeFlight_valid t (hg i))

private theorem small_insertion (hT : OrderedVertex S A T) (hF : x.F = S.fock c.hbar)
    (z : Residues p f w) (j : MarkKind) {g : Amp} (hg : Annular g)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (t : ℕ → ℝ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : OrderedTensor x.H.E x.H.E →L[ℂ] E)
    {C : ℝ} (hC : 0 ≤ C) (hD : ∀ r : realFrameSpace,
      ‖D ∘L orderedInsert (orderedPower S 1 r)‖ ≤ C * ‖orderedOpening S T (orderedPower S 1 r)‖) :
    Tendsto (fun k => D ∘L orderedInsert (markComplex j (orderedShift S)
      (freeFlight (t k) (z.undo j (dilate (L k) g))))) atTop (𝓝 0) :=
  ordered_incident_small z j hg hL t
    (fun u => D ∘L orderedInsert (markComplex j (orderedShift S) u))
    (OrderedVertex.mark_annular p hT whiteBasis hF D hC hD j)

set_option maxHeartbeats 650000 in
theorem OrderedColumns.product_limit (hm : OrderedColumns S T M)
    (hT : OrderedVertex S A T) (hF : x.F = S.fock c.hbar)
    (j : Fin n → MarkKind) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (t : ℕ → ℝ)
    {g : Fin n → Amp} (hg : ∀ i, Annular (g i)) :
    Tendsto (fun k => orderedError M j (t k) (a k) (invariant c (productLabel g)))
      atTop (𝓝 0) := by
  classical
  let N := 2*n+6
  let F := Complex.I • orderedCrossing S T N
  let G := -(orderedOpening S T).adjoint
  let L (k : ℕ) := (a k)⁻¹
  have hL : Tendsto L atTop atTop := tendsto_inv_nhdsGT_zero.comp ha
  have ha' : ∀ᶠ k in atTop, 0 < a k := (tendsto_nhdsWithin_iff.mp ha).2
  let y (k : ℕ) (i : Fin n) := dilate (L k) (g i)
  have hy (k : ℕ) (hk : 0 < a k) (i : Fin n) : Amplitude (y k i) :=
    dilate_valid (inv_pos.mpr hk) (hg i).1
  let q (k : ℕ) (i : Fin n) := freeFlight (t k) (z.undo (j i) (y k i))
  let u (k : ℕ) (i : Fin n) := p.single (q k i)
  let v (k : ℕ) (i : Fin n) := p.single (freeFlight (t k) (y k i))
  let r (k : ℕ) (i : Fin n) := markComplex (j i) (orderedShift S) (q k i)
  choose! b hb hEnd using fun k (hk : 0 < a k) => hm.product n j (t k) (y k) (hy k hk)
  choose d hd₀ hd hPair using fun k => exists_orderedFree S N (v k)
  have hsingle (i : Fin n) := ordered_incident_limits z S hF (j i) (hg i) hL t
  have hCross (i : Fin n) :
      Tendsto (fun k => F ∘L orderedInsert (r k i)) atTop (𝓝 0) := by
    obtain ⟨C, hC, hc⟩ := hT.crossing_norm N
    apply small_insertion hT hF z (j i) (hg i) hL t F hC
    intro h
    simpa only [F, ContinuousLinearMap.smul_comp, norm_smul, Complex.norm_I, one_mul] using hc h
  have hMerge (i : Fin n) :
      Tendsto (fun k => G ∘L orderedInsert (r k i)) atTop (𝓝 0) := by
    apply small_insertion hT hF z (j i) (hg i) hL t G (show 0 ≤ (2 : ℝ) by norm_num)
    intro h
    simpa only [G, ContinuousLinearMap.neg_comp, norm_neg] using hT.merge_norm h
  have hdiff := orderedStability (H := x.H) F G (orderedRecover S N) u v r b d S.vac
    (fun i => (hsingle i).1) (fun i => (hsingle i).2.1) (fun i => (hsingle i).2.2)
    hCross hMerge (ha'.mono fun k hk => ⟨(hb k hk).empty, hd₀ k⟩)
    (fun U hU => ha'.mono fun k hk => (hb k hk).step U hU)
    (fun U hU => Eventually.of_forall fun k => hd k U hU) Finset.univ
  let α := Real.sqrt (n.factorial : ℝ)
  have hα : α ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hres := ((x.J.continuous.tendsto 0).comp hdiff).const_smul α⁻¹
  simp only [map_zero, smul_zero, Function.comp_apply] at hres
  refine hres.congr' ?_
  filter_upwards [ha'] with k hk
  have hf := ordered_free_identify p S hF (hy k hk) (t k)
    (hPair k Finset.univ (by simp only [Finset.card_univ, Fintype.card_fin, N]; omega))
  rw [orderedError, ordered_rescale_product c g hk]
  change α⁻¹ • x.J (b k Finset.univ - d k Finset.univ) =
    M.C n j (t k) (invariant c (productLabel (y k))) -
      x.J (x.F.free (t k) (p.inject n (invariant c (productLabel (y k)))))
  have hJ (u : x.H.E) : x.J (α • u) = α • x.J u := by
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  rw [hEnd k hk, hf, map_sub, smul_sub, hJ, inv_smul_smul₀ hα]

end QG.Scalar.Scattering
