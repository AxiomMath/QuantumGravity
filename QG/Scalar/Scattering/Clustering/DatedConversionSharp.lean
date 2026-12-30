import QG.Scalar.Scattering.Clustering.DatedConversionInside

/-! Remove the annular spectator restriction at the two physical dates.
The lower products include the gated shifts on both sides. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields RadialRegistration

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H}
    {P : Set (Shell 2)} {Q : Set (Shell 3)} {F : Set (Sector 2)} {G : Set (Sector 3)}
    {δ ρ : ℝ} {a : ℕ → ℝ} {t : ℕ → Dates}
    {i : Fin 2 → MarkKind} {j : Fin 3 → MarkKind}

open Recognition

theorem datedCount_bound (hF : x.F = S.fock c.hbar) (m : ℕ)
    {E : ℝ} {u : x.H.E} (he : boundedEnergy x E u) :
    let v := orderedCount S m u
    x.F.number.P {(m:ℝ)} v = v ∧ boundedEnergy x E v ∧ ‖v‖ ≤ ‖u‖ := by
  intro v
  have h : x.F.number.P {(m:ℝ)} = orderedCount S m := by rw [hF]; rfl
  refine ⟨?_,?_,(fromSpectral (ShellObservable.number.spectral S)).toEvents.contract
    (measurableSet_singleton _) u⟩
  · rw [h, show v = orderedCount S m u from rfl, orderedCount_count, ite_eq_left rfl]
  · rw [boundedEnergy_iff, show v = orderedCount S m u from rfl, ← h]
    intro n
    filter_upwards [(boundedEnergy_iff _ _).mp he n,
      x.F.count _ (measurableSet_singleton (m:ℝ)) n u] with k hk hc hE
    simp only [hc, hk hE, ite_self]

theorem RadialRegistration.Calibrated.conversion_sharp (h : Calibrated p A f W start)
    (ha : Assigned x f) (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar) (M : Ends z)
    (hard : Hard P Q) (hF' : SmoothPackets c F P) (hG : SmoothPackets c G Q)
    (hsc : ∀ u ∈ F, ScalarPair u) (hten : ∀ v ∈ G, TensorTriple v)
    (hδ : 0 < δ) (hρ : 0 < ρ)
    (hP : ∀ k ∈ P, ∀ l, ‖k l‖ ∈ Icc (c.hbar * δ) (c.hbar * ρ))
    (hQ : ∀ k ∈ Q, ∀ l, ‖k l‖ ∈ Icc (c.hbar * δ) (c.hbar * ρ))
    (ht : fastDates a t) (ha' : ∀ l, 0 < a l) (out : Bool)
    (u : ℕ → Sector 2) (v : ℕ → Sector 3) (hu : ∀ l, u l ∈ F) (hv : ∀ l, v l ∈ G)
    {cut : ShearCut} {D : RareGapCut} (U V : ℕ → x.H.E)
    (hrow : ∀ᶠ l in atTop,
      x.F.wave 3 (datedDivided x (a l) (orderedCount S 3 (U l))) =ᵐ[volume]
        datedScalarRow c cut D (a l)⁻¹ (a l * (if out then (t l).outgoing else (t l).incoming))
          i (cartesian c (u l)) ∧
      x.F.wave 2 (datedDivided x (a l) (orderedCount S 2 (V l))) =ᵐ[volume]
        datedTensorRow c cut D (a l)⁻¹ (a l * (if out then (t l).incoming else (t l).outgoing))
          j (cartesian c (v l)))
    {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ᶠ l in atTop, boundedEnergy x (datedBudget (a l)^5) (U l) ∧
      ‖U l‖ ≤ datedBudget (a l)^5 * K) :
    let r := fun l => if out then (t l).outgoing else (t l).incoming
    let s := fun l => if out then (t l).incoming else (t l).outgoing
    Tendsto (fun l => ⟪datedLower R.low (s l) (p.trial (a l) (v l)),
      datedLower R.low (r l) (orderedCount S 3 (U l))⟫_ℂ / (a l : ℂ)^3) atTop (𝓝 0) ∧
    Tendsto (fun l => ⟪datedLower R.low (s l) (orderedCount S 2 (V l)),
      datedLower R.low (r l) (p.trial (a l) (u l))⟫_ℂ / (a l : ℂ)^3) atTop (𝓝 0) := by
  intro r s
  let C := fun l => orderedCount S 3 (U l)
  let inside := fun l => datedSpectatorCut x (a l * δ) (a l * ρ) (C l)
  obtain ⟨hsplit,hjoin⟩ := h.conversion_inside ha R hp gain hF M hard hF' hG hsc hten
    hδ hρ hP hQ ht ha' out u v hu hv U V hrow
  obtain ⟨E,_,H,hH,hw⟩ := fastTrial_window p hard hF' hG
  have he : Tendsto (fun l => a l * E) atTop (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp ht.1).1.mul_const E
  have hw' (l) := hw (a l) (ha' l) _ (hu l) _ (hv l)
  have hout : Tendsto (fun l => ⟪datedLower R.low (s l) (p.trial (a l) (v l)),
      datedLower R.low (r l) (C l - inside l)⟫_ℂ / (a l : ℂ)^3) atTop (𝓝 0) := by
    refine datedOutside_limit R.low hp h.core h.generator gain ht.1 r s _ _
      (show 0 < K + H from add_pos_of_nonneg_of_pos hK hH) ?_
    filter_upwards [hb,hrow,ht.1.eventually (datedBudget_dominates E hρ),
      (datedBudget_small ht.1).1.eventually self_mem_nhdsWithin] with l hn hr hd hpos
    obtain ⟨hc,hce,hcn⟩ := datedCount_bound hF 3 hn.1
    rw [Nat.cast_ofNat] at hc
    obtain ⟨hoc,hoe,hon,hos,hout⟩ := datedSpectatorCut_outside x (a l*δ) (a l*ρ) hc hce
      (datedDivided_spin (δ := δ) (ρ := ρ) x (ha' l) hr.1).2
    obtain ⟨hv₃,hin⟩ := datedTensorTrial_support p (ha' l) (hG.1 _ (hv l)).2.1
      (hten _ (hv l)) (datedBand_smooth hard.2.1 hG hδ hQ (hv l)).band
    exact ⟨hoe,boundedEnergy_mono hd.1 (hw' l).2.1,
      ((hon.trans hcn).trans hn.2).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hH.le) (pow_nonneg (le_of_lt hpos) _)),
      (hw' l).2.2.2.trans (le_add_of_nonneg_left hK),hoc,hv₃,hos,
      {k | ‖k‖ ∈ Icc (a l*δ) (a l*ρ)},hout,hin⟩
  have hsmall := (he.eventually (ge_mem_nhds one_pos)).and
    (he.eventually (gt_mem_nhds R.low.shifts.small.1))
  constructor
  · have hsum := hsplit.add hout
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hsmall] with l hl
    rw [datedFlight_free M R h ha.1 (s l) _ hl.1 hl.2 (hw' l).2.1]
    rw [map_sub, inner_sub_right, sub_div]
    exact add_sub_cancel _ _
  · refine hjoin.congr' ?_
    filter_upwards [hsmall] with l hl
    rw [datedFlight_free M R h ha.1 (r l) _ hl.1 hl.2 (hw' l).1]
    rfl

end QG.Scalar.Scattering
