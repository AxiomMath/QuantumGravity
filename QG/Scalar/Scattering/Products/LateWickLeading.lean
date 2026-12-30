import QG.Scalar.Scattering.Products.LateWickFlight
import QG.Scalar.Scattering.LateTime.Waves.LateFlightLeading
import QG.Scalar.Scattering.Products.LateSingleReturn
import QG.Scalar.Scattering.Transport.FieldPhysicalColour

/-! Project the actual chronological sum to its original incident
count. The limit at a fixed scale identifies the entire unsplit
contribution, with uniform errors at both signs of the date. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition QG.Scalar.Integration.RegisteredSplitting Canonical.RadialGroup

variable {N : ℕ} {c : Constants} {windows : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {U : Fin 2 → ℕ → Op x.H}
    {T : Op x.H} {Z Q : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}
    {p : Packets x} {f : Factors x} {w : Field x} {A : CollisionData} {full : Bool}

private theorem lateWickLeading_one (hΓ : DatedRotation x S Z Γ)
    (z : Residues p f w) (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar)
    (hvac : z.vacuum = fun j g => x.J (cutMark (lateShear c) S B j g))
    (ha : Assigned x f) (hgen : GeneratorLaw p A full) (hR : RadialEnds f)
    (hreg : f.regular = Z.trans Q) (k : ℕ) {E : ℝ} (hE : 0 < E)
    (hfix : ∀ V ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → finiteCount x (2+k) v → V v = v) :
    ∀ᶠ L : ℝ in atTop, ∀ (j : MarkKind) (g : Amp), Amplitude g →
      let u := cutMark (lateShear c) S B j g
      boundedEnergy x (c.hbar * (1/L)) u →
      ‖orderedCount S 1 (Z u) - p.single (z.z j g)‖ ≤
        6*((k : ℝ)+2)*((L ^ (-1/2 : ℝ))^(k+1)*(17/16*normAmp g)) := by
  filter_upwards [hΓ.late_return z hT B hF hvac ha hgen hR hreg k hE hfix,
    hΓ.late_sum hF 2 k (by norm_num : (0 : ℝ) < 1/2),eventually_gt_atTop (0 : ℝ)]
    with L hr ht hL j g hg u he
  have hn := (field_count_iff S hF).mpr (cutMark_counts p (lateShear c) S B hF j hg).2
  have hdiff := (ht u hn he).2.2.2
  rw [show (-1+1/2 : ℝ) = -1/2 by norm_num,Nat.cast_ofNat,
    show (2 : ℝ)+1 = 3 by norm_num] at hdiff
  let y := datedColourSum c Γ k u
  have hcl : ‖orderedCount S 1 (Z u) - orderedCount S 1 y‖ ≤
      3*((k : ℝ)+2)*((L ^ (-1/2 : ℝ))^(k+1)*(17/16*normAmp g)) := by
    rw [← map_sub]
    refine ((fromSpectral (S.fock c.hbar).number).toEvents.contract
      (measurableSet_singleton _) _).trans (hdiff.trans ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (cutMark_norm p S B hF j hg) (by positivity)) (by positivity)
  have hret := (hr j g hg he).2.2.2
  rw [norm_sub_rev] at hret
  exact (norm_sub_le_norm_sub_add_norm_sub _ (orderedCount S 1 y) _).trans
    ((add_le_add hcl hret).trans_eq (by ring))

set_option maxHeartbeats 1200000 in
/-- Both the tolerance for the joined rows and the accuracy of the
incident inverse may be chosen after the Taylor order. -/
theorem DatedRotation.late_wick_leading (hΓ : DatedRotation x S Z Γ)
    (z : Residues p f w) (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar)
    (hvac : z.vacuum = fun j g => x.J (cutMark (lateShear c) S B j g))
    (ha : Assigned x f) (hgen : GeneratorLaw p A full) (hR : RadialEnds f)
    (hreg : f.regular = Z.trans Q) (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d)
    (hZ : windows.Rotation C (ramp c) (profile c) S Z)
    (hU : ∀ i, windows.DatedWindow C (ramp c) (profile c) S (U i))
    (hl : ∀ i, windows.DatedLimit x S i (U i) (Γ i))
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {E : ℝ} (hE : 0 < E)
    (hfix : ∀ V ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → finiteCount x (2+k) v → V v = v)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ F ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {δ b D η e : ℝ}, δ ∈ Ioc (0 : ℝ) 1 →
      b ∈ Ioc (0 : ℝ) 1 → (n : ℝ)*(2*(c.hbar*b)) ≤ c.hbar*(1/L) →
      0 ≤ D → η ∈ Ioc (0 : ℝ) 1 → e ∈ Icc (0 : ℝ) (1/2) →
      ∀ (j : Fin n → MarkKind) (a g : Fin n → Amp),
      (∀ i, Amplitude (a i)) → (∀ i, normAmp (a i) ≤ K) →
      (∀ i, LateLeg (g i) δ D) → (∀ i, normAmp (g i) ≤ K) →
      (∀ i q, g i q ≠ 0 → ‖q‖ ∈ Icc δ (b^2/32)) →
      (∀ i, normAmp (a i - z.z (j i) (g i)) ≤ e) →
      ∀ t, 1 ≤ |t| * η^6 →
        let y := datedColourSum c Γ k (lateWickInput x S B j g t)
        ‖x.F.free (-t) (orderedCount S n y) - p.inject n (invariant c (productLabel a))‖ ≤
          F*(D^n/δ^(15*n+2*lateColourCost k)*η + e + (L ^ (-1/2 : ℝ))^(k+1)) := by
  have hAct := SplittingWindows.Rotation.fieldGroupAction (x := x) S hF C (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 hd hZ n true
  obtain ⟨R,hR₀,hMain⟩ := hAct.late_flight_leading p hF hK
  obtain ⟨P,hP,hFlight⟩ := hΓ.late_wick_flight p hT B hF hs hd hU hl n k
  obtain ⟨Q₀,hQ,hgroup⟩ := late_group_bound (x := x) S 2 n
    (K := 17/16*K) (by positivity)
  let A₁ := 6*((k : ℝ)+2)*(17/16*K)
  let A₂ := (((2*n : ℕ) : ℝ)+1)*((k : ℝ)+2)*Q₀
  let J := 1+A₁+A₂
  have h₁ : 0 ≤ A₁ := by unfold A₁; positivity
  have h₂ : 0 ≤ A₂ := by unfold A₂; positivity
  have hJ : 0 < J := by unfold J; positivity
  let τ (L : ℝ) := (L ^ (-1/2 : ℝ))^(k+1)
  have htend : Tendsto (fun L => J*τ L) atTop (𝓝 0) := by
    simpa only [τ, neg_div,zero_pow (Nat.succ_ne_zero k),mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).pow (k+1)).const_mul J
  refine ⟨R*(P+J),by positivity,?_⟩
  filter_upwards [hFlight,lateWickLeading_one hΓ z hT B hF hvac ha hgen hR hreg k hE hfix,
    hΓ.late_sum hF (2*n) k (by norm_num : (0 : ℝ) < 1/2),
    htend.eventually_le_const (by norm_num : (0 : ℝ) < 1/2),eventually_gt_atTop (0 : ℝ)]
    with L hFlt hOne hSum hsmall hL δ b D η e hδ hb hscale hD hη he j a g ha' hA hg hG
      hsupport hdiff t ht
  let v := fun i => cutMark (lateShear c) S B (j i) (g i)
  have hc (i) : v i ∈ orderedLow S 2 :=
    (field_count_iff S hF).mpr (cutMark_counts p (lateShear c) S B hF (j i) (hg i).valid).2
  have hlow (i) := late_cut_low p hT B hF hδ hb (j i) (hg i).valid (hsupport i)
  have hscale₁ : 2*(c.hbar*b) ≤ c.hbar*(1/L) :=
    (le_mul_of_one_le_left (mul_nonneg (by norm_num) (mul_nonneg c.quantum.le hb.1.le))
      (by exact_mod_cast hn : (1 : ℝ) ≤ n)).trans hscale
  have hτ : 0 < τ L := by unfold τ; positivity
  have hε : e+J*τ L ∈ Ioc (0 : ℝ) 1 :=
    ⟨add_pos_of_nonneg_of_pos he.1 (mul_pos hJ hτ), by linarith only [he.2,hsmall]⟩
  have hZ₁ (i) : ‖orderedCount S 1 (Z (v i)) - p.single (a i)‖ ≤ e+J*τ L := by
    have h := hOne (j i) _ (hg i).valid (boundedEnergy_mono hscale₁ (hlow i).1)
    have hd' := hdiff i
    have hpos := (z.positive (j i) _ (hg i).valid).1
    rw [← single_norm p (amplitude_sub (ha' i) hpos), single_sub p (ha' i) hpos,
      norm_sub_rev] at hd'
    refine (norm_sub_le_norm_sub_add_norm_sub _ (p.single (z.z (j i) (g i))) _).trans
      ((add_le_add h hd').trans ?_)
    rw [add_comm e]
    apply add_le_add_left
    calc
      _ ≤ 6*((k : ℝ)+2)*(τ L*(17/16*K)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hG i) (by norm_num)) hτ.le)
          (by positivity)
      _ = A₁*τ L := by unfold A₁; ring
      _ ≤ J*τ L := mul_le_mul_of_nonneg_right (by unfold J; linarith) hτ.le
  let y (s : ℝ) := datedColourSum c Γ k (lateWickInput x S B j g s)
  have hclose (s) : ‖Z (fieldNormalized (x := x) S 2 v s) - y s‖ ≤ e+J*τ L := by
    obtain ⟨hcnt,henergy,_⟩ := late_group_floor p S hF 2 v
      (fun i => (hlow i).2) (fun i => (hlow i).1) s
    have h := (hSum _ hcnt (boundedEnergy_mono hscale henergy)).2.2.2
    rw [show (-1+1/2 : ℝ) = -1/2 by norm_num] at h
    have hv := (hgroup v (fun i => (cutMark_norm p S B hF (j i) (hg i).valid).trans
      (mul_le_mul_of_nonneg_left (hG i) (by norm_num))) s).1
    refine h.trans (le_trans ?_ (le_add_of_nonneg_left he.1))
    calc
      _ ≤ (((2*n : ℕ) : ℝ)+1)*((k : ℝ)+2)*(τ L*Q₀) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hv hτ.le) (by positivity)
      _ = A₂*τ L := by unfold A₂; ring
      _ ≤ J*τ L := mul_le_mul_of_nonneg_right (by unfold J; linarith) hτ.le
  have hmain := hMain hδ.1 hη.1 hε 2 v a hc
    (fun i => cutMark_count_zero p hT B hF (j i) (hg i).valid) ha'
    (fun i => (single_norm p (ha' i)).trans_le (hA i)) hZ₁ y
    (hFlt hδ hb hscale hD hη j g hg hsupport n) hclose t ht
  refine hmain.trans ?_
  rw [mul_assoc R]
  apply mul_le_mul_of_nonneg_left _ hR₀
  have hδ' := hδ.1
  have hη' := hη.1
  have hpos : 0 ≤ D^n/δ^(15*n+2*lateColourCost k)*η := by positivity
  rw [mul_div_assoc, mul_assoc P, add_assoc _ e, mul_add (P+J), mul_add (P+J)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hJ.le) hpos)
    (add_le_add (le_mul_of_one_le_left he.1 (by unfold J; linarith))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hP) hτ.le))

end QG.Scalar.Scattering
