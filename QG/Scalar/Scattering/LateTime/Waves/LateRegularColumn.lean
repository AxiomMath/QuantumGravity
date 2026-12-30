import QG.Scalar.Scattering.LateTime.Waves.LateProductLoss
import QG.Scalar.Scattering.Products.LateProductCut
import QG.Scalar.Scattering.LateTime.Waves.LateSplitFlight
import QG.Scalar.Scattering.Products.LateWickLeading

/-! Approximation of a physical marked correction on a product of
regular legs. The approximant has only split groups. Its energy,
occupation, regularity and supports are uniform in the date. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Fields Recognition QG.Scalar.Integration.RegisteredSplitting RadialRegistration

variable {N : ℕ} {c : Constants} {windows : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {start : ℝ} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {T : Op x.H} {Z Q : Unitary x.H x.H}
    {p : Packets x} {f : Factors x} {w : Field x} {z : Residues p f w} {M : Ends z}
    {A : CollisionData}

set_option maxHeartbeats 1800000 in
/-- The approximation uses one correction of the pole per Taylor
degree. The error budget in η can be set after the Taylor order. -/
theorem OrderedColumns.late_regular_column (hm : OrderedColumns S T M)
    (R : RadialProduct.Data p A f) (hcal : Calibrated p A f W start) (ha : Assigned x f)
    (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hx : x.θ.boundary = (lateShear c).boundary S B)
    (hvac : z.vacuum = fun j g => x.J (cutMark (lateShear c) S B j g))
    (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d)
    (hZ : windows.Rotation C (ramp c) (profile c) S Z) (hreg : f.regular = Z.trans Q)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {E : ℝ} (hE : 0 < E)
    (hfix : ∀ V ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → finiteCount x (2*n+k) v → V v = v)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ H ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {δ b D η : ℝ}, δ ∈ Ioc (0 : ℝ) 1 →
      b ∈ Ioc (0 : ℝ) 1 → (n : ℝ)*(2*(c.hbar*b)) ≤ c.hbar*(1/L) →
      1 ≤ D → η ∈ Ioc (0 : ℝ) 1 →
      ∀ (j : Fin n → MarkKind) (a : Fin n → Amp),
      (∀ i, LateLeg (a i) δ D) → (∀ i, normAmp (a i) ≤ K) →
      (∀ i q, a i q ≠ 0 → ‖q‖ ∈ Icc δ (b^2/32)) →
      ∃ v : ℝ → x.H.E, LateSplitFlight x S n (2*n+k) δ (b^2/32) ((δ^2/32)^(3^k))
          η (c.hbar*L^(-1/2:ℝ)) (H*D^n/δ^lateProductCost n k) v ∧
        ∀ t, 1 ≤ |t| * η^24 →
          ‖markedEnergyCorrection M (some j) t (invariant c (productLabel a)) -
            datedLower R.low t (x.F.free (-t) (v t))‖ ≤
              H*(D^n/δ^lateProductCost n k*η + (L ^ (-1/2 : ℝ))^(k+1)) := by
  have hF : x.F = S.fock c.hbar := congrArg BoundaryData.fock hx
  obtain ⟨Γ,hΓ,hW⟩ := SplittingWindows.Rotation.dated
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 hF hd hZ
  choose U hU hl using hW
  have hfix' := fun V hV y hy (hv : finiteCount x (2+k) y) =>
    hfix V hV y hy (finiteCount_mono (by omega) hv)
  obtain ⟨P,hP,G,hG,hInv⟩ := hΓ.late_regular_inverse z hT B hF hvac ha hcal.generator
    hcal.ends hreg hs hd hU hl hk hE hfix'
  obtain ⟨I,hI,hDated⟩ := hm.late_wick_dated hT B hx hΓ R ha hreg n k hE hfix
    (by positivity : 0 ≤ 2*K)
  obtain ⟨Y,hY,hFlight⟩ := hΓ.late_wick_flight p hT B hF hs hd hU hl n k
  obtain ⟨F,hF₀,hLead⟩ := hΓ.late_wick_leading z hT B hF hvac ha hcal.generator hcal.ends hreg
    hs hd hZ hU hl hn k hE hfix' (by positivity : 0 ≤ 2*K)
  obtain ⟨J,hJ,hEx⟩ := late_flight_excess hF n
  obtain ⟨H,hH,hprice⟩ := late_product_loss hn k hP (mul_nonneg hG hK) hI hY hF₀ hJ
  have htend : Tendsto (fun L : ℝ => G*K*(L ^ (-1/2 : ℝ))^(k+1)) atTop (𝓝 0) := by
    simpa only [neg_div,zero_pow (Nat.succ_ne_zero k),mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).pow (k+1)).const_mul (G*K)
  refine ⟨H,hH,?_⟩
  filter_upwards [hInv,hDated,hFlight,hLead,hΓ.late_product_cut p hT B hF n k,
      late_product_free (n := n) M R hcal ha,
      htend.eventually_le_const (by norm_num : (0 : ℝ) < 1/2), eventually_gt_atTop (0 : ℝ)]
    with L hInv' hDated' hFlight' hLead' hCut hFree hsmall hL δ b D η hδ hb hscale hD hη
      j a hleg hA hband
  let τ := (L ^ (-1/2 : ℝ))^(k+1)
  let D' := (P+1)*D/δ^lateInverseCost k
  have hτ : 0 ≤ τ := by unfold τ; positivity
  have hδ₀ := hδ.1
  have hD₀ := zero_le_one.trans hD
  have hD' : 0 ≤ D' := by unfold D'; positivity
  have hscale₁ : 2*(c.hbar*b) ≤ c.hbar*(1/L) :=
    (le_mul_of_one_le_left (mul_nonneg (by norm_num) (mul_nonneg c.quantum.le hb.1.le))
      (by exact_mod_cast hn : (1 : ℝ) ≤ n)).trans hscale
  choose g hg hgs hgN hgE using fun i => hInv' hδ hb hscale₁ hD₀ (j i) (hleg i) (hband i)
  have hG' (i) : LateLeg (g i) δ D' := (hg i).mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hD₀) (by positivity))
  have hA' (i) := (hleg i).valid
  have hA₀ (i) : normAmp (a i) ≤ 2*K := (hA i).trans (by linarith only [hK])
  have hg₀ (i) : normAmp (g i) ≤ 2*K :=
    (hgN i).trans (mul_le_mul_of_nonneg_left (hA i) (by norm_num))
  have herr (i) : normAmp (a i - z.z (j i) (g i)) ≤ G*K*τ :=
    (hgE i).trans ((mul_le_mul_of_nonneg_left (hA i)
      (mul_nonneg hG hτ)).trans_eq (by ring))
  have hε : G*K*τ ∈ Icc (0 : ℝ) (1/2) := ⟨by positivity,hsmall⟩
  let y := fun t => datedColourSum c Γ k (lateWickInput x S B j g t)
  let f₀ := fun t => lateFlightExcess S n (2*n+k) (y t)
  have hpoly := hFlight' hδ hb hscale hD' hη j g hG' hgs
  have hc := hCut hδ hb hscale j g (fun i => (hg i).valid) hgs
  have hpr := hprice hδ hD hη.1.le hτ
  refine ⟨f₀,(LateSplitFlight.of_excess hF hpoly (fun t => (hc t).2) (2*n+k)).mono
    le_rfl hpr.1,?_⟩
  intro t ht
  have ht' : 1 ≤ |t| * η^6 := ht.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hη.1.le hη.2 (by decide)) (abs_nonneg _))
  have h₁ := (hDated' hδ hb hscale hD' hη ht ⟨hε.1,hε.2.trans (by norm_num)⟩
    j a g hA' hA₀ hG' hg₀ hgs herr).2.2.2
  have h₂ := hLead' hδ hb hscale hD' hη hε j a g hA' hA₀ hG' hg₀ hgs herr t ht'
  have h₃ := hEx (by omega : n ≤ 2*n+k) hδ.1 hη.1.le hpoly t (hc t).1 ht'
  exact (late_product_difference M R j _ t (y t) (orderedCount S n (y t)) (f₀ t)
    (hFree hb hscale a hA' hband t) h₁ h₂ h₃).trans hpr.2

end QG.Scalar.Scattering
