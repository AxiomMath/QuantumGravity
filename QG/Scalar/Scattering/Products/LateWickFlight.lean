import QG.Scalar.Scattering.Products.LateFieldProduct
import QG.Scalar.Scattering.LateTime.Waves.LateSingleFlight

/-! Apply the chronological expansion to the actual marked product,
including both mixed-count sectors on every incident leg. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition QG.Scalar.Integration.RegisteredSplitting

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {U : Fin 2 → ℕ → Op x.H}
    {T : Op x.H} {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}

/-- The incident annulus is retained on each original group. The leg
floor shrinks only a finite number of times. In particular it does
not depend on the chosen date, prefix or tolerance. -/
theorem DatedRotation.late_wick_flight (hΓ : DatedRotation x S Z Γ)
    (p : Packets x) (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hs : Scheduled W j₀ w) (hd : 25 ≤ w.d)
    (hU : ∀ i, w.DatedWindow C (ramp c) (profile c) S (U i))
    (hl : ∀ i, w.DatedLimit x S i (U i) (Γ i)) (n k : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {δ b D η : ℝ}, δ ∈ Ioc (0 : ℝ) 1 →
      b ∈ Ioc (0 : ℝ) 1 → (n : ℝ)*(2*(c.hbar*b)) ≤ c.hbar*(1/L) →
      0 ≤ D → η ∈ Ioc (0 : ℝ) 1 → ∀ (j : Fin n → MarkKind) (g : Fin n → Amp),
      (∀ i, LateLeg (g i) δ D) → (∀ i q, g i q ≠ 0 → ‖q‖ ∈ Icc δ (b^2/32)) →
      LateColourFlight S n δ (b^2/32) ((δ^2/32)^(3^k)) η
        (fun t => datedColourSum c Γ k (lateWickInput x S B j g t))
        (A*D^n/δ^(15*n+2*lateColourCost k)) := by
  obtain ⟨A,hA,hpol⟩ := hΓ.late_colour_flight p hF hs hd hU hl (2*n) k
  obtain ⟨P,hP,hcut⟩ := late_cut_flight p hT B hF
  obtain ⟨Q,hQ,hproduct⟩ := late_field_normalized S hF 2 n
  refine ⟨A*Q*P^n*32^lateColourCost k,by positivity,?_⟩
  filter_upwards [hpol] with L h δ b D η hδ hb hscale hD hη j g hg hband
  let v := fun i => cutMark (lateShear c) S B (j i) (g i)
  have hδ' := hδ.1
  have hb' : b^2/32 ≤ 1 := (late_flight_floor hb).2.trans (by norm_num)
  have hn (i) : v i ∈ orderedLow S 2 :=
    (field_count_iff S hF).mpr (cutMark_counts p (lateShear c) S B hF (j i) (hg i).valid).2
  have huv := hproduct (η := η) (D := P*D/δ^15) (by positivity) v hn
    (fun i => hcut hδ hb hD (j i) (hg i) (hband i))
  have hlow (i) := late_cut_low p hT B hF hδ hb (j i) (hg i).valid (hband i)
  have hgroup := late_group_floor p S hF 2 v (fun i => (hlow i).2) (fun i => (hlow i).1)
  have hout := h (late_flight_floor hδ) hb' hη huv (fun t => (hgroup t).1)
    (fun t => boundedEnergy_mono hscale (hgroup t).2.1) (fun t => (hgroup t).2.2)
  have hprice : A*(Q*(P*D/δ^15)^n)/(δ^2/32)^lateColourCost k =
      A*Q*P^n*32^lateColourCost k*D^n/δ^(15*n+2*lateColourCost k) := by
    rw [div_pow _ _ (lateColourCost k), div_div_eq_mul_div, pow_add, pow_mul, pow_mul,
      div_pow, mul_pow]
    ring
  rw [hprice] at hout
  exact hout

end QG.Scalar.Scattering
