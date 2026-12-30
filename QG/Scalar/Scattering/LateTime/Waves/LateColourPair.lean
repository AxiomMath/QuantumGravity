import QG.Scalar.Scattering.LateTime.Waves.LateColourPower

/-! Return from bounded prefixes to the actual two spectral generators.
The initial energy window comes first. The cutoff in the finite
realization is then common to every real date of this family. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields QG.Scalar.Integration.RegisteredSplitting

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {U : Fin 2 → ℕ → Op x.H}
    {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}

private theorem lateColourPair (p : Packets x) (hF : x.F = S.fock c.hbar)
    (hs : Scheduled W j₀ w) (hd : 25 ≤ w.d) (hΓ : DatedRotation x S Z Γ)
    (hU : ∀ i, w.DatedWindow C (ramp c) (profile c) S (U i))
    (hl : ∀ i, w.DatedLimit x S i (U i) (Γ i)) (r i j : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {n : ℕ} {a b δ η D : ℝ},
      δ ∈ Ioc (0 : ℝ) (1/16) → b ≤ 1 → η ∈ Ioc (0 : ℝ) 1 →
      ∀ {v : ℝ → x.H.E}, LateColourFlight S n a b δ η v D →
      (∀ t, v t ∈ orderedLow S r) → (∀ t, boundedEnergy x (c.hbar*(1/L)) (v t)) →
      (∀ t, datedLegFloor S δ (v t) = v t) →
      LateColourFlight S n a b (δ^(3^(i+j))) η (fun t => datedColourPair c Γ i j (v t))
        (A*D/δ^lateColourCost (i+j)) := by
  let K := r+i+j
  obtain ⟨A,hA,hfirst⟩ := late_colour_term p hF hs hd (hU 0) K i
  obtain ⟨B,hB,hsecond⟩ := late_colour_term p hF hs hd (hU 1) K j
  obtain ⟨E,hE,hpair⟩ := fastTreeColour_pair p hs hF hU hl hΓ.step r i j K le_rfl
  have hbase : Tendsto (fun L : ℝ => c.hbar * (1/L)) atTop (𝓝 0) := by
    simpa only [one_div,mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul c.hbar
  refine ⟨B*A,by positivity,?_⟩
  filter_upwards [hbase.eventually_le_const hE] with L hL n a b δ η D hδ hb hη v hv hn he hf
  obtain ⟨M,hM⟩ := (hpair δ hδ.1).exists
  let I (i) := wickVertexDyadic_colourBlockPrefix w.d i M
  let P (i) := ∑ l ∈ I i, w.datedShell S (U i) l
  have h₀ := hfirst (d := 0) (v := v) hδ hb hη hv.nonneg
    (by simpa only [lateColourCost,pow_zero,pow_one,div_one] using hv) (I 0)
  rw [Nat.zero_add] at h₀
  have h₁ := hsecond hδ hb hη (mul_nonneg hA hv.nonneg) h₀ (I 1)
  have hEq : (fun t => datedColourPair c Γ i j (v t)) =
      (fun t => fastTreeColourTerm c S K j (P 1) (fastTreeColourTerm c S K i (P 0) (v t))) :=
    funext fun t => hM _ (hn t) (boundedEnergy_mono hL (he t)) (hf t)
  rw [hEq,mul_assoc B]
  exact h₁

/-- At any fixed degree the physical Taylor polynomial is a finite sum
of regular grouped modes and errors. All constants are chosen before
the leg cutoff, the time tolerance and the input. -/
theorem DatedRotation.late_colour_flight (hΓ : DatedRotation x S Z Γ)
    (p : Packets x) (hF : x.F = S.fock c.hbar)
    (hs : Scheduled W j₀ w) (hd : 25 ≤ w.d)
    (hU : ∀ i, w.DatedWindow C (ramp c) (profile c) S (U i))
    (hl : ∀ i, w.DatedLimit x S i (U i) (Γ i)) (r k : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {n : ℕ} {a b δ η D : ℝ},
      δ ∈ Ioc (0 : ℝ) (1/16) → b ≤ 1 → η ∈ Ioc (0 : ℝ) 1 →
      ∀ {v : ℝ → x.H.E}, LateColourFlight S n a b δ η v D →
      (∀ t, v t ∈ orderedLow S r) → (∀ t, boundedEnergy x (c.hbar*(1/L)) (v t)) →
      (∀ t, datedLegFloor S δ (v t) = v t) →
      LateColourFlight S n a b (δ^(3^k)) η (fun t => datedColourSum c Γ k (v t))
        (A*D/δ^lateColourCost k) := by
  choose A hA hPair using lateColourPair p hF hs hd hΓ hU hl r
  let I := Finset.range (k+1)
  let J (i : ℕ) := Finset.range (k-i+1)
  refine ⟨∑ i ∈ I, ∑ j ∈ J i, A i j, Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => hA i j,?_⟩
  filter_upwards [(eventually_all_finset I).mpr fun i _ =>
    (eventually_all_finset (J i)).mpr fun j _ => hPair i j]
    with L hP n a b δ η D hδ hb hη v hv hn he hf
  simp only [datedColourSum, Finset.sum_mul, Finset.sum_div]
  refine LateColourFlight.sum I fun i hi => LateColourFlight.sum (J i) fun j hj => ?_
  have hi' : i < k+1 := Finset.mem_range.mp hi
  have hj' : j < k-i+1 := Finset.mem_range.mp hj
  exact (hP i hi j hj hδ hb hη hv hn he hf).degree
    ⟨hδ.1,hδ.2.trans (by norm_num)⟩ (mul_nonneg (hA i j) hv.nonneg) (by omega)

end QG.Scalar.Scattering
