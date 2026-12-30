import QG.Scalar.Scattering.LateTime.Angles.LateCutFlight
import QG.Scalar.Scattering.LateTime.Waves.LateColourPair
import QG.Scalar.Scattering.LateTime.Waves.LateFlightLeg
import QG.Scalar.Scattering.Products.LateWickDated

/-! The single-particle coefficient of the chronological polynomial has
a regular amplitude representative on the original incident annulus.
The date-zero conclusion is exact since there is just one group. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition QG.Scalar.Integration.RegisteredSplitting

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {U : Fin 2 → ℕ → Op x.H}
    {T : Op x.H} {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}

private theorem lateSingleFlight_zero (x : Realized c) (v : x.H.E) :
    fieldFlight x 0 v = v := by
  apply wave_extensionality x.F
  intro m
  filter_upwards [fieldFlight_wave x m v 0] with k hk
  simp only [hk,forward,zero_mul,zero_div,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_smul]

private theorem lateSingleFlight_floor (hF : x.F = S.fock c.hbar)
    {v : x.H.E} {δ : ℝ} (h : datedLegFloor S δ v = v) (t : ℝ) :
    datedLegFloor S δ (fieldFlight x t v) = fieldFlight x t v := by
  refine datedLegFloor_iff.mpr fun m => ?_
  have hw := fieldFlight_wave x m v t
  rw [hF] at hw
  filter_upwards [hw,datedLegFloor_iff.mp h m] with k hk h₀ hn
  change S.wave m (fieldFlight x t v) k =
    forward c.hbar t ‖(freeTotal c.hbar k).2‖ • S.wave m v k at hk
  exact h₀ fun he => hn (hk.trans (by rw [he,smul_zero]))

theorem late_flight_floor {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    δ^2/32 ∈ Ioc (0 : ℝ) (1/16) := by
  have h := hδ.1
  exact ⟨by positivity, by linarith only [pow_le_one₀ h.le hδ.2 (n := 2)]⟩

/-- The exact projected polynomial. The loss is linear in the initial
regularity constant, permitting repeated corrections of the input. -/
theorem DatedRotation.late_single_flight (hΓ : DatedRotation x S Z Γ)
    (p : Packets x) (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hs : Scheduled W j₀ w) (hd : 25 ≤ w.d)
    (hU : ∀ i, w.DatedWindow C (ramp c) (profile c) S (U i))
    (hl : ∀ i, w.DatedLimit x S i (U i) (Γ i)) (k : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {δ b D : ℝ}, δ ∈ Ioc (0 : ℝ) 1 →
      b ∈ Ioc (0 : ℝ) 1 → 2*(c.hbar*b) ≤ c.hbar*(1/L) → 0 ≤ D →
      ∀ (j : MarkKind) {g : Amp}, LateLeg g δ D →
      (∀ q, g q ≠ 0 → ‖q‖ ∈ Icc δ (b^2/32)) →
      ∃ u : Amp, LateLeg u δ (A*D/δ^(15+2*lateColourCost k)) ∧
        (∀ q, u q ≠ 0 → ‖q‖ ∈ Icc δ (b^2/32)) ∧
        orderedCount S 1 (datedColourSum c Γ k (cutMark (lateShear c) S B j g)) =
          p.single u := by
  obtain ⟨A,hA,hpol⟩ := hΓ.late_colour_flight p hF hs hd hU hl 2 k
  obtain ⟨P,hP,hcut⟩ := late_cut_flight p hT B hF
  refine ⟨A*P*32^lateColourCost k,by positivity,?_⟩
  filter_upwards [hpol] with L h δ b D hδ hb hscale hD j g hg hband
  let v := cutMark (lateShear c) S B j g
  let y (t) := fieldFlight x t v
  have hδ' := hδ.1
  have hb' : b^2/32 ≤ 1 := (late_flight_floor hb).2.trans (by norm_num)
  have hy : LateColourFlight S 1 δ (b^2/32) (δ^2/32) 1 y (P*D/δ^15) := by
    intro m
    obtain ⟨u,hp,hu,he⟩ := hcut hδ hb hD j hg hband m
    exact (LateTreeFlight.mode (by positivity) hp hu).congr fun t => (he t).symm
  obtain ⟨he,hfloor⟩ := late_cut_low p hT B hF hδ hb j hg.valid hband
  have hn : v ∈ orderedLow S 2 :=
    (field_count_iff S hF).mpr (cutMark_counts p (lateShear c) S B hF j hg.valid).2
  have hout := h (late_flight_floor hδ) hb' ⟨zero_lt_one,le_rfl⟩ hy
    (fun t => fieldFlight_low S hF t hn)
    (fun t => fieldFlight_energy_fixed S hF t (boundedEnergy_mono hscale he))
    (lateSingleFlight_floor hF hfloor)
  have hprice : A*(P*D/δ^15)/(δ^2/32)^lateColourCost k =
      A*P*32^lateColourCost k*D/δ^(15+2*lateColourCost k) := by
    rw [div_pow, div_div_eq_mul_div, pow_add, pow_mul]
    ring
  rw [hprice] at hout
  simpa only [y,lateSingleFlight_zero] using
    late_flight_leg p hF (hout 1) hδ.1 zero_le_one

end QG.Scalar.Scattering
