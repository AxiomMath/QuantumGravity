import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionPath

/-! The physical symbol and its velocity error on every longer prefix. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

variable {c : Constants} {N : ℕ} {H : Hilbert}
    {P : WickVertexCubeFamily N} {R : WickShellRamp} {ρ : ℝ → ℝ}
    {w : SplittingWindows N c} {S : Sectors H} {B : ℕ → Op H}
    {L t b G : ℝ} {q : ℕ} {i : Fin 2}

private theorem pulse_taylor_label_rate (hL : 4 ≤ L) :
    4*L^2*L^(-(6:ℝ)) ≤ L^(-(3:ℝ)) := by
  have hp : 0 < L := by linarith
  calc
    _ ≤ L*L^2*L^(-(6:ℝ)) := by gcongr
    _ = _ := by
      rw [← pow_succ',← Real.rpow_natCast,← Real.rpow_add hp]
      norm_num

/-- The low comparison and the commutator use the same scalar and
the very same velocity on both incident and weighted columns. -/
theorem PulseColourPath.test (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (hB : PulseContacts P R ρ w S B) (hL : 4 ≤ L) (hb : b^2 ≤ 1) (hSize : 6*pulseWidth L^(q+1) ≤ L)
    {X₀ : Amp} {hX₀ : Amplitude X₀} {X : IdealColourFinitePath (-1/c.hbar) t}
    (h : PulseColourPath S c (pulseContactBlock S B (pulseIndices w L q i))
      L b G q hX₀ X) :
    ∀ᶠ M in atTop, ∀ s ∈ uIcc 0 t,
      let J := wickVertexDyadic_colourBlockPrefix w.d i M
      let A := pulseContactBlock S B J
      let u := X.centre s
      PulseSymbolTest S c A L u (X.velocity s) (X.scalar s) ∧
        normAmp (weightAmp (labelWeight 1) (idealColourVelocity S c A (X.amplitude s) - X.velocity s)) ≤ b^2 ∧
        (∀ᵐ k ∂volume, k ∉ pulseRegion L (q+1) →
          (idealColourVelocity S c A (X.amplitude s) - X.velocity s) k = 0) ∧
        pulseQuadraticCost w L u J ≤ pulsePrefixPrice L q / L * normAmp u *
          (pulseShellWidth w + pulseWidth L^(q+1)) := by
  have hL₁ : 1 ≤ L := by linarith
  have hq := pulseRegion_size_mono hL₁ (Nat.le_succ q) hSize
  filter_upwards [pulseIndices_prefix w hL₁ hq i] with M hM
  intro s hs J A u
  have hu : Amplitude u := X.amplitude s
  have hSup (k) (hk : k ∉ pulseRegion L q) : u k = 0 := (h.support s hs k hk).1
  obtain ⟨hScalar,hVel,hCost⟩ := pulseContactBlock_stable
    hρ₀ hρ₁ hB hM.1 hM.2 hu hSup
  let e := idealColourVelocity S c A hu - X.velocity s
  have he : Amplitude e := amplitude_sub (idealColourVelocity_amplitude S c A hu)
    (X.velocity_amplitude s hs).1
  have heS : ∀ᵐ k ∂volume, k ∉ pulseRegion L (q+1) → e k = 0 := by
    filter_upwards [pulseRegion_velocity hρ₀ hρ₁ hB hL₁ hq J hu hSup] with k hV hk
    have hn := mt (@pulseRegion_mono L hL₁ q (q+1) (Nat.le_succ q) k) hk
    exact (congrArg₂ (· - ·) (hV hk) (h.support s hs k hn).2).trans (sub_zero _)
  have heN : normAmp e ≤ L^(-(6:ℝ))*b^2 :=
    (normAmp_ae_eq (hVel.symm.sub (EventuallyEq.rfl (f := X.velocity s)))).trans_le (h.defect s hs)
  obtain ⟨heW,hN⟩ := pulseRegion_label_weight (by linarith : 2 ≤ L) hSize he heS
  have hW := (idealColour_radial_interval_weights c hu
    (show 0 < 1/(L*pulseWidth L^q) by positivity [pulseWidth_one hL₁])
    (R := pulseWidth L^q/L) (fun k hk => by
      by_contra hn
      exact hk (hSup k hn))).2 255
  have hE : normAmp (weightAmp (labelWeight 1) e) ≤ L^(-(3:ℝ))*b^2 := by
    refine hN.trans ((mul_le_mul_of_nonneg_left heN (by positivity)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pulse_taylor_label_rate hL) (sq_nonneg _)
  refine ⟨⟨hu,hW,(h.scalar s).trans (congrArg Complex.re hScalar),heW,?_⟩,
    ?_,heS,hCost.symm.trans_le (pulseIndices_cost w hL₁ hq i hu)⟩
  · exact hE.trans (mul_le_of_le_one_right (by positivity) hb)
  · exact hE.trans (mul_le_of_le_one_left (sq_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      hL₁ (by norm_num)))

end QG.Scalar.Dynamics.Radiation
