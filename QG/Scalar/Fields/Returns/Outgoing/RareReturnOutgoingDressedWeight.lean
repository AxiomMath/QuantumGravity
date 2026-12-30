import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDressedSupport

/-! The marked lower weight on the registered dressed capped first kick. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral

variable {c : Constants} {x : Realized c}

/-- Every capped moving-frame input gives the marked lower graph after
the literal dressing throughout the signed free orbit. The dyad scale
is retained in the one-leg bound. -/
theorem rareReturn_outgoing_dressed_first_kick_weight {N : ℕ} (C : WickVertexCubeFamily N)
    (ramp : WickShellRamp) {ρ : ℝ → ℝ} (windows : SplittingWindows N c)
    (hd : 25 ≤ windows.d) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (Z P O : Unitary x.H x.H) (hZ : windows.Rotation C ramp ρ S Z)
    {d dMax b₀ edge η κ : ℝ} (hdMax : d ≤ dMax) (hb₀ : b₀ < edge)
    (hη : 0 < η) (hη₁ : η < 1/2) (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hPrefix : ∀ v, boundedEnergy x dMax v → P v = v)
    (hOuter : ∀ v, boundedEnergy x b₀ v → O v = v)
    (A : Shear c) {f : Amp} (hf : Annular f) :
    ∀ᶠ L : ℝ in atTop, ∀ R : ℝ, 1 ≤ R → R ≤ L^(1/100 : ℝ) →
      ∀ b t : ℝ, ∀ w : x.H.E,
        x.F.energy.P (Iic (R*L^η)) w = w →
        let E := x.F.energy
        let u := rareReturnOutgoingFirstKickFrame A S f L b w
        let z := E.P (Iic b₀) (O (Z (P (E.P (Iic d) (x.F.free t u)))))
        let a := c.hbar*L/(R*L^η)
        let B := c.hbar*a^(-1+κ)
        E.P (Iio edge) z = z ∧
          (∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, B < c.hbar*‖k j‖) → S.wave n z k = 0) ∧
          ∀ {p : ℝ}, 0 ≤ p → ∀ j : ℕ, p ≤ j →
          ∃ y, Graph (((markedEnergyOccupation c.hbar).spectral S).mult
            (fun q => ((q.1^p/(1+q.2)^j : ℝ) : ℂ))) z y ∧ ‖y‖ ≤ B^p*‖w‖ := by
  obtain ⟨δ,M,hδ,hδM,hAnn⟩ := hf.2.2
  have hM := (hδ.trans hδM).le
  have hP (v : x.H.E) (hv : (S.fock c.hbar).energy.P (Iic dMax) v = v) : P v = v := by
    apply hPrefix
    change x.F.energy.P (Iic dMax) v = v
    simpa only [hF] using hv
  have hO (v : x.H.E) (hv : (S.fock c.hbar).energy.P (Iic b₀) v = v) : O v = v := by
    apply hOuter
    change x.F.energy.P (Iic b₀) v = v
    simpa only [hF] using hv
  obtain ⟨a₀,hAt⟩ := eventually_atTop.mp
    (rareReturn_outgoing_dressing_soft C ramp windows hd S Z P O hZ hdMax hb₀ hκ hκ₁ hP hO)
  have hGrow := (tendsto_rpow_atTop (show 0 < 1-η-1/100 by linarith)).const_mul_atTop c.quantum
  filter_upwards [eventually_ge_atTop (1 : ℝ), hGrow.eventually_ge_atTop a₀,
    (tendsto_rpow_atTop hη).eventually_ge_atTop (c.hbar*(2*M))]
    with L hL hLarge hAnnLarge
  intro R hR hRupper b t w hw E u z a B
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hCap : 0 < R*L^η := mul_pos hR₀ (Real.rpow_pos_of_pos hL₀ _)
  have ha : 0 < a := by dsimp only [a]; positivity [c.quantum]
  have hB : 0 ≤ B := by dsimp only [B]; positivity [c.quantum]
  have ha₀ : a₀ ≤ a := by
    refine hLarge.trans ?_
    change c.hbar*L^(1-η-1/100) ≤ c.hbar*L/(R*L^η)
    calc
      _ = c.hbar*(L^(1 : ℝ)/L^(1/100+η)) := by
        rw [← Real.rpow_sub hL₀]
        congr 2
        ring
      _ = c.hbar*L/(L^(1/100 : ℝ)*L^η) := by
        rw [Real.rpow_one, Real.rpow_add hL₀, ← mul_div_assoc]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity [c.quantum]) hCap
        (mul_le_mul_of_nonneg_right hRupper (by positivity))
  have hK : c.hbar*(2*M) ≤ R*L^η := hAnnLarge.trans (le_mul_of_one_le_left (by positivity) hR)
  have hFree := rareReturn_outgoing_capped_first_kick_soft A S hF hf.1 hδ hM hL₀ hK hAnn b t hw
  have hEq : c.hbar*(1/a) = R*L^η/L := by
    dsimp only [a]
    field_simp [c.quantum.ne',hL₀.ne',hCap.ne']
  have hInput (n : ℕ) : ∀ᵐ k ∂volume, (∃ i : Fin n, 1/a < ‖k i‖) →
      S.wave n ((S.fock c.hbar).free t u) k = 0 := by
    change ∀ᵐ k ∂volume, (∃ i : Fin n, 1/a < ‖k i‖) →
      S.wave n ((S.fock c.hbar).free t
        (rareReturnOutgoingFirstKickFrame A S f L b w)) k = 0
    have hFree' := hFree n
    rw [hF] at hFree'
    filter_upwards [hFree'] with k hk ⟨i,hi⟩
    exact hk ⟨i,by rw [← hEq]; exact mul_lt_mul_of_pos_left hi c.quantum⟩
  obtain ⟨hBelow,hNorm,hSoft⟩ := hAt a ha₀ ((S.fock c.hbar).free t u) hInput
  have hz : z = (S.fock c.hbar).energy.P (Iic b₀)
      (O (Z (P ((S.fock c.hbar).energy.P (Iic d) ((S.fock c.hbar).free t u))))) := by
    dsimp only [z,E]
    rw [hF]
  have hSupport (n : ℕ) : ∀ᵐ k ∂volume, (∃ j : Fin n, B < c.hbar*‖k j‖) →
      S.wave n z k = 0 := by
    rw [hz]
    filter_upwards [hSoft n] with k hk ⟨i,hi⟩
    exact hk ⟨i,lt_of_mul_lt_mul_left hi c.quantum.le⟩
  refine ⟨?_,hSupport,?_⟩
  · change x.F.energy.P (Iio edge) z = z
    rw [hz,hF]
    exact hBelow
  · intro p hp j hj
    obtain ⟨y,hy,hyn⟩ := rareReturn_outgoing_clock_soft_weight S c.quantum.le hB hp j hj hSupport
    have hNorm' : ‖z‖ ≤ ‖w‖ := by
      rw [hz]
      have he : ‖(S.fock c.hbar).free t u‖ = ‖u‖ := by
        rw [← hF]
        exact QG.Scalar.Scattering.free_norm t u
      exact hNorm.trans_eq (he.trans ((rareReturnOutgoingFirstKickFrame A S f L b).norm_map w))
    exact ⟨y,hy,hyn.trans (mul_le_mul_of_nonneg_left hNorm' (by positivity))⟩

end QG.Scalar.Fields
