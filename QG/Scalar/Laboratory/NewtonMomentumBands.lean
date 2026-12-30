import QG.Scalar.Laboratory.Newton.Flow.NewtonBandValue
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramBand
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramTransfer
import QG.Scalar.Laboratory.NewtonIncidentBand
import QG.Scalar.Laboratory.NewtonMeasuredBand
import QG.Scalar.Laboratory.NewtonMomentumDyads
import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftAction
import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftFrame
import QG.Scalar.Laboratory.Newton.Localizers.NewtonWeight

/-! Opening at a pure momentum pulse by two bounded spectral tests. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay QG.Spectral Fields
open Canonical.CellRegion (scale)

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {M : UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}
    (P : EinsteinStages A b ℓ C₀) (S : Sectors x.H)
    (Z : Unitary x.H x.H)

private def bandProbe {H : Hilbert} (c : Constants) (S : Sectors H) (Z : Unitary H H) (a : ℝ)
    {T : Type} (weight : NewtonWeight)
    (value : Amp → ℝ → ℕ → T → ℝ) (column : Amp → ℝ → ℕ → H.E → T → Prop)
    (z : Label) (Q : Set Amp) (θ L η d₀ : ℝ) : Prop :=
  ∃ (f : Amp) (t : ℕ → T), Amplitude f ∧ (∀ j, Amplitude (weightAmp (labelWeight j) f)) ∧
    Amplitude (toEnergy c f) ∧ (∃ q ∈ Q, normAmp (toEnergy c f - q) ≤ η) ∧
    normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) ∧
    normAmp (weightAmp (labelWeight 2) f) ≤ L^(1/1024:ℝ) ∧
    let U := (S.displacement (L • f)).trans (S.scaling L)
    let W := ((S.displacement (L • amplitude c.hbar z)).trans (S.scaling L)).trans Z
    let E := weight.spectrum c S
    let e := normAmp (toEnergy c f)^2
    (∀ v, (S.jointEnergy c.hbar 1).P (Iic (L^θ)) v = v → ‖v‖ ≤ 1 →
      let u := U.symm (W v)
      ‖u - E.P (Iic (L^(1/256:ℝ))) u‖ ≤ L^(-(7/8):ℝ)) ∧
    ∀ I : Finset ℕ, I.card ≤ 5 →
      (∀ i, i ∈ I ↔ L*e/4 ≤ c.mass*a * scale i ∧ c.mass*a * scale i ≤ 4*(L*e)) →
      d₀ = e + ∑ i ∈ I, value f L i (t i) ∧
      ∀ i ∈ I, ∀ w, E.P (Iic (L^(1/256:ℝ))) w = w → ‖w‖ ≤ 1 →
        column f L i (U w) (t i)

private def momentumProbes (probe : Label → Set Amp → ℝ → ℝ → ℝ → ℝ → Prop)
    (energy : Label → ℝ) : Prop :=
  ∀ p : Test, HasCompactSupport p → p ≠ 0 → ∀ᶠ α : ℝ in 𝓝[>] 0,
    let z := α • momentumPulse p
    ∃ Q : Set Amp, (∀ q ∈ Q, Amplitude q ∧ 0 < normAmp q) ∧ IsCompact (ampLp '' Q) ∧
      ∃ θ > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∃ d₀,
        |d₀ - energy z| ≤ η ∧ probe z Q θ L η d₀

/-- Test the middle of each near Gram row on the free band of the fitted
frame. The amplitude and all middle values precede both vector tests. -/
def NewtonGramProbe (z : Label) (Q : Set Amp) (θ L η d₀ : ℝ) : Prop :=
  bandProbe c S Z a .energy (newtonGramTerm d A)
    (fun _ L i u t => ‖newtonGramMiddle d P i u - t • u‖ ≤ L^(-449/512:ℝ)) z Q θ L η d₀

/-- Positive compact centres and a single incident exponent suffice at
each fixed small strength. The scalar and centre tolerances can go to
zero arbitrarily slowly, at the same real lab scales. -/
def NewtonMomentumBands (energy : Label → ℝ) : Prop :=
  momentumProbes (NewtonGramProbe d P S Z) energy

/-- On the fitted joint band test only the two Taylor margins and
three measured columns at each lower edge where the exterior is active.
The same six measured values give the dyad's contribution to the scalar. -/
def NewtonColumnProbe (z : Label) (Q : Set Amp) (θ L η d₀ : ℝ) : Prop :=
  bandProbe c S Z a .joint (newtonDyadValue d P)
    (fun f L i u w => NewtonDyadColumns d P f L i w u (L^(31/256:ℝ))) z Q θ L η d₀

/-- The opening tests with both incident and fitted counts bounded. -/
def NewtonMomentumColumns (energy : Label → ℝ) : Prop :=
  momentumProbes (NewtonColumnProbe d P S Z) energy

variable {P S Z}

private theorem bounded_dyads {T : Type} (weight : NewtonWeight)
    (value : Amp → ℝ → ℕ → T → ℝ) (column : Amp → ℝ → ℕ → x.H.E → T → Prop)
    (D : TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass))
    (rows : ∀ {Q : Set Amp}, (∀ p ∈ Q, Amplitude p ∧ 0 < normAmp p) →
      IsCompact (ampLp '' Q) →
      ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ Q, ∀ {f : Amp},
        Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
        Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
        normAmp (weightAmp (labelWeight 2) f) ≤ L^(1/1024:ℝ) →
        let e := normAmp (toEnergy c f)^2
        ∀ i : ℕ, L*e/4 ≤ c.mass*a * scale i ∧ c.mass*a * scale i ≤ 4*(L*e) →
          ∀ {v : x.H.E}, (weight.spectrum c S).P (Iic (L^(1/256:ℝ))) v = v → ‖v‖ ≤ 1 →
            let u := S.scaling L (S.displacement (L • f) v)
            ∀ t, column f L i u t → ‖P.rows d i u - (L * value f L i t) • u‖ ≤ L^(1/8:ℝ))
    {energy : Label → ℝ}
    (test : momentumProbes (bandProbe c S Z a weight value column) energy)
    {V : Unitary x.H x.H} (soft : NewtonSoftAction c S V) :
    NewtonMomentumDyads c energy (Z.trans V) S (c.mass*a) (P.rows d) := by
  intro p hc hn
  filter_upwards [test p hc hn] with α hα
  intro z
  obtain ⟨Q,hQ,compact,θ,hθ,probes⟩ := hα
  obtain ⟨d₀,hd₀,select⟩ := newton_band_value
    (Q := bandProbe c S Z a weight value column z Q θ) probes
  obtain ⟨b₀,hb₀,B,hB,r,hr,range⟩ := newton_energy_range hQ compact
  obtain ⟨ρ,hρ,gram⟩ := rows hQ compact
  obtain ⟨δ,hδ,fixed⟩ := soft Q hQ compact
  let B' := max B (|energy z| + 1)
  have hB' : 0 < B' := hB.trans_le (le_max_left _ _)
  have hLim : |energy z| < B' := (lt_add_one _).trans_le (le_max_right _ _)
  refine ⟨d₀,hd₀,Q,hQ,compact,?_⟩
  intro s hs v _ hOrders
  refine ⟨5 + 6 * B', by positivity, ?_⟩
  filter_upwards [select (min s (min r (min ρ δ))) (lt_min hs (lt_min hr (lt_min hρ hδ))),
    fixed, newton_soft_frame_cut (weight.nonnegative c S),
    gram, newton_gram_band_first (weight.nonnegative c S),
    newton_incident_band _ hθ hOrders, hd₀.abs.eventually_le_const hLim,
    eventually_ge_atTop (1 : ℝ)] with L hProbe hFixed hCutFrame hGram hFirst hCut hBound hL
  intro w
  obtain ⟨η,hη,f,t,hf,hW,hE,⟨q,hq,hClose⟩,h₁₇,h₂,hFrame,hMid⟩ := hProbe
  let U := (S.displacement (L • f)).trans (S.scaling L)
  let W := ((S.displacement (L • amplitude c.hbar z)).trans (S.scaling L)).trans Z
  let e := normAmp (toEnergy c f)^2
  have hClose' := hClose.trans (hη.trans (min_le_right _ _))
  have hTight := hClose'.trans (min_le_right _ _)
  obtain ⟨g,hg,hgN,hDist⟩ := hCutFrame U W V hCut.2.1 hCut.2.2 (hFrame _ hCut.1 hCut.2.1)
    (fun _ hu => (hFixed q hq hE (hTight.trans (min_le_right _ _)) hf hW h₁₇
      (weight.free (by norm_num) hu)).1)
  have he := range q hq hE (hClose'.trans (min_le_left _ _))
  have hL₀ := zero_lt_one.trans_le hL
  have ht : 0 < L * e := mul_pos hL₀ (hb₀.trans_le he.1)
  have htB : L * e ≤ B' * L := by
    rw [mul_comm B']
    exact mul_le_mul_of_nonneg_left (he.2.trans (le_max_left _ _)) hL₀.le
  refine ⟨f,g,hf,hW,hE,⟨q,hq,hClose.trans (hη.trans (min_le_left _ _))⟩,
    h₂.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)),
    weight.free zero_le_one (hFirst hg hgN),
    hDist.trans (mul_le_mul_of_nonneg_right (by linarith only [hB']) (by positivity)),?_⟩
  intro u I hI hNear
  obtain ⟨hsum,mid⟩ := hMid I hI hNear
  apply newton_gram_transfer D (EinsteinStages.small c) hL₀ ht htB hBound I hI
    (fun i hi => ((hNear i).mp hi).2) (fun i => value f L i (t i)) _ hDist
  · intro i hi
    exact hGram q hq hE (hTight.trans (min_le_left _ _)) hf hW h₁₇ h₂ i
      ((hNear i).mp hi) hg hgN (t i) (mid i hi g hg hgN)
  · rw [mul_div_cancel_left₀ _ hL₀.ne']
    exact hsum

/-- Test the opening before the additional factors. They are needed only
on the projection into the fitted free band, where order 16 is bounded. -/
theorem NewtonMomentumBands.dyads_trans (hFree : x.F = S.fock c.hbar)
    (D : TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass))
    {energy : Label → ℝ} (test : NewtonMomentumBands d P S Z energy)
    {V : Unitary x.H x.H} (soft : NewtonSoftAction c S V) :
    NewtonMomentumDyads c energy (Z.trans V) S (c.mass*a) (P.rows d) :=
  bounded_dyads d .energy (newtonGramTerm d A)
    (fun _ L i u t => ‖newtonGramMiddle d P i u - t • u‖ ≤ L^(-449/512:ℝ)) D
    (newton_gram_band d P S hFree) test soft

/-- Use the selected clock's two polynomial bounds and the measured
columns at the nonzero exteriors. The number cutoff on the fitted
side is imposed before the two occupied factors and conversion. -/
theorem NewtonMomentumColumns.dyads_trans (hFree : x.F = S.fock c.hbar)
    (hP : P.controls) (hC : 0 < C₀) (hb : Tendsto b atTop atTop)
    (D : TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass))
    {energy : Label → ℝ} (test : NewtonMomentumColumns d P S Z energy)
    {V : Unitary x.H x.H} (soft : NewtonSoftAction c S V) :
    NewtonMomentumDyads c energy (Z.trans V) S (c.mass*a) (P.rows d) :=
  bounded_dyads d .joint (newtonDyadValue d P)
    (fun f L i u w => NewtonDyadColumns d P f L i w u (L^(31/256:ℝ))) D
    (newton_measured_band d P hP hC hb S hFree) test soft

/-- Select the common scalar before the incident family. All unbounded
graph estimates used after the regular map are on the comparison band. -/
theorem NewtonMomentumBands.dyads (hFree : x.F = S.fock c.hbar)
    (D : TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass))
    {energy : Label → ℝ} (test : NewtonMomentumBands d P S Z energy) :
    NewtonMomentumDyads c energy Z S (c.mass*a) (P.rows d) := by
  let I : Unitary x.H x.H := LinearIsometryEquiv.refl ℂ _
  have fixed : NewtonSoftAction c S I := by
    intro _ _ _
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    intro p hp f hE hNear hf hw h₁₇ v hv u
    change ‖u-u‖ ≤ L⁻¹ ∧ ‖u-u‖ ≤ L⁻¹
    simp only [sub_self, norm_zero, inv_nonneg, hL, and_self]
  exact NewtonMomentumBands.dyads_trans d hFree D test fixed

end QG.Scalar.Laboratory
