import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellPhase
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellIntegrable
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationFourierPlateau

/-! Both physical averages fix the uncut contact at its exact transfer. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral

open private wickShellPairChart_preserving from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellMeasure

/-- A bounded block has this identity when its matrix elements are the
normalized uncut contact on the original sectors. -/
def RelativeEntryWickShellRealizes {H : Hilbert} (S : Sectors H) (m : ℕ)
    (f g h : Amp) (B : Op H) : Prop :=
  ∀ u v, ⟪u, B v⟫_ℂ = ∫ p,
    relativeEntry_wickShellKernel f g h (S.wave (2+m) u) (S.wave (1+m) v) p
      ∂relativeEntry_wickShellMeasure m

private theorem wickShell_energy_phase {H : Hilbert} (S : Sectors H) (hbar t : ℝ)
    (n : ℕ) (v : H.E) : ∀ᵐ q ∂volume,
    S.wave n ((S.fock hbar).energy.bounded (wave t) v) q =
      wave t (∑ i, hbar * ‖q i‖) • S.wave n v q := by
  change ∀ᵐ q ∂volume, S.wave n
    ((marginal (S.fock hbar).charge measurable_fst).spectral.bounded (wave t) v) q = _
  rw [marginalBounded (S.fock hbar).charge measurable_fst (waveBB t)]
  simpa only [Function.comp_apply, freeTotal_time] using S.charge_bounded (hbar := hbar)
    ⟨(waveBB t).1.comp measurable_fst, 1, fun p => (waveNorm t p.1).le⟩ n v

private theorem wickShell_kernel_ne_zero {n : ℕ} {f g h : Amp} {u : Sector (2+n)}
    {v : Sector (1+n)} {p : RegularWickShellCoordinates n} {s : Set Space3}
    (hf : (regularPairChart p.2).1 0 ∉ s → f ((regularPairChart p.2).1 0) = 0)
    (hg : (regularPairChart p.2).1 1 ∉ s → g ((regularPairChart p.2).1 1) = 0)
    (hh : p.2.1 ∉ s → h p.2.1 = 0)
    (hp : relativeEntry_wickShellKernel f g h u v p ≠ 0) :
    (regularPairChart p.2).1 0 ∈ s ∧ (regularPairChart p.2).1 1 ∈ s ∧ p.2.1 ∈ s := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hx
    exact hp (by simp [relativeEntry_wickShellKernel, regularPairProbe, hf hx])
  · by_contra hx
    exact hp (by simp [relativeEntry_wickShellKernel, regularPairProbe, hg hx])
  · by_contra hx
    exact hp (by simp [relativeEntry_wickShellKernel, relativeEntry_wickSingleProfile, hh hx])

private theorem wickShell_pairLeg_ae {m : ℕ} (i : Fin 2) {s : Set Space3} {a : Amp}
    (ha : ∀ᵐ q ∂volume, q ∉ s → a q = 0) :
    ∀ᵐ p ∂relativeEntry_wickShellMeasure m,
      (regularPairChart p.2).1 i ∉ s → a ((regularPairChart p.2).1 i) = 0 :=
  (wickShellPairChart_preserving m).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (μ := dm 2) (ν := dm m)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell 2)))
        (ν := (Measure.count : Measure (Spins 2)))).ae
          ((Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => (volume : Measure Space3)) i).ae ha)))

set_option maxHeartbeats 1000000 in
/-- The plateau applies to a normalized uncut contact using the phase of
the original diagonal law. Its transfer is a difference of active legs
on the plane and has no contribution from spectators. -/
theorem relativeEntry_wickShell_average_fixed {H : Hilbert} (S : Sectors H)
    (m : ℕ) {f g h : Amp} (hf : Amplitude f) (hg : Amplitude g) (hh : Amplitude h)
    (hfMeas : ∀ i, Measurable fun q => f q i) (hgMeas : ∀ i, Measurable fun q => g q i)
    {M : ℝ} (hF : ∀ q i, ‖f q i‖ ≤ M) (hH : ∀ q i, ‖h q i‖ ≤ M)
    {B : Op H} (hB : RelativeEntryWickShellRealizes S m f g h B)
    (A : Spectrum H) {a : Space3 → ℝ} (ha : Measurable a)
    (hAct : ∀ t n v, ∀ᵐ q ∂volume, S.wave n (A.bounded (wave t) v) q =
      wave t (∑ i, a (q i)) • S.wave n v q)
    {s : Set Space3} (hfS : ∀ᵐ q ∂volume, q ∉ s → f q = 0)
    (hgS : ∀ᵐ q ∂volume, q ∉ s → g q = 0) (hhS : ∀ᵐ q ∂volume, q ∉ s → h q = 0)
    {w : ℝ} {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    (hFlat : ∀ p : Space3 × RegularPairFibre,
      (regularPairChart p).1 0 ∈ s → (regularPairChart p).1 1 ∈ s → p.1 ∈ s →
      (∫ t, ψ t * wave (t/w) (relativeEntry_wickShellTransfer a p)) = 1) :
    relativeEntry_countAverage A w B hψ = B := by
  ext v
  apply ext_inner_left ℂ
  intro u
  let K := relativeEntry_wickShellKernel f g h (S.wave (2+m) u) (S.wave (1+m) v)
  have hK : Integrable K (relativeEntry_wickShellMeasure m) :=
    relativeEntry_wickShellKernel_integrable S m hf hg hh hfMeas hgMeas hF hH u v
  rw [hB u v]
  apply relativeEntry_wickOccupation_averagePlateau A w B u v hψ hK
    (δ := fun p : RegularWickShellCoordinates m => relativeEntry_wickShellTransfer a p.2)
    ((relativeEntry_wickShellTransfer_measurable ha).comp measurable_snd)
  · intro t
    rw [← ContinuousLinearMap.adjoint_inner_left, boundedAdj A (waveBB (t/w)), ← waveNeg,
      ← neg_div, hB]
    apply integral_congr_ae
    exact (relativeEntry_wickShellKernel_phase S (t/w) m f g h u v
      (hAct (-(t/w)))).mono fun _ hp => by simpa only [K, neg_div] using hp
  · have hh' : ∀ᵐ p ∂relativeEntry_wickShellMeasure m, p.2.1 ∉ s → h p.2.1 = 0 :=
      (Measure.quasiMeasurePreserving_snd (μ := dm m)
        (ν := (volume : Measure Space3).prod regularPairFibreMeasure)).ae
          ((Measure.quasiMeasurePreserving_fst (ν := regularPairFibreMeasure)).ae hhS)
    filter_upwards [wickShell_pairLeg_ae 0 hfS, wickShell_pairLeg_ae 1 hgS, hh'] with p h₀ h₁ h₂
    intro hp
    have hs := wickShell_kernel_ne_zero h₀ h₁ h₂ hp
    exact hFlat p.2 hs.1 hs.2.1 hs.2.2

private theorem wickShell_transfer_le {a : Space3 → ℝ} {s : Set Space3} {c : ℝ}
    (hBound : ∀ q ∈ s, |a q| ≤ c) (p : Space3 × RegularPairFibre)
    (h₀ : (regularPairChart p).1 0 ∈ s) (h₁ : (regularPairChart p).1 1 ∈ s) (h₂ : p.1 ∈ s) :
    |relativeEntry_wickShellTransfer a p| ≤ 3*c := by
  rw [relativeEntry_wickShellTransfer, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_neg]
  linarith [hBound _ h₀, hBound _ h₁, hBound _ h₂]

private theorem wickShell_normalizedPlateau {ψ : ℝ → ℂ} {a : Space3 → ℝ}
    {s : Set Space3} {c w : ℝ} (hw : 0 < w) (hWidth : 3*c ≤ w)
    (hBound : ∀ q ∈ s, |a q| ≤ c)
    (hψ : ∀ x, |x| ≤ 1 → (∫ t, ψ t * wave t x) = 1)
    (p : Space3 × RegularPairFibre) (h₀ : (regularPairChart p).1 0 ∈ s)
    (h₁ : (regularPairChart p).1 1 ∈ s) (h₂ : p.1 ∈ s) :
    (∫ t, ψ t * wave (t/w) (relativeEntry_wickShellTransfer a p)) = 1 := by
  simp_rw [show ∀ t δ : ℝ, wave (t/w) δ = wave t (δ/w) by
    intro t δ
    rw [wave, wave, div_mul_eq_mul_div, mul_div_assoc]]
  apply hψ
  rw [abs_div, abs_of_pos hw, div_le_iff₀ hw, one_mul]
  exact (wickShell_transfer_le hBound p h₀ h₁ h₂).trans hWidth

/-- The physical energy average fixes the uncut term before applying the
physical sum-of-squares average. If the one-leg energy is bounded by `U`
on the three probe supports, widths `3*U` and `3*U²` suffice. -/
theorem relativeEntry_wickShell_physicalAverages_fixed {H : Hilbert} (S : Sectors H)
    (m : ℕ) {f g h : Amp} (hf : Amplitude f) (hg : Amplitude g) (hh : Amplitude h)
    (hfMeas : ∀ i, Measurable fun q => f q i) (hgMeas : ∀ i, Measurable fun q => g q i)
    {M : ℝ} (hF : ∀ q i, ‖f q i‖ ≤ M) (hH : ∀ q i, ‖h q i‖ ≤ M)
    {B : Op H} (hB : RelativeEntryWickShellRealizes S m f g h B)
    {s : Set Space3} (hfS : ∀ᵐ q ∂volume, q ∉ s → f q = 0)
    (hgS : ∀ᵐ q ∂volume, q ∉ s → g q = 0) (hhS : ∀ᵐ q ∂volume, q ∉ s → h q = 0)
    {hbar U wE wSq : ℝ} (hBand : ∀ q ∈ s, |hbar * ‖q‖| ≤ U)
    (hE : 0 < wE) (hSq : 0 < wSq) (hWE : 3*U ≤ wE) (hWSq : 3*U^2 ≤ wSq)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) (hPlateau : ∀ x, |x| ≤ 1 → (∫ t, ψ t * wave t x) = 1) :
    let E := (S.fock hbar).energy
    let Sq := (relativeEntry_countSquareEnergy hbar).spectral S
    relativeEntry_countAverage E wE B hψ = B ∧
      relativeEntry_countAverage Sq wSq B hψ = B ∧
      relativeEntry_countOrderedAverages E Sq wE wSq B hψ = B := by
  intro E Sq
  have h₁ : relativeEntry_countAverage E wE B hψ = B :=
    relativeEntry_wickShell_average_fixed S m hf hg hh hfMeas hgMeas hF hH hB E
      (measurable_const.mul continuous_norm.measurable) (wickShell_energy_phase S hbar)
      hfS hgS hhS hψ (wickShell_normalizedPlateau hE hWE hBand hPlateau)
  have hSquareBound (q : Space3) (hq : q ∈ s) : |(hbar * ‖q‖)^2| ≤ U^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hBand q hq) 2
  have h₂ : relativeEntry_countAverage Sq wSq B hψ = B :=
    relativeEntry_wickShell_average_fixed S m hf hg hh hfMeas hgMeas hF hH hB Sq
      ((measurable_const.mul continuous_norm.measurable).pow_const 2)
      (fun t n v => (relativeEntry_countSquareEnergy hbar).spectral_bounded S (waveBB t) n v)
      hfS hgS hhS hψ (wickShell_normalizedPlateau hSq hWSq hSquareBound hPlateau)
  exact ⟨h₁, h₂, by rw [relativeEntry_countOrderedAverages, h₁, h₂]⟩

end QG.Scalar.Fields
