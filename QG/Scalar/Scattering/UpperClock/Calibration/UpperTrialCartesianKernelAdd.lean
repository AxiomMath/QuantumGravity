import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorPairing
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockWindow

/-! Addition of measured densities commutes with the spin, spectator
and full occupation sums at zero time. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open Canonical.CellFrame (atSpatial)
open private trialReducedDensity trialReducedDensity_memLp
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorAdjoint
open private trialMemLp_section trialFibrePair_integrable
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint
open private spectatorOutgoing_preserving
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private trialCartesianAnnularRow trialCartesianAnnularRow_bound trialUnchangedEnergy_measurable
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries
open private compressRow from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow

section Spectator

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
    {m n : ℕ} {R C₁ C₂ : ℝ} {E : S → ℝ} (hE : Measurable E) (hR : 0 ≤ R)
local notation "ν" j => (volume : Measure (Shell j))
local notation "μ" => τ.prod (trialSpatialMeasure c)

variable {K₁ K₂ : Shell (m+1) × Shell (n+1+1) → ℂ} (hm₁ : Measurable K₁) (hm₂ : Measurable K₂)
    (hb₁ : ∀ z, ‖K₁ z‖ ≤ C₁) (hb₂ : ∀ z, ‖K₂ z‖ ≤ C₂)
    (hs₁ : ∀ {z}, K₁ z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (hs₂ : ∀ {z}, K₂ z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

private theorem trialKernel_add_bound {X : Type*} {p q : X → ℂ} {A B : ℝ}
    (h₁ : ∀ z, ‖p z‖ ≤ A) (h₂ : ∀ z, ‖q z‖ ≤ B) (z : X) :
    ‖(p+q) z‖ ≤ A+B :=
  (norm_add_le _ _).trans (add_le_add (h₁ z) (h₂ z))

private theorem trialKernel_add_support {o i : ℕ} {R : ℝ} {p q : Shell o × Shell i → ℂ}
    (h₁ : ∀ {z}, p z ≠ 0 → (∀ j, ‖z.1 j‖ ≤ R) ∧ (∀ j, ‖z.2 j‖ ≤ R))
    (h₂ : ∀ {z}, q z ≠ 0 → (∀ j, ‖z.1 j‖ ≤ R) ∧ (∀ j, ‖z.2 j‖ ≤ R))
    {z} (h : (p+q) z ≠ 0) :
    (∀ j, ‖z.1 j‖ ≤ R) ∧ (∀ j, ‖z.2 j‖ ≤ R) := by
  by_cases h₀ : p z = 0
  · apply h₂
    simpa only [Pi.add_apply, h₀, zero_add] using h
  · exact h₁ h₀

set_option maxHeartbeats 500000 in
include hE hR hm₁ hm₂ hb₁ hb₂ hs₁ hs₂ in
private theorem trialSpectatorRow_add :
    spatialTrialSpectatorRow c τ hE hR (K := K₁+K₂) (hm₁.add hm₂)
      (trialKernel_add_bound hb₁ hb₂) (trialKernel_add_support hs₁ hs₂) 0 =
      spatialTrialSpectatorRow c τ hE hR (K := K₁) hm₁ hb₁ hs₁ 0 +
        spatialTrialSpectatorRow c τ hE hR (K := K₂) hm₂ hb₂ hs₂ 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [add_apply, inner_add_right]
  let F (K : Shell (m+1) × Shell (n+1+1) → ℂ) (b : S × Space3) (z : Shell m × Shell (n+1)) :=
    conj (v (b.1,atSpatial c b.2 z.1)) * trialReducedDensity c K b z *
      u (b.1,atSpatial c b.2 z.2)
  let I (K : Shell (m+1) × Shell (n+1+1) → ℂ) (b : S × Space3) := ∫ z, F K b z ∂(ν m).prod (ν (n+1))
  have int₁ := spatialTrialSpectatorRow_pairing c τ hE hR (K := K₁) hm₁ hb₁ hs₁ v u
  have int₂ := spatialTrialSpectatorRow_pairing c τ hE hR (K := K₂) hm₂ hb₂ hs₂ v u
  have int₃ := spatialTrialSpectatorRow_pairing c τ hE hR (K := K₁+K₂) (hm₁.add hm₂)
    (trialKernel_add_bound hb₁ hb₂) (trialKernel_add_support hs₁ hs₂) v u
  change Integrable (I K₁) μ ∧ _ = ∫ b, I K₁ b ∂μ at int₁
  change Integrable (I K₂) μ ∧ _ = ∫ b, I K₂ b ∂μ at int₂
  change Integrable (I (K₁+K₂)) μ ∧ _ = ∫ b, I (K₁+K₂) b ∂μ at int₃
  refine int₃.2.trans (?_ : (∫ b, I (K₁+K₂) b ∂μ) = _)
  refine Eq.trans ?_ (congrArg₂ (· + ·) int₁.2.symm int₂.2.symm)
  rw [← integral_add int₁.1 int₂.1]
  have sectionLp (j : ℕ) (f : Lp ℂ 2 (τ.prod (ν (j+1)))) :
      ∀ᵐ b ∂μ, MemLp (fun z : Shell j => f (b.1,atSpatial c b.2 z)) 2 (ν j) :=
    trialMemLp_section ((Lp.memLp f).comp_measurePreserving (spectatorOutgoing_preserving c τ))
  apply integral_congr_ae
  filter_upwards [sectionLp m v, sectionLp (n+1) u] with b hv hu
  let u' (z : Shell (n+1)) : ℂ := u (b.1,atSpatial c b.2 z)
  let v' (z : Shell m) : ℂ := v (b.1,atSpatial c b.2 z)
  have hfibre {K : Shell (m+1) × Shell (n+1+1) → ℂ} {C : ℝ}
      (hkm : Measurable K) (hkb : ∀ z, ‖K z‖ ≤ C)
      (hks : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R)) :
      Integrable (F K b) ((ν m).prod (ν (n+1))) := by
    let K' := trialReducedDensity c K b
    have hK' : MemLp K' 2 ((ν m).prod (ν (n+1))) :=
      trialReducedDensity_memLp c (m := m) (n := n) (K := K) hR hkm hkb hks b
    exact trialFibrePair_integrable (u := u') (v := v') (K := K') hu hv hK'
  have hi₁ := hfibre (K := K₁) hm₁ hb₁ hs₁
  have hi₂ := hfibre (K := K₂) hm₂ hb₂ hs₂
  change (∫ z, F (K₁+K₂) b z ∂(ν m).prod (ν (n+1))) = _
  change (∫ z, F (K₁+K₂) b z ∂(ν m).prod (ν (n+1))) =
    (∫ z, F K₁ b z ∂(ν m).prod (ν (n+1))) + (∫ z, F K₂ b z ∂(ν m).prod (ν (n+1)))
  rw [← integral_add hi₁ hi₂]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    simp only [F, trialReducedDensity, Pi.add_apply, mul_add, add_mul]

end Spectator

section Spin

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
    {m n : ℕ} {R C₁ C₂ : ℝ} {E : S → ℝ} (hE : Measurable E) (hR : 0 ≤ R)
    {K₁ K₂ : Spins (m+1) → Spins (n+1+1) → Shell (m+1) × Shell (n+1+1) → ℂ}
    (hm₁ : ∀ d e, Measurable (K₁ d e)) (hm₂ : ∀ d e, Measurable (K₂ d e))
    (hb₁ : ∀ d e z, ‖K₁ d e z‖ ≤ C₁) (hb₂ : ∀ d e z, ‖K₂ d e z‖ ≤ C₂)
    (hs₁ : ∀ d e {z}, K₁ d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (hs₂ : ∀ d e {z}, K₂ d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

private theorem spatialTrialSpinRow_add :
    spatialTrialSpinRow c τ hE hR (fun d e => (hm₁ d e).add (hm₂ d e))
      (fun d e => trialKernel_add_bound (hb₁ d e) (hb₂ d e))
      (fun d e => trialKernel_add_support (hs₁ d e) (hs₂ d e)) 0 =
      spatialTrialSpinRow c τ hE hR hm₁ hb₁ hs₁ 0 +
        spatialTrialSpinRow c τ hE hR hm₂ hb₂ hs₂ 0 := by
  ext u d : 2
  simp only [add_apply, PiLp.add_apply, spatialTrialSpinRow_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have h := trialSpectatorRow_add c τ hE hR (hm₁ d e) (hm₂ d e)
    (hb₁ d e) (hb₂ d e) (hs₁ d e) (hs₂ d e)
  exact DFunLike.congr_fun h (u e)

/-- Adding the original conserving densities adds their bounded operators
on the physical spin space at arbitrary spectator measure. -/
theorem spatialTrialActiveSpinRow_add :
    spatialTrialActiveSpinRow c τ hE hR (fun d e => (hm₁ d e).add (hm₂ d e))
      (fun d e => trialKernel_add_bound (hb₁ d e) (hb₂ d e))
      (fun d e => trialKernel_add_support (hs₁ d e) (hs₂ d e)) 0 =
      spatialTrialActiveSpinRow c τ hE hR hm₁ hb₁ hs₁ 0 +
        spatialTrialActiveSpinRow c τ hE hR hm₂ hb₂ hs₂ 0 := by
  unfold spatialTrialActiveSpinRow
  rw [spatialTrialSpinRow_add c τ hE hR hm₁ hm₂ hb₁ hb₂ hs₁ hs₂,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

end Spin

section Occupation

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) (c : Constants)
    {V : Set Space3} (hV : MeasurableSet V) {o i : ℕ} {r B : ℝ}
    (hr : 1 ≤ r) (hB : 0 ≤ B)
    {A D T : TrialAnnularRowFamily V o i} {a b d : ℝ}

private theorem trialAnnularSeries_add (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hA : ∀ s k, ‖A s k‖ ≤ a) (hD : ∀ s k, ‖D s k‖ ≤ b)
    (hT : ∀ s k, ‖T s k‖ ≤ d) (he : ∀ s k, T s k = A s k + D s k) :
    trialAnnularSeries F hV o i hr hB hd T hT =
      trialAnnularSeries F hV o i hr hB ha A hA + trialAnnularSeries F hV o i hr hB hb D hD := by
  apply ContinuousLinearMap.ext
  intro v
  rw [add_apply]
  have h := (trialAnnularSeries_hasSum F hV o i hr hB ha A hA v).add
    (trialAnnularSeries_hasSum F hV o i hr hB hb D hD v)
  have h' := trialAnnularSeries_hasSum F hV o i hr hB hd T hT v
  apply h'.unique
  apply h.congr
  intro Z
  apply Finset.sum_congr rfl
  intro z _
  dsimp only [trialAnnularCutSlice, Pi.add_apply]
  split_ifs with hz
  · simp only [he, trialAnnularFockSlice, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add, smul_add, add_apply]
  · simp only [zero_apply, zero_add]

end Occupation

section Fock

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    {m n : ℕ} {R C₁ C₂ : ℝ} (hR : 0 ≤ R)
    {K₁ K₂ : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hm₁ : ∀ d e, Measurable (K₁ d e)) (hm₂ : ∀ d e, Measurable (K₂ d e))
    (hb₁ : ∀ d e z, ‖K₁ d e z‖ ≤ C₁) (hb₂ : ∀ d e z, ‖K₂ d e z‖ ≤ C₂)
    (hs₁ : ∀ d e {z}, K₁ d e z ≠ 0 → (∀ k, ‖z.1 k‖ ≤ R) ∧ (∀ k, ‖z.2 k‖ ≤ R))
    (hs₂ : ∀ d e {z}, K₂ d e z ≠ 0 → (∀ k, ‖z.1 k‖ ≤ R) ∧ (∀ k, ‖z.2 k‖ ≤ R))
    {r B : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B) (f : ℝ → ℝ)

set_option maxHeartbeats 1400000 in
/-- Summing two conserving densities adds their full Fock rows, with
both active count windows and all spectator occupations unchanged. -/
theorem trialWindowedCartesianFockSeries_add :
    trialWindowedCartesianFockSeries x hV hR
      (K := K₁+K₂) (fun d e => (hm₁ d e).add (hm₂ d e))
      (fun d e => trialKernel_add_bound (hb₁ d e) (hb₂ d e))
      (fun d e => trialKernel_add_support (hs₁ d e) (hs₂ d e)) hr hB f 0 =
      trialWindowedCartesianFockSeries x hV hR hm₁ hb₁ hs₁ hr hB f 0 +
      trialWindowedCartesianFockSeries x hV hR hm₂ hb₂ hs₂ hr hB f 0 := by
  unfold trialWindowedCartesianFockSeries trialCartesianFockSeries
  rw [← add_mul, ← mul_add]
  congr 1
  congr 1
  apply trialAnnularSeries_add
  intro s d
  unfold trialCartesianAnnularRow
  rw [spatialTrialActiveSpinRow_add c _ _ hR hm₁ hm₂ hb₁ hb₂ hs₁ hs₂]
  simp only [trialAnnularChangedLegRow, compressRow, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

end Fock

end QG.Scalar.Scattering
