import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalFibreL2
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorPairing

/-! The sharp weighted Gram estimate on the actual Cartesian row with
all unchanged momenta and spins retained in their original measure. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open Canonical.CellFrame (atSpatial)
open private trialLocalTripleFibreChange trialLocalTripleFibreChange_preserving
  trialLocalTripleChart_eq from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalTripleChart
open private trialReducedDensity from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorAdjoint
open private trialMemLp_section from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint
open private spectatorOutgoing spectatorOutgoing_preserving from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow

open private atSpatial_eq_snoc from QG.Scalar.Scattering.Reserves.ReserveSpatialFibre

private abbrev Legs := Space3 × Space3
local notation "μ" => trialLocalFibreMeasure
local notation "ν" => (volume : Measure (Shell 2))

private theorem trialTripleChart_atSpatial (c : Constants) (P : Space3) (z : Legs) :
    atSpatial c P (trialLocalTripleFibreChange (c.hbar⁻¹ • P) z) =
      trialLocalTripleChart (c.hbar⁻¹ • P) z := by
  rw [atSpatial_eq_snoc]
  exact trialLocalTripleChart_eq (c.hbar⁻¹ • P) z

private theorem tripleEnergyDensity_measurable {A : Type*} [MeasurableSpace A]
    (c : Constants) {k : A → Shell 3} (hk : Measurable k)
    {u : A → Spins 3 → ℂ} (hu : ∀ d, Measurable (fun z => u z d)) :
    Measurable (fun z => trialTripleEnergyDensity c (k z) (u z)) := by
  exact (ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
    ((measurable_pi_apply i).comp hk).norm.const_mul _)).mul
      (Finset.measurable_sum _ fun d _ => (hu d).enorm.pow_const 2)

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
    {E : S → ℝ} (hE : Measurable E)
variable {g θ θ' w : Space3 → ℝ} (hg : Measurable g) (hG : ∀ x, |g x| ≤ 1)
    (hθm : Measurable θ) (hθ'm : Measurable θ') (hwm : Measurable w)
    (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hgi : Integrable g)
    {D : Set Space3} (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
    {R W C : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    (hw : ∀ p, w p ∈ Icc 0 W)

private def trialTripleKernel (c : Constants) (g θ θ' w : Space3 → ℝ)
    (d e : Spins 3) (z : Shell 3 × Shell 3) : ℂ :=
  trialLocalizedWeightedGuardCoeff c g θ θ' w z.1 z.2 d e

local notation "K" => trialTripleKernel c g θ θ' w
local notation "baseμ" => Measure.prod τ (trialSpatialMeasure c)
local notation "ζ" => Measure.prod τ (volume : Measure (Shell 3))

variable (hmK : ∀ d e, Measurable (trialTripleKernel c g θ θ' w d e))
    (hC : ∀ d e z, ‖trialTripleKernel c g θ θ' w d e z‖ ≤ C)
variable (hK : ∀ d e {z}, trialTripleKernel c g θ θ' w d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

set_option maxHeartbeats 1800000 in
include hg hG hθm hθ'm hwm hθ hθ' hgi hD hSupp hR hIn hw hE hmK hC hK in
/-- Uniformly over the spectator coordinates and the conserved
momentum, the diagonal of the weighted row costs at most the raw
physical energy product times the supremum of the reserve. -/
theorem spatialTrialActiveSpinRow_gram_le (u : TrialActiveSpinL2 τ 3)
    (hfin : (∫⁻ z, trialTripleEnergyDensity c z.2 (u z) ∂ζ) < ⊤) :
    let J := ⟪u, spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0 u⟫_ℂ
    J.im = 0 ∧ 0 ≤ J.re ∧ ENNReal.ofReal J.re ≤ ENNReal.ofReal W *
      ∫⁻ z, trialTripleEnergyDensity c z.2 (u z) ∂ζ := by
  intro J
  let U := (Lp.memLp u).aestronglyMeasurable.mk u
  have hU : u =ᵐ[ζ] U := (Lp.memLp u).aestronglyMeasurable.ae_eq_mk
  have hUm : Measurable U := (Lp.memLp u).aestronglyMeasurable.measurable_mk
  let A (b : S × Space3) (z : Shell 2) (d : Spins 3) := U (b.1,atSpatial c b.2 z) d
  let F (b : S × Space3) := ∫⁻ z : Shell 2, trialTripleEnergyDensity c (atSpatial c b.2 z) (A b z)
  let G (b : S × Space3) := ∑ d : Spins 3, ∑ e : Spins 3,
    ∫ z : Shell 2 × Shell 2, conj (A b z.1 d) *
      trialReducedDensity c (K d e) b z * A b z.2 e ∂Measure.prod ν ν
  let M := spectatorOutgoing_preserving c τ (m := 2)
  have hAE : ∀ᵐ b ∂baseμ, ∀ᵐ z : Shell 2 ∂ν, u (b.1,atSpatial c b.2 z) = U (b.1,atSpatial c b.2 z) :=
    ae_ae_of_ae_prod (M.quasiMeasurePreserving.ae hU)
  let f : S × Shell 3 → ℝ≥0∞ := fun z => trialTripleEnergyDensity c z.2 (U z)
  have hm : Measurable f := tripleEnergyDensity_measurable c measurable_snd
    (fun d => (EuclideanSpace.proj d).continuous.measurable.comp hUm)
  have hFm : Measurable F := (hm.comp M.measurable).lintegral_prod_right'
  have hIntA : (∫⁻ b, F b ∂baseμ) = ∫⁻ z, trialTripleEnergyDensity c z.2 (u z) ∂ζ := by
    change (∫⁻ b, ∫⁻ z, f (spectatorOutgoing c (S := S) (m := 2) (b,z)) ∂ν ∂baseμ) = _
    calc
      _ = ∫⁻ z, f (spectatorOutgoing c (S := S) (m := 2) z) ∂Measure.prod baseμ ν :=
        (lintegral_prod (f ∘ spectatorOutgoing c (S := S) (m := 2))
          (hm.comp M.measurable).aemeasurable).symm
      _ = ∫⁻ z, f z ∂ζ := M.lintegral_comp_emb
        (spectatorOutgoing c (S := S) (m := 2)).measurableEmbedding f
      _ = _ := lintegral_congr_ae (hU.mono fun z hz => by simp only [f, hz])
  have hFAe : ∀ᵐ b ∂baseμ, F b < ⊤ := ae_lt_top' hFm.aemeasurable ((hIntA.trans_lt hfin).ne)
  have hL2 (d : Spins 3) : ∀ᵐ b ∂baseμ, MemLp (fun z => A b z d) 2 ν := by
    have hm : MemLp (fun z : S × Shell 3 => u z d) 2 ζ :=
      (EuclideanSpace.proj (𝕜 := ℂ) d).comp_memLp' (Lp.memLp u)
    have hu' := (hm.ae_eq (hU.mono fun _ h => congrArg (fun v => v d) h)).comp_measurePreserving M
    exact trialMemLp_section (σ := baseμ) (ρ := ν) hu'
  have hA₂ := ae_all_iff.mpr hL2
  have hGlocal : ∀ᵐ b ∂baseμ, (G b).im = 0 ∧ 0 ≤ (G b).re ∧
      ENNReal.ofReal (G b).re ≤ ENNReal.ofReal W * F b := by
    filter_upwards [hFAe, hA₂] with b hb h₂
    let P := c.hbar⁻¹ • b.2
    let e := trialLocalTripleFibreChange P
    let he := trialLocalTripleFibreChange_preserving P
    have hA (d : Spins 3) : Measurable (fun z => A b (e z) d) :=
      (EuclideanSpace.proj d).continuous.measurable.comp (hUm.comp
        (measurable_const.prodMk ((measurable_atSpatial c 2).comp (measurable_const.prodMk e.measurable))))
    have hChart (z : Legs) : trialLocalTripleChart P z = atSpatial c b.2 (e z) :=
      (trialTripleChart_atSpatial c b.2 z).symm
    have hE' : (∫⁻ z, trialTripleEnergyDensity c (trialLocalTripleChart P z) (A b (e z)) ∂μ) = F b := by
      simp_rw [hChart]
      exact he.lintegral_comp_emb e.measurableEmbedding
        (fun z : Shell 2 => trialTripleEnergyDensity c (atSpatial c b.2 z) (A b z))
    have hK' (k l : Shell 3) (a d : Spins 3)
        (hn : trialLocalizedWeightedGuardCoeff c g θ θ' w k l a d ≠ 0) :
        (∀ i, ‖k i‖ ≤ R) ∧ ∀ i, ‖l i‖ ≤ R :=
      hK a d (z := (k,l)) hn
    have h₂' (d : Spins 3) : MemLp (fun z : Legs => A b (e z) d) 2 μ :=
      (h₂ d).comp_measurePreserving he
    have hl := trialLocalTripleFibre_quadratic_L2 c hg hG hθm hθ'm hwm hθ hθ' hgi
      hD hSupp hR hIn hw hK' P (u := fun z => A b (e z)) hA h₂' (hE'.trans_lt hb)
    have hJ' : (∑ d : Spins 3, ∑ f : Spins 3, ∫ z, conj (A b (e z.1) d) *
        trialLocalizedWeightedGuardCoeff c g θ θ' w
          (trialLocalTripleChart P z.1) (trialLocalTripleChart P z.2) d f *
        A b (e z.2) f ∂Measure.prod μ μ) = G b := by
      unfold G
      simp_rw [hChart]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro f _
      exact (he.prod he).integral_comp (e.prodCongr e).measurableEmbedding
        (fun z : Shell 2 × Shell 2 =>
          conj (A b z.1 d) * trialReducedDensity c (K d f) b z * A b z.2 f)
    dsimp only at hl
    rwa [hJ', hE'] at hl
  let Jb (b : S × Space3) := ∑ d : Spins 3, ∑ e : Spins 3,
    ∫ z : Shell 2 × Shell 2, conj (u (b.1,atSpatial c b.2 z.1) d) *
      trialReducedDensity c (K d e) b z * u (b.1,atSpatial c b.2 z.2) e ∂Measure.prod ν ν
  have hG' : Jb =ᵐ[baseμ] G := by
    filter_upwards [hAE] with b hb
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro e _
    apply integral_congr_ae
    filter_upwards [quasiMeasurePreserving_fst.ae hb, quasiMeasurePreserving_snd.ae hb] with z h₁ h₂
    simp only [A, h₁, h₂]
  obtain ⟨hI, hJ⟩ := spatialTrialActiveSpinRow_pairing c τ hE hR hmK hC hK u u
  have hIG : Integrable G baseμ :=
    (integrable_finsetSum _ (fun d _ => integrable_finsetSum _ (fun e _ => hI d e))).congr hG'
  change J = ∫ b, Jb b ∂baseμ at hJ
  have hRe : (∫ b, G b ∂baseμ).re = ∫ b, (G b).re ∂baseμ :=
    (Complex.reCLM.integral_comp_comm hIG).symm
  have hIm : (∫ b, G b ∂baseμ).im = ∫ b, (G b).im ∂baseμ :=
    (Complex.imCLM.integral_comp_comm hIG).symm
  rw [hJ, integral_congr_ae hG', hRe, hIm]
  have hPos : 0 ≤ᵐ[baseμ] fun b => (G b).re := hGlocal.mono fun _ hb => hb.2.1
  refine ⟨?_, integral_nonneg_of_ae hPos, ?_⟩
  · have hzero : (fun b => (G b).im) =ᵐ[baseμ] (fun _ => 0) := hGlocal.mono fun _ hb => hb.1
    rw [integral_congr_ae hzero, integral_zero]
  · have hIGRe : Integrable (fun b => (G b).re) baseμ := hIG.re
    rw [ofReal_integral_eq_lintegral_ofReal hIGRe hPos, ← hIntA,
      ← lintegral_const_mul _ hFm]
    exact lintegral_mono_ae (hGlocal.mono fun _ hb => hb.2.2)

end QG.Scalar.Scattering
