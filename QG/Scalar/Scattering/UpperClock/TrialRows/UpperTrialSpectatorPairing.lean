import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpinAdjoint

/-! Matrix elements of the zero-time Cartesian Wick row with the
original measured spectator coordinates. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open Canonical.CellFrame (atSpatial)
open private trialSpectatorPullback trialSpectatorPullback_ae trialReducedDensity
  trialReducedDensity_memLp trialSpectatorPullback_row from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorAdjoint
open private spectatorOutgoing_preserving from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private trialMemLp_section trialFibrePair_integrable from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
    {m n : ℕ} {R C : ℝ} {E : S → ℝ}
variable (hE : Measurable E) (hR : 0 ≤ R)

local notation "σ" => τ.prod (trialSpatialMeasure c)
local notation "vol" j => (volume : Measure (Shell j))

/-- The spin component pairing first keeps the conserved momentum and
spectators fixed, then integrates over their original base measure. -/
theorem spatialTrialSpectatorRow_pairing
    {K : Shell (m+1) × Shell ((n+1)+1) → ℂ}
    (hmK : Measurable K) (hC : ∀ z, ‖K z‖ ≤ C)
    (hK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (v : Lp ℂ 2 (τ.prod (vol (m+1)))) (u : Lp ℂ 2 (τ.prod (vol ((n+1)+1)))) :
    let F := fun b : S × Space3 => ∫ z : Shell m × Shell (n+1),
      conj (v (b.1,atSpatial c b.2 z.1)) * trialReducedDensity c K b z *
        u (b.1,atSpatial c b.2 z.2) ∂(vol m).prod (vol (n+1))
    Integrable F σ ∧ ⟪v, spatialTrialSpectatorRow c τ hE hR hmK hC hK 0 u⟫_ℂ = ∫ b, F b ∂σ := by
  intro F
  let U := trialSpectatorPullback c τ (n+1) u
  let V := trialSpectatorPullback c τ m v
  let T := trialSpectatorPullback c τ m (spatialTrialSpectatorRow c τ hE hR hmK hC hK 0 u)
  have hU := trialMemLp_section (Lp.memLp U)
  have hV := trialMemLp_section (Lp.memLp V)
  have hu := ae_ae_of_ae_prod (trialSpectatorPullback_ae c τ (n+1) u)
  have hv := ae_ae_of_ae_prod (trialSpectatorPullback_ae c τ m v)
  have ht := ae_ae_of_ae_prod (trialSpectatorPullback_row c τ hE hR hmK hC hK u)
  have hPair : ∀ᵐ b ∂σ, (∫ k : Shell m, ⟪V (b,k), T (b,k)⟫_ℂ ∂vol m) = F b := by
    filter_upwards [hU, hV, hu, hv, ht] with b hU hV hu hv ht
    have hi := trialFibrePair_integrable hU hV
      (trialReducedDensity_memLp c hR hmK hC hK b)
    calc
      _ = ∫ z : Shell m × Shell (n+1),
          conj (V (b,z.1)) * trialReducedDensity c K b z * U (b,z.2)
          ∂(vol m).prod (vol (n+1)) := by
        rw [integral_prod _ hi]
        apply integral_congr_ae
        filter_upwards [ht] with k ht
        change T (b,k) = _ at ht
        rw [RCLike.inner_apply', ht, ← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun z => (mul_assoc _ _ _).symm
      _ = F b := by
        apply integral_congr_ae
        filter_upwards [quasiMeasurePreserving_fst.ae hv, quasiMeasurePreserving_snd.ae hu] with z hv hu
        change V (b,z.1) = v (b.1,atSpatial c b.2 z.1) at hv
        change U (b,z.2) = u (b.1,atSpatial c b.2 z.2) at hu
        simp only [hv, hu]
  have hInt := L2.integrable_inner (𝕜 := ℂ) V T
  refine ⟨hInt.integral_prod_left.congr hPair, ?_⟩
  rw [← (trialSpectatorPullback c τ m).inner_map_map]
  change ⟪V,T⟫_ℂ = _
  rw [L2.inner_def, integral_prod _ hInt]
  exact integral_congr_ae hPair

/-- Pair a full spin-valued Cartesian row on its original L² spaces.
The finite spin sums leave the spectator measure unchanged. -/
theorem spatialTrialActiveSpinRow_pairing
    {K : Spins (m+1) → Spins ((n+1)+1) → Shell (m+1) × Shell ((n+1)+1) → ℂ}
    (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (v : TrialActiveSpinL2 τ (m+1)) (u : TrialActiveSpinL2 τ ((n+1)+1)) :
    let F := fun (d : Spins (m+1)) (e : Spins ((n+1)+1)) (b : S × Space3) =>
      ∫ z : Shell m × Shell (n+1),
        conj (v (b.1,atSpatial c b.2 z.1) d) * trialReducedDensity c (K d e) b z *
          u (b.1,atSpatial c b.2 z.2) e ∂(vol m).prod (vol (n+1))
    (∀ d e, Integrable (F d e) σ) ∧
      ⟪v, spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0 u⟫_ℂ =
        ∫ b, ∑ d, ∑ e, F d e b ∂σ := by
  intro F
  let ei := trialSpinComponentEquiv (I := Spins ((n+1)+1)) (τ.prod (vol ((n+1)+1)))
  let eo := trialSpinComponentEquiv (I := Spins (m+1)) (τ.prod (vol (m+1)))
  let V := eo v
  let U := ei u
  have hPair (d : Spins (m+1)) (e : Spins ((n+1)+1)) :
      Integrable (F d e) σ ∧
        ⟪V d, spatialTrialSpectatorRow c τ hE hR (hmK d e) (hC d e) (hK d e) 0 (U e)⟫_ℂ =
          ∫ b, F d e b ∂σ := by
    have h := spatialTrialSpectatorRow_pairing c τ hE hR (hmK d e) (hC d e) (hK d e) (V d) (U e)
    have hv := ae_ae_of_ae_prod ((spectatorOutgoing_preserving c τ (m := m)).quasiMeasurePreserving.ae
      (trialSpinComponentEquiv_ae_eq (τ.prod (vol (m+1))) v d))
    have hu := ae_ae_of_ae_prod ((spectatorOutgoing_preserving c τ (m := n+1)).quasiMeasurePreserving.ae
      (trialSpinComponentEquiv_ae_eq (τ.prod (vol ((n+1)+1))) u e))
    have he : ∀ᵐ b ∂σ, (∫ z : Shell m × Shell (n+1),
        conj (V d (b.1,atSpatial c b.2 z.1)) * trialReducedDensity c (K d e) b z *
          U e (b.1,atSpatial c b.2 z.2) ∂(vol m).prod (vol (n+1))) = F d e b := by
      filter_upwards [hv, hu] with b hv hu
      apply integral_congr_ae
      filter_upwards [quasiMeasurePreserving_fst.ae hv, quasiMeasurePreserving_snd.ae hu] with z hv hu
      change V d (b.1,atSpatial c b.2 z.1) = v (b.1,atSpatial c b.2 z.1) d at hv
      change U e (b.1,atSpatial c b.2 z.2) = u (b.1,atSpatial c b.2 z.2) e at hu
      simp only [hv, hu]
    exact ⟨h.1.congr he, h.2.trans (integral_congr_ae he)⟩
  refine ⟨fun d e => (hPair d e).1, ?_⟩
  rw [← eo.inner_map_map]
  change ⟪V, eo (eo.symm (spatialTrialSpinRow c τ hE hR hmK hC hK 0 U))⟫_ℂ = _
  rw [eo.apply_symm_apply, PiLp.inner_apply, integral_finsetSum _ (fun d _ =>
    integrable_finsetSum _ (fun e _ => (hPair d e).1))]
  apply Finset.sum_congr rfl
  intro d _
  rw [spatialTrialSpinRow_apply, inner_sum, integral_finsetSum _ (fun e _ => (hPair d e).1)]
  exact Finset.sum_congr rfl (fun e _ => (hPair d e).2)

end QG.Scalar.Scattering
