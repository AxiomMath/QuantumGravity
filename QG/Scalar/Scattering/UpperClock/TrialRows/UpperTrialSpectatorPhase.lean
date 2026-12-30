import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorConservation

/-! Exact phase covariance of a Cartesian row that changes legs in a single group. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellFrame
open private fibrePhase_measurable fibrePhase_norm from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion
open private spectatorIncoming spectatorIncoming_preserving spectatorOutgoing
  spectatorOutgoing_preserving from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private trialProductMomentum trialProductMomentum_measurable trialProductMomentum_atSpatial
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorConservation

section Multiplier

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) {φ : X → ℝ} (hφ : Measurable φ)

include hφ in
private theorem trialPhase_memLp (u : Lp ℂ 2 μ) :
    MemLp (fun x => cis (φ x) * u x) 2 μ :=
  (Lp.memLp u).congr_norm
    ((fibrePhase_measurable hφ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun x => by rw [norm_mul, fibrePhase_norm, one_mul])

private def trialPhaseMul (u : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (trialPhase_memLp μ hφ u).toLp _

private theorem trialPhaseMul_ae (u : Lp ℂ 2 μ) :
    (trialPhaseMul μ hφ u : X → ℂ) =ᵐ[μ] fun x => cis (φ x) * u x :=
  (trialPhase_memLp μ hφ u).coeFn_toLp

private theorem trialPhaseMul_inv (u : Lp ℂ 2 μ) :
    trialPhaseMul μ hφ.neg (trialPhaseMul μ hφ u) = u := by
  apply Lp.ext
  filter_upwards [trialPhaseMul_ae μ hφ.neg (trialPhaseMul μ hφ u), trialPhaseMul_ae μ hφ u]
    with x h₁ h₂
  rw [h₁, h₂, ← mul_assoc]
  simp [cis, ← Complex.exp_add]

/-- Multiplication by the literal phase in the given measure, with the
opposite phase as inverse and Hilbert adjoint. -/
def trialPhaseIsometry : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun := trialPhaseMul μ hφ
  invFun := trialPhaseMul μ hφ.neg
  left_inv := trialPhaseMul_inv μ hφ
  right_inv u := by simpa only [neg_neg] using trialPhaseMul_inv μ hφ.neg u
  map_add' u v := by
    apply Lp.ext
    filter_upwards [trialPhaseMul_ae μ hφ (u + v), trialPhaseMul_ae μ hφ u,
      trialPhaseMul_ae μ hφ v, Lp.coeFn_add u v,
      Lp.coeFn_add (trialPhaseMul μ hφ u) (trialPhaseMul μ hφ v)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, h₅]
    simp only [Pi.add_apply, h₂, h₃, mul_add]
  map_smul' a u := by
    apply Lp.ext
    filter_upwards [trialPhaseMul_ae μ hφ (a • u), trialPhaseMul_ae μ hφ u,
      Lp.coeFn_smul a u, Lp.coeFn_smul a (trialPhaseMul μ hφ u)] with x h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁, h₃, h₄]
    simp only [Pi.smul_apply, smul_eq_mul, h₂, mul_left_comm _ a]
  norm_map' u := by
    change ‖trialPhaseMul μ hφ u‖ = ‖u‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (trialPhaseMul_ae μ hφ u)]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
      (trialPhase_memLp μ hφ u).aestronglyMeasurable (Lp.aestronglyMeasurable u)
      (Eventually.of_forall fun x => by rw [norm_mul, fibrePhase_norm, one_mul]))

theorem trialPhaseIsometry_ae (u : Lp ℂ 2 μ) :
    (trialPhaseIsometry μ hφ u : X → ℂ) =ᵐ[μ] fun x => cis (φ x) * u x :=
  trialPhaseMul_ae μ hφ u

end Multiplier

section Row

variable {S : Type*} [MeasurableSpace S] (c : Constants) (τ : Measure S) [SFinite τ]
variable {m n : ℕ} {R C : ℝ} {E : S → ℝ} {K : Shell (m+1) × Shell ((n+1)+1) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R) (hmK : Measurable K) (hC : ∀ z, ‖K z‖ ≤ C)
variable (hK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
variable {φ : S × Space3 → ℝ} (hφ : Measurable φ)

/-- Pull a phase on the unchanged spectators and physical changed-leg total
back to the Cartesian sector with the given occupation. -/
def trialSpectatorPhase (j : ℕ) :
    Lp ℂ 2 (τ.prod (volume : Measure (Shell j))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (τ.prod (volume : Measure (Shell j))) :=
  trialPhaseIsometry _ (hφ.comp (trialProductMomentum_measurable c j))

local notation "Pᵢ" => trialSpectatorPhase c τ hφ ((n+1)+1)
local notation "Pₒ" => trialSpectatorPhase c τ hφ (m+1)
local notation "row" => spatialTrialSpectatorRow c τ hE hR hmK hC hK

/-- If the changed legs lie in one phase group, the entire phase is a function
of the unchanged spectators and the conserved changed-leg total. The two
measured Cartesian rows, with this multiplier on either side, agree exactly. -/
theorem spatialTrialSpectatorRow_phase (t : ℝ) :
    (row t).comp (Pᵢ : _ →L[ℂ] _) = (Pₒ : _ →L[ℂ] _).comp (row t) := by
  ext u : 1
  change row t (Pᵢ u) = Pₒ (row t u)
  let eo := spectatorOutgoing c (S := S) (m := m)
  let heo := spectatorOutgoing_preserving c τ (m := m)
  let hei := spectatorIncoming_preserving c τ (n := n)
  have hOut := heo.quasiMeasurePreserving.ae
    (trialPhaseIsometry_ae _ (hφ.comp (trialProductMomentum_measurable c (m+1))) (row t u))
  have hIn := hei.quasiMeasurePreserving.ae
    (trialPhaseIsometry_ae _ (hφ.comp (trialProductMomentum_measurable c ((n+1)+1))) u)
  have hin := (quasiMeasurePreserving_fst (ν := (volume : Measure (Shell m)))).ae
    (ae_ae_of_ae_prod hIn)
  have ha : ∀ᵐ y ∂((τ.prod (trialSpatialMeasure c)).prod (volume : Measure (Shell m))),
      row t (Pᵢ u) (eo y) = Pₒ (row t u) (eo y) := by
    filter_upwards [hOut, hin, spatialTrialSpectatorRow_ae_eq c τ hE hR hmK hC hK t (Pᵢ u),
      spatialTrialSpectatorRow_ae_eq c τ hE hR hmK hC hK t u] with y hy hiy h₁ h₂
    change Pₒ (row t u) (eo y) =
      cis (φ (trialProductMomentum c (m+1) (y.1.1, atSpatial c y.1.2 y.2))) *
        row t u (eo y) at hy
    rw [trialProductMomentum_atSpatial] at hy
    rw [hy]
    change row t (Pᵢ u) (y.1.1, atSpatial c y.1.2 y.2) =
      cis (φ y.1) * row t u (y.1.1, atSpatial c y.1.2 y.2)
    rw [h₁, h₂, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hiy] with z hz
    change Pᵢ u (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) =
      cis (φ (trialProductMomentum c ((n+1)+1)
        (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2)))) *
        u (y.1.1, atSpatial c y.1.2 (Fin.snoc z.1 z.2)) at hz
    rw [trialProductMomentum_atSpatial] at hz
    rw [hz]
    ring
  apply Lp.ext
  filter_upwards [(heo.symm eo).quasiMeasurePreserving.ae ha] with z hz
  simpa only [eo.apply_symm_apply] using hz

private theorem adjoint_intertwines_phase {I O : Type*}
    [NormedAddCommGroup I] [InnerProductSpace ℂ I] [CompleteSpace I]
    [NormedAddCommGroup O] [InnerProductSpace ℂ O] [CompleteSpace O]
    (A : I →L[ℂ] O) (U : I ≃ₗᵢ[ℂ] I) (V : O ≃ₗᵢ[ℂ] O)
    (h : A.comp (U : _ →L[ℂ] _) = (V : _ →L[ℂ] _).comp A) :
    A.adjoint.comp (V : _ →L[ℂ] _) = (U : _ →L[ℂ] _).comp A.adjoint := by
  have h' := congrArg ContinuousLinearMap.adjoint h
  simp only [ContinuousLinearMap.adjoint_comp, U.adjoint_eq_symm, V.adjoint_eq_symm] at h'
  ext v : 1
  change A.adjoint (V v) = U (A.adjoint v)
  have hv := DFunLike.congr_fun h' (V v)
  change U.symm (A.adjoint (V v)) = A.adjoint (V.symm (V v)) at hv
  apply U.symm.injective
  rw [U.symm_apply_apply]
  simpa only [V.symm_apply_apply] using hv

/-- The genuine Hilbert adjoint intertwines the same phase multipliers in the
reverse direction. No kernel representation of the adjoint is required. -/
theorem spatialTrialSpectatorRow_adjoint_phase (t : ℝ) :
    (row t).adjoint.comp (Pₒ : _ →L[ℂ] _) = (Pᵢ : _ →L[ℂ] _).comp (row t).adjoint :=
  adjoint_intertwines_phase (row t) Pᵢ Pₒ
    (spatialTrialSpectatorRow_phase c τ hE hR hmK hC hK hφ t)

end Row

end QG.Scalar.Scattering
