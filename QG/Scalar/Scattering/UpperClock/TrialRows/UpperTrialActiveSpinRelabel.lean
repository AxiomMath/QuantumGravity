import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairRelabel

/-! The paired momentum and polarization relabellings of the Cartesian Wick row. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open Canonical.CellFrame (atSpatial)
open private trialLpReindex from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier
open private trialLpValueReindex from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier
open private spectatorOutgoing spectatorOutgoing_preserving from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private spinMomentumPerm spinMomentumPerm_preserving relabelledSpinKernel
  relabelledSpinKernel_measurable relabelledSpinKernel_norm_le relabelledSpinKernel_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairRelabel

/-- Reindex the spin labels by the same slots as the Bose momenta. -/
def trialSpinSlotPerm {j : ℕ} (σ : Equiv.Perm (Fin j)) : Equiv.Perm (Spins j) where
  toFun i := i ∘ σ
  invFun i := i ∘ σ.symm
  left_inv i := by funext l; exact congrArg i (σ.apply_symm_apply l)
  right_inv i := by funext l; exact congrArg i (σ.symm_apply_apply l)

theorem trialSpinSlotPerm_apply {j : ℕ} (σ : Equiv.Perm (Fin j)) (i : Spins j) :
    trialSpinSlotPerm σ i = i ∘ σ := rfl

variable {S : Type*} [MeasurableSpace S]

section ActivePerm

variable (τ : Measure S)

private def trialActiveSpinIndexPerm {j : ℕ} (π : Equiv.Perm (Spins j)) :
    TrialActiveSpinL2 τ j ≃ₗᵢ[ℂ] TrialActiveSpinL2 τ j :=
  trialLpValueReindex (τ.prod volume) (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ π.symm)

private theorem trialActiveSpinIndexPerm_ae {j : ℕ} (π : Equiv.Perm (Spins j))
    (u : TrialActiveSpinL2 τ j) : ∀ᵐ z ∂τ.prod (volume : Measure (Shell j)),
    ∀ i, trialActiveSpinIndexPerm τ π u z i = u z (π i) := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ π.symm
  filter_upwards [e.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL (p := 2) u] with z hz i
  exact congrArg (fun w : EuclideanSpace ℂ (Spins j) => w i) hz

/-- Permute the active momenta and finite spin indices together, keeping
the spectator coordinates fixed. -/
def trialActiveSpinPerm [SFinite τ] {j : ℕ} (σ : Equiv.Perm (Fin j)) (π : Equiv.Perm (Spins j)) :
    TrialActiveSpinL2 τ j ≃ₗᵢ[ℂ] TrialActiveSpinL2 τ j :=
  (trialActiveSpinIndexPerm τ π).trans
    (trialLpReindex (spinMomentumPerm σ) (spinMomentumPerm_preserving τ σ))

theorem trialActiveSpinPerm_ae [SFinite τ] {j : ℕ} (σ : Equiv.Perm (Fin j))
    (π : Equiv.Perm (Spins j)) (u : TrialActiveSpinL2 τ j) :
    ∀ᵐ z ∂τ.prod (volume : Measure (Shell j)),
    ∀ i, trialActiveSpinPerm τ σ π u z i = u (z.1, trialShellPerm σ z.2) (π i) := by
  let u' := trialActiveSpinIndexPerm τ π u
  have h := (spinMomentumPerm_preserving τ σ).quasiMeasurePreserving.ae
    (trialActiveSpinIndexPerm_ae τ π u)
  filter_upwards [trialActiveSpinMomentumPerm_ae τ σ u', h] with z hz hzi i
  change trialActiveSpinMomentumPerm τ σ u' z i = _
  rw [hz]
  exact hzi i

private theorem trialSpinComponentEquiv_indexPerm {j : ℕ} (π : Equiv.Perm (Spins j))
    (u : TrialActiveSpinL2 τ j) (i : Spins j) :
    trialSpinComponentEquiv (τ.prod (volume : Measure (Shell j))) (trialActiveSpinIndexPerm τ π u) i =
      trialSpinComponentEquiv (τ.prod (volume : Measure (Shell j))) u (π i) := by
  apply Lp.ext
  filter_upwards [trialSpinComponentEquiv_ae_eq _ (trialActiveSpinIndexPerm τ π u) i,
    trialSpinComponentEquiv_ae_eq _ u (π i), trialActiveSpinIndexPerm_ae τ π u] with z h₁ h₂ h₃
  rw [h₁, h₂]
  exact h₃ i

end ActivePerm

variable (c : Constants) (τ : Measure S) [SFinite τ] {m n : ℕ} {R C : ℝ} {E : S → ℝ}
variable {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

/-- Transfer the incoming permutations to the coefficient by inverse
reindexing of the integrated momentum and summed spin. -/
def trialActiveSpinInputKernel {o i : ℕ} (σ : Equiv.Perm (Fin i)) (π : Equiv.Perm (Spins i))
    (K : Spins o → Spins i → Shell o × Shell i → ℂ) : Spins o → Spins i → Shell o × Shell i → ℂ :=
  fun d e z => K d (π.symm e) (z.1, trialShellPerm σ.symm z.2)

/-- Transfer the outgoing permutations to the coefficient by reindexing
the evaluated momentum and spin. -/
def trialActiveSpinOutputKernel {o i : ℕ} (σ : Equiv.Perm (Fin o)) (π : Equiv.Perm (Spins o))
    (K : Spins o → Spins i → Shell o × Shell i → ℂ) : Spins o → Spins i → Shell o × Shell i → ℂ :=
  fun d e z => K (π d) e (trialShellPerm σ z.1,z.2)

include hmK in
theorem trialActiveSpinInputKernel_measurable (σ : Equiv.Perm (Fin (n+2)))
    (π : Equiv.Perm (Spins (n+2))) (d e) : Measurable (trialActiveSpinInputKernel σ π K d e) :=
  relabelledSpinKernel_measurable hmK σ d (π.symm e)

include hC in
theorem trialActiveSpinInputKernel_norm_le (σ : Equiv.Perm (Fin (n+2)))
    (π : Equiv.Perm (Spins (n+2))) (d e z) : ‖trialActiveSpinInputKernel σ π K d e z‖ ≤ C :=
  relabelledSpinKernel_norm_le hC σ d (π.symm e) z

include hK in
theorem trialActiveSpinInputKernel_support (σ : Equiv.Perm (Fin (n+2))) (π : Equiv.Perm (Spins (n+2)))
    (d e) {z} (hz : trialActiveSpinInputKernel σ π K d e z ≠ 0) :
    (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R) :=
  relabelledSpinKernel_support hK σ d (π.symm e) hz

include hmK in
theorem trialActiveSpinOutputKernel_measurable (σ : Equiv.Perm (Fin (m+1)))
    (π : Equiv.Perm (Spins (m+1))) (d e) : Measurable (trialActiveSpinOutputKernel σ π K d e) :=
  (hmK (π d) e).comp (((trialShellPerm σ).measurable.comp measurable_fst).prodMk measurable_snd)

include hC in
theorem trialActiveSpinOutputKernel_norm_le (σ : Equiv.Perm (Fin (m+1)))
    (π : Equiv.Perm (Spins (m+1))) (d e z) : ‖trialActiveSpinOutputKernel σ π K d e z‖ ≤ C :=
  hC (π d) e (trialShellPerm σ z.1,z.2)

include hK in
theorem trialActiveSpinOutputKernel_support (σ : Equiv.Perm (Fin (m+1)))
    (π : Equiv.Perm (Spins (m+1))) (d e) {z} (hz : trialActiveSpinOutputKernel σ π K d e z ≠ 0) :
    (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R) := by
  obtain ⟨ho, hi⟩ := hK (π d) e hz
  refine ⟨fun i => ?_, hi⟩
  have h := ho (σ.symm i)
  change ‖trialShellPerm σ z.1 (σ.symm i)‖ ≤ R at h
  simpa only [trialShellPerm_apply, Equiv.apply_symm_apply] using h

private theorem spatialTrialActiveSpinRow_inputIndexPerm
    (π : Equiv.Perm (Spins (n+2))) (u : TrialActiveSpinL2 τ (n+2)) :
    spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0 (trialActiveSpinIndexPerm τ π u) =
      spatialTrialActiveSpinRow c τ hE hR (fun d e => hmK d (π.symm e))
        (fun d e => hC d (π.symm e)) (fun d e => hK d (π.symm e)) 0 u := by
  let eo := trialSpinComponentEquiv (I := Spins (m+1)) (τ.prod (volume : Measure (Shell (m+1))))
  let ei := trialSpinComponentEquiv (I := Spins (n+2)) (τ.prod (volume : Measure (Shell (n+2))))
  apply eo.injective
  apply (WithLp.equiv 2 _).injective
  funext d
  change eo (eo.symm (spatialTrialSpinRow c τ hE hR hmK hC hK 0 (ei (trialActiveSpinIndexPerm τ π u)))) d =
    eo (eo.symm (spatialTrialSpinRow c τ hE hR (fun d e => hmK d (π.symm e))
      (fun d e => hC d (π.symm e)) (fun d e => hK d (π.symm e)) 0 (ei u))) d
  simp only [eo.apply_symm_apply, spatialTrialSpinRow_apply, ei, trialSpinComponentEquiv_indexPerm]
  exact Fintype.sum_equiv π _ _ fun j => by simp only [Equiv.symm_apply_apply]

/-- The input permutation is absorbed into the coefficient on the same
physical conserved-momentum fibre. The spin permutation reindexes the
finite spin sum. -/
theorem spatialTrialActiveSpinRow_inputPerm (σ : Equiv.Perm (Fin (n+2)))
    (π : Equiv.Perm (Spins (n+2))) (u : TrialActiveSpinL2 τ (n+2)) :
    spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0 (trialActiveSpinPerm τ σ π u) =
      spatialTrialActiveSpinRow c τ hE hR (trialActiveSpinInputKernel_measurable hmK σ π)
        (trialActiveSpinInputKernel_norm_le hC σ π) (trialActiveSpinInputKernel_support hK σ π) 0 u := by
  change spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0
    (trialActiveSpinMomentumPerm τ σ (trialActiveSpinIndexPerm τ π u)) = _
  rw [spatialTrialActiveSpinRow_relabel]
  exact spatialTrialActiveSpinRow_inputIndexPerm c τ hE hR (relabelledSpinKernel_measurable hmK σ)
    (relabelledSpinKernel_norm_le hC σ) (relabelledSpinKernel_support hK σ) π u

/-- Apply the outgoing permutation on the original measured Cartesian
output by reindexing the coefficient on the same spatial total. -/
theorem spatialTrialActiveSpinRow_outputPerm (σ : Equiv.Perm (Fin (m+1)))
    (π : Equiv.Perm (Spins (m+1))) (u : TrialActiveSpinL2 τ (n+2)) :
    trialActiveSpinPerm τ σ π (spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0 u) =
      spatialTrialActiveSpinRow c τ hE hR (trialActiveSpinOutputKernel_measurable hmK σ π)
        (trialActiveSpinOutputKernel_norm_le hC σ π) (trialActiveSpinOutputKernel_support hK σ π) 0 u := by
  let ρ := (τ.prod (trialSpatialMeasure c)).prod (volume : Measure (Shell m))
  let e := spectatorOutgoing c (S := S) (m := m)
  let U := spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0 u
  let hmJ := trialActiveSpinOutputKernel_measurable hmK σ π
  let hCJ := trialActiveSpinOutputKernel_norm_le hC σ π
  let hJ := trialActiveSpinOutputKernel_support hK σ π
  let V := spatialTrialActiveSpinRow c τ hE hR hmJ hCJ hJ 0 u
  let f := e.trans ((spinMomentumPerm σ).trans e.symm)
  have he := spectatorOutgoing_preserving c τ (m := m)
  have hf : MeasurePreserving f ρ ρ := (he.symm e).comp ((spinMomentumPerm_preserving τ σ).comp he)
  have hfe (y : (S × Space3) × Shell m) :
      e (f y) = spinMomentumPerm σ (e y) := by
    change e (e.symm (spinMomentumPerm σ (e y))) = _
    rw [e.apply_symm_apply]
  have hcoord (y : (S × Space3) × Shell m) :
      atSpatial c y.1.2 (trialSpatialFibrePerm c y.1.2 σ y.2) =
        trialShellPerm σ (atSpatial c y.1.2 y.2) :=
    (atSpatial_trialSpatialFibrePerm c y.1.2 σ y.2).trans
      (funext (trialShellPerm_apply σ (atSpatial c y.1.2 y.2))).symm
  have hfy (y : (S × Space3) × Shell m) :
      f y = (y.1,trialSpatialFibrePerm c y.1.2 σ y.2) := by
    apply e.injective
    rw [hfe]
    change (y.1.1, trialShellPerm σ (atSpatial c y.1.2 y.2)) =
      (y.1.1, atSpatial c y.1.2 (trialSpatialFibrePerm c y.1.2 σ y.2))
    rw [hcoord]
  have hU := he.quasiMeasurePreserving.ae (trialActiveSpinPerm_ae τ σ π U)
  have h₁ := hf.quasiMeasurePreserving.ae
    (ae_all_iff.mpr (spatialTrialActiveSpinRow_ae_eq c τ hE hR hmK hC hK 0 u))
  have h₂ := ae_all_iff.mpr (spatialTrialActiveSpinRow_ae_eq c τ hE hR hmJ hCJ hJ 0 u)
  have hEq : ∀ᵐ y ∂ρ, trialActiveSpinPerm τ σ π U (e y) = V (e y) := by
    filter_upwards [hU, h₁, h₂] with y hyu hy₁ hy₂
    ext d
    have h₃ := hyu d
    change trialActiveSpinPerm τ σ π U (e y) d = U (spinMomentumPerm σ (e y)) (π d) at h₃
    change trialActiveSpinPerm τ σ π U (e y) d = V (e y) d
    rw [h₃, ← hfe]
    change U ((f y).1.1, atSpatial c (f y).1.2 (f y).2) (π d) =
      V (y.1.1,atSpatial c y.1.2 y.2) d
    rw [hy₁ (π d), hy₂ d]
    simp only [hfy y, zero_mul, neg_zero, show cis 0 = 1 by simp [cis], one_mul,
      trialActiveSpinOutputKernel, hcoord y]
  apply Lp.ext
  filter_upwards [(he.symm e).quasiMeasurePreserving.ae hEq] with y hy
  simpa only [e.apply_symm_apply] using hy

end QG.Scalar.Scattering
