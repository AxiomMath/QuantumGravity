import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSpatialRelabel
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairPhysical

/-! Change active Cartesian slots before invoking split-pair decay. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open Canonical.CellFrame (atSpatial)
open private trialShellSnoc from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianRow
open private spectatorIncoming spectatorIncoming_preserving spectatorOutgoing spectatorOutgoing_preserving
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private atSpatial_eq_snoc from QG.Scalar.Scattering.Reserves.ReserveSpatialFibre

variable {S : Type*} [MeasurableSpace S]

private def splitIncomingPerm (c : Constants) (P : Space3) {n : ℕ}
    (σ : Equiv.Perm (Fin (n+2))) : Shell n × Space3 ≃ᵐ Shell n × Space3 :=
  (trialShellSnoc n).trans ((trialSpatialFibrePermEquiv c P σ).trans (trialShellSnoc n).symm)

private theorem splitIncomingPerm_preserving (c : Constants) (P : Space3) {n : ℕ}
    (σ : Equiv.Perm (Fin (n+2))) :
    MeasurePreserving (splitIncomingPerm c P σ)
      ((volume : Measure (Shell n)).prod (volume : Measure Space3))
      ((volume : Measure (Shell n)).prod (volume : Measure Space3)) :=
  let h := shell_snoc_volume_preserving n
  (h.symm (trialShellSnoc n)).comp ((trialSpatialFibrePerm_measurePreserving c P σ).comp h)

private theorem atSpatial_splitIncomingPerm (c : Constants) (P : Space3) {n : ℕ}
    (σ : Equiv.Perm (Fin (n+2))) (x : Shell n × Space3) :
    atSpatial c P (trialShellSnoc n (splitIncomingPerm c P σ x)) =
      trialShellPerm σ (atSpatial c P (trialShellSnoc n x)) := by
  change atSpatial c P (trialShellSnoc n ((trialShellSnoc n).symm
    (trialSpatialFibrePerm c P σ (trialShellSnoc n x)))) = _
  rw [(trialShellSnoc n).apply_symm_apply, atSpatial_trialSpatialFibrePerm]
  funext i
  rw [trialShellPerm_apply]

private def spinMomentumPerm {j : ℕ} (σ : Equiv.Perm (Fin j)) : S × Shell j ≃ᵐ S × Shell j :=
  (MeasurableEquiv.refl S).prodCongr (trialShellPerm σ)

private theorem spinMomentumPerm_preserving (τ : Measure S) [SFinite τ] {j : ℕ}
    (σ : Equiv.Perm (Fin j)) :
    MeasurePreserving (spinMomentumPerm (S := S) σ) (τ.prod volume) (τ.prod volume) :=
  (MeasurePreserving.id τ).prod (trialShellPerm_measurePreserving σ)

/-- Reindex the momenta of the incoming spin components. Spin indices may
remain fixed because each spin column has its own arbitrary coefficient. -/
def trialActiveSpinMomentumPerm (τ : Measure S) [SFinite τ] {j : ℕ} (σ : Equiv.Perm (Fin j)) :
    TrialActiveSpinL2 τ j →ₗᵢ[ℂ] TrialActiveSpinL2 τ j :=
  Lp.compMeasurePreservingₗᵢ ℂ (spinMomentumPerm σ) (spinMomentumPerm_preserving τ σ)

theorem trialActiveSpinMomentumPerm_ae (τ : Measure S) [SFinite τ] {j : ℕ}
    (σ : Equiv.Perm (Fin j)) (u : TrialActiveSpinL2 τ j) :
    trialActiveSpinMomentumPerm τ σ u =ᵐ[τ.prod (volume : Measure (Shell j))]
      fun z => u (z.1, trialShellPerm σ z.2) :=
  Lp.coeFn_compMeasurePreserving u (spinMomentumPerm_preserving τ σ)

variable (c : Constants) (τ : Measure S) [SFinite τ] {m n : ℕ} {R C : ℝ} {E : S → ℝ}
variable {K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ}
variable (hE : Measurable E) (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

private def relabelledSpinKernel (σ : Equiv.Perm (Fin (n+2)))
    (K : Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ) :
    Spins (m+1) → Spins (n+2) → Shell (m+1) × Shell (n+2) → ℂ :=
  fun d e z => K d e (z.1,trialShellPerm σ⁻¹ z.2)

include hmK in
private theorem relabelledSpinKernel_measurable (σ : Equiv.Perm (Fin (n+2))) (d e) :
    Measurable (relabelledSpinKernel σ K d e) :=
  (hmK d e).comp (measurable_fst.prodMk ((trialShellPerm σ⁻¹).measurable.comp measurable_snd))

include hC in
private theorem relabelledSpinKernel_norm_le (σ : Equiv.Perm (Fin (n+2))) (d e z) :
    ‖relabelledSpinKernel σ K d e z‖ ≤ C :=
  hC d e (z.1,trialShellPerm σ⁻¹ z.2)

include hK in
private theorem relabelledSpinKernel_support (σ : Equiv.Perm (Fin (n+2))) (d e) {z}
    (hz : relabelledSpinKernel σ K d e z ≠ 0) :
    (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R) := by
  obtain ⟨ho, hi⟩ := hK d e hz
  refine ⟨ho, fun i => ?_⟩
  have h := hi (σ i)
  change ‖trialShellPerm σ⁻¹ z.2 (σ i)‖ ≤ R at h
  rw [trialShellPerm_apply] at h
  change ‖z.2 (σ.symm (σ i))‖ ≤ R at h
  simpa only [Equiv.symm_apply_apply] using h

private theorem trialShellPerm_inv_cancel {j : ℕ} (σ : Equiv.Perm (Fin j)) (q : Shell j) :
    trialShellPerm σ⁻¹ (trialShellPerm σ q) = q := by
  funext i
  simp only [trialShellPerm_apply]
  exact congrArg q (σ.apply_symm_apply i)

/-- A change of variables on the original relative fibre transfers the
incoming slot permutation to the coefficient at zero time. -/
theorem spatialTrialActiveSpinRow_relabel (σ : Equiv.Perm (Fin (n+2))) (u : TrialActiveSpinL2 τ (n+2)) :
    spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0 (trialActiveSpinMomentumPerm τ σ u) =
      spatialTrialActiveSpinRow c τ hE hR (relabelledSpinKernel_measurable hmK σ)
        (relabelledSpinKernel_norm_le hC σ) (relabelledSpinKernel_support hK σ) 0 u := by
  let ρ := (τ.prod (trialSpatialMeasure c)).prod (volume : Measure (Shell m))
  let e := spectatorOutgoing c (S := S) (m := m)
  let u' := trialActiveSpinMomentumPerm τ σ u
  let J := relabelledSpinKernel σ K
  have hmJ := relabelledSpinKernel_measurable hmK σ
  have hCJ := relabelledSpinKernel_norm_le hC σ
  have hJ := relabelledSpinKernel_support hK σ
  have hOut := spectatorOutgoing_preserving c τ (m := m)
  have hRow : ∀ᵐ y ∂ρ,
      spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0 u' (e y) =
        spatialTrialActiveSpinRow c τ hE hR hmJ hCJ hJ 0 u (e y) := by
    have hin := (spectatorIncoming_preserving c τ (n := n)).quasiMeasurePreserving.ae
      (trialActiveSpinMomentumPerm_ae τ σ u)
    have hf := (quasiMeasurePreserving_fst (ν := (volume : Measure (Shell m)))).ae
      (ae_ae_of_ae_prod hin)
    have h₁ := ae_all_iff.mpr (spatialTrialActiveSpinRow_ae_eq c τ hE hR hmK hC hK 0 u')
    have h₂ := ae_all_iff.mpr (spatialTrialActiveSpinRow_ae_eq c τ hE hR hmJ hCJ hJ 0 u)
    filter_upwards [h₁, h₂, hf] with y hy₁ hy₂ hyin
    ext d
    change spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0 u' (y.1.1, atSpatial c y.1.2 y.2) d =
      spatialTrialActiveSpinRow c τ hE hR hmJ hCJ hJ 0 u (y.1.1, atSpatial c y.1.2 y.2) d
    rw [hy₁ d, hy₂ d]
    simp only [zero_mul, neg_zero, show cis 0 = 1 by simp [cis], one_mul]
    apply Finset.sum_congr rfl
    intro j _
    let f (x : Shell n × Space3) :=
      J d j (atSpatial c y.1.2 y.2, atSpatial c y.1.2 (trialShellSnoc n x)) *
        u (y.1.1, atSpatial c y.1.2 (trialShellSnoc n x)) j
    change _ = ∫ z, f z ∂(volume : Measure (Shell n)).prod volume
    rw [← (splitIncomingPerm_preserving c y.1.2 σ).integral_comp' f]
    apply integral_congr_ae
    filter_upwards [hyin] with z hz
    have hz' := congrArg (fun w : EuclideanSpace ℂ (Spins (n+2)) => w j) hz
    change u' (y.1.1, atSpatial c y.1.2 (trialShellSnoc n z)) j =
      u (y.1.1, trialShellPerm σ (atSpatial c y.1.2 (trialShellSnoc n z))) j at hz'
    change K d j (_, atSpatial c y.1.2 (trialShellSnoc n z)) *
      u' (y.1.1, atSpatial c y.1.2 (trialShellSnoc n z)) j = f (splitIncomingPerm c y.1.2 σ z)
    rw [hz']
    simp only [f, atSpatial_splitIncomingPerm, J, relabelledSpinKernel, trialShellPerm_inv_cancel]
  apply Lp.ext
  filter_upwards [(hOut.symm e).quasiMeasurePreserving.ae hRow] with y hy
  simpa only [e.apply_symm_apply] using hy

variable {s : ℕ} {v : S × Shell n → Shell s} (hv : Measurable v) (p : SignedPhasePartition s)
variable (g₁ g₂ : Finset (Fin s)) (ε η : Bool)

/-- The same split-row limit after any incoming Cartesian slot permutation.
The selected split pair is the last pair in the reordered list. -/
theorem spatialTrialActiveSpinRow_relabelledSignedSplitPair_tendsto
    (σ : Equiv.Perm (Fin (n+2))) (ϑ : Cutoff) (u : TrialActiveSpinL2 τ (n+2)) :
    Tendsto (fun t => spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0
      (trialActiveSpinMomentumPerm τ σ
        (signedSplitPairActiveSpinPhase c τ hv p g₁ g₂ ε η t u))) (cocompact ℝ) (𝓝 0) := by
  have h := spatialTrialActiveSpinRow_signedSplitPair_tendsto c τ hv p g₁ g₂ ε η hE hR
    (relabelledSpinKernel_measurable hmK σ) (relabelledSpinKernel_norm_le hC σ)
    (relabelledSpinKernel_support hK σ) ϑ u
  exact h.congr' (Eventually.of_forall fun t =>
    (spatialTrialActiveSpinRow_relabel c τ hE hR hmK hC hK σ
      (signedSplitPairActiveSpinPhase c τ hv p g₁ g₂ ε η t u)).symm)

/-- The momenta used by the attached partition. The first `n` entering
momenta may be mixed with the spectators by `v`. -/
def splitPairPartitionMomenta {n s : ℕ} (v : S × Shell n → Shell s)
    (z : S × Shell (n+2)) : Shell (s+2) :=
  Fin.append (v (z.1,fun i => z.2 i.castSucc.castSucc))
    ![z.2 (Fin.last n).castSucc,z.2 (Fin.last (n+1))]

omit [MeasurableSpace S] in
private theorem splitPairPartitionMomenta_atSpatial (c : Constants) {n s : ℕ}
    (v : S × Shell n → Shell s) (z : (S × Space3) × (Shell n × Space3)) :
    splitPairPartitionMomenta v (z.1.1, atSpatial c z.1.2 (Fin.snoc z.2.1 z.2.2)) =
      Fin.append (v (z.1.1,z.2.1)) ![z.2.2,trialPairTotal c z.1.2 z.2.1 - z.2.2] := by
  simp only [splitPairPartitionMomenta, atSpatial_eq_snoc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.sum_univ_castSucc, trialPairTotal, sub_add_eq_sub_sub]

/-- Relabel the momenta in the literal split phase on the original
Cartesian carrier. The input wave function keeps its original slots. -/
def signedSplitPairRelabelledSpinPhase (σ : Equiv.Perm (Fin (n+2))) (t : ℝ) :
    TrialActiveSpinL2 τ (n+2) →L[ℂ] TrialActiveSpinL2 τ (n+2) :=
  (trialActiveSpinMomentumPerm τ σ).toContinuousLinearMap.comp
    ((signedSplitPairActiveSpinPhase c τ hv p g₁ g₂ ε η t).comp
      (trialActiveSpinMomentumPerm τ σ⁻¹).toContinuousLinearMap)

theorem signedSplitPairRelabelledSpinPhase_norm (σ : Equiv.Perm (Fin (n+2)))
    (t : ℝ) (u : TrialActiveSpinL2 τ (n+2)) :
    ‖signedSplitPairRelabelledSpinPhase c τ hv p g₁ g₂ ε η σ t u‖ = ‖u‖ := by
  change ‖trialActiveSpinMomentumPerm τ σ (signedSplitPairActiveSpinPhase c τ hv p g₁ g₂ ε η t
    (trialActiveSpinMomentumPerm τ σ⁻¹ u))‖ = ‖u‖
  rw [LinearIsometry.norm_map, signedSplitPairActiveSpinPhase_norm, LinearIsometry.norm_map]

private theorem signedSplitPairActiveSpinPhase_cartesian_ae (t : ℝ)
    (u : TrialActiveSpinL2 τ (n+2)) (d : Spins (n+2)) :
    (fun z => signedSplitPairActiveSpinPhase c τ hv p g₁ g₂ ε η t u z d)
      =ᵐ[τ.prod (volume : Measure (Shell (n+2)))] fun z =>
        signedPhaseFactor c (signedPhaseAttachSplitPair p g₁ g₂ ε η) t
          (splitPairPartitionMomenta v z) * u z d := by
  let e := spectatorIncoming c (S := S) (n := n)
  have he := spectatorIncoming_preserving c τ (n := n)
  have h : ∀ᵐ z ∂(τ.prod (trialSpatialMeasure c)).prod
      ((volume : Measure (Shell n)).prod (volume : Measure Space3)),
      signedSplitPairActiveSpinPhase c τ hv p g₁ g₂ ε η t u (e z) d =
        signedPhaseFactor c (signedPhaseAttachSplitPair p g₁ g₂ ε η) t
          (splitPairPartitionMomenta v (e z)) * u (e z) d := by
    filter_upwards [signedSplitPairActiveSpinPhase_ae c τ hv p g₁ g₂ ε η t u d] with z hz
    change signedSplitPairActiveSpinPhase c τ hv p g₁ g₂ ε η t u (e z) d =
      signedPhaseFactor c (signedPhaseAttachSplitPair p g₁ g₂ ε η) t
        (splitPairPartitionMomenta v (z.1.1, atSpatial c z.1.2 (Fin.snoc z.2.1 z.2.2))) * u (e z) d
    rw [splitPairPartitionMomenta_atSpatial]
    exact hz
  filter_upwards [(he.symm e).quasiMeasurePreserving.ae h] with z hz
  simpa only [e.apply_symm_apply] using hz

/-- Pointwise phase formula in the original physical Cartesian measure. -/
theorem signedSplitPairRelabelledSpinPhase_ae (σ : Equiv.Perm (Fin (n+2)))
    (t : ℝ) (u : TrialActiveSpinL2 τ (n+2)) (d : Spins (n+2)) :
    (fun z => signedSplitPairRelabelledSpinPhase c τ hv p g₁ g₂ ε η σ t u z d)
      =ᵐ[τ.prod (volume : Measure (Shell (n+2)))] fun z =>
        signedPhaseFactor c (signedPhaseAttachSplitPair p g₁ g₂ ε η) t
          (splitPairPartitionMomenta v (z.1,trialShellPerm σ z.2)) * u z d := by
  let v' := trialActiveSpinMomentumPerm τ σ⁻¹ u
  let w := signedSplitPairActiveSpinPhase c τ hv p g₁ g₂ ε η t v'
  have hperm := (spinMomentumPerm_preserving τ σ).quasiMeasurePreserving
  have hw := hperm.ae (signedSplitPairActiveSpinPhase_cartesian_ae c τ hv p g₁ g₂ ε η t v' d)
  have hv' := hperm.ae (trialActiveSpinMomentumPerm_ae τ σ⁻¹ u)
  filter_upwards [trialActiveSpinMomentumPerm_ae τ σ w, hw, hv'] with z hz hzw hzv
  change trialActiveSpinMomentumPerm τ σ w z d = _
  rw [hz]
  change w (z.1, trialShellPerm σ z.2) d =
    signedPhaseFactor c (signedPhaseAttachSplitPair p g₁ g₂ ε η) t
      (splitPairPartitionMomenta v (z.1, trialShellPerm σ z.2)) * v' (z.1, trialShellPerm σ z.2) d at hzw
  change v' (z.1, trialShellPerm σ z.2) = u (z.1, trialShellPerm σ⁻¹ (trialShellPerm σ z.2)) at hzv
  rw [hzw, hzv, trialShellPerm_inv_cancel]

theorem spatialTrialActiveSpinRow_signedSplitPairRelabelled_tendsto
    (σ : Equiv.Perm (Fin (n+2))) (ϑ : Cutoff) (u : TrialActiveSpinL2 τ (n+2)) :
    Tendsto (fun t => spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0
      (signedSplitPairRelabelledSpinPhase c τ hv p g₁ g₂ ε η σ t u)) (cocompact ℝ) (𝓝 0) :=
  spatialTrialActiveSpinRow_relabelledSignedSplitPair_tendsto c τ hE hR hmK hC hK hv p g₁ g₂ ε η σ ϑ
    (trialActiveSpinMomentumPerm τ σ⁻¹ u)

end QG.Scalar.Scattering
