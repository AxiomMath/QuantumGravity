import QG.Scalar.Scattering.Reserves.FourReserveAxialClasses
import QG.Scalar.Scattering.Reserves.PhysicalAxialCuts

/-! Returning conjugation on the internal Cartesian Hilbert space. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Scalar.Binding QG.Canonical
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open RadialDelay LogMass CellReserve CellFrame UpperClock
open BindingSourceBundle (InternalFibre OccupationFibre)
open BindingSourceFubini (Fibre)
open private fourOccupation from QG.Scalar.Scattering.Reserves.FourReserveAxialClasses
open private atSpatial_rotate from QG.Scalar.Scattering.Reserves.FourReserveCartesianSymmetry

private def scalarConjugation : ℂ →SL[starRingEnd ℂ] ℂ where
  toFun := conj
  map_add' := map_add (starRingEnd ℂ)
  map_smul' := map_mul (starRingEnd ℂ)
  cont := Complex.continuous_conj

private theorem shellNeg_measurePreserving (n : ℕ) :
    MeasurePreserving (Neg.neg : Shell n → Shell n) volume volume :=
  volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
    (fun _ => Measure.measurePreserving_neg _)

private def shellMate (n : ℕ) : Fibre n →SL[starRingEnd ℂ] Fibre n :=
  (scalarConjugation.compLpL 2 volume).comp
    (Lp.compMeasurePreservingₗᵢ ℂ Neg.neg (shellNeg_measurePreserving n)).toContinuousLinearMap

private theorem shellMate_ae {n : ℕ} (f : Fibre n) :
    shellMate n f =ᵐ[volume] fun q => conj (f (-q)) := by
  filter_upwards [(scalarConjugation.coeFn_compLpL
    (Lp.compMeasurePreserving Neg.neg (shellNeg_measurePreserving n) f)),
    Lp.coeFn_compMeasurePreserving f (shellNeg_measurePreserving n)] with q h₁ h₂
  exact h₁.trans (congrArg scalarConjugation h₂)

private theorem shellMate_norm_le {n : ℕ} (f : Fibre n) : ‖shellMate n f‖ ≤ ‖f‖ := by
  have h : ‖scalarConjugation‖ ≤ 1 := scalarConjugation.opNorm_le_bound zero_le_one
    (fun z => by simp [scalarConjugation])
  change ‖(scalarConjugation.compLpL 2 volume)
    (Lp.compMeasurePreserving Neg.neg (shellNeg_measurePreserving n) f)‖ ≤ ‖f‖
  apply ((scalarConjugation.compLpL 2 volume).le_opNorm _).trans
  rw [Lp.norm_compMeasurePreserving f (shellNeg_measurePreserving n)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((scalarConjugation.norm_compLpL_le).trans h)

private def lpConjugation {I : Type*} {E : I → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    (J : ∀ i, E i →SL[starRingEnd ℂ] E i) (hJ : ∀ i v, ‖J i v‖ ≤ ‖v‖) :
    lp E 2 →SL[starRingEnd ℂ] lp E 2 := by
  let L : lp E 2 →ₛₗ[starRingEnd ℂ] lp E 2 :=
    { toFun := fun v => ⟨fun i => J i (v i), (lp.memℓp v).mono' (fun i => hJ i (v i))⟩
      map_add' := fun u v => lp.ext (funext (fun i => (J i).map_add (u i) (v i)))
      map_smul' := fun z v => lp.ext (funext (fun i => (J i).map_smulₛₗ z (v i))) }
  exact L.mkContinuous 1 fun v => by
    rw [one_mul]
    exact lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) (fun i => hJ i (v i))

private def occupationMate (n : ℕ) : OccupationFibre n →SL[starRingEnd ℂ] OccupationFibre n :=
  lpConjugation (fun _ => shellMate n) (fun _ => shellMate_norm_le)

/-- Conjugate reversal of the free-leg variables, at the reflected base
momentum. -/
def internalFibreMate : InternalFibre →SL[starRingEnd ℂ] InternalFibre :=
  lpConjugation occupationMate (fun n f =>
    lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) (fun σ => shellMate_norm_le (f σ)))

theorem internalFibreMate_ae (v : InternalFibre) (n : ℕ) (σ : Spins (n+1)) :
    internalFibreMate v n σ =ᵐ[volume] fun q => conj (v n σ (-q)) :=
  shellMate_ae (v n σ)

theorem internalFibreMate_involutive : Function.Involutive internalFibreMate := by
  intro v
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  apply Lp.ext
  filter_upwards [internalFibreMate_ae (internalFibreMate v) n σ,
    (shellNeg_measurePreserving n).quasiMeasurePreserving.ae (internalFibreMate_ae v n σ)]
    with q h₁ h₂
  change internalFibreMate v n σ (-q) = conj (v n σ (-(-q))) at h₂
  rw [h₁, h₂, Complex.conj_conj, neg_neg]

theorem norm_internalFibreMate (v : InternalFibre) : ‖internalFibreMate v‖ = ‖v‖ := by
  have hl (u : InternalFibre) : ‖internalFibreMate u‖ ≤ ‖u‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro n
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro σ
    exact shellMate_norm_le (u n σ)
  refine le_antisymm (hl v) ?_
  have h := hl (internalFibreMate v)
  rw [internalFibreMate_involutive v] at h
  exact h

/-- The fitted cut at the reflected total returns to the same fitted cut. -/
theorem fittedInternalCut_mate {c : Constants} {x : Realized c} {M : UpperMesh}
    {ϑ : Cutoff} (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (P : Space3) (v : InternalFibre) :
    internalFibreMate (fittedInternalCut d V A (-P) v) =
      fittedInternalCut d V A P (internalFibreMate v) := by
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  apply Lp.ext
  filter_upwards [internalFibreMate_ae (fittedInternalCut d V A (-P) v) n σ,
    fittedInternalCut_ae d V A P (internalFibreMate v) n σ, internalFibreMate_ae v n σ,
    (shellNeg_measurePreserving n).quasiMeasurePreserving.ae (fittedInternalCut_ae d V A (-P) v n σ)]
    with q h₁ h₂ h₃ h₄
  rw [h₁, h₂]
  change fittedInternalCut d V A (-P) v n σ (-q) =
    (atSpatial c (-P) ⁻¹' fittedRegion d V A (n+1)).indicator (v n σ) (-q) at h₄
  rw [h₄]
  have he : (-q) ∈ atSpatial c (-P) ⁻¹' fittedRegion d V A (n+1) ↔
      q ∈ atSpatial c P ⁻¹' fittedRegion d V A (n+1) := by
    let R : Space3 ≃ₗᵢ[ℝ] Space3 := LinearIsometryEquiv.neg ℝ
    change atSpatial c (R P) (R ∘ q) ∈ fittedRegion d V A (n+1) ↔
      atSpatial c P q ∈ fittedRegion d V A (n+1)
    rw [atSpatial_rotate]
    exact fittedRegion_rotate d V A R (atSpatial c P q)
  by_cases hq : q ∈ atSpatial c P ⁻¹' fittedRegion d V A (n+1)
  · rw [indicator_of_mem (he.mpr hq), indicator_of_mem hq, h₃]
  · rw [indicator_of_notMem (fun h => hq (he.mp h)), indicator_of_notMem hq, map_zero]

/-- The installed phased columns at opposite total momenta are related by the
actual internal returning conjugation. -/
theorem ae_fourReserveInternalColumn_mate (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ right s odd k,
      internalFibreMate (fourReserveInternalColumn c M ϑ j right s odd k (-P)) =
        fourReserveInternalColumn c M ϑ j right s odd k P := by
  have h (right : Bool) (s : ℤ) (odd : Bool) := ae_fourReserveInternalColumn_wave c M ϑ j right s odd
  have hw := ae_all_iff.mpr (fun right => ae_all_iff.mpr (fun s => ae_all_iff.mpr (h right s)))
  have hb := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hw
  filter_upwards [hw, hb] with P hP hneg hE right s odd k
  have hEneg : eligible c M j (-P) := by simpa only [eligible, neg_ne_zero, norm_neg] using hE
  let u := fourReserveInternalColumn c M ϑ j right s odd k (-P)
  let v := fourReserveInternalColumn c M ϑ j right s odd k P
  change internalFibreMate u = v
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  by_cases hn : n = 3
  · subst n
    apply Lp.ext
    filter_upwards [internalFibreMate_ae u 3 σ, hP right s odd hE k,
      (shellNeg_measurePreserving 3).quasiMeasurePreserving.ae (hneg right s odd hEneg k)]
      with q h₁ h₂ h₃
    change ∀ σ, u 3 σ (-q) = _ at h₃
    rw [h₁, h₂ σ, h₃ σ]
    exact fourReserveCartesianRealColumn_return c M ϑ j right s odd k P 3 q σ
  · have hu : u n = 0 := lp.single_apply_ne 2 3
      (fourOccupation (fourReserveHilbertColumn c M ϑ j right s odd k (-P))) hn
    have hv : v n = 0 := lp.single_apply_ne 2 3
      (fourOccupation (fourReserveHilbertColumn c M ϑ j right s odd k P)) hn
    change shellMate n (u n σ) = v n σ
    rw [hu, hv]
    exact map_zero _

end QG.Scalar.Scattering
