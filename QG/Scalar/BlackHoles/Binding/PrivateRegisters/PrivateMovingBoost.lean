import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingRotate

/-! Rest rotations of the assembled marked Bose occupation waves. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Canonical.MovingProduct
open QG.ScalarModel.BH hiding Base
open scoped Classical

namespace QG.Scalar.Binding.PrivateMovingBoost

open BindingSourceRotation (spinWeight spinMix)
open MovingFillingFamilies (ActiveCell)
open MovingBlockSymmetrization
open QG.Canonical.ReserveFibre (symmetrization)
open MovingAttachmentRotation (restLift sectionRotate tripleRotate)
open PrivateSchedule (Schedule digits)
open private Momenta momentumMeasure spinWeight_toScalar spinWeight_append
  appendBlocks_rotate spinMix_perm from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentRotation
open private appendBlocks appendMeasurableEquiv appendBlocks_preserving from
  QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open private piece from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOccupationAssembly

private theorem spinMix_ordered {n h l : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (g : Momenta n h l → Spins n → Spins l → ℂ) (q : Momenta n h l)
    (t : Spins n) (s : Spins h) (f : Spins l) :
    spinMix R (orderedCoefficient g (appendBlocks n h l q)) (appendBlocks n h l (t, s, f)) =
      if s = (fun _ => sc) then
        ∑ η : Spins n, ∑ ρ : Spins l, (spinWeight R t η * spinWeight R f ρ) * g q η ρ
      else 0 := by
  unfold spinMix
  rw [← Equiv.sum_comp (appendBlocks n h l)]
  simp only [Fintype.sum_prod_type, spinWeight_append, orderedCoefficient, Equiv.symm_apply_apply]
  have he (η : Spins n) (s' : Spins h) (ρ : Spins l) :
      spinWeight R t η * (spinWeight R s s' * spinWeight R f ρ) *
        (if s' = (fun _ => sc) then g q η ρ else 0) =
      if s' = (fun _ => sc) then
        spinWeight R t η * (spinWeight R s (fun _ => sc) * spinWeight R f ρ) * g q η ρ
      else 0 := by
    by_cases hs : s' = fun _ => sc
    · subst s'
      simp
    · simp [hs]
  simp_rw [he]
  by_cases hs : s = fun _ => sc
  · simp only [ite_eq_left hs, spinWeight_toScalar, one_mul]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp [spinWeight_toScalar, hs]

private theorem orderedCoefficient_rotate {n h l : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {g g' : Momenta n h l → Spins n → Spins l → ℂ}
    (he : ∀ᵐ q ∂momentumMeasure n h l, ∀ t f,
      g' q t f = ∑ η : Spins n, ∑ ρ : Spins l,
        (spinWeight R t η * spinWeight R f ρ) * g (tripleRotate R.symm q) η ρ) :
    ∀ᵐ k : Shell (n + (h + l)) ∂volume, ∀ σ,
      orderedCoefficient g' k σ = spinMix R
        (orderedCoefficient g (vacancyShellIsometry R.symm _ k)) σ := by
  let e := appendMeasurableEquiv n h l
  have hμ : MeasurePreserving e (momentumMeasure n h l) volume := appendBlocks_preserving n h l
  rw [← hμ.map_eq, e.measurableEmbedding.ae_map_iff]
  filter_upwards [he] with q hq σ
  obtain ⟨⟨t, s, f⟩, rfl⟩ := (appendBlocks n h l).surjective σ
  change orderedCoefficient g' (appendBlocks n h l q) (appendBlocks n h l (t,s,f)) =
    spinMix R (orderedCoefficient g (vacancyShellIsometry R.symm _ (appendBlocks n h l q)))
      (appendBlocks n h l (t,s,f))
  rw [appendBlocks_rotate, spinMix_ordered]
  simp only [orderedCoefficient, Equiv.symm_apply_apply, hq]

private theorem assemble_rotate {n h l : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {g g' : Momenta n h l → Spins n → Spins l → ℂ}
    (he : ∀ᵐ q ∂momentumMeasure n h l, ∀ t f,
      g' q t f = ∑ η : Spins n, ∑ ρ : Spins l,
        (spinWeight R t η * spinWeight R f ρ) * g (tripleRotate R.symm q) η ρ) :
    ∀ᵐ k : Shell (n + (h + l)) ∂volume, ∀ σ,
      assemble (orderedCoefficient g') k σ = spinMix R
        (assemble (orderedCoefficient g) (vacancyShellIsometry R.symm _ k)) σ := by
  have hp (π : Equiv.Perm (Fin (n + (h + l)))) :=
    (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae (orderedCoefficient_rotate R he)
  filter_upwards [ae_all_iff.mpr hp] with k hk σ
  let w (π : Equiv.Perm (Fin (n + (h + l)))) (η : Spins (n + (h + l))) :=
    orderedCoefficient g (vacancyShellIsometry R.symm _ k ∘ π) (η ∘ π)
  change (symmetrization n h l : ℂ) *
    ((∑ π : Equiv.Perm (Fin (n + (h + l))), orderedCoefficient g' (k ∘ π) (σ ∘ π)) / _) =
    spinMix R (fun η => (symmetrization n h l : ℂ) * ((∑ π, w π η) / _)) σ
  have hπ (π : Equiv.Perm (Fin (n + (h + l)))) :
      orderedCoefficient g' (k ∘ π) (σ ∘ π) = spinMix R (w π) σ :=
    (hk π (σ ∘ π)).trans (spinMix_perm R _ π σ)
  simp only [hπ, spinMix, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun π _ => by ring

private theorem occupationSector_rotate {h : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {g g' : OccupationCoefficients h}
    (he : ∀ n l, ∀ᵐ q ∂momentumMeasure n h l, ∀ t f,
      g' n l q t f = ∑ η : Spins n, ∑ ρ : Spins l,
        (spinWeight R t η * spinWeight R f ρ) * g n l (tripleRotate R.symm q) η ρ)
    (d : ℕ) : ∀ᵐ k : Shell d ∂volume, ∀ σ,
      occupationSector g' d k σ =
        spinMix R (occupationSector g d (vacancyShellIsometry R.symm d k)) σ := by
  have hp (q : Counts h d) : ∀ᵐ k : Shell d ∂volume, ∀ σ,
      piece g' q k σ = spinMix R (piece g q (vacancyShellIsometry R.symm d k)) σ := by
    rcases q with ⟨⟨n,l⟩,rfl⟩
    exact assemble_rotate R (he n l)
  filter_upwards [ae_all_iff.mpr hp] with k hk σ
  simp only [occupationSector, Finset.sum_apply, hk, spinMix, Finset.mul_sum]
  exact Finset.sum_comm

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
  (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)

/-- The physical attachment on the actual marked code intertwines rest
rotations of the joint Bochner section and of the full Fock vector. -/
theorem attach_rotate (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (v v' : MovingCellCoefficients.State a.val c S.first (digits S m))
    (hv : MovingCellSections.curry x v' = sectionRotate x a.val A hA (digits S m)
      (MovingCellSections.curry x v))
    (hg : AdmissibleOccupations (movingBands c a.val.scale) (PrivateMovingBridge.raw S hm a v))
    (hg' : AdmissibleOccupations (movingBands c a.val.scale) (PrivateMovingBridge.raw S hm a v')) :
    attachOccupations x.F (movingBands_disjoint c a.val.scale) hg' =
      x.F.boost A (attachOccupations x.F (movingBands_disjoint c a.val.scale) hg) := by
  let w := attachOccupations x.F (movingBands_disjoint c a.val.scale) hg
  let w' := attachOccupations x.F (movingBands_disjoint c a.val.scale) hg'
  let R := (restLift A hA).momentum
  change w' = x.F.boost A w
  apply (RowTableSpectrum.sectors x).ext
  intro d
  change x.F.wave d w' =ᵐ[volume] x.F.wave d (x.F.boost A w)
  have hL : x.F.wave d w =ᵐ[volume] occupationSector (PrivateMovingBridge.raw S hm a v) d :=
    attachOccupations_wave x.F (movingBands_disjoint c a.val.scale) hg d
  have hR : x.F.wave d w' =ᵐ[volume] occupationSector (PrivateMovingBridge.raw S hm a v') d :=
    attachOccupations_wave x.F (movingBands_disjoint c a.val.scale) hg' d
  have hO := occupationSector_rotate R (PrivateMovingRotate.raw_rotate S hm a A hA v v' hv) d
  filter_upwards [(vacancyShellIsometry_measurePreserving R.symm d).quasiMeasurePreserving.ae hL,
    hR, hO, BindingSourceRotation.wave_boost_rest x.F A hA d w] with k hl hr ho hb
  funext σ
  change x.F.wave d w (vacancyShellIsometry R.symm d k) =
    occupationSector (PrivateMovingBridge.raw S hm a v) d (vacancyShellIsometry R.symm d k) at hl
  exact (congrFun hr σ).trans ((ho σ).trans ((congrArg (fun u => spinMix R u σ) hl).symm.trans
    (hb σ).symm))

end QG.Scalar.Binding.PrivateMovingBoost
