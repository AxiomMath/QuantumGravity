import QG.Scalar.Measurements.NullFaces.Operators.FaceBandwiseCoherent

/-! Passing the retained coherent products to every physical sector. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Boson
open private FaceModeSectorCoords faceModeProduct faceModeSectorSpan faceModeSectorCoords
  from QG.Scalar.Measurements.NullFaces.Operators.FaceModeSpace

variable {H : Hilbert} {hbar R a : ℝ} {d : ℕ}

private theorem faceExponential_family (u : Fin d → Amp) (c : Fin d → ℂ) (n : ℕ) :
    exponentialSector (∑ i, c i • u i) n =
      ∑ τ : Fin n → Fin d, ((Real.sqrt n.factorial : ℂ)⁻¹ * ∏ j, c (τ j)) •
        productSector (u ∘ τ) := by
  funext k i
  simp only [exponentialSector, productSector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply]
  rw [Fintype.prod_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.prod_mul_distrib]
  ring

private theorem faceModeProduct_combination_ae {u : Fin d → Amp} (hu : ∀ i, Amplitude (u i))
    (n : ℕ) (c : (Fin n → Fin d) → ℂ) (i : Spins n) :
    ⇑((∑ τ, c τ • faceModeProduct u n τ) i) =ᵐ[volume]
      fun k => (∑ τ, c τ • productSector (u ∘ τ)) k i := by
  simp only [Finset.sum_apply, Pi.smul_apply]
  have hTerm : ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ τ : Fin n → Fin d,
      (c τ • faceModeProduct u n τ i : Lp ℂ 2 volume) k = c τ * productSector (u ∘ τ) k i := by
    apply ae_all_iff.mpr
    intro τ
    have hProd := sqCoe (product_mem (fun j => hu (τ j)) i)
    filter_upwards [Lp.coeFn_smul (c τ) (faceModeProduct u n τ i), hProd] with k hk hp
    change faceModeProduct u n τ i k = productSector (u ∘ τ) k i at hp
    rw [hk, Pi.smul_apply, hp, smul_eq_mul]
  filter_upwards [hTerm, Lp.coeFn_finsetSum Finset.univ
    (fun τ : Fin n → Fin d => c τ • faceModeProduct u n τ i)] with k ht hs
  rw [hs]
  simp only [Finset.sum_apply, smul_eq_mul, ht]

private theorem faceModeSectorCoords_expansion (F : Fock H hbar) {u : Fin d → Amp}
    (hu : ∀ i, Amplitude (u i)) (v : H.E) (n : ℕ) (c : (Fin n → Fin d) → ℂ) :
    faceModeSectorCoords F n v = ∑ τ, c τ • faceModeProduct u n τ ↔
      F.wave n v =ᵐ[volume] ∑ τ, c τ • productSector (u ∘ τ) := by
  constructor
  · intro h
    refine (ae_all_iff.2 fun i : Spins n => ?_).mono fun _ hk => funext hk
    have hC := (faceFockSectors F).coordinate_ae ⟨n, i⟩ v
    change ⇑(faceModeSectorCoords F n v i) =ᵐ[volume] (fun k => F.wave n v k i) at hC
    rw [h] at hC
    exact hC.symm.trans (faceModeProduct_combination_ae hu n c i)
  · intro h
    funext i
    apply Lp.ext
    have hWave : (fun k => F.wave n v k i) =ᵐ[volume]
        (fun k => (∑ τ, c τ • productSector (u ∘ τ)) k i) :=
      h.mono fun _ hk => congrFun hk i
    exact ((faceFockSectors F).coordinate_ae ⟨n, i⟩ v).trans
      (hWave.trans (faceModeProduct_combination_ae hu n c i).symm)

/-- Removing both events leaves actual retained-mode product waves
on every particle sector of the original Fock vector. -/
theorem faceBandwise_surviving_waves (F : Fock H hbar) (M : FaceBandwiseOneBody hbar R a)
    (v : H.E) (n : ℕ) : ∃ c : (Fin n → Fin M.retainedSize) → ℂ,
    F.wave n ((1 - faceMomentumOccupation F R 1)
        ((1 - (faceFamilyExhaustion F M.unused).wholeOccupation) v)) =ᵐ[volume]
      ∑ τ, c τ • productSector (M.retained ∘ τ) := by
  let A := faceFamilyExhaustion F M.unused
  let T : Op H := (1 - faceMomentumOccupation F R 1).comp (1 - A.wholeOccupation)
  let D := faceModeSectorSpan M.retained n
  let : FiniteDimensional ℂ D := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let coord : H.E →L[ℂ] FaceModeSectorCoords n :=
    ContinuousLinearMap.pi fun i => QG.Scalar.Fields.spinCoord (faceFockSectors F) n i
  let K : Submodule ℂ H.E := D.comap (coord.comp T).toLinearMap
  have hClosed : IsClosed (K : Set H.E) :=
    (Submodule.closed_of_finiteDimensional D).preimage (coord.comp T).continuous
  have hGen : Submodule.span ℂ (F.expVec '' {f | Amplitude f}) ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    change faceModeSectorCoords F n (T (F.expVec f)) ∈ D
    have hCoh : T (F.expVec f) =
        F.expVec (faceFamilyAmplitude M.retained Finset.univ (faceLowAmplitude hbar R f)) :=
      faceBandwise_surviving_coherent F M hf
    let b (j : Fin M.retainedSize) := pairAmp (M.retained j) (faceLowAmplitude hbar R f)
    let c (τ : Fin n → Fin M.retainedSize) := (Real.sqrt n.factorial : ℂ)⁻¹ * ∏ j, b (τ j)
    have hExp : F.wave n (T (F.expVec f)) =ᵐ[volume]
        ∑ τ, c τ • productSector (M.retained ∘ τ) := by
      rw [hCoh]
      exact (F.exponential _ (faceFamilyAmplitude_valid M.retainedValid _ _) n).trans
        (EventuallyEq.of_eq (faceExponential_family M.retained b n))
    rw [(faceModeSectorCoords_expansion F M.retainedValid _ _ _).mpr hExp]
    exact Submodule.sum_mem _ fun τ _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self τ))
  have hTop := (Submodule.dense_iff_topologicalClosure_eq_top).mp F.total
  have hAll := Submodule.topologicalClosure_minimal _ hGen hClosed
  rw [hTop] at hAll
  have hv : v ∈ K := hAll Submodule.mem_top
  change faceModeSectorCoords F n (T v) ∈ D at hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  exact ⟨c, (faceModeSectorCoords_expansion F M.retainedValid _ _ _).mp hc.symm⟩

/-- Construct the chart required by the finite-rank incident tightness
argument from fixed low-frequency one-body families and their completeness. -/
def faceBandwiseChart (F : Fock H hbar) (M : FaceBandwiseOneBody hbar R a) :
    FaceBandwiseModeChart F R a where
  unused := faceFamilyExhaustion F M.unused
  retainedSize := M.retainedSize
  retained := M.retained
  valid := M.retainedValid
  bandFloor := M.retainedFloor
  survivingWaves := faceBandwise_surviving_waves F M

open QG.Canonical.Null

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b C : ℝ} {z : Label} {D : QG.Canonical.Null.Diamond e b z}
  {H₀ : QG.ScalarModel.Null.Harmonics} {positive : Bool}

/-- The canonical tightness consumer with the bandwise Fock chart
constructed from the one-body families and their complete expansion. -/
theorem faceInputTightness_of_bandwiseOneBody (w : Field x) (J : Inverse H₀ D positive C)
    (W : ℝ)
    (hUnused : ∀ R > (0 : ℝ), ∀ η > (0 : ℝ), ∃ a > (0 : ℝ),
      ∃ M : FaceBandwiseOneBody c.hbar R a, ∀ᶠ L : ℝ in atTop,
        ∀ ρ ∈ Promise w J L W, ∀ n,
          (ρ.read (faceFamilyOccupation x.F M.unused (Finset.range n))).re ≤ η) :
    FaceInputTightness w J W := by
  apply faceInputTightness_of_modeExhaustion w J W
  intro R hR η hη
  obtain ⟨a, ha, M, hM⟩ := hUnused R hR η hη
  exact ⟨a, ha, faceBandwiseChart x.F M, hM⟩

end QG.Scalar.Laboratory
