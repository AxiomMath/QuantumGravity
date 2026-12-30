import QG.Scalar.Scattering.Reserves.PhysicalAxialAction
import QG.Scalar.Scattering.Reserves.FourReserveCartesianSymmetry
import QG.Scalar.Scattering.Reserves.FourReserveHilbertColumns

/-! Membership of the installed four-leg reserve columns in the physical
joint axial and parity eigenspaces. -/

noncomputable section
open MeasureTheory Filter TopologicalSpace QG.ScalarModel QG.Scalar.Binding
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Scattering
open Canonical.RadialDelay Canonical.LogMass Canonical.CellReserve
open BindingSourceBundle (InternalFibre OccupationFibre)
open BindingSourceRotation (spinMix)
open BindingInternalRotation (spatial representation representation_ae)
open private representation_occupation occupationMap from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private spinMix_const_mul from QG.Scalar.Scattering.Reserves.FourReserveCartesianSymmetry
open private axialCircle_sq from QG.Scalar.Scattering.Reserves.PhysicalAxialAction
open private character_cancel from QG.Scalar.Scattering.Reserves.AxialClassProjection

private def fourSpinCoordinate (σ : Spins 4) :
    FourReserveFibreHilbert →L[ℂ] BindingSourceFubini.Fibre 3 :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Spins 4 => ℂ) σ).compLpL 2 volume

private def fourOccupation (f : FourReserveFibreHilbert) : OccupationFibre 3 :=
  ⟨fun σ => fourSpinCoordinate σ f, Memℓp.all _⟩

private theorem fourOccupation_apply (f : FourReserveFibreHilbert) (σ : Spins 4) :
    fourOccupation f σ = fourSpinCoordinate σ f := rfl

private theorem fourOccupation_inner (u v : FourReserveFibreHilbert) :
    ⟪fourOccupation u, fourOccupation v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_fintype, L2.inner_def]
  simp_rw [fourOccupation_apply, L2.inner_def]
  have hInt (σ : Spins 4) :
      Integrable (fun q => ⟪fourSpinCoordinate σ u q, fourSpinCoordinate σ v q⟫_ℂ) volume :=
    L2.integrable_inner (fourSpinCoordinate σ u) (fourSpinCoordinate σ v)
  rw [← integral_finsetSum _ (fun σ _ => hInt σ)]
  apply integral_congr_ae
  have he (f : FourReserveFibreHilbert) (σ : Spins 4) :
      ∀ᵐ q : Shell 3 ∂volume, fourSpinCoordinate σ f q = (f q).ofLp σ :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Spins 4 => ℂ) σ).coeFn_compLpL f
  filter_upwards [ae_all_iff.mpr (he u), ae_all_iff.mpr (he v)] with q hu hv
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun σ _ => congrArg₂ (inner ℂ) (hu σ) (hv σ))

private theorem stronglyMeasurable_finite_lp {X I : Type*} [MeasurableSpace X] [Fintype I]
    {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    (f : X → lp E 2) (hf : ∀ i, StronglyMeasurable (fun x => f x i)) :
    StronglyMeasurable f := by
  classical
  have he (x : X) : f x = ∑ i, lp.single 2 i (f x i) := by
    simpa only [tsum_fintype] using (lp.hasSum_single (by norm_num) (f x)).tsum_eq.symm
  conv => arg 1; ext x; rw [he x]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (lp.singleContinuousLinearMap ℂ E 2 i).continuous.comp_stronglyMeasurable (hf i)

/-- The four-leg Hilbert column with all other occupation components zero. -/
def fourReserveInternalColumn (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3) : InternalFibre :=
  lp.single 2 3 (fourOccupation (fourReserveHilbertColumn c M ϑ j right s odd k P))

theorem fourReserveInternalColumn_stronglyMeasurable (c : Constants) (M : UpperMesh) (ϑ : Cutoff)
    (j : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) :
    StronglyMeasurable (fourReserveInternalColumn c M ϑ j right s odd k) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology FourReserveFibreHilbert := by
    let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let : MeasureTheory.IsSeparable (volume : Measure (Shell 3)) := inferInstance
    let : SeparableSpace (ReserveSpinSpace 4) := by
      change SeparableSpace (EuclideanSpace ℂ (Spins 4))
      infer_instance
    exact Lp.SecondCountableTopology
  let : MeasurableSpace FourReserveFibreHilbert := borel _
  let : BorelSpace FourReserveFibreHilbert := ⟨rfl⟩
  have hf : StronglyMeasurable (fourReserveHilbertColumn c M ϑ j right s odd k) :=
    (measurable_fourReserveHilbertColumn c M ϑ j right s odd k).stronglyMeasurable
  apply (lp.singleContinuousLinearMap ℂ OccupationFibre 2 3).continuous.comp_stronglyMeasurable
  refine stronglyMeasurable_finite_lp
    (fun P => fourOccupation (fourReserveHilbertColumn c M ϑ j right s odd k P)) ?_
  intro σ
  exact (fourSpinCoordinate σ).continuous.comp_stronglyMeasurable hf

set_option maxRecDepth 4096 in
theorem ae_fourReserveInternalColumn_wave (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ k : ℕ, ∀ᵐ q : Shell 3 ∂volume,
      ∀ σ : Spins 4, fourReserveInternalColumn c M ϑ j right s odd k P 3 σ q =
        fourReserveCartesianRealColumn c M ϑ j right s odd k P 3 q σ := by
  filter_upwards [ae_fourReserveHilbertColumn_wave c M ϑ j right s odd] with P hP hm k
  apply ae_all_iff.mpr
  intro σ
  let f := fourReserveHilbertColumn c M ϑ j right s odd k P
  change lp.single 2 3 (fourOccupation f) 3 σ =ᵐ[volume] _
  rw [lp.single_apply_self, fourOccupation_apply]
  exact ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Spins 4 => ℂ) σ).coeFn_compLpL f).trans
    ((hP hm k).fun_comp (fun z => z.ofLp σ))

/-- The installed forward reserve-wave convention of weight s gives
weight −s for the physical inverse-pull action. -/
theorem ae_fourReserveInternalColumn_mem_class (c : Constants) (M : UpperMesh)
    (ϑ : Cutoff) (j : ℕ) :
    ∀ᵐ P : Space3 ∂volume, P ≠ 0 → eligible c M j P → ∀ right s odd k,
      fourReserveInternalColumn c M ϑ j right s odd k P ∈
        (physicalAxialAction P).classSpace (-s) odd := by
  have hw (right : Bool) (s : ℤ) (odd : Bool) :=
    ae_fourReserveInternalColumn_wave c M ϑ j right s odd
  filter_upwards [ae_all_iff.mpr (fun right => ae_all_iff.mpr (fun s => ae_all_iff.mpr (hw right s)))]
    with P hP hn hm right s odd k
  let U := physicalAxialAction P
  let v := fourReserveInternalColumn c M ϑ j right s odd k P
  let a₀ : OccupationFibre 3 := fourOccupation (fourReserveHilbertColumn c M ϑ j right s odd k P)
  let w := fourReserveCartesianRealColumn c M ϑ j right s odd k P 3
  have hv : v = lp.single 2 3 a₀ := rfl
  have hW : ∀ᵐ q : Shell 3 ∂volume, ∀ σ : Spins 4, v 3 σ q = w q σ := hP right s odd hm k
  apply (U.mem_classSpace (-s) odd v).mpr
  constructor
  · intro a
    let g := physicalAxial P a
    let R := spatial g
    let A := physicalRotationLorentz g
    let hA := physicalRotationLorentz_rest g
    let J := vacancyShellIsometry R.symm 3
    have hR : (vacancyLorentzRotation A hA).val = R := physicalRotationLorentz_spatial g
    have hRF : R P = P := physicalAxial_fixes P a
    obtain ⟨he, hf⟩ := physicalAxial_transverse P hn a
    have hfwd (q : Shell 3) :
        w (R ∘ q) = AxialAction.character s a • spinMix R (w q) := by
      have h := fourReserveCartesianRealColumn_rotate c M ϑ j right s odd k A hA
        (hR.symm ▸ hRF) (axialCircle a : ℂ).re (axialCircle a : ℂ).im
        (axialCircle_sq a) (hR.symm ▸ he) (hR.symm ▸ hf) q
      rw [axialCharacter_power]
      have hz : ((axialCircle a : ℂ).re : ℂ) + ((axialCircle a : ℂ).im : ℂ) * Complex.I =
          (axialCircle a : ℂ) := Complex.re_add_im _
      simpa only [hR, hz] using h
    change representation g v = AxialAction.character (-s) a • v
    apply lp.ext
    funext n
    by_cases hn' : n = 3
    · subst n
      apply lp.ext
      funext σ
      apply Lp.ext
      have hJ := (vacancyShellIsometry_measurePreserving R.symm 3).quasiMeasurePreserving
      filter_upwards [representation_ae g v 3 σ, hW, hJ.ae hW,
        Lp.coeFn_smul (AxialAction.character (-s) a) (v 3 σ)] with q hrot hq hj hsmul
      change representation g v 3 σ q =
        (AxialAction.character (-s) a • v 3 σ) q
      rw [hrot, hsmul]
      change spinMix R (fun τ => v 3 τ (J q)) σ = AxialAction.character (-s) a * v 3 σ q
      change ∀ τ, v 3 τ (J q) = w (J q) τ at hj
      simp_rw [hj, hq]
      have heq : R ∘ J q = q := funext (fun i => R.apply_symm_apply (q i))
      have hwq := hfwd (J q)
      rw [heq] at hwq
      rw [hwq]
      change _ = AxialAction.character (-s) a *
        (AxialAction.character s a * spinMix R (w (J q)) σ)
      rw [← mul_assoc, mul_comm (AxialAction.character (-s) a), character_cancel, one_mul]
    · rw [representation_occupation]
      change occupationMap g n (v n) = AxialAction.character (-s) a • v n
      rw [hv, lp.single_apply_ne 2 3 a₀ hn', map_zero, smul_zero]
  · change internalScalarSign v = AxialAction.paritySign odd • v
    apply lp.ext
    funext n
    apply lp.ext
    funext σ
    change internalScalarSign v n σ = AxialAction.paritySign odd • v n σ
    rw [internalScalarSign_apply]
    by_cases hn' : n = 3
    · subst n
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (RowSign.weight σ) (v 3 σ),
        Lp.coeFn_smul (AxialAction.paritySign odd) (v 3 σ), hW] with q h₁ h₂ hq
      rw [h₁, h₂]
      simpa only [Pi.smul_apply, smul_eq_mul, hq, AxialAction.paritySign, w] using
        fourReserveCartesianRealColumn_parity c M ϑ j right s odd k P q σ
    · rw [hv, lp.single_apply_ne 2 3 a₀ hn']
      change RowSign.weight σ • (0 : BindingSourceFubini.Fibre n) =
        AxialAction.paritySign odd • (0 : BindingSourceFubini.Fibre n)
      rw [smul_zero, smul_zero]

/-- The same two orthonormal reserve sequences in the common internal
Hilbert carrier used for the axial splice. -/
theorem ae_fourReserveInternalColumn_orthonormal (c : Constants) (M : UpperMesh)
    (ϑ : Cutoff) (j : ℕ) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      (∀ right s odd, Orthonormal ℂ (fun k => fourReserveInternalColumn c M ϑ j right s odd k P)) ∧
      (∀ s t odd even k l, ⟪fourReserveInternalColumn c M ϑ j false s odd k P,
        fourReserveInternalColumn c M ϑ j true t even l P⟫_ℂ = 0) := by
  filter_upwards [ae_fourReserveHilbertColumn_orthonormal c M ϑ j] with P hP h
  obtain ⟨hs, hc⟩ := hP h
  have he (r₁ r₂ : Bool) (s t : ℤ) (odd even : Bool) (k l : ℕ) :
      ⟪fourReserveInternalColumn c M ϑ j r₁ s odd k P,
        fourReserveInternalColumn c M ϑ j r₂ t even l P⟫_ℂ =
      ⟪fourReserveHilbertColumn c M ϑ j r₁ s odd k P,
        fourReserveHilbertColumn c M ϑ j r₂ t even l P⟫_ℂ := by
    change ⟪lp.single 2 3 (fourOccupation _), lp.single 2 3 (fourOccupation _)⟫_ℂ = _
    rw [lp.inner_single_left, lp.single_apply_self]
    exact fourOccupation_inner _ _
  exact ⟨fun r s odd => orthonormal_iff_ite.mpr fun k l =>
      (he r r s s odd odd k l).trans (orthonormal_iff_ite.mp (hs r s odd) k l),
    fun s t odd even k l => (he false true s t odd even k l).trans (hc s t odd even k l)⟩

end QG.Scalar.Scattering
