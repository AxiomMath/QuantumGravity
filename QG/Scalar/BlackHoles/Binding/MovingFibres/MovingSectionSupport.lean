import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellSections

/-! Exact norm and physical support of the curried moving-cell section. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel
open scoped Classical ENNReal

namespace QG.Scalar.Binding.MovingSectionSupport

open QG.Canonical.MovingProduct
open QG.Boson (WaveIndex waveMeasure)
open MovingCellCoefficients (Base State raw raw_admissible linearRepresentative linearRepresentative_ae)
open MovingCellInternal (Allowed)
open MovingCellSections (curry product)
open private assemble assemble_ae from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle
open private fockBundle fockBundle_ae fockBundle_norm fockAnalysis fockSection
  fockSection_ae sectionArray stateSumSwapped sumLpSq from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellSections

set_option maxHeartbeats 1000000

variable {a : Cell} {c : Constants} {first N : ℕ} (x : Realized c)

private theorem fockSection_norm (v : State a c first N) (i : Allowed N) :
    ‖fockSection x i v‖ = ‖fockBundle i v‖ := by
  have he : ∀ᵐ z ∂(volume : Measure Base), fockAnalysis x (fockSection x i v z) = fockBundle i v z := by
    filter_upwards [ae_all_iff.mpr (fun q : WaveIndex => fockBundle_ae v i q),
      fockSection_ae x v i] with z hclass hsection
    apply lp.ext
    funext q
    apply Lp.ext
    exact (hsection q).trans (hclass q).symm
  have hn : ∀ᵐ z ∂(volume : Measure Base), ‖fockSection x i v z‖ = ‖fockBundle i v z‖ := by
    filter_upwards [he] with z hz
    exact ((fockAnalysis x).norm_map (fockSection x i v z)).symm.trans
      (congrArg (fun f => ‖f‖) hz)
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hn.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (hn.mono fun _ h => h.ge))

/-- Bochner currying preserves the full coefficient-space Hilbert norm. -/
theorem curry_norm (v : State a c first N) : ‖curry x v‖ = ‖v‖ := by
  change ‖assemble (sectionArray x v)‖ = ‖v‖
  rw [LinearIsometryEquiv.norm_map]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hs := stateSumSwapped v
  have hf := hs.prod_fiberwise fun i => (hs.summable.prod_factor i).hasSum
  apply (sumLpSq (sectionArray x v)).unique
  apply hf.congr_fun
  intro i
  change ‖fockSection x i v‖ ^ 2 = ∑' n, ‖v (n, i)‖ ^ 2
  rw [fockSection_norm x v i, fockBundle_norm v i]

/-- On one conull set of base variables, all allowed coordinates have the
actual Fock wave of the corresponding coefficient slice in every occupation. -/
theorem curry_wave_ae (v : State a c first N) :
    ∀ᵐ z ∂(volume : Measure Base), ∀ (i : Allowed N) (n : ℕ),
      x.F.wave n (curry x v z i) =ᵐ[volume] raw v n i.val z := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [assemble_ae (sectionArray x v) i, fockSection_ae x v i] with z hz hf n
  change curry x v z i = fockSection x i v z at hz
  rw [hz]
  have he (σ : Spins n) : (fun k => x.F.wave n (fockSection x i v z) k σ) =ᵐ[volume]
      fun k => raw v n i.val z k σ :=
    ((RowTableSpectrum.sectors x).coordinate_ae ⟨n, σ⟩ (fockSection x i v z)).symm.trans (hf ⟨n, σ⟩)
  exact (ae_all_iff.mpr he).mono fun _ h => funext h

/-- The actual travelling Fock wave vanishes off the exact enlarged joint
cut, for all allowed labels and occupations at almost every base point. -/
theorem curry_wave_support (v : State a c first N) :
    ∀ᵐ z ∂(volume : Measure Base), ∀ (i : Allowed N) (n : ℕ), ∀ᵐ k ∂volume,
      ¬ (first ≤ a.scaleIndex ∧ a.band.Nonempty ∧ a.enlarged z.1 z.2 n k c) →
        x.F.wave n (curry x v z i) k = 0 := by
  have hcut : ∀ᵐ z ∂(volume : Measure Base), ∀ (i : Allowed N) (n : ℕ), ∀ᵐ k ∂volume,
      ¬ (first ≤ a.scaleIndex ∧ a.band.Nonempty ∧ a.enlarged z.1 z.2 n k c) → raw v n i.val z k = 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun n =>
      ((raw_admissible v).2.1 n i.val).mono fun _ hz => hz.2
  filter_upwards [curry_wave_ae x v, hcut] with z hz hc i n
  filter_upwards [hz i n, hc i n] with k hw hk ho
  exact hw.trans (hk ho)

/-- The internal Bochner section vanishes off the admitted hard-energy and
centre-momentum domain. -/
theorem curry_zero_off_fibreDomain (v : State a c first N) :
    ∀ᵐ z ∂(volume : Measure Base), ¬ a.fibreDomain first z.1 z.2 → curry x v z = 0 := by
  filter_upwards [curry_wave_support x v] with z hz hdom
  apply lp.ext
  funext i
  change curry x v z i = (0 : x.H.E)
  apply (fockAnalysis x).injective
  rw [map_zero]
  apply lp.ext
  funext q
  apply Lp.ext
  have hread := (RowTableSpectrum.sectors x).coordinate_ae q (curry x v z i)
  filter_upwards [hread, hz i q.1, Lp.coeFn_zero ℂ 2 (waveMeasure q)] with k hw hk hzero
  change _ = (0 : Lp ℂ 2 (waveMeasure q)) k
  rw [hzero]
  exact hw.trans (congrFun (hk (fun h => hdom (Cell.fibreDomain_of_enlarged h.1 h.2.1 h.2.2))) q.2)

/-- The literal fibre field of the frozen coordinates agrees almost
everywhere with the Bochner section. -/
theorem product_fibre_ae (hN : 0 < N) (v : State a c first N) :
    ∀ᵐ z ∂(volume : Measure Base), (product x hN).fibre v z.1 z.2 = curry x v z := by
  change (linearRepresentative (volume : Measure Base) (curry x v)) =ᵐ[volume] _
  exact linearRepresentative_ae (curry x v)

end QG.Scalar.Binding.MovingSectionSupport
