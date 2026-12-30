import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralScale
import QG.Spectral.Calculus
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation

/-! The body momentum filter on the original realized Fock columns. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Spectral QG.Boson MeasureTheory Set Filter
open scoped Classical FourierTransform InnerProductSpace SchwartzMap ENNReal

namespace QG.Scalar.Binding.PressureFillingNeutralFilter

open PressureFillingMomentumBump PressureFillingNeutralSpectral PressureFillingNeutralScale
open private bumpSchwartz from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingMomentumTrace
open QG.Canonical.BodyPlacement (Supported)
open BindingSourceRotation (spinMix wave_boost_rest)
open private wave_bounded from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight
open private frequency_measurable actualSectors restLorentz rotation_integrable from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral

/-- The literal Fourier bump in the body momentum variable. -/
def filterSymbol (r A : ℝ) (k : Space3) : ℂ :=
  𝓕 (fun z => (momentumBump r z : ℂ)) (A • k)

/-- The (j)-th component of angular momentum in body units. -/
def bodyMomentum (A : ℝ) (j : Axis) (k : Space3) : ℂ :=
  ((2 * Real.pi * (A • k) j : ℝ) : ℂ)

private theorem bodyMomentum_measurable (A : ℝ) (j : Axis) :
    Measurable (bodyMomentum A j) := by
  apply Continuous.measurable
  unfold bodyMomentum
  fun_prop

private def bumpFourier {r : ℝ} (hr : 0 < r) : 𝓢(Space3, ℂ) :=
  𝓕 ((bumpSchwartz hr).postcompCLM Complex.ofRealCLM)

private theorem filterSymbol_eq {r A : ℝ} (hr : 0 < r) (k : Space3) :
    filterSymbol r A k = bumpFourier hr (A • k) := rfl

set_option maxHeartbeats 1000000 in
theorem filterSymbol_bb {r : ℝ} (hr : 0 < r) (A : ℝ) :
    IsBoundedBorel (filterSymbol r A) := by
  let F := bumpFourier hr
  have hF (k : Space3) : filterSymbol r A k = F (A • k) := filterSymbol_eq hr k
  have hM : Measurable (fun k : Space3 => F (A • k)) :=
    F.continuous.measurable.comp ((continuous_const (y := A)).smul continuous_id).measurable
  refine ⟨(funext hF).symm ▸ hM, SchwartzMap.seminorm ℂ 0 0 F, fun k => ?_⟩
  rw [hF]
  exact SchwartzMap.norm_le_seminorm ℂ F (A • k)

private theorem readSymbol_bb {r : ℝ} (hr : 0 < r) (A : ℝ) (j : Axis) :
    IsBoundedBorel (bodyMomentum A j * filterSymbol r A) := by
  refine ⟨(bodyMomentum_measurable A j).mul (filterSymbol_bb hr A).1,
    2 * Real.pi * SchwartzMap.seminorm ℂ 1 0 (bumpFourier hr), fun k => ?_⟩
  have h := SchwartzMap.norm_pow_mul_le_seminorm ℂ (bumpFourier hr) 1 (A • k)
  rw [pow_one, ← filterSymbol_eq hr] at h
  rw [Pi.mul_apply, norm_mul, bodyMomentum, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (A • k) j) (norm_nonneg _)).trans h)
    (by positivity)

variable {c : Constants} (x : Realized c)

/-- First project the original column by normalized Haar, then apply the
bounded radial multiplier of the original spatial momentum marginal. -/
def filtered (r A : ℝ) (v : x.H.E) : x.H.E :=
  (momentumPVM x).spectral.bounded (filterSymbol r A) (singlet x v)

/-- The bounded product multiplier on the original Haar-projected column.
Its value is the full momentum component of the filtered column. -/
def momentumRead (r A : ℝ) (j : Axis) (v : x.H.E) : x.H.E :=
  (momentumPVM x).spectral.bounded (bodyMomentum A j * filterSymbol r A) (singlet x v)

theorem filtered_momentum_graph {r : ℝ} (hr : 0 < r) (A : ℝ) (j : Axis) (v : x.H.E) :
    Graph ((momentumPVM x).spectral.mult (bodyMomentum A j))
      (filtered x r A v) (momentumRead x r A j v) := by
  apply (graphProduct (filterSymbol_bb hr A).1 (bodyMomentum_measurable A j)
    (graphBounded _ (filterSymbol_bb hr A) (singlet x v))).2
  exact graphBounded _ (readSymbol_bb hr A j) _

/-- The graph also belongs to the joint four-charge resolution on the
original realized space, with the momentum expressed in body units. -/
theorem filtered_charge_graph {r : ℝ} (hr : 0 < r) (A : ℝ) (j : Axis) (v : x.H.E) :
    Graph (x.F.charge.mult (bodyMomentum A j ∘ momentumFrequency (c := c)))
      (filtered x r A v) (momentumRead x r A j v) :=
  (marginalGraph x.F.charge frequency_measurable (bodyMomentum_measurable A j) _ _).mp
    (filtered_momentum_graph x hr A j v)

theorem filtered_law {r : ℝ} (hr : 0 < r) (A : ℝ) (v : x.H.E) :
    (momentumPVM x).law (filtered x r A v) =
      weight ((momentumPVM x).law (singlet x v)) (filterSymbol r A) := by
  let S := (momentumPVM x).spectral
  exact graphLaw (A := S) (filterSymbol_bb hr A).1
    (graphBounded S (filterSymbol_bb hr A) (singlet x v))

theorem filtered_norm_sq {r : ℝ} (hr : 0 < r) (A : ℝ) (v : x.H.E) :
    ‖filtered x r A v‖ ^ 2 =
      ∫ k, ‖filterSymbol r A k‖ ^ 2 ∂(momentumPVM x).law (singlet x v) :=
  graphNorm _ (filterSymbol_bb hr A).1 (graphBounded _ (filterSymbol_bb hr A) _)

private theorem moment_sum (r A : ℝ) (k : Space3) :
    (∑ j : Axis, ‖(bodyMomentum A j * filterSymbol r A) k‖ ^ 2) =
      (2 * Real.pi) ^ 2 * ‖A • k‖ ^ 2 * ‖filterSymbol r A k‖ ^ 2 := by
  simp only [Pi.mul_apply, norm_mul, bodyMomentum, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, mul_pow, ← Finset.sum_mul, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]

private theorem momentumRead_integrable {r : ℝ} (hr : 0 < r) (A : ℝ)
    (j : Axis) (v : x.H.E) :
    Integrable (fun k => ‖(bodyMomentum A j * filterSymbol r A) k‖ ^ 2)
      ((momentumPVM x).law (singlet x v)) := by
  let := (momentumPVM x).finite (singlet x v)
  exact sqInt (bbLp _ (readSymbol_bb hr A j))

theorem momentumRead_norm_sq {r : ℝ} (hr : 0 < r) (A : ℝ) (v : x.H.E) :
    (∑ j : Axis, ‖momentumRead x r A j v‖ ^ 2) =
      ∫ k, (2 * Real.pi) ^ 2 * ‖A • k‖ ^ 2 * ‖filterSymbol r A k‖ ^ 2
        ∂(momentumPVM x).law (singlet x v) := by
  have h (j : Axis) : ‖momentumRead x r A j v‖ ^ 2 =
      ∫ k, ‖(bodyMomentum A j * filterSymbol r A) k‖ ^ 2
        ∂(momentumPVM x).law (singlet x v) :=
    graphNorm (momentumPVM x).spectral (readSymbol_bb hr A j).1
      (graphBounded _ (readSymbol_bb hr A j) (singlet x v))
  simp_rw [h]
  rw [← integral_finsetSum Finset.univ (fun j _ => momentumRead_integrable x hr A j v)]
  exact integral_congr_ae (ae_of_all _ (moment_sum r A))

/-- The two singlet spectral integrals are exactly the normalized sums
of ordinary Hilbert norms and true coordinate-momentum graph norms. -/
theorem filtered_menu_norms {ι : Type} [Fintype ι] {r : ℝ} (hr : 0 < r) (A : ℝ)
    (v : ι → x.H.E) :
    let D := ∫ k, ‖filterSymbol r A k‖ ^ 2 ∂singletMomentumLaw x v
    let N := ∫ k, (2 * Real.pi) ^ 2 * ‖A • k‖ ^ 2 * ‖filterSymbol r A k‖ ^ 2
      ∂singletMomentumLaw x v
    D = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖filtered x r A (v i)‖ ^ 2 ∧
    N = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ j : Axis, ‖momentumRead x r A j (v i)‖ ^ 2 := by
  intro D N
  dsimp only [D, N]
  have hcard : 0 ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
  simp only [singletMomentumLaw, integral_smul_measure, ENNReal.toReal_ofReal hcard, smul_eq_mul]
  constructor
  · rw [integral_finsetSum_measure]
    · simp_rw [filtered_norm_sq x hr A]
    · intro i _
      let := (momentumPVM x).finite (singlet x (v i))
      exact sqInt (bbLp _ (filterSymbol_bb hr A))
  · rw [integral_finsetSum_measure]
    · simp_rw [momentumRead_norm_sq x hr A]
    · intro i _
      simp_rw [← moment_sum r A]
      exact integrable_finsetSum _ (fun j _ => momentumRead_integrable x hr A j (v i))

/-- The multiplier acts diagonally on the original Cartesian shell,
including the empty sector and every spin component. -/
theorem filtered_wave {r : ℝ} (hr : 0 < r) (A : ℝ) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (filtered x r A v) k =
      filterSymbol r A (momentumFrequency (c := c) (freeTotal c.hbar k)) •
        x.F.wave n (singlet x v) k := by
  unfold filtered momentumPVM
  rw [marginalBounded x.F.charge frequency_measurable (filterSymbol_bb hr A)]
  let f := filterSymbol r A ∘ momentumFrequency (c := c)
  obtain ⟨C, hC⟩ := (filterSymbol_bb hr A).2
  have hf : IsBoundedBorel f :=
    ⟨(filterSymbol_bb hr A).1.comp frequency_measurable, C, fun k => hC _⟩
  exact wave_bounded x hf n (singlet x v)

private theorem filterSymbol_rotate (r A : ℝ) (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) :
    filterSymbol r A (R k) = filterSymbol r A k := by
  let f : Space3 → ℂ :=
    fun z => Real.fourierChar (-⟪z, A • R k⟫_ℝ) • (momentumBump r z : ℂ)
  calc
    _ = ∫ z, f z := by rw [filterSymbol, Real.fourier_eq]
    _ = ∫ z, f (R z) :=
      (R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding f).symm
    _ = _ := by
      rw [filterSymbol, Real.fourier_eq]
      apply integral_congr_ae
      filter_upwards with z
      dsimp only [f]
      rw [← R.map_smul, R.inner_map_map, momentumBump_radial r (R.norm_map z)]

private theorem momentumFrequency_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (k : Shell n) :
    momentumFrequency (c := c) (freeTotal c.hbar (vacancyShellIsometry R n k)) =
      R (momentumFrequency (c := c) (freeTotal c.hbar k)) := by
  simp only [momentumFrequency, freeTotal_space, map_smul, map_sum]
  rfl

private theorem spinMix_smul (R : Space3 ≃ₗᵢ[ℝ] Space3) (a : ℂ)
    {n : ℕ} (u : Spins n → ℂ) (σ : Spins n) :
    spinMix R (a • u) σ = a * spinMix R u σ := by
  simp only [spinMix, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

/-- The radial momentum multiplier preserves the original Lorentz-rest
singlet condition. -/
theorem filtered_singlet {r : ℝ} (hr : 0 < r) (A : ℝ) (v : x.H.E) :
    QG.Canonical.BodyPlacement.RotationSinglet x (filtered x r A v) := by
  intro L hL
  let R := (vacancyLorentzRotation L hL).val
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro n
  let J := vacancyShellIsometry R.symm n
  have hJ := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving
  have hSing := wave_boost_rest x.F L hL n (singlet x v)
  rw [boost_singlet x L hL] at hSing
  filter_upwards [wave_boost_rest x.F L hL n (filtered x r A v), hSing,
    hJ.ae (filtered_wave x hr A n v), filtered_wave x hr A n v] with k hB hS hF hV
  change x.F.wave n (filtered x r A v) (J k) = _ at hF
  have hfreq := momentumFrequency_rotate (c := c) R.symm k
  change momentumFrequency (c := c) (freeTotal c.hbar (J k)) =
    R.symm (momentumFrequency (c := c) (freeTotal c.hbar k)) at hfreq
  funext σ
  rw [hB σ, hF, hV, spinMix_smul, hfreq, filterSymbol_rotate, ← hS σ]
  rfl

/-- The momentum multiplier preserves any actual support of the Haar
projection, without shrinking energy or changing occupation labels. -/
theorem filtered_supported_of_singlet {r : ℝ} (hr : 0 < r) (A : ℝ) {v : x.H.E}
    {test : ∀ n, Shell n → Spins n → Prop} (hv : Supported x (singlet x v) test) :
    Supported x (filtered x r A v) test := by
  intro n
  filter_upwards [filtered_wave x hr A n v, hv n] with k h hk
  intro σ hn
  refine hk σ (fun hz => hn ?_)
  rw [h, Pi.smul_apply, hz, smul_zero]

private def shellIndicator (S : ∀ n, Set (Shell n)) (hS : ∀ n, MeasurableSet (S n))
    (hPerm : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ S n ↔ k ∈ S n) :
    ShellObservable ℝ where
  value n := (S n).indicator (fun _ => 1)
  measurable n := measurable_const.indicator (hS n)
  perm n σ k := by simp only [Set.indicator, hPerm n σ k]

/-- The original Haar projection preserves any Borel symmetric shell event
invariant under spatial isometries. This applies simultaneously to total
energy bounds and to the occupation counts in any fixed radial bands. -/
theorem singlet_shell_supported {S : ∀ n, Set (Shell n)} (hS : ∀ n, MeasurableSet (S n))
    (hPerm : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ S n ↔ k ∈ S n)
    (hRot : ∀ n (R : Space3 ≃ₗᵢ[ℝ] Space3) k, vacancyShellIsometry R n k ∈ S n ↔ k ∈ S n)
    {v : x.H.E} (hv : Supported x v (fun n k _ => k ∈ S n)) :
    Supported x (singlet x v) (fun n k _ => k ∈ S n) := by
  let O := shellIndicator S hS hPerm
  let P := (O.spectral (actualSectors x)).P {1}
  have hP (u : x.H.E) (n : ℕ) :
      x.F.wave n (P u) =ᵐ[volume] fun k => if k ∈ S n then x.F.wave n u k else 0 := by
    filter_upwards [O.spectral_event (actualSectors x) {1} (measurableSet_singleton _) n u]
      with k hk
    change x.F.wave n (P u) k = _ at hk
    have h : O.value n k ∈ ({1} : Set ℝ) ↔ k ∈ S n := by
      by_cases h : k ∈ S n <;> simp [O, shellIndicator, h]
    exact hk.trans (if_congr h rfl rfl)
  have hFixed (u : x.H.E) (hu : Supported x u (fun n k _ => k ∈ S n)) : P u = u := by
    apply (actualSectors x).ext
    intro n
    change x.F.wave n (P u) =ᵐ[volume] x.F.wave n u
    filter_upwards [hP u n, hu n] with k hk h
    rw [hk]
    by_cases hi : k ∈ S n
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi]
      funext σ
      exact (not_not.mp (mt (h σ) hi)).symm
  have hRotSup (g : VacancySO3) : Supported x (rotation x g v) (fun n k _ => k ∈ S n) := by
    intro n
    let L := restLorentz g
    have hL : L.L (1, 0) = (1, 0) := by change (1, spatial g 0) = (1, 0); rw [map_zero]
    let R := (vacancyLorentzRotation L hL).val
    let J := vacancyShellIsometry R.symm n
    have hJ := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving
    filter_upwards [wave_boost_rest x.F L hL n v, hJ.ae (hv n)] with k hB hV
    intro σ hNZ
    by_contra hn
    have hzero (τ : Spins n) : x.F.wave n v (J k) τ = 0 :=
      not_not.mp (mt (hV τ) (mt (hRot n R.symm k).mp hn))
    apply hNZ
    change x.F.wave n (x.F.boost L v) k σ = 0
    rw [hB σ, show x.F.wave n v (J k) = 0 from funext hzero]
    simp [spinMix]
  have hPsing : P (singlet x v) = singlet x v := by
    rw [singlet, ← P.integral_comp_comm (rotation_integrable x v)]
    exact integral_congr_ae (ae_of_all _ fun g => hFixed _ (hRotSup g))
  intro n
  have hh := hP (singlet x v) n
  rw [hPsing] at hh
  filter_upwards [hh] with k hk
  intro σ hNZ
  by_contra hn
  exact hNZ (congrFun (hk.trans (ite_eq_right hn)) σ)

/-- The same rotation-invariant shell event supports the fully filtered
column. Momentum graph readings apply on these very columns. -/
theorem filtered_shell_supported {r : ℝ} (hr : 0 < r) (A : ℝ)
    {S : ∀ n, Set (Shell n)} (hS : ∀ n, MeasurableSet (S n))
    (hPerm : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ S n ↔ k ∈ S n)
    (hRot : ∀ n (R : Space3 ≃ₗᵢ[ℝ] Space3) k, vacancyShellIsometry R n k ∈ S n ↔ k ∈ S n)
    {v : x.H.E} (hv : Supported x v (fun n k _ => k ∈ S n)) :
    Supported x (filtered x r A v) (fun n k _ => k ∈ S n) :=
  filtered_supported_of_singlet x hr A (singlet_shell_supported x hS hPerm hRot hv)

/-- The filter preserves every Borel symmetric test of the occupied
radii. Such tests include the degree, total energy, and per-band counts. -/
theorem filtered_radial_supported {r : ℝ} (hr : 0 < r) (A : ℝ)
    {U : ∀ n, Set (Fin n → ℝ)} (hU : ∀ n, MeasurableSet (U n))
    (hPerm : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ U n ↔ k ∈ U n)
    {v : x.H.E} (hv : Supported x v (fun n k _ => (fun j => ‖k j‖) ∈ U n)) :
    Supported x (filtered x r A v) (fun n k _ => (fun j => ‖k j‖) ∈ U n) := by
  let S (n : ℕ) := (fun k : Shell n => fun j => ‖k j‖) ⁻¹' U n
  refine filtered_shell_supported x hr A (S := S) (fun n => (hU n).preimage ?_)
    (fun n σ k => hPerm n σ (fun j => ‖k j‖)) ?_ hv
  · exact (continuous_pi fun j => (continuous_apply j).norm).measurable
  · intro n R k
    simp only [S, Set.mem_preimage, vacancyShellIsometry_apply, R.norm_map]

open scoped Matrix.Norms.Elementwise in
/-- The polynomial trace budget on the realized occupation menu is the
average output norm of the original physical filter, and controls the
sum of the three squared graph readings before column renormalization. -/
theorem filtered_menu_polynomial {ι : ℝ → Type} [∀ K, Fintype (ι K)]
    (v : ∀ K, ι K → x.H.E)
    (hv : ∀ᶠ K in atTop, ∀ i, ‖v K i‖ = 1) (A : ℝ → ℝ) (hA : ∀ᶠ K in atTop, 0 < A K)
    {r R B : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hB : 0 ≤ B) (d : ℕ)
    (hhalf : ∀ᶠ K in atTop, ∀ q : VacancySO3 × Space3,
      K ^ d * (R * K ^ 4 * ‖q.1.val - (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ +
        B * K / A K * ‖q.2‖) ≤ 1 / 2 → 1 / 2 ≤ rotationTrace x (v K) q)
    (hneg : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ K in atTop,
      ∀ q, ‖q.2‖ < 2 * (A K * r) → -(C / K ^ p) ≤ rotationTrace x (v K) q) :
    ∃ L > 0, ∀ᶠ K in atTop,
      let D := (Fintype.card (ι K) : ℝ)⁻¹ * ∑ i, ‖filtered x r (A K) (v K i)‖ ^ 2
      let N := (Fintype.card (ι K) : ℝ)⁻¹ *
        ∑ i, ∑ j : Axis, ‖momentumRead x r (A K) j (v K i)‖ ^ 2
      L / K ^ (9 * (d + 4) + 3 * (d + 1)) ≤ D ∧ N ≤ 648 * r⁻¹ ^ 2 * D := by
  obtain ⟨L, hL, h⟩ :=
    rotationTrace_spectral_of_polynomial_offsets x v hv A hA hr hR hB d hhalf hneg
  refine ⟨L, hL, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with K hK hK₁
  obtain ⟨hD, hN⟩ := filtered_menu_norms x hr (A K) (v K)
  change _ ≤ (∫ k, ‖filterSymbol r (A K) k‖ ^ 2 ∂singletMomentumLaw x (v K)) ∧
    (∫ k, (2 * Real.pi) ^ 2 * ‖A K • k‖ ^ 2 * ‖filterSymbol r (A K) k‖ ^ 2
        ∂singletMomentumLaw x (v K)) /
      (∫ k, ‖filterSymbol r (A K) k‖ ^ 2 ∂singletMomentumLaw x (v K)) ≤ _ at hK
  rw [hD, hN] at hK
  have hpos : 0 < L / K ^ (9 * (d + 4) + 3 * (d + 1)) :=
    div_pos hL (pow_pos (zero_lt_one.trans_le hK₁) _)
  exact ⟨hK.1, (div_le_iff₀ (hpos.trans_le hK.1)).1 hK.2⟩

end QG.Scalar.Binding.PressureFillingNeutralFilter
