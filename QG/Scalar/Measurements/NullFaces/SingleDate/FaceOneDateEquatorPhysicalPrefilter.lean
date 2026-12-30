import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateEquatorPrefilter
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalPair
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPairAmplitude

/-! The attained physical pair supplies the original calibrated Bose prefilter. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH
open scoped Matrix.Norms.Elementwise
open scoped BigOperators Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.PressureFillingPairedPolar
open QG.Scalar.Binding.PressureFillingPhysicalPair
open QG.Scalar.Binding.PressureFillingPairAmplitude (bankVec bankVec_inner pairMate_bankVec)
open QG.Scalar.Binding.PressureFillingNeutralSpectral (rotation translation)
open QG.Scalar.Binding (VacancySO3)
open QG.Scalar.Binding.PressureFillingOneParticle (embed screened spatialRead)
open QG.Scalar.Binding.PressureFillingSemiclassical (exteriorProjection)
open QG.Canonical.BodyPlacement (Supported)
open private paired_finrank from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalPair

private def bankIndex {r : ℕ} (j : Fin 2 × Fin r) : Fin r ⊕ Fin r :=
  if j.1 = 0 then Sum.inl j.2 else Sum.inr j.2

private theorem bankIndex_injective (r : ℕ) : Function.Injective (bankIndex (r := r)) := by
  rintro ⟨s, j⟩ ⟨t, k⟩ h
  fin_cases s <;> fin_cases t <;> simp_all [bankIndex]

/-- One attained pair of annular banks in the original scaled spatial
chart. The exterior and motion bounds are uniform on the full bank. -/
structure OneDatePhysicalPairedBin {c : Constants} (x : Realized c)
    (b lo hi ξ K A τ ρ M : ℝ) (C : ℕ → ℝ) (hA : 0 < A) where
  H : Hilbert
  finite : FiniteDimensional ℂ H.E
  count : (1 - ξ) * oneDateBinDensity (b ^ 3 / Real.pi) lo hi * K ^ 3 ≤
    (Module.finrank ℂ H.E : ℝ)
  install : Iso (pairHilbert H) x.H
  band : ∀ u, Supported x (install u) (fun n k _ =>
    n = 1 ∧ ∀ j, frequency c (k j) ∈ Set.Ioo (lo * K / A) (hi * K / A))
  mate : ∀ u, install (pairMate (@finiteMate H finite) (@finiteMate_involutive H finite) u) =
    x.θ.boundary.symmetry.mate (install u)
  exterior : ∀ (N : ℕ) t, |t| ≤ τ → ∀ (u : (pairHilbert H).E) (i : Component),
    ‖exteriorProjection b (spatialRead x (A * c.length) (x.F.free ((A * c.length) * t) (install u)) i)‖ ≤
      C N * (K ^ N)⁻¹ * ‖install u‖
  cross : ∀ (N : ℕ) (g : VacancySO3) (z : Space3), ‖z‖ ≤ ρ * A → ∀ u v : H.E,
    ‖⟪install (side H false u), rotation x g (translation x z (install (side H true v)))⟫_ℂ‖ ≤
      C N * (K ^ N)⁻¹ * ‖u‖ * ‖v‖
  offset : ∀ (g : VacancySO3) (z : Space3) (u : (pairHilbert H).E),
    ‖rotation x g (translation x z (install u)) - install u‖ ≤
      2 * (M * K ^ 4 * ‖g.val - (1 : Matrix Axis Axis ℝ)‖ + hi * K / A * ‖z‖) * ‖install u‖
  screened : ∀ u, ∃ p : screened,
    install u = embed x (mul_pos hA (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum))) p

/-- All bins supply their physical pair at a common large-scale threshold.
Each short-flight interval and displacement radius is fixed before `K` and `A`. -/
theorem oneDate_physical_paired_bins {c : Constants} (x : Realized c)
    {b ξ : ℝ} (hb : 0 < b) (hξ : 0 < ξ)
    {z g : ℝ → ℝ} {lower upper entropy : ℝ}
    (D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower upper entropy) :
    ∃ τ ρ M : Fin D.size → ℝ, ∃ C : Fin D.size → ℕ → ℝ,
      (∀ i, 0 < τ i ∧ 0 < ρ i ∧ 0 ≤ M i ∧ ∀ N, 0 ≤ C i N) ∧
      ∀ᶠ K : ℝ in atTop, ∀ (A : ℝ) (hA : 0 < A) (i : Fin D.size),
        Nonempty (OneDatePhysicalPairedBin x b (D.lo i) (D.hi i) ξ K A (τ i) (ρ i) (M i) (C i) hA) := by
  have hPair (i : Fin D.size) := physical_attained_pair x c.quantum hb
    (D.lo_pos i) ((D.tag_inside i).1.trans (D.tag_inside i).2) hξ
  choose τ hτ ρ hρ M hM C hC hPair using hPair
  refine ⟨τ, ρ, M, C, fun i => ⟨hτ i, hρ i, hM i, hC i⟩, ?_⟩
  filter_upwards [eventually_all.mpr hPair] with K hK
  intro A hA i
  obtain ⟨E, hFinite, hRank, hInstall⟩ := hK i
  let : FiniteDimensional ℂ E := hFinite
  let H := retainedHilbert E
  obtain ⟨W, hBand, hMate, hExterior, hCross, hOffset, hScreened⟩ := hInstall A hA
  have hDensity : oneDateBinDensity (b ^ 3 / Real.pi) (D.lo i) (D.hi i) =
      b ^ 3 * (D.hi i ^ 3 - D.lo i ^ 3) / (3 * Real.pi) := by
    unfold oneDateBinDensity
    field_simp [Real.pi_ne_zero]
  have hR : (1 - ξ) * oneDateBinDensity (b ^ 3 / Real.pi) (D.lo i) (D.hi i) * K ^ 3 ≤
      (Module.finrank ℂ H.E : ℝ) := by
    change 2 * ((1 - ξ) * (b ^ 3 * (D.hi i ^ 3 - D.lo i ^ 3) / (3 * Real.pi)) * K ^ 3) ≤
      (Module.finrank ℂ (pairHilbert H).E : ℝ) at hRank
    rw [paired_finrank, Nat.cast_mul, Nat.cast_ofNat] at hRank
    rw [hDensity]
    linarith
  exact ⟨⟨H, hFinite, hR, W, hBand, hMate, hExterior, hCross, hOffset, hScreened⟩⟩

variable {c : Constants} {x : Realized c} {b lo hi ξ K A τ ρ M : ℝ}
  {C : ℕ → ℝ} {hA : 0 < A}

/-- The two signed coordinate banks of the retained isometry. -/
def OneDatePhysicalPairedBin.column (B : OneDatePhysicalPairedBin x b lo hi ξ K A τ ρ M C hA)
    (j : Fin 2 × Fin (Module.finrank ℂ B.H.E)) : x.H.E :=
  B.install (@bankVec B.H B.finite (bankIndex j))

private theorem OneDatePhysicalPairedBin.column_orthonormal
    (B : OneDatePhysicalPairedBin x b lo hi ξ K A τ ρ M C hA) : Orthonormal ℂ B.column := by
  let : FiniteDimensional ℂ B.H.E := B.finite
  apply orthonormal_iff_ite.mpr
  intro j k
  unfold OneDatePhysicalPairedBin.column
  rw [B.install.inner_map_map, bankVec_inner]
  simp only [(bankIndex_injective _).eq_iff]

private theorem OneDatePhysicalPairedBin.column_mate
    (B : OneDatePhysicalPairedBin x b lo hi ξ K A τ ρ M C hA) (j : Fin (Module.finrank ℂ B.H.E)) :
    x.θ.boundary.symmetry.mate (B.column (0,j)) = B.column (1,j) := by
  let : FiniteDimensional ℂ B.H.E := B.finite
  have h := B.mate (bankVec B.H (Sum.inl j))
  rw [pairMate_bankVec] at h
  exact h.symm

private theorem OneDatePhysicalPairedBin.column_band
    (B : OneDatePhysicalPairedBin x b lo hi ξ K A τ ρ M C hA) (j : Fin 2 × Fin (Module.finrank ℂ B.H.E)) :
    Supported x (B.column j) (fun n k _ => n = 1 ∧ ∀ l, frequency c (k l) ∈ Set.Ioo (lo * K / A) (hi * K / A)) :=
  B.band _

/-- The B-owned physical pairs supply both signs in the original grouped
prefilter. The coordinate mate takes each retained index to its mate. -/
theorem oneDate_paired_bin_supplier_of_physical_pair {c : Constants} (x : Realized c)
    {b ξ : ℝ} (hb : 0 < b) (hξ : 0 < ξ)
    {z g : ℝ → ℝ} {lower upper entropy : ℝ}
    (D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower upper entropy) :
    OneDatePairedBinSupplier x D ξ := by
  obtain ⟨τ, ρ, M, C, _, hSupply⟩ := oneDate_physical_paired_bins x hb hξ D
  filter_upwards [hSupply] with K hK
  intro a ha i
  obtain ⟨B⟩ := hK a ha i
  exact ⟨Module.finrank ℂ B.H.E, B.count, B.column, B.column_orthonormal, B.column_mate, B.column_band⟩

/-- Both signs together have a degree bounded by a fixed multiple of
`K ^ 3`, uniformly for every nonnegative filling scale. -/
theorem oneDate_prefilter_degree_le {C lower upper entropy ξ K : ℝ} {z g : ℝ → ℝ}
    (D : OneDateFillingBinDesign C z g lower upper entropy)
    (hξ : ξ ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K) (hz : ∀ i, 0 ≤ z (D.tag i)) :
    (∑ i, 2 * (oneDatePrefilterPopulation D ξ K i : ℝ)) ≤
      (∑ i, 2 * (oneDatePrefilterDensity D ξ i * z (D.tag i))) * K ^ 3 := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hi := (D.tag_inside i).1.trans (D.tag_inside i).2
  have hBand : 0 ≤ D.hi i ^ 3 - D.lo i ^ 3 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (D.lo_pos i).le hi.le 3)
  have hd : 0 ≤ oneDatePrefilterDensity D ξ i := by
    unfold oneDatePrefilterDensity oneDateBinDensity
    exact mul_nonneg (sub_nonneg.mpr hξ) (div_nonneg (mul_nonneg hC hBand) (by norm_num))
  have hr := Nat.floor_le (mul_nonneg hd (pow_nonneg hK 3))
  have hp : (oneDatePrefilterPopulation D ξ K i : ℝ) ≤
      (oneDatePrefilterModeCount D ξ K i : ℝ) * z (D.tag i) := by
    unfold oneDatePrefilterPopulation QG.Scalar.Binding.roundedBinPopulation
    simp only [Fintype.card_fin]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hz i))
  calc
    _ ≤ 2 * ((oneDatePrefilterDensity D ξ i * K ^ 3) * z (D.tag i)) :=
      mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_right hr (hz i))) (by norm_num)
    _ = _ := by ring

/-- On the original one-particle carrier, the sharp quadratic prefilling
count and both spectral endpoints follow from the attained physical pair. -/
theorem oneDate_equator_physical_prefilter_count {c : Constants} (x : Realized c)
    {radius : Radius} (p : Body.Calibration radius) {b lower η ε : ℝ}
    (hb : 0 < b) (hlo : lower < 1) (hη : 0 < η) (hε : 0 < ε) :
    ∃ β, Body.boseScale b < β ∧ β < Body.boseScale b + ε ∧
      ∃ D : OneDateFillingBinDesign (b ^ 3 / Real.pi) (oneDateBosePopulation β) (oneDateBinEntropy 1)
        lower 1 (4 * Body.boseScale b / 3 - η * p.κ ^ 2),
        ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ a : ℝ in atTop, Nonempty (OneDatePrefilterData x p D ξ a) :=
  oneDate_equator_prefilter_count x p hb hlo hη hε fun _ _ _ D _ hξ =>
    oneDate_paired_bin_supplier_of_physical_pair x hb hξ.1 D

/-- The same rounded modes used by the calibrated count are columns of
the physical banks with the fixed exterior and motion bounds. -/
theorem oneDate_equator_physical_prefilter_with_rates {c : Constants} (x : Realized c)
    {radius : Radius} (p : Body.Calibration radius) {b lower η ε : ℝ}
    (hb : 0 < b) (hlo : lower < 1) (hη : 0 < η) (hε : 0 < ε) :
    ∃ β, Body.boseScale b < β ∧ β < Body.boseScale b + ε ∧
      ∃ D : OneDateFillingBinDesign (b ^ 3 / Real.pi) (oneDateBosePopulation β) (oneDateBinEntropy 1)
        lower 1 (4 * Body.boseScale b / 3 - η * p.κ ^ 2),
      ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, ∃ τ ρ M : Fin D.size → ℝ, ∃ C : Fin D.size → ℕ → ℝ,
        (∀ i, 0 < τ i ∧ 0 < ρ i ∧ 0 ≤ M i ∧ ∀ N, 0 ≤ C i N) ∧
        ∀ᶠ a : ℝ in atTop, ∃ F : OneDatePrefilterData x p D ξ a, ∃ hA : 0 < a,
          let K := oneDatePrefilterScale p a
          ∃ B : ∀ i : Fin D.size,
            OneDatePhysicalPairedBin x b (D.lo i) (D.hi i) ξ K a (τ i) (ρ i) (M i) (C i) hA,
          ∃ hFloor : ∀ i, oneDatePrefilterModeCount D ξ K i ≤ Module.finrank ℂ (B i).H.E,
          ∀ i s (j : Fin (oneDatePrefilterModeCount D ξ K i)),
            F.modes.mode ⟨(i,s),j⟩ = (B i).column (s,Fin.castLE (hFloor i) j) := by
  classical
  obtain ⟨β, hβ, hNear, D, ξ, hξ, hCount⟩ := oneDate_equator_physical_prefilter_count x p hb hlo hη hε
  obtain ⟨τ, ρ, M, C, hPos, hSupply⟩ := oneDate_physical_paired_bins x hb hξ.1 D
  refine ⟨β, hβ, hNear, D, ξ, hξ, τ, ρ, M, C, hPos, ?_⟩
  have hRate := (oneDate_prefilterScale_atTop p).eventually hSupply
  filter_upwards [hCount, hRate] with a hF hB
  obtain ⟨F⟩ := hF
  let K := oneDatePrefilterScale p a
  have ha : 0 < a := zero_lt_one.trans F.large
  have hK : 0 < K := Real.rpow_pos_of_pos (div_pos ha p.price.1) _
  let B (i : Fin D.size) := Classical.choice (hB a ha i)
  have hFloor (i : Fin D.size) :
      oneDatePrefilterModeCount D ξ K i ≤ Module.finrank ℂ (B i).H.E :=
    Nat.floor_le_of_le (B i).count
  obtain ⟨modes, hModes⟩ := oneDate_prefilter_modes_at hK ha _ hFloor (fun i => (B i).column)
    (fun i => (B i).column_orthonormal) (fun i => (B i).column_mate) (fun i => (B i).column_band)
  exact ⟨{ F with modes }, ha, B, hFloor, hModes⟩

end QG.Scalar.Laboratory
