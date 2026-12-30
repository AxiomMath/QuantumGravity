import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.AttainedParityCompression
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateParityShell
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryFillingRank

/-! Project the attained body filling before choosing any digit isometry. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalFillingParityRank

open PhysicalLocalizedFillingPrice (FillingShell)
open PressureFillingAttainedCode (attainedCoefficients)
open PressureFillingOccupationLocalization (test)
open private wave_parity parity_singlet even_with_markers from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateParityShell

variable {c : Constants} {x : Realized c} {b : BH.Radius} {p : BH.Body.Calibration b}
  {m τ rate count ext : ℝ} {bound : ℕ → ℝ}

/-- The normalized code is the retained projected image with its original
Fock norm. Its linear pullback lands in the unchanged attained code. -/
structure Compression (W : FillingShell x p m τ rate count ext bound) where
  even : Bool
  coefficients : Submodule ℂ x.H.E
  finite : FiniteDimensional ℂ coefficients
  half_rank : Module.finrank ℂ W.coefficients ≤ 2 * Module.finrank ℂ coefficients
  pullback : coefficients →ₗ[ℂ] W.coefficients
  projected : ∀ v : coefficients,
    RowSign.parity x.θ.boundary.symmetry even (W.install (pullback v)) = v
  pullback_bound : ∀ v : coefficients, ‖pullback v‖ ≤ Real.sqrt 2 * ‖v‖

/-- Apply the split of the even Gram on the actual range of the attained
isometry. Pulling back through that isometry leaves the √2 bound exact. -/
theorem exists_compression (W : FillingShell x p m τ rate count ext bound) :
    Nonempty (Compression W) := by
  let : FiniteDimensional ℂ W.coefficients := W.finite
  let Z := W.install.equivRange
  obtain ⟨e, T, hT, hRank, L, hL⟩ :=
    AttainedParityCompression.select_parity x W.install.toLinearMap.range
  have hRank' : Module.finrank ℂ W.coefficients ≤ 2 * Module.finrank ℂ T := by
    simpa only [LinearMap.finrank_range_of_inj W.install.injective] using hRank
  refine ⟨⟨e, T, hT, hRank', Z.symm.toLinearEquiv.toLinearMap.comp L, ?_, ?_⟩⟩
  · intro v
    change RowSign.parity x.θ.boundary.symmetry e (W.install (Z.symm (L v))) = v
    have hZ : W.install (Z.symm (L v)) = (L v : x.H.E) :=
      congrArg Subtype.val (Z.apply_symm_apply (L v))
    rw [hZ]
    exact (hL v).1
  · intro v
    change ‖Z.symm (L v)‖ ≤ Real.sqrt 2 * ‖v‖
    rw [Z.symm.norm_map]
    exact (hL v).2

namespace Compression

variable {W : FillingShell x p m τ rate count ext bound} (C : Compression W)

theorem phase (v : C.coefficients) :
    x.θ.boundary.symmetry.sign v = RowSign.eigenvalue C.even • (v : x.H.E) := by
  simpa only [C.projected v] using
    RowSign.parity_eigen x.θ.boundary.symmetry C.even (W.install (C.pullback v))

/-- The support predicate is unchanged, including any tests of the spins. -/
theorem supported (v : C.coefficients) {P : ∀ n, Shell n → Spins n → Prop}
    (h : BodyPlacement.Supported x (W.install (C.pullback v)) P) :
    BodyPlacement.Supported x (v : x.H.E) P := by
  intro n
  have hw := wave_parity x C.even n (W.install (C.pullback v))
  rw [C.projected] at hw
  filter_upwards [hw, h n] with k hp hu σ hv
  apply hu σ
  intro h0
  exact hv (by rw [hp σ, h0]; simp)

/-- The exterior estimate uses the same degree, chart and mask. -/
theorem exterior (hBound : ∀ j, 0 ≤ bound j) (j : ℕ) (v : C.coefficients) :
    ‖test x W.chartLength_pos ext W.degree (v : x.H.E)‖ ≤
      (Real.sqrt 2 * bound j) / m ^ (2*j) * ‖v‖ := by
  nth_rw 1 [← C.projected v]
  calc
    _ ≤ ‖test x W.chartLength_pos ext W.degree (W.install (C.pullback v))‖ :=
      PrivateSignExterior.test_parity_le x W.chartLength_pos ext W.degree C.even _
    _ ≤ bound j / m ^ (2*j) * ‖C.pullback v‖ := W.exterior j _
    _ ≤ bound j / m ^ (2*j) * (Real.sqrt 2 * ‖v‖) :=
      mul_le_mul_of_nonneg_left (C.pullback_bound v)
        (div_nonneg (hBound j) (by rw [pow_mul]; positivity))
    _ = _ := by ring

/-- The positive-rank condition permits taking the logarithm of the
half-rank estimate without assigning a finite logarithm to an empty code. -/
theorem log_rank (hDim : 0 < Module.finrank ℂ W.coefficients) :
    rate * m ^ 2 ≤ Real.log 2 + Real.log (Module.finrank ℂ C.coefficients : ℝ) := by
  have hOut : 0 < Module.finrank ℂ C.coefficients := by
    have := C.half_rank
    omega
  have hRank : (Module.finrank ℂ W.coefficients : ℝ) ≤ 2 * (Module.finrank ℂ C.coefficients : ℝ) := by
    exact_mod_cast C.half_rank
  have hIn : (Module.finrank ℂ W.coefficients : ℝ) ∈ Set.Ioi (0 : ℝ) :=
    Set.mem_Ioi.mpr (Nat.cast_pos.mpr hDim)
  have hImage : 2 * (Module.finrank ℂ C.coefficients : ℝ) ∈ Set.Ioi (0 : ℝ) :=
    Set.mem_Ioi.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr hOut))
  have h := Real.strictMonoOn_log.monotoneOn hIn hImage hRank
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Nat.cast_ne_zero.mpr hOut.ne')] at h
  rw [← LinearMap.finrank_range_of_inj W.install.injective] at h
  exact W.rank.trans h

/-- The projected range can pass through the existing attained-shell
interfaces after reserving the finite log-rank loss. -/
def toShell {rate' : ℝ} (hRate : rate' * m ^ 2 + Real.log 2 ≤ rate * m ^ 2)
    (hDim : 0 < Module.finrank ℂ W.coefficients) (hBound : ∀ j, 0 ≤ bound j) :
    FillingShell x p m τ rate' count ext (fun j => Real.sqrt 2 * bound j) where
  coefficients := C.coefficients
  finite := C.finite
  install := C.coefficients.subtypeₗᵢ
  degree := W.degree
  bins := W.bins
  binBand := W.binBand
  population := W.population
  momentumScale := W.momentumScale
  momentumScale_pos := W.momentumScale_pos
  chartLength := W.chartLength
  chartLength_pos := W.chartLength_pos
  chartLength_le := W.chartLength_le
  charge := W.charge
  rank := by
    rw [LinearMap.finrank_range_of_inj C.coefficients.subtypeₗᵢ.injective]
    linarith [C.log_rank hDim]
  count_with_marker := W.count_with_marker
  rotations v := by
    change BodyPlacement.RotationSinglet x (v : x.H.E)
    rw [← C.projected v]
    exact parity_singlet x C.even (W.rotations (C.pullback v))
  rounded_support v := C.supported v (W.rounded_support (C.pullback v))
  support v := C.supported v (W.support (C.pullback v))
  exterior := C.exterior hBound

/-- Every digit uses the preferred scalar action, uniformly over the whole
digit space. The standard basis may now be selected on this pure range. -/
theorem exists_digits {d : ℕ} (hd : d ≤ Module.finrank ℂ C.coefficients) :
    ∃ Z : (Dits d).E →ₗᵢ[ℂ] x.H.E, ∀ u,
      (Z u) ∈ C.coefficients ∧
      x.θ.boundary.symmetry.sign (Z u) = RowSign.eigenvalue C.even • Z u := by
  let : FiniteDimensional ℂ C.coefficients := C.finite
  let J := attainedCoefficients hd
  exact ⟨C.coefficients.subtypeₗᵢ.comp J, fun u => ⟨(J u).property, C.phase (J u)⟩⟩

/-- The manuscript's marker count makes the total scalar count even:
one triple for the odd code, two for the even code. This count is
conditional on the markers having the prescribed all-scalar profiles. -/
theorem marker_count_support (v : C.coefficients) :
    BodyPlacement.Supported x (v : x.H.E) (fun _ _ σ =>
      Even ((Finset.univ.filter (fun j => σ j = sc)).card + (if C.even then 3 else 0) + 3)) := by
  intro n
  let T := x.θ.boundary.symmetry
  let ε := RowSign.eigenvalue C.even
  have hε := (RowTableSpectrum.sectors x).wave_smul n ε (v : x.H.E)
  change x.F.wave n (ε • (v : x.H.E)) =ᵐ[volume] ε • x.F.wave n v at hε
  rw [← C.phase v] at hε
  filter_upwards [hε, RowSign.wave_sign T n v] with k hk hs σ hv
  have hEq : RowSign.weight σ * x.F.wave n v k σ = ε * x.F.wave n v k σ := by
    rw [← hs σ, hk]
    rfl
  exact even_with_markers C.even σ (mul_right_cancel₀ hv hEq)

end Compression

/-- Any fixed positive rate margin absorbs the exact log-two loss,
uniformly over shells of sufficiently large physical mass. -/
theorem eventually_rank_budget {rate' : ℝ} (hRatePos : 0 < rate) (hGap : rate' < rate) :
    ∀ᶠ m in atTop, ∀ W : FillingShell x p m τ rate count ext bound,
      rate' * m ^ 2 + Real.log 2 ≤ rate * m ^ 2 ∧
        0 < Module.finrank ℂ W.coefficients := by
  let δ := rate - rate'
  have hδ : 0 < δ := sub_pos.mpr hGap
  filter_upwards [eventually_ge_atTop (max 1 (Real.log 2 / δ))] with m hm W
  have hm₁ : 1 ≤ m := (le_max_left _ _).trans hm
  have hm₀ : 0 < m := zero_lt_one.trans_le hm₁
  have hAbsorb : Real.log 2 ≤ δ * m := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hm)
  have hAbsorb' : Real.log 2 ≤ δ * m ^ 2 :=
    hAbsorb.trans (mul_le_mul_of_nonneg_left (by nlinarith) hδ.le)
  have hRate : rate' * m ^ 2 + Real.log 2 ≤ rate * m ^ 2 := by
    dsimp [δ] at hAbsorb'
    linarith
  have hDim : 0 < Module.finrank ℂ W.coefficients := by
    by_contra! h
    have hRank := W.rank
    rw [LinearMap.finrank_range_of_inj W.install.injective, Nat.eq_zero_of_le_zero h,
      Nat.cast_zero, Real.log_zero] at hRank
    exact (not_le_of_gt (mul_pos hRatePos (sq_pos_of_pos hm₀))) hRank
  exact ⟨hRate, hDim⟩

/-- The interior exponent and translated aperture are uniform over the
compressed code and the same large-mass sector of the original setting. -/
theorem eventually_compressed_interior {rate' aperture N : ℝ}
    (hRatePos : 0 < rate) (hGap : rate' < rate) (hCount : 0 ≤ count)
    (hBound : ∀ j, 0 ≤ bound j) (hExt : 0 < ext) (hAperture : ext < aperture)
    (hN : 0 < N) (l : ℕ) :
    ∀ᶠ m in atTop, ∀ W : FillingShell x p m τ rate count ext bound, ∀ C : Compression W,
      ∃ (hRate : rate' * m ^ 2 + Real.log 2 ≤ rate * m ^ 2)
        (hDim : 0 < Module.finrank ℂ W.coefficients),
        ∀ s : BH.IdleLaw.Setting, BH.IdleLaw.threshold s ≤ m →
          (C.toShell hRate hDim hBound).Interior (aperture*m)
            ((BH.r s.1)^(1/4:ℝ)) (m^(-N)) l := by
  have hInterior := PhysicalLocalizedFillingPrice.eventually_interior x p
    (rate := rate') (τ := τ) hCount (bound := fun j => Real.sqrt 2 * bound j)
    (fun j => mul_nonneg (Real.sqrt_nonneg 2) (hBound j)) hExt hAperture hN l
  have hBudget := eventually_rank_budget (x := x) (p := p) (τ := τ)
    (count := count) (ext := ext) (bound := bound) hRatePos hGap
  filter_upwards [hInterior, hBudget] with m hInterior hBudget W C
  obtain ⟨hRate, hDim⟩ := hBudget W
  exact ⟨hRate, hDim, hInterior (C.toShell hRate hDim hBound)⟩

end QG.Scalar.Microscopic.PhysicalFillingParityRank
