import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalBoseMenu
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingKineticRange

/-! Calibrated kinetic rank and one coefficient inverse on the physical Bose menu. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral QG.Scalar.Laboratory
open scoped Classical FourierTransform SchwartzMap InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingCalibratedRank

open QG.Canonical.BodyPlacement (Supported RotationSinglet)
open PressureFillingBinMenu (MenuIndex RadialProfile)
open PressureFillingPhysicalBoseMenu (LocalChoice physicalMenu orthonormal_physicalMenu radialBands
  filtered_physicalMenu_supported radialProfile_supported_energy physicalMenu_filtered_polynomial
  oneDate_physical_bose_menu)
open PressureFillingKineticRange (exists_normalized_time_profile exists_kinetic_range)
open PressureFillingNeutralSpectral (momentumFrequency)
open PressureFillingNeutralFilter (filtered momentumRead bodyMomentum)
open PressureFillingNeutralOperators (neutralBound)
open PressureFillingEnergyCentre (schwartzSquare_core_pos)
open PressureFillingEnergyFilter (energyFilter energyRead energyDeviation energyFilter_supported)

variable {c : Constants} {x : Realized c}

set_option maxHeartbeats 800000 in
/-- Isometric synthesis of the exact orthonormal columns in their original carrier. -/
def menuSynthesis {ι : Type} [Fintype ι] (v : ι → x.H.E) (hv : Orthonormal ℂ v) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] x.H.E := by
  let b := EuclideanSpace.basisFun ι ℂ
  let L : EuclideanSpace ℂ ι →ₗ[ℂ] x.H.E := b.toBasis.constr ℂ v
  have hL (i : ι) : L (b i) = v i := Module.Basis.constr_basis _ _ _ _
  refine L.isometryOfOrthonormal (v := b.toBasis) b.orthonormal (orthonormal_iff_ite.mpr ?_)
  intro i j
  change ⟪L (b i), L (b j)⟫_ℂ = _
  rw [hL, hL]
  exact orthonormal_iff_ite.mp hv i j

theorem menuSynthesis_basis {ι : Type} [Fintype ι] (v : ι → x.H.E) (hv : Orthonormal ℂ v) (i : ι) :
    menuSynthesis v hv (EuclideanSpace.basisFun ι ℂ i) = v i :=
  Module.Basis.constr_basis _ _ _ _

theorem menuSynthesis_apply {ι : Type} [Fintype ι] (v : ι → x.H.E) (hv : Orthonormal ℂ v)
    (u : EuclideanSpace ℂ ι) :
    menuSynthesis v hv u = ∑ i, u i • v i := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℂ).sum_repr u, map_sum]
  simp only [map_smul, menuSynthesis_basis, EuclideanSpace.basisFun_repr]

/-- The selected physical range, its original graph readings and its single
inverse to the retained coefficient space. -/
structure KineticSelection {ι : Type} [Fintype ι] (x : Realized c)
    (r : ℝ) (η : 𝓢(ℝ, ℂ)) (A lo hi penalty : ℝ)
    (W : EuclideanSpace ℂ ι →ₗᵢ[ℂ] x.H.E) (test : ∀ n, Shell n → Spins n → Prop) where
  centre : ℝ
  centre_mem : centre ∈ Icc (lo - 1 / A) (hi + 1 / A)
  coefficients : Submodule ℂ (EuclideanSpace ℂ ι)
  range : Submodule ℂ x.H.E
  pullback : range ≃L[ℂ] coefficients
  output : ∀ w : range,
    let u := W (pullback w : EuclideanSpace ℂ ι)
    let d := energyRead x η A centre (filtered x r A u)
    let p (j : Axis) := energyFilter x η A centre (momentumRead x r A j u)
    energyFilter x η A centre (filtered x r A u) = (w : x.H.E) ∧
    RotationSinglet x (w : x.H.E) ∧
    Supported x (w : x.H.E) (fun n k σ => test n k σ ∧ Body.energy c k ∈ Icc lo hi) ∧
    Graph (x.F.charge.mult (energyDeviation c A centre)) (w : x.H.E) d ∧
    (∀ j, Graph (x.F.charge.mult (bodyMomentum A j ∘ momentumFrequency (c := c))) (w : x.H.E) (p j)) ∧
    ‖d‖ ^ 2 + ∑ j, ‖p j‖ ^ 2 ≤ penalty⁻¹ * ‖w‖ ^ 2

/-- The selected physical space is finite dimensional by its exact coefficient inverse. -/
theorem KineticSelection.finite {ι : Type} [Fintype ι] {r A lo hi penalty : ℝ} {η : 𝓢(ℝ, ℂ)}
    {W : EuclideanSpace ℂ ι →ₗᵢ[ℂ] x.H.E} {test : ∀ n, Shell n → Spins n → Prop}
    (S : KineticSelection x r η A lo hi penalty W test) : FiniteDimensional ℂ S.range :=
  FiniteDimensional.of_injective S.pullback.toLinearMap S.pullback.injective

/-- Both the coefficient inverse and synthesis back into the raw menu pay
the same norm bound. -/
theorem KineticSelection.raw_le {ι : Type} [Fintype ι] {r A lo hi penalty : ℝ} {η : 𝓢(ℝ, ℂ)}
    {W : EuclideanSpace ℂ ι →ₗᵢ[ℂ] x.H.E} {test : ∀ n, Shell n → Spins n → Prop}
    (S : KineticSelection x r η A lo hi penalty W test) {C : ℝ}
    (hC : ‖S.pullback.toContinuousLinearMap‖ ≤ C) (w : S.range) :
    ‖W (S.pullback w : EuclideanSpace ℂ ι)‖ ≤ C * ‖w‖ := by
  rw [W.norm_map]
  exact S.pullback.toContinuousLinearMap.le_of_opNorm_le hC w

/-- Any defect that is rapid on the raw coefficients remains rapid on the
selected range, through the same pullback for every required order. -/
theorem KineticSelection.transfer_raw_rate {ι : Type} [Fintype ι] {r A lo hi penalty : ℝ}
    {η : 𝓢(ℝ, ℂ)} {W : EuclideanSpace ℂ ι →ₗᵢ[ℂ] x.H.E} {test : ∀ n, Shell n → Spins n → Prop}
    (S : KineticSelection x r η A lo hi penalty W test) {C B K : ℝ} (hK : 0 < K) (hB : 0 ≤ B)
    {d p : ℕ} (hInverse : ‖S.pullback.toContinuousLinearMap‖ ≤ C * K ^ d)
    (defect : EuclideanSpace ℂ ι → ℝ)
    (hDefect : ∀ u, defect u ≤ B / K ^ (p + d) * ‖u‖) (w : S.range) :
    defect (S.pullback w) ≤ C * B / K ^ p * ‖w‖ := by
  have hScale : 0 ≤ B / K ^ (p + d) := by positivity
  calc
    _ ≤ B / K ^ (p + d) * ‖(S.pullback w : EuclideanSpace ℂ ι)‖ := hDefect _
    _ ≤ B / K ^ (p + d) * (C * K ^ d * ‖w‖) :=
      mul_le_mul_of_nonneg_left (S.pullback.toContinuousLinearMap.le_of_opNorm_le hInverse w) hScale
    _ = _ := by rw [pow_add]; field_simp [hK.ne']

/-- A polynomial rank fraction only loses logarithmically many states in
the logarithmic count. The loss fits any fixed cubic margin in the filling scale. -/
theorem eventually_log_rank_loss {q slack : ℝ} (hq : 0 < q) (hSlack : 0 < slack) (d : ℕ) :
    ∀ᶠ K : ℝ in atTop, ∀ {m n : ℕ}, 0 < m → q / K ^ d * m ≤ (n : ℝ) →
      Real.log (m : ℝ) - slack * K ^ 3 ≤ Real.log (n : ℝ) := by
  let C := (d : ℝ) + |Real.log q|
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (C / slack)] with K hK hBig
  intro m n hm hRank
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hFactor : 0 < q / K ^ d := div_pos hq (pow_pos hKpos _)
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hLog := Real.log_le_log (mul_pos hFactor hmpos) hRank
  rw [Real.log_mul hFactor.ne' hmpos.ne', Real.log_div hq.ne' (pow_ne_zero _ hKpos.ne'), Real.log_pow] at hLog
  have hLoss : (d : ℝ) * Real.log K - Real.log q ≤ slack * K ^ 3 := by
    calc
      _ ≤ (d : ℝ) * K + |Real.log q| * K := by
        have hLogK := (Real.log_le_sub_one_of_pos hKpos).trans (sub_le_self K zero_le_one)
        have h₁ := mul_le_mul_of_nonneg_left hLogK (Nat.cast_nonneg d)
        have h₂ := (neg_le_abs (Real.log q)).trans
          (le_mul_of_one_le_right (abs_nonneg (Real.log q)) hK)
        linarith
      _ = C * K := by dsimp [C]; ring
      _ ≤ slack * K ^ 2 := by
        have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hSlack).mp hBig) hKpos.le
        convert h using 1
        ring
      _ ≤ slack * K ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by decide)) hSlack.le
  linarith

set_option maxHeartbeats 1000000 in
/-- The exponent-75 neutral mass and the width of the exact kinetic
interval yield a rank fraction with exponent 79 and a single inverse
with exponent 40. The time profile and penalty are fixed before the scale. -/
theorem exists_polynomial_kinetic_selection (x : Realized c) {r τ lower L : ℝ}
    (hr : 0 < r) (hτ : 0 < τ) (hlo : lower < 1) (hL : 0 < L) :
    ∃ η : 𝓢(ℝ, ℂ), tsupport η ⊆ Icc (-τ) τ ∧
      (∀ t, ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖ ≤ (neutralBound hr)⁻¹) ∧
      ∃ penalty > 0, ∃ q > 0, ∃ C > 0,
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] {A K : ℝ}, 0 < A → 1 ≤ K →
        ∀ (W : EuclideanSpace ℂ ι →ₗᵢ[ℂ] x.H.E) (test : ∀ n, Shell n → Spins n → Prop),
          let lo := lower * K ^ 4 / A
          let hi := K ^ 4 / A
          let v i := W (EuclideanSpace.basisFun ι ℂ i)
          let mass := (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖filtered x r A (v i)‖ ^ 2
          (∀ u, Supported x (filtered x r A (W u))
            (fun n k σ => test n k σ ∧ Body.energy c k ∈ Icc lo hi)) →
          L / K ^ (75 : ℕ) ≤ mass →
          (Fintype.card ι : ℝ)⁻¹ * (∑ i, ∑ j : Axis, ‖momentumRead x r A j (v i)‖ ^ 2) ≤
            (648 * r⁻¹ ^ 2) * mass →
          ∃ S : KineticSelection x r η A lo hi penalty W test,
            q / K ^ (79 : ℕ) * Fintype.card ι ≤ (Module.finrank ℂ S.range : ℝ) ∧
            ‖S.pullback.toContinuousLinearMap‖ ≤ C * K ^ (40 : ℕ) := by
  obtain ⟨η, hηSupport, hηZero, hηNorm⟩ := exists_normalized_time_profile hr hτ
  have hM : 0 ≤ 648 * r⁻¹ ^ 2 := by positivity
  obtain ⟨penalty, hPenalty, select⟩ :=
    exists_kinetic_range x hr η hηZero hηNorm (zero_lt_one : (0 : ℝ) < 1) hM
  let core := ∫ t in Icc (-1 : ℝ) 1, ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖ ^ 2
  have hCore : 0 < core := schwartzSquare_core_pos (𝓕 η : 𝓢(ℝ, ℂ)) (t := 0) (by norm_num) hηZero
  let q := core * L / (8 * (1 - lower + 2))
  have hq : 0 < q := div_pos (mul_pos hCore hL)
    (mul_pos (by norm_num) (add_pos (sub_pos.mpr hlo) (by norm_num)))
  refine ⟨η, hηSupport, hηNorm, penalty, hPenalty, q, hq, (Real.sqrt q)⁻¹,
    inv_pos.mpr (Real.sqrt_pos_of_pos hq), ?_⟩
  intro ι instI instN A K hA hK W test lo hi v mass hSupport hMass hMomentum
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hWindow : lo ≤ hi := by
    dsimp [lo, hi]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) hlo.le) hA.le
  have hMassPos : 0 < mass := (div_pos hL (pow_pos hKpos _)).trans_le hMass
  have hColumn (i : ι) : Supported x (filtered x r A (v i)) (fun _ k _ => Body.energy c k ∈ Icc lo hi) :=
    fun n => (hSupport (EuclideanSpace.basisFun ι ℂ i) n).mono fun _ hk σ hσ => (hk σ hσ).2
  obtain ⟨e, he, E, S, R, hRank, hInverse, hOutput⟩ := select hA hWindow W hColumn hMassPos hMomentum
  let θ := core * mass / (8 * (A * (hi - lo) + 2))
  simp only [mul_one] at hRank hInverse
  change θ * Fintype.card ι ≤ (Module.finrank ℂ S : ℝ) at hRank
  change ‖R.toContinuousLinearMap‖ ≤ (Real.sqrt θ)⁻¹ at hInverse
  let result : KineticSelection x r η A lo hi penalty W test :=
    ⟨e, he, E, S, R, fun w => by
      obtain ⟨hEq, hSpin, hD, hP, hMom⟩ := hOutput w
      refine ⟨hEq, hSpin, ?_, hD, hP, hMom⟩
      rw [← hEq]
      exact energyFilter_supported x η A e (hSupport (R w : EuclideanSpace ℂ ι))⟩
  have hLen : A * (hi - lo) + 2 = (1 - lower) * K ^ 4 + 2 := by
    dsimp [lo, hi]
    field_simp [hA.ne']
  have hLenPos : 0 < 8 * (A * (hi - lo) + 2) := by
    rw [hLen]
    exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hlo.le) (by positivity)) (by norm_num))
  have hLenBound : 8 * (A * (hi - lo) + 2) ≤ 8 * (1 - lower + 2) * K ^ 4 := by
    have hK₄ : 1 ≤ K ^ 4 := one_le_pow₀ hK
    rw [hLen]
    nlinarith
  have hθ : q / K ^ (79 : ℕ) ≤ θ := by
    calc
      _ = (core * (L / K ^ (75 : ℕ))) / (8 * (1 - lower + 2) * K ^ 4) := by
        dsimp [q]
        have hbase : (1 - lower + 2) ≠ 0 := (add_pos (sub_pos.mpr hlo) (by norm_num)).ne'
        rw [show (79 : ℕ) = 75 + 4 by decide, pow_add]
        field_simp [hbase, hKpos.ne']
      _ ≤ _ := by
        dsimp only [θ]
        exact (div_le_div_of_nonneg_left (mul_nonneg hCore.le (by positivity)) hLenPos hLenBound).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMass hCore.le) hLenPos.le)
  have hθ₈₀ : q / K ^ (80 : ℕ) ≤ θ :=
    (div_le_div_of_nonneg_left hq.le (pow_pos hKpos _) (pow_le_pow_right₀ hK (by decide))).trans hθ
  have hSqrt : Real.sqrt (q / K ^ (80 : ℕ)) = Real.sqrt q / K ^ (40 : ℕ) := by
    rw [Real.sqrt_div hq.le, show (80 : ℕ) = 40 * 2 by decide, pow_mul, Real.sqrt_sq (by positivity)]
  have hRootLe := Real.sqrt_le_sqrt hθ₈₀
  have hRootPos : 0 < Real.sqrt (q / K ^ (80 : ℕ)) := Real.sqrt_pos_of_pos (div_pos hq (pow_pos hKpos _))
  refine ⟨result, (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _)).trans hRank, ?_⟩
  change ‖R.toContinuousLinearMap‖ ≤ _
  calc
    _ ≤ (Real.sqrt θ)⁻¹ := hInverse
    _ ≤ (Real.sqrt (q / K ^ (80 : ℕ)))⁻¹ :=
      (inv_le_inv₀ (hRootPos.trans_le hRootLe) hRootPos).mpr hRootLe
    _ = _ := by rw [hSqrt, inv_div, div_eq_mul_inv, mul_comm]

section BoseSynthesis

variable {b lower upper entropy ξ K A : ℝ} {z g : ℝ → ℝ} {hA : 0 < A}
variable {D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower upper entropy}
variable {τ ρ M : Fin D.size → ℝ} {tail : Fin D.size → ℕ → ℝ}
variable (B : ∀ i, OneDatePhysicalPairedBin x b (D.lo i) (D.hi i) ξ K A (τ i) (ρ i) (M i) (tail i) hA)
variable (hK : 0 < K) (hFloor : ∀ i, oneDatePrefilterModeCount D ξ K i ≤ Module.finrank ℂ (B i).H.E)

/-- The raw coefficient synthesis used by kinetic selection. Its basis
columns are the physical Bose menu on the retained rounded alphabet. -/
def boseSynthesis : EuclideanSpace ℂ (MenuIndex (LocalChoice D ξ K)) →ₗᵢ[ℂ] x.H.E :=
  menuSynthesis (physicalMenu B hK hFloor) (orthonormal_physicalMenu B hK hFloor)

theorem boseSynthesis_basis (i : MenuIndex (LocalChoice D ξ K)) :
    boseSynthesis B hK hFloor (EuclideanSpace.basisFun _ ℂ i) = physicalMenu B hK hFloor i :=
  menuSynthesis_basis _ _ i

private theorem boseSynthesis_neutral_profile {r : ℝ} (hr : 0 < r)
    (u : EuclideanSpace ℂ (MenuIndex (LocalChoice D ξ K))) :
    Supported x (filtered x r A (boseSynthesis B hK hFloor u))
      (fun n k _ => RadialProfile c (radialBands D K A) (oneDatePrefilterPopulation D ξ K) n k) := by
  rw [boseSynthesis, menuSynthesis_apply]
  exact filtered_physicalMenu_supported B hK hFloor hr Finset.univ fun i => u i

end BoseSynthesis

section Canonical

variable {b lower entropy ξ : ℝ} {z g : ℝ → ℝ} {radius : Radius}
variable {D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower 1 entropy}
variable {τ ρ M : Fin D.size → ℝ} {tail : Fin D.size → ℕ → ℝ}

private theorem scale_of_chart (p : Body.Calibration radius) {K : ℝ} (hK : 0 ≤ K) :
    oneDatePrefilterScale p (p.κ * K ^ (3 / 2 : ℝ)) = K := by
  rw [oneDatePrefilterScale, mul_comm p.κ, mul_div_cancel_right₀ _ p.price.1.ne',
    ← Real.rpow_mul hK, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one]

private theorem chart_of_scale (p : Body.Calibration radius) {A : ℝ} (hA : 0 ≤ A) :
    p.κ * (oneDatePrefilterScale p A) ^ (3 / 2 : ℝ) = A := by
  rw [oneDatePrefilterScale, ← Real.rpow_mul (div_nonneg hA p.price.1.le),
    show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one, mul_comm p.κ, div_mul_cancel₀ _ p.price.1.ne']

/-- The selected range for the very same calibrated prefilter, with the
two exact energy endpoints and one bounded inverse to the raw Bose coefficients. -/
structure BoseKineticOutcome (x : Realized c) (p : Body.Calibration radius)
    (D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower 1 entropy)
    (ξ : ℝ) (τ ρ M : Fin D.size → ℝ) (tail : Fin D.size → ℕ → ℝ)
    (A r : ℝ) (η : 𝓢(ℝ, ℂ)) (penalty q pull rate : ℝ) where
  prefilter : OneDatePrefilterData x p D ξ A
  chart_pos : 0 < A
  banks : ∀ i, OneDatePhysicalPairedBin x b (D.lo i) (D.hi i) ξ (oneDatePrefilterScale p A) A
    (τ i) (ρ i) (M i) (tail i) chart_pos
  floor_fit : ∀ i, oneDatePrefilterModeCount D ξ (oneDatePrefilterScale p A) i ≤
    Module.finrank ℂ (banks i).H.E
  scale_pos : 0 < oneDatePrefilterScale p A
  same_modes : ∀ i s (j : Fin (oneDatePrefilterModeCount D ξ (oneDatePrefilterScale p A) i)),
    prefilter.modes.mode ⟨(i,s),j⟩ = (banks i).column (s, Fin.castLE (floor_fit i) j)
  selection :
    let K := oneDatePrefilterScale p A
    KineticSelection x r η A (lower * K ^ 4 / A) (K ^ 4 / A) penalty
      (boseSynthesis banks scale_pos floor_fit)
      (fun n k _ => RadialProfile c (radialBands D K A) (oneDatePrefilterPopulation D ξ K) n k)
  rank_fraction :
    let K := oneDatePrefilterScale p A
    q / K ^ (79 : ℕ) * Fintype.card (MenuIndex (LocalChoice D ξ K)) ≤
      (Module.finrank ℂ selection.range : ℝ)
  rank_count : rate * A ^ 2 ≤ Real.log (Module.finrank ℂ selection.range : ℝ)
  pullback_norm :
    ‖selection.pullback.toContinuousLinearMap‖ ≤ pull * (oneDatePrefilterScale p A) ^ (40 : ℕ)

set_option maxHeartbeats 1600000 in
/-- The exact physical Bose menu retains the calibrated quadratic count
after one common neutral filter and one kinetic selection, for any fixed
positive entropy slack and fixed positive cap on the neutral displacement
radius. All later estimates on the raw menu use the same polynomial
coefficient inverse. -/
theorem oneDate_calibrated_kinetic_range_with_radius_cap (x : Realized c) (p : Body.Calibration radius)
    {b lower slack ε cap : ℝ} (hb : 0 < b) (hlo : lower < 1) (hSlack : 0 < slack) (hε : 0 < ε)
    (hCap : 0 < cap) :
    ∃ β, Body.boseScale b < β ∧ β < Body.boseScale b + ε ∧
      ∃ D : OneDateFillingBinDesign (b ^ 3 / Real.pi) (oneDateBosePopulation β) (oneDateBinEntropy 1)
        lower 1 (4 * Body.boseScale b / 3 - (slack / 2) * p.κ ^ 2),
      ∃ ξ ∈ Ioo (0 : ℝ) 1, ∃ τ ρ M : Fin D.size → ℝ, ∃ tail : Fin D.size → ℕ → ℝ,
        (∀ i, 0 < τ i ∧ 0 < ρ i ∧ 0 ≤ M i ∧ ∀ N, 0 ≤ tail i N) ∧
        ∃ (r : ℝ) (hr : 0 < r), r ≤ cap ∧ (∀ i, 2 * r ≤ ρ i) ∧
        ∃ τ₀ > 0, (∀ i, 4 * Real.pi * τ₀ ≤ τ i) ∧
        ∃ η : 𝓢(ℝ, ℂ), tsupport η ⊆ Icc (-τ₀) τ₀ ∧
          (∀ t, ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖ ≤ (neutralBound hr)⁻¹) ∧
          ∃ penalty > 0, ∃ q > 0, ∃ pull > 0, ∀ᶠ A : ℝ in atTop,
            Nonempty (BoseKineticOutcome x p D ξ τ ρ M tail A r η penalty q pull
              (4 * Body.boseScale b / (3 * p.κ ^ 2) - slack)) := by
  obtain ⟨β, hβ, hNear, D, ξ, hξ, τ, ρ, M, tail, hRates, Q, hQ, hData⟩ :=
    oneDate_physical_bose_menu x p hb hlo (half_pos hSlack) hε
  let : Nonempty (Fin D.size) := ⟨⟨0, D.size_pos⟩⟩
  obtain ⟨iρ, _, hρmin⟩ := Finset.exists_min_image Finset.univ ρ Finset.univ_nonempty
  obtain ⟨iτ, _, hτmin⟩ := Finset.exists_min_image Finset.univ τ Finset.univ_nonempty
  let r := min cap (ρ iρ / 2)
  have hr : 0 < r := lt_min hCap (half_pos (hRates iρ).2.1)
  have hTimeFactor : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  let τ₀ := τ iτ / (4 * Real.pi)
  have hτ₀ : 0 < τ₀ := div_pos (hRates iτ).1 hTimeFactor
  have hTime (i : Fin D.size) : 4 * Real.pi * τ₀ ≤ τ i := by
    dsimp [τ₀]
    rw [mul_div_cancel₀ _ hTimeFactor.ne']
    exact hτmin i (Finset.mem_univ i)
  have hRadius (i : Fin D.size) : 2 * r ≤ ρ i := by
    have hHalf : r ≤ ρ iρ / 2 := min_le_right _ _
    linarith only [hHalf, hρmin i (Finset.mem_univ i)]
  have hβ₀ : 0 < Body.boseScale b := by unfold Body.boseScale; positivity
  have hz (i : Fin D.size) : 0 ≤ oneDateBosePopulation β (D.tag i) := by
    have he := Real.one_lt_exp_iff.mpr (mul_pos (hβ₀.trans hβ) ((D.lo_pos i).trans (D.tag_inside i).1))
    exact div_nonneg zero_le_one (sub_nonneg.mpr he.le)
  obtain ⟨A₀, hTail⟩ := eventually_atTop.mp hData
  let Amin := max 2 A₀
  let chart (K : ℝ) := max Amin (p.κ * K ^ (3 / 2 : ℝ))
  let K' (K : ℝ) := oneDatePrefilterScale p (chart K)
  have hChart (K : ℝ) : A₀ ≤ chart K := (le_max_right _ _).trans (le_max_left _ _)
  have hPullScale : ∀ᶠ K in atTop, K' K = K := by
    have hTop : Tendsto (fun K : ℝ => p.κ * K ^ (3 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : 0 < (3 / 2 : ℝ))).const_mul_atTop p.price.1
    filter_upwards [hTop.eventually_ge_atTop Amin, eventually_ge_atTop (0 : ℝ)] with K hKlarge hK
    exact (congrArg (oneDatePrefilterScale p) (max_eq_right hKlarge)).trans (scale_of_chart p hK)
  have hFamily (K : ℝ) := hTail (chart K) (hChart K)
  choose F hA B hFloor hK' hModes hOrtho hCount hDegree using hFamily
  obtain ⟨L, hL, hNeutral⟩ := physicalMenu_filtered_polynomial x hb hξ.2.le
    (fun i => (hRates i).2.2.1) (fun i => (hRates i).2.2.2) hz
    chart K' hA hK' hPullScale B hFloor hr hRadius
  obtain ⟨η, hη, hηNorm, penalty, hPenalty, q, hq, pull, hPull, select⟩ :=
    exists_polynomial_kinetic_selection x hr hτ₀ hlo hL
  refine ⟨β, hβ, hNear, D, ξ, hξ, τ, ρ, M, tail, hRates, r, hr, min_le_left _ _, hRadius,
    τ₀, hτ₀, hTime, η, hη, hηNorm, penalty, hPenalty,
    q, hq, pull, hPull, ?_⟩
  let Outcome (A : ℝ) := BoseKineticOutcome x p D ξ τ ρ M tail A r η penalty q pull
    (4 * Body.boseScale b / (3 * p.κ ^ 2) - slack)
  have hMargin : 0 < (slack / 2) * p.κ ^ 2 := mul_pos (half_pos hSlack) (sq_pos_of_pos p.price.1)
  have hResult : ∀ᶠ K in atTop, Nonempty (Outcome (chart K)) := by
    filter_upwards [hNeutral, hPullScale, eventually_ge_atTop (1 : ℝ),
      eventually_log_rank_loss hq hMargin 79] with K hNeutralK hScaleK hK hLoss
    let W := boseSynthesis (B K) (hK' K) (hFloor K)
    let test (n : ℕ) (k : Shell n) (_ : Spins n) :=
      RadialProfile c (radialBands D (K' K) (chart K)) (oneDatePrefilterPopulation D ξ (K' K)) n k
    have hSupp (u : EuclideanSpace ℂ (MenuIndex (LocalChoice D ξ (K' K)))) :
        Supported x (filtered x r (chart K) (W u))
          (fun n k σ => test n k σ ∧ Body.energy c k ∈
            Icc (lower * (K' K) ^ 4 / chart K) ((K' K) ^ 4 / chart K)) :=
      radialProfile_supported_energy (F K)
        (boseSynthesis_neutral_profile (B K) (hK' K) (hFloor K) hr u)
    have hMass := hNeutralK.1
    have hEq : L / K ^ (75 : ℕ) = L / (K' K) ^ (75 : ℕ) := by rw [hScaleK]
    rw [hEq] at hMass
    have hKlarge : 1 ≤ K' K := hScaleK.symm ▸ hK
    have hMass' : L / (K' K) ^ (75 : ℕ) ≤
        (Fintype.card (MenuIndex (LocalChoice D ξ (K' K))) : ℝ)⁻¹ *
          ∑ i, ‖filtered x r (chart K) (W (EuclideanSpace.basisFun _ ℂ i))‖ ^ 2 := by
      simpa only [W, boseSynthesis_basis] using hMass
    have hMomentum :
        (Fintype.card (MenuIndex (LocalChoice D ξ (K' K))) : ℝ)⁻¹ *
          (∑ i, ∑ j : Axis, ‖momentumRead x r (chart K) j (W (EuclideanSpace.basisFun _ ℂ i))‖ ^ 2) ≤
          (648 * r⁻¹ ^ 2) * ((Fintype.card (MenuIndex (LocalChoice D ξ (K' K))) : ℝ)⁻¹ *
            ∑ i, ‖filtered x r (chart K) (W (EuclideanSpace.basisFun _ ℂ i))‖ ^ 2) := by
      simpa only [W, boseSynthesis_basis] using hNeutralK.2
    obtain ⟨S, hRank, hInv⟩ := select (hA K) hKlarge W test hSupp hMass' hMomentum
    have hRank' : q / K ^ (79 : ℕ) * Fintype.card (MenuIndex (LocalChoice D ξ (K' K))) ≤
        (Module.finrank ℂ S.range : ℝ) := by
      calc
        _ = q / (K' K) ^ (79 : ℕ) * Fintype.card (MenuIndex (LocalChoice D ξ (K' K))) :=
          congrArg (fun t : ℝ => q / t ^ (79 : ℕ) *
            (Fintype.card (MenuIndex (LocalChoice D ξ (K' K))) : ℝ)) hScaleK.symm
        _ ≤ _ := hRank
    have hlog := hLoss Fintype.card_pos hRank'
    have hCube : K ^ 3 = (chart K / p.κ) ^ 2 := calc
      _ = (K' K) ^ 3 := congrArg (fun t : ℝ => t ^ (3 : ℕ)) hScaleK.symm
      _ = _ := (oneDate_prefilterScale_normalization p (hA K)).1
    have hQuadratic : (slack / 2) * p.κ ^ 2 * K ^ 3 = (slack / 2) * (chart K) ^ 2 := by
      rw [hCube]
      field_simp [p.price.1.ne']
    rw [hQuadratic] at hlog
    refine ⟨⟨F K, hA K, B K, hFloor K, hK' K, hModes K, S, hRank, ?_, hInv⟩⟩
    calc
      _ = (4 * Body.boseScale b / (3 * p.κ ^ 2) - slack / 2) * (chart K) ^ 2 -
          (slack / 2) * (chart K) ^ 2 := by ring
      _ ≤ _ := (sub_le_sub_right (hCount K) _).trans hlog
  have hResultA := (oneDate_prefilterScale_atTop p).eventually hResult
  filter_upwards [hResultA, eventually_ge_atTop Amin] with A hA hLarge
  have hA₀ : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 2).trans ((le_max_left _ _).trans hLarge)
  have hEq : chart (oneDatePrefilterScale p A) = A := by
    dsimp [chart]
    rw [chart_of_scale p hA₀, max_eq_right hLarge]
  exact (congrArg (fun a => Nonempty (Outcome a)) hEq) ▸ hA

/-- The calibrated quadratic count and its shared polynomial coefficient
inverse with a neutral displacement radius selected from the bank bounds. -/
theorem oneDate_calibrated_kinetic_range (x : Realized c) (p : Body.Calibration radius)
    {b lower slack ε : ℝ} (hb : 0 < b) (hlo : lower < 1) (hSlack : 0 < slack) (hε : 0 < ε) :
    ∃ β, Body.boseScale b < β ∧ β < Body.boseScale b + ε ∧
      ∃ D : OneDateFillingBinDesign (b ^ 3 / Real.pi) (oneDateBosePopulation β) (oneDateBinEntropy 1)
        lower 1 (4 * Body.boseScale b / 3 - (slack / 2) * p.κ ^ 2),
      ∃ ξ ∈ Ioo (0 : ℝ) 1, ∃ τ ρ M : Fin D.size → ℝ, ∃ tail : Fin D.size → ℕ → ℝ,
        (∀ i, 0 < τ i ∧ 0 < ρ i ∧ 0 ≤ M i ∧ ∀ N, 0 ≤ tail i N) ∧
        ∃ (r : ℝ) (hr : 0 < r), (∀ i, 2 * r ≤ ρ i) ∧
        ∃ τ₀ > 0, (∀ i, 4 * Real.pi * τ₀ ≤ τ i) ∧
        ∃ η : 𝓢(ℝ, ℂ), tsupport η ⊆ Icc (-τ₀) τ₀ ∧
          (∀ t, ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖ ≤ (neutralBound hr)⁻¹) ∧
          ∃ penalty > 0, ∃ q > 0, ∃ pull > 0, ∀ᶠ A : ℝ in atTop,
            Nonempty (BoseKineticOutcome x p D ξ τ ρ M tail A r η penalty q pull
              (4 * Body.boseScale b / (3 * p.κ ^ 2) - slack)) := by
  obtain ⟨β, hβ, hNear, D, ξ, hξ, τ, ρ, M, tail, hRates, r, hr, _, hRadius, hData⟩ :=
    oneDate_calibrated_kinetic_range_with_radius_cap x p hb hlo hSlack hε (zero_lt_one : (0 : ℝ) < 1)
  exact ⟨β, hβ, hNear, D, ξ, hξ, τ, ρ, M, tail, hRates, r, hr, hRadius, hData⟩

end Canonical

end QG.Scalar.Binding.PressureFillingCalibratedRank
