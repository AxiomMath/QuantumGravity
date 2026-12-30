import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The actual radial aperture band and its compressed momentum bound. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven MeasureTheory Filter Set

variable {d : Mesh} {R : ℝ}

local notation "WaveL2" => (ℝ →₂[volume] ℂ)

open private momentum optical_momentum_band from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms

private theorem radialMemLp {f : Wave} (hf : positiveBand f) : MemLp f 2 volume :=
  (hf.1 0).continuous.memLp_of_hasCompactSupport hf.2.1

def radialLp {f : Wave} (hf : positiveBand f) : WaveL2 :=
  (radialMemLp hf).toLp f

theorem radialLp_ae {f : Wave} (hf : positiveBand f) :
    (radialLp hf : Wave) =ᵐ[volume] f :=
  (radialMemLp hf).coeFn_toLp

theorem radialLp_inner {f g : Wave} (hf : positiveBand f) (hg : positiveBand g) :
    ⟪radialLp hf, radialLp hg⟫_ℂ = waveGram f g := by
  rw [L2.inner_def, waveGram, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards [radialLp_ae hf, radialLp_ae hg] with k hk hl
    rw [RCLike.inner_apply', hk, hl]
  · intro k hk
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hk (hg.2.2 hs)), mul_zero]

variable {a : Aperture d R} (O : Optics a)

private def opticsLp (u : (Dits O.n).E) : WaveL2 :=
  radialLp (O.unit u u).2

private theorem opticsLp_inner (u v : (Dits O.n).E) :
    ⟪opticsLp O u, opticsLp O v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (radialLp_inner (O.unit u u).2 (O.unit v v).2).trans (O.unit u v).1

private theorem opticsLp_norm (u : (Dits O.n).E) : ‖opticsLp O u‖ = ‖u‖ := by
  have h : ‖opticsLp O u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), opticsLp_inner]
  nlinarith [norm_nonneg (opticsLp O u), norm_nonneg u]

private theorem opticsLp_ae (u : (Dits O.n).E) :
    (opticsLp O u : Wave) =ᵐ[volume] O.V u :=
  radialLp_ae (O.unit u u).2

private theorem opticsLp_basis (u : (Dits O.n).E) :
    opticsLp O u = ∑ j : Fin O.n, ⟪ket j, u⟫_ℂ • opticsLp O (ket j) := by
  let T := ∑ j : Fin O.n, ⟪ket j, u⟫_ℂ • opticsLp O (ket j)
  have h (v : (Dits O.n).E) : ⟪opticsLp O v, T⟫_ℂ = ⟪v, u⟫_ℂ := by
    calc
      _ = ⟪v, ∑ j : Fin O.n, ⟪ket j, u⟫_ℂ • ket j⟫_ℂ := by
        simp only [T, inner_sum, inner_smul_right, opticsLp_inner]
      _ = _ := by rw [show (∑ j : Fin O.n, ⟪ket j, u⟫_ℂ • ket j) = u from
        (EuclideanSpace.basisFun (Fin O.n) ℂ).sum_repr' u]
  have hz (v : (Dits O.n).E) : ⟪opticsLp O v, opticsLp O u - T⟫_ℂ = 0 := by
    rw [inner_sub_right, opticsLp_inner, h, sub_self]
  have hT : ⟪T, opticsLp O u - T⟫_ℂ = 0 := by
    simp only [T, sum_inner, inner_smul_left, hz, mul_zero, Finset.sum_const_zero]
  have hzero : opticsLp O u - T = 0 := inner_self_eq_zero (𝕜 := ℂ) |>.mp (by rw [inner_sub_left, hz, hT, sub_zero])
  exact sub_eq_zero.mp hzero

private theorem optics_basis_off_band (j : Fin O.n) :
    ∀ᵐ k ∂volume, k ∉ Icc (gap d R / 4) (3 * bandwidth R) → O.V (ket j) k = 0 := by
  obtain ⟨r, hr, he⟩ := O.eigen j
  filter_upwards [he] with k hk hband
  have hη : a.η k = 0 := image_eq_zero_of_notMem_tsupport fun ht => hband (a.band.2.2.2 ht)
  have hz : r • O.V (ket j) k = 0 := by
    change aperture a (O.V (ket j)) k = r • O.V (ket j) k at hk
    simpa only [aperture, hη, Complex.ofReal_zero, zero_mul] using hk.symm
  exact (smul_eq_zero.mp hz).resolve_left (by linarith)

theorem optics_radial_support (u : (Dits O.n).E) :
    tsupport (O.V u) ⊆ Icc (gap d R / 4) (3 * bandwidth R) := by
  have hcoeff : O.V u =ᵐ[volume] ∑ j : Fin O.n, ⟪ket j, u⟫_ℂ • O.V (ket j) := by
    apply (opticsLp_ae O u).symm.trans
    rw [opticsLp_basis O u]
    exact (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun j _ =>
      (Lp.coeFn_smul _ _).trans ((opticsLp_ae O (ket j)).mono fun k hk =>
        congrArg (fun z : ℂ => ⟪ket j, u⟫_ℂ • z) hk))
  have hpoint : O.V u = ∑ j : Fin O.n, ⟪ket j, u⟫_ℂ • O.V (ket j) := by
    apply Measure.eq_of_ae_eq hcoeff ((O.unit u u).2.1 0).continuous
    change Continuous (fun k => (∑ j : Fin O.n, ⟪ket j, u⟫_ℂ • O.V (ket j)) k)
    simp_rw [Finset.sum_apply]
    exact continuous_finsetSum _ fun j _ =>
      ((O.unit (ket j) (ket j)).2.1 0).continuous.const_smul (⟪ket j, u⟫_ℂ)
  have hzero (j : Fin O.n) (k : ℝ) (hk : k ∉ Icc (gap d R / 4) (3 * bandwidth R)) :
      O.V (ket j) k = 0 := by
    have hc : Continuous (O.V (ket j)) := ((O.unit (ket j) (ket j)).2.1 0).continuous
    have heq : ∀ᵐ x ∂volume.restrict (Icc (gap d R / 4) (3 * bandwidth R))ᶜ,
        O.V (ket j) x = 0 := (ae_restrict_iff' isClosed_Icc.isOpen_compl.measurableSet).mpr
      (optics_basis_off_band O j)
    let U := (Icc (gap d R / 4) (3 * bandwidth R))ᶜ
    have hopen : IsOpen U := isClosed_Icc.isOpen_compl
    have hz := (Measure.eqOn_open_of_ae_eq heq hopen hc.continuousOn continuousOn_const)
    exact hz hk
  apply closure_minimal _ isClosed_Icc
  intro k hk
  by_contra hk'
  apply hk
  rw [hpoint, Finset.sum_apply]
  simp [hzero _ k hk']

private theorem opticsLp_momentum_norm (u : (Dits O.n).E) :
    ‖radialLp (optical_momentum_band (O.unit u u).2)‖ ≤ (3 * bandwidth R) * ‖u‖ := by
  rw [← opticsLp_norm O u]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [radialLp_ae (optical_momentum_band (O.unit u u).2), opticsLp_ae O u]
    with k hk hl
  rw [hk, hl]
  change ‖(k : ℂ) * O.V u k‖ ≤ (3 * bandwidth R) * ‖O.V u k‖
  by_cases ht : k ∈ tsupport (O.V u)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((O.unit u u).2.2.2 ht).le]
    exact mul_le_mul_of_nonneg_right ((optics_radial_support O u ht).2) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport ht]

private theorem opNorm_le_from_inner {n : ℕ} (A : Op (Dits n)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ u v, ‖⟪u, A v⟫_ℂ‖ ≤ ‖u‖ * (M * ‖v‖)) : ‖A‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
  by_cases hzero : A v = 0
  · rw [hzero, norm_zero]
    positivity
  have hx : 0 < ‖A v‖ := norm_pos_iff.mpr hzero
  have hh := h (A v) v
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
    pow_two] at hh
  exact le_of_mul_le_mul_left hh hx

theorem optics_energy_norm (hR : 0 < R) : ‖O.H‖ ≤ 3 * bandwidth R := by
  apply opNorm_le_from_inner _ (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hR.le))
  intro u v
  rw [(O.forms u v).1]
  change ‖waveGram (O.V u) (momentum (O.V v))‖ ≤ _
  rw [← radialLp_inner (O.unit u u).2 (optical_momentum_band (O.unit v v).2)]
  refine (norm_inner_le_norm _ _).trans ?_
  change ‖opticsLp O u‖ * _ ≤ _
  rw [opticsLp_norm]
  exact mul_le_mul_of_nonneg_left (opticsLp_momentum_norm O v) (norm_nonneg _)

end QG.Scalar.Records
