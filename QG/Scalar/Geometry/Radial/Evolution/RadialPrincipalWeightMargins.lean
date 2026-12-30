import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix
import QG.Scalar.Geometry.MassVariation.MassRayCompactEntranceJets
import QG.Scalar.Geometry.Radial.Evolution.RadialPhaseSixSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Uniform symmetrizer margins at the actual radial continuation dates. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow
open private norm_fderiv_le_sum from QG.Scalar.Geometry.Dirichlet.PerturbSobolev

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The prescribed centre inherits the joint smoothness of its actual
flow from any entrance in the compact date set. -/
theorem radial_centre_auxiliary_joint_on_compact (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) :
    ∀ (q : AuxiliarySlot) (n : ℕ),
      ContDiffOn ℝ n (fun p : ℝ × Space3 => auxiliarySlot (A.a p.1) q p.2)
        (K ×ˢ (univ : Set Space3)) := by
  intro q n
  by_cases hn : K.Nonempty
  · obtain ⟨t, ht⟩ := hn
    obtain ⟨I, _, _, hKI, _, _, _, d, hd, ε, hε, _, _, hSolve, hDesc, hMove⟩ := A.moves K hK
    obtain ⟨hCenter, _, _, hSlab, _⟩ := hMove t ht
    have hNear : admissible (A.y t) ε (A.y t) :=
      ⟨(A.lift t).2.1, by simpa only [sub_self, xNorm_zero] using hε⟩
    let f (s : ℝ) := A.flow t s (A.y t)
    have hSlab' := (hSlab _ hNear).2
    obtain ⟨i, rfl⟩ := coordinateSlot_surjective q
    apply (((hSlab'.1 n).2.1 i.val).mono (Set.prod_mono_left hKI)).congr
    intro p hp
    have hp' : p.1 ∈ I := hKI hp.1
    rw [← auxiliarySlot_coordinateSlot, hDesc p.1 hp' (f p.1) (A.y p.1)
      (hSlab'.2 p.1 hp').1 ⟨(A.lift p.1).2.1, by simpa only [sub_self, xNorm_zero] using hd⟩
      (hCenter p.1 hp'), hSolve p.1 hp']
  · simp [Set.not_nonempty_iff_eq_empty.mp hn]

/-- With a common Lipschitz and physical L⁶ bound, a radial family has a
uniform tail. A large value would give an equally large lower bound on
an entire thin shell, whose volume grows with its radius. -/
private theorem radial_uniform_tail {K : Set ℝ} {f : ℝ → Space3 → ℝ}
    {L : ℝ≥0} {B : ℝ}
    (hLip : ∀ t ∈ K, LipschitzWith L (f t))
    (hRad : ∀ t ∈ K, ∀ x y, ‖x‖ = ‖y‖ → f t x = f t y)
    (hSix : ∀ t ∈ K, MemLp (f t) 6 volume ∧ lpNorm (f t) 6 volume ≤ B) :
    ∃ R ≥ (1 : ℝ), ∀ t ∈ K, ∀ x : Space3, R < ‖x‖ → ‖f t x‖ ≤ 1 / 2 := by
  let ρ : ℝ := (4 * (1 + (L : ℝ)))⁻¹
  let C : ℝ := 3 * ρ * (Real.pi * 4 / 3) * (1 / 4) ^ 6
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨max 1 (B ^ 6 / C), le_max_left _ _, fun t ht x hx => ?_⟩
  by_contra! hbig
  let r : ℝ := ‖x‖
  have hr : 1 < r := (le_max_left _ _).trans_lt hx
  let S : Set Space3 := closedBall 0 (r + ρ) \ closedBall 0 r
  have hS : MeasurableSet S := measurableSet_closedBall.diff measurableSet_closedBall
  let e := axis (0 : Axis)
  have he : ‖e‖ = 1 := by simp [e, axis]
  have hrad (z : Space3) : f t z = f t (‖z‖ • e) :=
    hRad t ht z _ (by rw [norm_smul, he, mul_one, Real.norm_of_nonneg (norm_nonneg z)])
  have hdist (z : Space3) (hz : z ∈ S) : ‖f t z - f t x‖ ≤ 1 / 4 := by
    have hlo : r < ‖z‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hz.2
    have hhi : ‖z‖ ≤ r + ρ := by simpa only [mem_closedBall, dist_zero_right] using hz.1
    rw [hrad z, hrad x]
    have h := (hLip t ht).dist_le_mul (‖z‖ • e) (‖x‖ • e)
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, he, mul_one,
      Real.norm_of_nonneg (sub_nonneg.mpr hlo.le)] at h
    have hgap : ‖z‖ - r ≤ ρ := by linarith only [hhi]
    refine (h.trans (mul_le_mul_of_nonneg_left hgap L.coe_nonneg)).trans ?_
    dsimp only [ρ]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hbound (z : Space3) (hz : z ∈ S) : (1 / 4 : ℝ) ^ 6 ≤ ‖f t z‖ ^ 6 := by
    apply pow_le_pow_left₀ (by norm_num) _ 6
    have hh := norm_sub_norm_le (f t x) (f t z)
    rw [norm_sub_rev] at hh
    linarith only [hh, hdist z hz, hbig]
  have hVol (u : ℝ) (hu : 0 ≤ u) : (volume : Measure Space3).real (closedBall 0 u) =
      u ^ 3 * (Real.pi * 4 / 3) := by
    simp [measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  have hVolS : (volume : Measure Space3).real S =
      ((r + ρ)^3 - r^3) * (Real.pi * 4 / 3) := by
    dsimp only [S]
    rw [measureReal_sdiff (closedBall_subset_closedBall (le_add_of_nonneg_right hρ.le))
      measurableSet_closedBall measure_closedBall_lt_top.ne,
      hVol _ (by linarith), hVol _ (by linarith), sub_mul]
  obtain ⟨hf, hfB⟩ := hSix t ht
  have hfInt : Integrable (fun z => ‖f t z‖ ^ 6) := hf.integrable_norm_pow (by decide)
  have hIntBound : (∫ z, ‖f t z‖ ^ 6) ≤ B ^ 6 := by
    have h := pow_le_pow_left₀ lpNorm_nonneg hfB 6
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
      ENNReal.toReal_ofNat] at h
    let I := ∫ z, ‖f t z‖ ^ (6 : ℝ)
    have hI : 0 ≤ I := integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg (f t z)) _)
    change (I ^ (6 : ℝ)⁻¹) ^ (6 : ℕ) ≤ B ^ 6 at h
    rw [← Real.rpow_mul_natCast hI, show (6 : ℝ)⁻¹ * ↑(6 : ℕ) = 1 by norm_num, Real.rpow_one] at h
    simpa only [I, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h
  have hInt : (∫ _ in S, (1 / 4 : ℝ) ^ 6) ≤ ∫ z, ‖f t z‖ ^ 6 := by
    have hfin : (volume : Measure Space3) S < ∞ :=
      (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top
    have hc := integrableOn_const (C := (1 / 4 : ℝ) ^ 6) hfin.ne
    exact (integral_mono_ae hc hfInt.integrableOn
      ((ae_restrict_iff' hS).mpr (.of_forall hbound))).trans
      (setIntegral_le_integral hfInt (.of_forall fun z => by positivity))
  have hLower : C * r ≤ ∫ _ in S, (1 / 4 : ℝ) ^ 6 := by
    rw [setIntegral_const, smul_eq_mul, hVolS]
    have hr₂ : r ≤ r ^ 2 := by nlinarith only [mul_nonneg (by linarith : 0 ≤ r) (by linarith : 0 ≤ r - 1)]
    have hPoly : 3 * ρ * r ≤ (r + ρ) ^ 3 - r ^ 3 := by
      calc
        _ ≤ 3 * ρ * r ^ 2 := mul_le_mul_of_nonneg_left hr₂ (by positivity)
        _ ≤ _ := by nlinarith only [show 0 ≤ 3 * r * ρ ^ 2 + ρ ^ 3 by positivity]
    calc
      C * r = (3 * ρ * r * (Real.pi * 4 / 3)) * (1 / 4) ^ 6 := by dsimp [C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPoly (by positivity)) (by norm_num)
  have hcontra := (div_lt_iff₀ hC).mp ((le_max_right _ _).trans_lt hx)
  linarith only [hcontra, hLower.trans (hInt.trans hIntBound)]

/-- The actual selected lapse has a positive lower bound on each compact
set of dates and all physical space. -/
theorem radial_lapse_floor_on_compact (A : Canonical.BH.Continuation g J) {K : Set ℝ}
    (hK : IsCompact K) :
    ∃ n > (0 : ℝ), ∀ t ∈ K, ∀ x : Space3, n ≤ 1 + (A.a t).2.1 x := by
  let f (t : ℝ) := (A.a t).2.1
  obtain ⟨B, hB, hAux⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK 1
  let L : ℝ≥0 := ⟨(Fintype.card Axis : ℝ) * B, by positivity⟩
  have hLip (t : ℝ) (ht : t ∈ K) : LipschitzWith L (f t) := by
    have hs := (A.lift t).2.2.2.2.2.1
    apply lipschitzWith_of_nnnorm_fderiv_le
      ((hs.regular _ (auxiliarySlot_mem (A.a t) (true, none))).1 1).differentiable_one
    intro x
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (norm_fderiv_le_sum _ x).trans (by
      change _ ≤ (Fintype.card Axis : ℝ) * B
      calc
        _ ≤ ∑ _i : Axis, B := Finset.sum_le_sum (fun i _ => (hAux t ht (true, none) [i] (by simp)).1 x)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  obtain ⟨R, hR, hTail⟩ := radial_uniform_tail hLip
    (fun t _ x y h => (continuationCentre_radial_scalar_slots A t x y h).2)
    (fun t ht => (hAux t ht (true, none) [] (by simp)).2.1)
  let S := K ×ˢ closedBall (0 : Space3) R
  have hS : IsCompact S := hK.prod (isCompact_closedBall 0 R)
  have hN (t : ℝ) (x : Space3) : 0 < 1 + f t x :=
    ((A.lift t).2.2.2.2.2.1.margins x).2.1
  by_cases hne : S.Nonempty
  · have hc : ContinuousOn (fun p : ℝ × Space3 => 1 + f p.1 p.2) S :=
      (continuousOn_const.add
        (radial_centre_auxiliary_joint_on_compact A hK (true, none) 0).continuousOn).mono
          (Set.prod_mono_right (subset_univ _))
    obtain ⟨p, _, hp⟩ := hS.exists_isMinOn hne hc
    refine ⟨min (1 + f p.1 p.2) (1 / 2), lt_min (hN p.1 p.2) (by norm_num),
      fun t ht x => ?_⟩
    by_cases hx : x ∈ closedBall (0 : Space3) R
    · exact (min_le_left _ _).trans (hp (show (t, x) ∈ S from ⟨ht, hx⟩))
    · have h := hTail t ht x (by simpa only [mem_closedBall, dist_zero_right, not_le] using hx)
      rw [Real.norm_eq_abs, abs_le] at h
      exact (min_le_right _ _).trans (by linarith only [h.1])
  · exact ⟨1 / 2, by norm_num, fun t ht _ => False.elim
      (hne ⟨(t, 0), ht, mem_closedBall_self (zero_le_one.trans hR)⟩)⟩

/-- The exact scalar and tensor weights in the Volume IV energy have common positive lower
and finite upper bounds on compact continuation dates. -/
theorem radial_principal_weight_margins_on_compact
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ m > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ t ∈ K, ∀ x c j,
      m ≤ radialPrincipalWeight A t x c j ∧ radialPrincipalWeight A t x c j ≤ M := by
  obtain ⟨n, hn, hN⟩ := radial_lapse_floor_on_compact A hK
  obtain ⟨C, hC, hAux⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK 0
  let U := 1 + C
  have hU : 1 ≤ U := le_add_of_nonneg_right hC
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  have hInv : 0 < (U ^ 6)⁻¹ := inv_pos.mpr (pow_pos hU₀ _)
  have hiU : (U ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hU)
  refine ⟨n * (U ^ 6)⁻¹, mul_pos hn hInv, U * U ^ 2, by positivity, fun t ht x c j => ?_⟩
  let N := 1 + (A.a t).2.1 x
  let ψ := conf (A.D t) ‖x‖
  have hψ : 1 ≤ ψ :=
    regularSolve_conformal_ge_one (regularSolve_toAmp_of_represents (A.lift t)) x
  have hψ₀ : 0 < ψ := zero_lt_one.trans_le hψ
  have haux (b : Bool) : |auxiliarySlot (A.a t) (b, none) x| ≤ C :=
    (hAux t ht (b, none) [] (by simp)).1 x
  have hψU : ψ ≤ U := by
    have hField : (A.a t).1.1 x = ψ ^ 4 - 1 := ((A.lift t).2.2.2.1 x).1
    have hBound := (abs_le.mp (haux false)).2
    change (A.a t).1.1 x ≤ C at hBound
    rw [hField] at hBound
    have hp : ψ ≤ ψ ^ 4 := calc
      ψ ≤ ψ * ψ ^ 3 := le_mul_of_one_le_right hψ₀.le (one_le_pow₀ hψ)
      _ = _ := by ring
    dsimp only [U]
    linarith only [hp, hBound]
  have hNU : N ≤ U := add_le_add_right (abs_le.mp (haux true)).2 1
  have hN₀ : 0 ≤ N := hn.le.trans (hN t ht x)
  have hψ2 : 1 ≤ ψ ^ 2 := one_le_pow₀ hψ
  have hψ6 : 1 ≤ ψ ^ 6 := one_le_pow₀ hψ
  have hLo (b : ℝ) (hb : (U ^ 6)⁻¹ ≤ b) : n * (U ^ 6)⁻¹ ≤ N * b :=
    mul_le_mul (hN t ht x) hb hInv.le hN₀
  have hHi (b : ℝ) (hb : b ≤ U ^ 2) (hb₀ : 0 ≤ b) : N * b ≤ U * U ^ 2 :=
    mul_le_mul hNU hb hb₀ hU₀.le
  have hPositive : _ ≤ N * ψ ^ 2 ∧ N * ψ ^ 2 ≤ _ := ⟨hLo (ψ ^ 2) (hiU.trans hψ2), hHi (ψ ^ 2)
    (pow_le_pow_left₀ hψ₀.le hψU 2) (sq_nonneg ψ)⟩
  have hInverse : _ ≤ N * (ψ ^ 6)⁻¹ ∧ N * (ψ ^ 6)⁻¹ ≤ _ := ⟨hLo (ψ ^ 6)⁻¹ (inv_anti₀ (pow_pos hψ₀ _) (pow_le_pow_left₀ hψ₀.le hψU 6)),
    hHi (ψ ^ 6)⁻¹ ((inv_le_one_of_one_le₀ hψ6).trans (one_le_pow₀ hU))
      (inv_nonneg.mpr (pow_nonneg hψ₀.le _))⟩
  rcases c with c | c <;> cases j <;> first | exact hPositive | exact hInverse

/-- One comparison works for all smooth directions and their physical
L² representatives at the actual dates on the compact set. -/
theorem radial_symmetrized_norm_comparison_on_compact
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ m > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ t ∈ K, ∀ v : Amp,
      SmoothEnergy (toEnergy units v) →
      ∀ U : RadialEnergySlotSix → Lp ℝ 2 (volume : Measure Space3),
        (∀ i, ⇑(U i) =ᵐ[volume] radialSymmetrizedProfileSix A t v i) →
        m * xNorm 6 (toEnergy units v) ^ 2 ≤ (∑ i, ‖U i‖ ^ 2) ∧
        (∑ i, ‖U i‖ ^ 2) ≤ M * xNorm 6 (toEnergy units v) ^ 2 := by
  obtain ⟨m, hm, M, hM, hWeights⟩ := radial_principal_weight_margins_on_compact A hK
  exact ⟨m * (2 / 20), by positivity, M * 2, by positivity, fun t ht v hv U hU =>
    radial_symmetrized_profile_six_norm_comparison A t hv hm.le (hWeights t ht) U hU⟩

end QG.Scalar.Geometry.Dirichlet
