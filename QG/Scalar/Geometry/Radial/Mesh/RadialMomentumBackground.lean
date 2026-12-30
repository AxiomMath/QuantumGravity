import QG.Scalar.Geometry.Radial.Evolution.RadialReciprocalJets
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedVariationPrice
import QG.Scalar.Geometry.MassVariation.MassRayCompactEntranceJets
import QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
import QG.Scalar.Geometry.Radial.Evolution.RadialRepresentation
import QG.Scalar.Geometry.Radial.Evolution.RadialConformalMass

/-! Compact-date coefficient bounds at the original radial centres. -/

noncomputable section
open MeasureTheory Set Matrix
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Canonical.BH.RegularFlow

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open private radial_word_add radial_word_scale from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice
open private radial_diff_word_concat from QG.Scalar.Geometry.Radial.Evolution.RadialReciprocalJets
open private radial_gradient_jet_price from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedVariationPrice
open private compact_profile_spatial_decay profile_smooth bracket_ge_one from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
open private sliceProfile from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler

namespace RadialCoefficientJets

theorem mono {B C : ℝ} {f : Function3} (hf : RadialCoefficientJets B f) (hBC : B ≤ C) :
    RadialCoefficientJets C f :=
  ⟨hf.smooth, fun l hl x => (hf.bound l hl x).trans hBC⟩

theorem scale {B : ℝ} {f : Function3} (hf : RadialCoefficientJets B f) (c : ℝ) :
    RadialCoefficientJets (‖c‖ * B) (c • f) := by
  refine ⟨fun n => (hf.smooth n).const_smul c, fun l hl x => ?_⟩
  rw [radial_word_scale, Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hf.bound l hl x) (norm_nonneg _)

theorem add {B C : ℝ} {f g : Function3}
    (hf : RadialCoefficientJets B f) (hg : RadialCoefficientJets C g) :
    RadialCoefficientJets (B + C) (f + g) := by
  refine ⟨fun n => (hf.smooth n).add (hg.smooth n), fun l hl x => ?_⟩
  rw [radial_word_add hf.smooth hg.smooth, Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound l hl x) (hg.bound l hl x))

theorem sub {B C : ℝ} {f g : Function3}
    (hf : RadialCoefficientJets B f) (hg : RadialCoefficientJets C g) :
    RadialCoefficientJets (B + C) (f - g) := by
  simpa only [norm_neg, norm_one, one_mul, neg_one_smul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem sum {ι : Type*} {B : ℝ} {f : ι → Function3} (s : Finset ι)
    (h : ∀ i ∈ s, RadialCoefficientJets B (f i)) :
    RadialCoefficientJets ((s.card : ℝ) * B) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_empty]
    exact ⟨fun _ => contDiff_const, fun l _ x => by
      change ‖spatialDerivative (0 : Function3) l x‖ ≤ 0
      rw [spatialDerivative_zero]; simp⟩
  | insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    simp only [Finset.sum_insert hi]
    exact ((h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono (by rw [add_comm])

end RadialCoefficientJets

private theorem radial_longitudinal_coefficient {B : ℝ} (hB : 0 ≤ B) {Y : Vector3}
    (hY : ∀ i k, RadialCoefficientJets B (partialD (Y i) k)) (i j : Axis) :
    RadialCoefficientJets (4 * B) (fun x => radialLongitudinal Y x i j) := by
  have hSum := RadialCoefficientJets.sum Finset.univ fun k _ => hY k k
  have h := ((hY i j).add (hY j i)).sub (hSum.scale ((2 / 3 : ℝ) * kr i j))
  change RadialCoefficientJets _ (fun x => radialLongitudinal Y x i j) at h
  refine h.mono ?_
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, norm_mul]
  have hKr : ‖kr i j‖ ≤ 1 := by by_cases he : i = j <;> simp [kr, he]
  calc
    _ ≤ B + B + (‖(2 / 3 : ℝ)‖ * 1) * (3 * B) := by gcongr
    _ = _ := by norm_num; ring

private theorem radial_background_scalar_rates
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K,
      RadialCoefficientJets B (velocity (A.y t) sc) ∧
      (∀ k, RadialCoefficientJets B (partialD (position (A.y t) sc) k) ∧
        RadialRateJets B (partialD (position (A.y t) sc) k)) := by
  choose C hC hDecay using fun n => compact_profile_spatial_decay A hK n
  obtain ⟨D,hD,hNorm⟩ := continuation_compact_xNorm_bound A hK 6
  let B := ∑ n ∈ Finset.range 7, C n
  have hB : 0 ≤ B := Finset.sum_nonneg fun n _ => hC n
  refine ⟨max B (2 * D), hB.trans (le_max_left _ _), fun t ht => ?_⟩
  have hy := (A.lift t).2.1
  have hS (q : Option Axis) : RadialCoefficientJets B (sliceProfile (A.y t) q) := by
    refine ⟨fun n => (profile_smooth hy q).of_le (by simp), fun l hl x => ?_⟩
    have h₁ : 1 ≤ ScalarModel.bracket x ^ (4 + l.length) := one_le_pow₀ (bracket_ge_one x)
    have hh := hDecay l.length t ht q l rfl x
    refine hh.trans ((div_le_self (hC _) h₁).trans ?_)
    exact Finset.single_le_sum (fun n _ => hC n) (Finset.mem_range.mpr (by omega))
  exact ⟨(hS none).mono (le_max_left _ _), fun i =>
    ⟨(hS (some i)).mono (le_max_left _ _),
      (radial_gradient_jet_price (position_smooth_order hy sc) (G := 2 * D) fun l h₀ hl => by
        obtain ⟨hm, hn⟩ := radial_position_word_l2 (m := 6) l (by omega) hl hy sc
        exact ⟨hm, hn.trans (mul_le_mul_of_nonneg_left (hNorm t ht) (by norm_num))⟩) i
        |>.mono (le_max_right _ _)⟩⟩

/-- At the actual compact family of scalar centres, the inverse metric is
(bI). All coefficient jets needed for the longitudinal ADM source have
one compact-date bound. -/
theorem continuation_radial_momentum_background
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K,
      let z := Energy.data (A.y t)
      let p := Energy.potentials (A.a t)
      let H := z.metric units p
      let b : Function3 := fun x => (1 + (A.a t).1.1 x)⁻¹
      (∀ x, (H x)⁻¹ = b x • (1 : Mat3)) ∧
      RadialCoefficientJets C b ∧ RadialValueJets C b ∧
      (∀ i j, RadialCoefficientJets C (fun x => (H x)⁻¹ i j)) ∧
      (∀ k i j, RadialCoefficientJets C (fun x => matD H k x i j) ∧
        RadialRateJets C (fun x => matD H k x i j)) ∧
      (∀ i j, RadialCoefficientJets C (fun x => z.momentum units p x i j)) ∧
      RadialCoefficientJets C z.pi ∧
      (∀ k, RadialCoefficientJets C (partialD z.phi k) ∧ RadialRateJets C (partialD z.phi k)) := by
  obtain ⟨B,hB,hAux⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK 7
  obtain ⟨D,hD,hMatter⟩ := radial_background_scalar_rates A hK
  have hAuxSmooth (t : ℝ) (q : AuxiliarySlot) :
      ∀ n : ℕ, ContDiff ℝ n (auxiliarySlot (A.a t) q) :=
    ((A.lift t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem _ q)).1
  have hc (t : ℝ) (ht : t ∈ K) (q : AuxiliarySlot) (i : Axis) :
      RadialCoefficientJets B (partialD (auxiliarySlot (A.a t) q) i) ∧
      RadialRateJets B (partialD (auxiliarySlot (A.a t) q) i) := by
    have hs (n : ℕ) := partialD_smooth (hAuxSmooth t q (n+1)) i
    refine ⟨⟨hs, fun l hl => ?_⟩, ⟨hs, fun l hl => ?_⟩⟩
    · rw [radial_diff_word_concat]
      exact (hAux t ht q (l ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega)).1
    · rw [radial_diff_word_concat]
      exact ((hAux t ht q (l ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega)).2.2
        (by simp)).1
  let f (t : K) (x : Space3) := 1 + (A.a t).1.1 x
  have hf (t : K) (n : ℕ) : ContDiff ℝ n (f t) :=
    contDiff_const.add (hAuxSmooth t (false,none) n)
  have hd (t : K) (i : Axis) : partialD (f t) i = partialD (auxiliarySlot (A.a t) (false,none)) i := by
    funext x
    simp only [f, partialD, fderiv_const_add]
    rfl
  have hlo (t : K) (x : Space3) : 1 ≤ f t x := by
    have hψ := regularSolve_conformal_ge_one (regularSolve_toAmp_of_represents (A.lift t)) x
    have hfield := ((A.lift t).2.2.2.1 x).1
    dsimp only [f]
    rw [hfield]
    have := one_le_pow₀ hψ (n := 4)
    linarith
  obtain ⟨R,hR,hRecip⟩ := radial_reciprocal_jet_price (ι := ↥K) hB zero_lt_one hf hlo
    (fun t i => by rw [hd]; exact (hc t t.2 (false,none) i).1)
    (fun t i => by rw [hd]; exact (hc t t.2 (false,none) i).2)
  let C := R + 4 * B + D
  have hRC : R ≤ C := by dsimp [C]; linarith
  have hBC : B ≤ C := by dsimp [C]; linarith
  have hPC : 4 * B ≤ C := by dsimp [C]; linarith
  have hDC : D ≤ C := by dsimp [C]; linarith
  refine ⟨C, hR.trans hRC, fun t ht => ?_⟩
  let z := Energy.data (A.y t)
  let p := Energy.potentials (A.a t)
  let H := z.metric units p
  let b (x : Space3) := (1 + (A.a t).1.1 x)⁻¹
  have hH : H = fun x => f ⟨t, ht⟩ x • (1 : Mat3) := by
    have he := Energy.spatialMetric_conformal_of_scalarOnly (c := units)
      (A.lift t).1 (fun x => ((A.lift t).2.2.2.1 x).1)
    change (Energy.data (A.y t)).metric units (Energy.potentials (A.a t)) = _
    rw [Energy.metric_data, he]
    funext x
    have hf₄ := ((A.lift t).2.2.2.1 x).1
    simp only [Energy.conformalMetric, f, hf₄]
    ring_nf
  have hInv (x : Space3) : (H x)⁻¹ = b x • (1 : Mat3) := by
    let : Invertible (f ⟨t,ht⟩ x) :=
      invertibleOfNonzero (zero_lt_one.trans_le (hlo ⟨t,ht⟩ x)).ne'
    rw [hH]
    change (f ⟨t, ht⟩ x • (1 : Mat3))⁻¹ = (f ⟨t, ht⟩ x)⁻¹ • (1 : Mat3)
    have hdet : IsUnit ((1 : Mat3).det) := by rw [Matrix.det_one]; exact isUnit_one
    rw [Matrix.inv_smul (1 : Mat3) (f ⟨t, ht⟩ x) hdet, invOf_eq_inv, inv_one]
  obtain ⟨hb, hbV⟩ := hRecip ⟨t,ht⟩
  have hKr (i j : Axis) : ‖kr i j‖ ≤ 1 := by by_cases he : i = j <;> simp [kr, he]
  refine ⟨hInv, hb.mono hRC, hbV.mono hRC, fun i j => ?_, fun k i j => ?_,
    fun i j => ?_, (hMatter t ht).1.mono hDC, fun k => ?_⟩
  · have he : (fun x => (H x)⁻¹ i j) = kr i j • b := by
      funext x
      rw [hInv, Matrix.smul_apply, Matrix.one_apply]
      simp [kr, smul_eq_mul, mul_comm]
    rw [he]
    have hr : ‖kr i j‖ * R ≤ R := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hKr i j) hR
    exact (hb.scale _).mono (hr.trans hRC)
  · have he : (fun x => matD H k x i j) =
        kr i j • partialD (auxiliarySlot (A.a t) (false,none)) k := by
      funext x
      change partialD (fun y => H y i j) k x = _
      rw [hH]
      have hh : (fun y => (f ⟨t, ht⟩ y • (1 : Mat3)) i j) =
          fun y => f ⟨t, ht⟩ y * kr i j := by
        funext y
        simp [Matrix.one_apply, kr]
      rw [hh]
      have hs := (hf ⟨t,ht⟩ 1).differentiable one_ne_zero x
      simp only [partialD, fderiv_mul_const hs, _root_.smul_apply, Pi.smul_apply, smul_eq_mul]
      rw [← show partialD (f ⟨t,ht⟩) k x =
        fderiv ℝ (f ⟨t,ht⟩) x (axis k) from rfl, hd]
      rfl
    rw [he]
    obtain ⟨hq, hq₂⟩ := hc t ht (false,none) k
    have hr : ‖kr i j‖ * B ≤ B := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hKr i j) hB
    have hscale : ‖kr i j‖ * B ≤ C := hr.trans hBC
    exact ⟨(hq.scale _).mono hscale, (hq₂.scale _).mono hscale⟩
  ·
    rw [Energy.momentum_data, scalar_momentum_longitudinal _ (A.lift t).1]
    exact (radial_longitudinal_coefficient hB
      (fun i k => (hc t ht (false,some i) k).1) i j).mono hPC
  · exact ⟨((hMatter t ht).2 k).1.mono hDC, ((hMatter t ht).2 k).2.mono hDC⟩

end QG.Scalar.Geometry.Dirichlet
