import QG.Scalar.Measurements.Stations.Variation.StationVaryCoord
import QG.Scalar.Measurements.Stations.Variation.StationVaryShift
import QG.Scalar.Measurements.Stations.Variation.StationVaryRow
import QG.Scalar.Measurements.Stations.Cells.StationCellConformalJets

/-! Uniform variation of a conformal profile on one fixed affine cell. -/

noncomputable section

open Set QG.ScalarModel.Null QG.Canonical.StationPlacement
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem StationCellChoice.piece_vary {C : StationCellCore} {U : Set StationCellPoint}
    {G b y r : ℝ} {u : ℝ × ℝ} {n d : ℕ} {B : StationCellBasis n} {I : Band}
    (T : StationCellChoice (stationCellMatrix d C.wave B) U G b u y r) (h : C.Analytic U)
    (hI : StationCellPatch b y r I) (hG : 0 < G) (hr : r < u.1) {w : ℝ} (hw : 0 < w) :
    ∃ K > (0:ℝ), ∀ {N : ℕ}, 0 < N → ∀ θ ∈ Metric.closedBall u r,
      ∀ φ ∈ Metric.closedBall u r, ∀ J : Cell, J.range ⊆ I.range →
      J.lower + J.upper = 2*J.center → J.upper - J.lower = w * (b/N) →
      ∀ v : Bool → ℝ,
      let X := C.conformal G b θ
      let Y := C.conformal G b φ
      let q := Real.sqrt ((v false)^2+(v true)^2)
      ∃ F H : ℝ → ℝ,
        (ContDiff ℝ ∞ F ∧ tsupport F ⊆ Ioo (X J.lower) (X J.upper)) ∧
        (ContDiff ℝ ∞ H ∧ tsupport H ⊆ Ioo (Y J.lower) (Y J.upper)) ∧
        (∀ s ∈ Icc I.A I.B, F (X s) = T.row B θ J v s ∧ H (Y s) = T.row B φ J v s) ∧
        ∀ x, |F x - H x| ≤ K*N*‖θ-φ‖*q ∧
          |deriv F x - deriv H x| ≤ K*(N:ℝ)^2*‖θ-φ‖*q := by
  obtain ⟨L,hL,hCoord⟩ := h.conformal_vary T.inside hI hG hr
  obtain ⟨A,hA,hJets⟩ := T.conformal_jets h hI hw
  obtain ⟨M,hM,hRow⟩ := T.row_vary B hI hw
  let A' := max (A 0 1) (A 0 2)
  have hA' : 0 ≤ A' := (hA 0 1).le.trans (le_max_left _ _)
  obtain ⟨K,hK,hShift⟩ := stationVary_shift hL hA' hM.le
  refine ⟨K,hK,?_⟩
  intro N hN θ hθ φ hφ J hJ hMid hWidth v X Y q
  obtain ⟨F,hFSmooth,hFSupp,hFRead,_,hFBounds⟩ :=
    hJets hN θ hθ J hJ hMid hWidth v 0 le_rfl
  obtain ⟨H,hHSmooth,hHSupp,hHRead,_,hHBounds⟩ :=
    hJets hN φ hφ J hJ hMid hWidth v 0 le_rfl
  refine ⟨F 0,H 0,⟨hFSmooth 0 (Nat.zero_le _),hFSupp 0 (Nat.zero_le _)⟩,
    ⟨hHSmooth 0 (Nat.zero_le _),hHSupp 0 (Nat.zero_le _)⟩,
    fun s hs => ⟨hFRead s hs,hHRead s hs⟩,?_⟩
  obtain ⟨_,hXMono,hXImage,hXBounds⟩ := hCoord θ hθ φ hφ
  obtain ⟨_,hYMono,hYImage,hYBounds⟩ := hCoord φ hφ θ hθ
  have hOrder := (J.ordered.1.trans J.ordered.2).le
  have hLo : J.lower ∈ Icc I.A I.B := Ioo_subset_Icc_self (hJ (left_mem_Icc.mpr hOrder))
  have hHi : J.upper ∈ Icc I.A I.B := Ioo_subset_Icc_self (hJ (right_mem_Icc.mpr hOrder))
  have hBand : I.A ≤ I.B := hLo.1.trans hLo.2
  have hWide {Z W : ℝ → ℝ} (hZ : StrictMonoOn Z (Icc I.A I.B))
      (hW : tsupport W ⊆ Ioo (Z J.lower) (Z J.upper)) :
      tsupport W ⊆ Ioo (Z I.A) (Z I.B) :=
    hW.trans (Ioo_subset_Ioo (hZ.monotoneOn (left_mem_Icc.mpr hBand) hLo hLo.1)
      (hZ.monotoneOn hHi (right_mem_Icc.mpr hBand) hHi.2))
  have hJet (Z : ℕ → ℝ → ℝ)
      (hZ : ∀ j : Fin (d+1), ∀ l x, |iteratedDeriv l (Z j.val) x| ≤
        A j l * (N:ℝ)^(j.val+l) * (1+(0:ℝ)/N)^(2*j.val) * q)
      {l : ℕ} (hl : l = 1 ∨ l = 2) (x : ℝ) :
      |iteratedDeriv l (Z 0) x| ≤ A' * (N:ℝ)^l * q := by
    have hAl : A 0 l ≤ A' := by
      rcases hl with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hZ0 := hZ 0 l x
    simp only [Fin.val_zero,zero_add,mul_zero,pow_zero,mul_one] at hZ0
    exact hZ0.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAl (by positivity)) (Real.sqrt_nonneg _))
  have hSecond (Z : ℝ → ℝ) : iteratedDeriv 2 Z = deriv (deriv Z) := by
    rw [show (2:ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hDeriv (x : ℝ) :
      |deriv (F 0) x| ≤ A'*N*q ∧ |deriv (H 0) x| ≤ A'*N*q ∧
        |deriv (deriv (F 0)) x| ≤ A'*(N:ℝ)^2*q ∧
        |deriv (deriv (H 0)) x| ≤ A'*(N:ℝ)^2*q :=
    ⟨by simpa only [iteratedDeriv_one,pow_one] using hJet F hFBounds (Or.inl rfl) x,
      by simpa only [iteratedDeriv_one,pow_one] using hJet H hHBounds (Or.inl rfl) x,
      by simpa only [hSecond] using hJet F hFBounds (Or.inr rfl) x,
      by simpa only [hSecond] using hJet H hHBounds (Or.inr rfl) x⟩
  have hN' : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from hN)
  refine hShift hN' (norm_nonneg (θ-φ)) (Real.sqrt_nonneg _) X Y (T.row B θ J v)
    (T.row B φ J v) (F 0) (H 0) hXImage hYImage
    (hWide hXMono (hFSupp 0 (Nat.zero_le _))) (hWide hYMono (hHSupp 0 (Nat.zero_le _)))
    (hFSmooth 0 (Nat.zero_le _)) (hHSmooth 0 (Nat.zero_le _)) hDeriv ?_
  intro s hs
  have hs' := Ioo_subset_Icc_self hs
  obtain ⟨hX,hLower,hDiff,hDiffDeriv⟩ := hXBounds s hs'
  have hY := (hYBounds s hs').1
  obtain ⟨hValue,hSlope⟩ := hRow hN θ hθ φ hφ J hJ hWidth v s
  exact ⟨hFRead s hs',hHRead s hs',hX,hY,hLower,hDiff,hDiffDeriv,hValue,hSlope⟩

end QG.Scalar.Measurements.Stations
