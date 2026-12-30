import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! Pointwise stability for smooth profiles on two varying bands. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationVary_shift {L A K : ℝ} (hL : 1 ≤ L) (hA : 0 ≤ A) (hK : 0 ≤ K) :
    ∃ C > (0:ℝ), ∀ {a b N D q : ℝ}, 1 ≤ N → 0 ≤ D → 0 ≤ q →
    ∀ (X Y f g F G : ℝ → ℝ),
      X '' Ioo a b = Ioo (X a) (X b) → Y '' Ioo a b = Ioo (Y a) (Y b) →
      tsupport F ⊆ Ioo (X a) (X b) → tsupport G ⊆ Ioo (Y a) (Y b) →
      ContDiff ℝ ∞ F → ContDiff ℝ ∞ G →
      (∀ x, |deriv F x| ≤ A*N*q ∧ |deriv G x| ≤ A*N*q ∧
        |deriv (deriv F) x| ≤ A*N^2*q ∧ |deriv (deriv G) x| ≤ A*N^2*q) →
      (∀ s ∈ Ioo a b, F (X s) = f s ∧ G (Y s) = g s ∧
        DifferentiableAt ℝ X s ∧ DifferentiableAt ℝ Y s ∧ L⁻¹ ≤ deriv X s ∧
        |X s - Y s| ≤ L*D ∧ |deriv X s - deriv Y s| ≤ L*D ∧
        |f s - g s| ≤ K*D*q ∧ |deriv f s - deriv g s| ≤ K*N*D*q) →
      ∀ x, |F x - G x| ≤ C*N*D*q ∧ |deriv F x - deriv G x| ≤ C*N^2*D*q := by
  have hLPos : 0 < L := zero_lt_one.trans_le hL
  let B := K + A * L
  let C := L * B + A * L + K + 1
  have hB : 0 ≤ B := add_nonneg hK (mul_nonneg hA hLPos.le)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCB : B ≤ C := by
    dsimp only [B,C]
    linarith only [mul_nonneg hLPos.le hB]
  have hCD : L * B + A * L ≤ C := by
    dsimp only [C]
    linarith only [hK]
  refine ⟨C,hC,?_⟩
  intro a b N D q hN hD hq X Y f g F G hXImage hYImage hFSupp hGSupp hF hG hSize hBand
  have hNPos : 0 < N := zero_lt_one.trans_le hN
  have hFD := hF.differentiable (by simp)
  have hGD := hG.differentiable (by simp)
  have hFD2 := (hF.of_le (show 2 ≤ ∞ by simp)).differentiable_deriv_two
  have hGD2 := (hG.of_le (show 2 ≤ ∞ by simp)).differentiable_deriv_two
  have hMove {u : ℝ → ℝ} (hu : Differentiable ℝ u) {c : ℝ}
      (hBound : ∀ x, |deriv u x| ≤ c) (x y : ℝ) : |u x - u y| ≤ c * |x-y| := by
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun t _ => hu t) (fun t _ => by simpa only [Real.norm_eq_abs] using hBound t)
        (mem_univ y) (mem_univ x)
  have hValueTarget : K*D*q + A*N*q*(L*D) ≤ C*N*D*q := calc
    _ ≤ K*N*D*q + A*N*q*(L*D) := by
      refine add_le_add ?_ le_rfl
      nlinarith only [mul_nonneg (sub_nonneg.mpr hN) (show 0 ≤ K*D*q by positivity)]
    _ = B*N*D*q := by dsimp only [B]; ring
    _ ≤ _ := by gcongr
  have hDerivTarget : L*(B*N*D*q) + A*N^2*q*(L*D) ≤ C*N^2*D*q := calc
    _ ≤ L*(B*N^2*D*q) + A*N^2*q*(L*D) := by
      have hN2 : N ≤ N^2 := by nlinarith only [mul_nonneg hNPos.le (sub_nonneg.mpr hN)]
      gcongr
    _ = (L*B + A*L)*N^2*D*q := by ring
    _ ≤ _ := by gcongr
  have hAt (s : ℝ) (hs : s ∈ Ioo a b) :
      (|F (X s) - G (X s)| ≤ C*N*D*q ∧
        |deriv F (X s) - deriv G (X s)| ≤ C*N^2*D*q) ∧
      (|F (Y s) - G (Y s)| ≤ C*N*D*q ∧
        |deriv F (Y s) - deriv G (Y s)| ≤ C*N^2*D*q) := by
    obtain ⟨hFX,hGY,hX,hY,hXLower,hCoord,hCoordDeriv,hValue,hDeriv⟩ := hBand s hs
    have hTransfer {u v : ℝ → ℝ} {c d : ℝ} (hc : 0 ≤ c)
        (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
        (hbu : ∀ t, |deriv u t| ≤ c) (hbv : ∀ t, |deriv v t| ≤ c)
        (hMid : |u (X s) - v (Y s)| ≤ d) :
        |u (X s) - v (X s)| ≤ d + c*(L*D) ∧ |u (Y s) - v (Y s)| ≤ d + c*(L*D) := by
      have hShift : |Y s - X s| ≤ L*D := (abs_sub_comm _ _).le.trans hCoord
      have hvMove := (hMove hv hbv (Y s) (X s)).trans (mul_le_mul_of_nonneg_left hShift hc)
      have huMove := (hMove hu hbu (Y s) (X s)).trans (mul_le_mul_of_nonneg_left hShift hc)
      exact ⟨(abs_sub_le (u (X s)) (v (Y s)) (v (X s))).trans (add_le_add hMid hvMove),
        (abs_sub_le (u (Y s)) (u (X s)) (v (Y s))).trans
          (by simpa only [add_comm] using add_le_add huMove hMid)⟩
    have hValueMid : |F (X s) - G (Y s)| ≤ K*D*q := by rwa [hFX,hGY]
    have hValuePair := hTransfer (show 0 ≤ A*N*q by positivity) hFD hGD
      (fun t => (hSize t).1) (fun t => (hSize t).2.1) hValueMid
    have hfComp : F ∘ X =ᶠ[𝓝 s] f := (isOpen_Ioo.eventually_mem hs).mono fun t ht => (hBand t ht).1
    have hgComp : G ∘ Y =ᶠ[𝓝 s] g := (isOpen_Ioo.eventually_mem hs).mono fun t ht => (hBand t ht).2.1
    have hfDeriv : deriv f s = deriv F (X s) * deriv X s :=
      hfComp.deriv_eq.symm.trans (((hFD (X s)).hasDerivAt.comp s hX.hasDerivAt).deriv)
    have hgDeriv : deriv g s = deriv G (Y s) * deriv Y s :=
      hgComp.deriv_eq.symm.trans (((hGD (Y s)).hasDerivAt.comp s hY.hasDerivAt).deriv)
    have hIdentity : deriv X s * (deriv F (X s) - deriv G (Y s)) =
        (deriv f s - deriv g s) + (deriv Y s - deriv X s) * deriv G (Y s) := by
      rw [hfDeriv,hgDeriv]
      ring
    have hScaled : L⁻¹ * |deriv F (X s) - deriv G (Y s)| ≤ B*N*D*q := calc
      _ ≤ deriv X s * |deriv F (X s) - deriv G (Y s)| :=
        mul_le_mul_of_nonneg_right hXLower (abs_nonneg _)
      _ = |deriv X s * (deriv F (X s) - deriv G (Y s))| := by
        rw [abs_mul,abs_of_nonneg ((inv_nonneg.mpr hLPos.le).trans hXLower)]
      _ = |(deriv f s - deriv g s) + (deriv Y s - deriv X s) * deriv G (Y s)| := by rw [hIdentity]
      _ ≤ |deriv f s - deriv g s| + |(deriv Y s - deriv X s) * deriv G (Y s)| := abs_add_le _ _
      _ ≤ K*N*D*q + (L*D)*(A*N*q) := by
        rw [abs_mul,abs_sub_comm (deriv Y s) (deriv X s)]
        exact add_le_add hDeriv
          (mul_le_mul hCoordDeriv (hSize (Y s)).2.1 (abs_nonneg _) (by positivity))
      _ = _ := by dsimp only [B]; ring
    have hDerivMid : |deriv F (X s) - deriv G (Y s)| ≤ L*(B*N*D*q) := by
      simpa only [← mul_assoc,mul_inv_cancel₀ hLPos.ne',one_mul] using
        mul_le_mul_of_nonneg_left hScaled hLPos.le
    have hDerivPair := hTransfer (show 0 ≤ A*N^2*q by positivity) hFD2 hGD2
      (fun t => (hSize t).2.2.1) (fun t => (hSize t).2.2.2) hDerivMid
    exact ⟨⟨hValuePair.1.trans hValueTarget,hDerivPair.1.trans hDerivTarget⟩,
      ⟨hValuePair.2.trans hValueTarget,hDerivPair.2.trans hDerivTarget⟩⟩
  intro x
  by_cases hx : x ∈ Ioo (X a) (X b)
  · rw [← hXImage] at hx
    obtain ⟨s,hs,rfl⟩ := hx
    exact (hAt s hs).1
  by_cases hy : x ∈ Ioo (Y a) (Y b)
  · rw [← hYImage] at hy
    obtain ⟨s,hs,rfl⟩ := hy
    exact (hAt s hs).2
  have hFOff : x ∉ tsupport F := fun ht => hx (hFSupp ht)
  have hGOff : x ∉ tsupport G := fun ht => hy (hGSupp ht)
  rw [image_eq_zero_of_notMem_tsupport hFOff,image_eq_zero_of_notMem_tsupport hGOff,
    deriv_of_notMem_tsupport hFOff,deriv_of_notMem_tsupport hGOff,sub_self,abs_zero]
  exact ⟨by positivity,by positivity⟩

end QG.Scalar.Measurements.Stations
