import QG.Scalar.Scattering.LateTime.Angles.LateAngularModel
import QG.Scalar.Scattering.LateTime.Angles.LateAngularError
import QG.Scalar.Scattering.LateTime.Angles.LateAngularRestBound
import QG.Scalar.Scattering.LateTime.Angles.LateMarkedImages

/-! Uniform regularization of the positive marked-band angular rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands

set_option maxHeartbeats 850000 in
theorem late_angular_marked (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (hR : A.Rs ≤ 1/2) (m l n : ℕ) (hml : m+l = 1) :
    LateAngularModel c n (latePositiveBands A c canonicalActiveBands m l) := by
  obtain ⟨κ, hκ, a, b, H, hH, L, hL, hCuts⟩ := late_marked_cuts A c hA hR
  have hBand (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (ρ : ℝ) (hρ : ρ ∈ Ioc (0 : ℝ) (δ^2/2))
      (K : KernelRS (2+m) (2+l)) (hK : K ∈ latePositiveBands A c canonicalActiveBands m l) :
      LateCutControl K κ δ ρ (H/ρ^a) (L*ρ/δ^b) := by
    obtain ⟨k, rfl⟩ := hK
    have h := hCuts δ hδ ρ hρ (k/2)
    have hb : ActiveBands.block canonicalActiveBands A c (k+1) =
        if k % 2 = 0 then originalLaw A c (canonicalActiveBands.angular (k/2))
        else otherLaw A c (canonicalActiveBands.angular (k/2)) := rfl
    dsimp only
    rw [hb]
    rcases (show (m = 0 ∧ l = 1) ∨ (m = 1 ∧ l = 0) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · split
      · exact h true
      · exact h false
    · split
      · exact (h true).reverse
      · exact (h false).reverse
  obtain ⟨f, I, hI, hError⟩ := late_angular_error c m l n hκ
  obtain ⟨d, J, hJ, hChart⟩ := late_extended_chart m l
  obtain ⟨g, T, hT, k, hBound⟩ := late_angular_rest_bound (2+m) (2+l)
  -- The two additional powers of δ remain after paying both error exponents.
  let Z := b + f + 2
  -- A single polynomial price pays for the chart, secant and extension.
  let N := d + g + Z*a
  let G := J + T + H*2^a
  let V := (occupationRestMeasure m).real univ
  let U := latePullCost (2+m) (2+l)
  let Cchart := (1+V*U)*G^8
  let Cbound := G^k
  let C := 1 + I*L + Cchart + Cbound
  have hH₂ : 0 ≤ H*2^a := by positivity
  have hG : 0 ≤ G := by dsimp only [G]; linarith
  have hV : 0 ≤ V := measureReal_nonneg
  have hU : 0 ≤ U := late_pull_cost_nonneg _ _
  have hCchart : 0 ≤ Cchart := by dsimp only [Cchart]; positivity
  have hCbound : 0 ≤ Cbound := pow_nonneg hG _
  have hIL : 0 ≤ I*L := mul_nonneg hI hL
  have hC : 0 < C := by dsimp only [C]; linarith
  refine ⟨κ, hκ, 1, ⟨zero_lt_one, le_rfl⟩, 25*(N*8)+1, 25*(N*k)+1, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos, Ioc_mem_nhdsGT (inv_pos.mpr hC)] with
    ε hε hsmall α hα K hK
  let δ := ε^25
  let ρ := δ^Z/2
  let B := G/δ^N
  have hδ : δ ∈ Ioc (0 : ℝ) 1 := ⟨pow_pos hε.1 _, pow_le_one₀ hε.1.le hε.2⟩
  have hρ : ρ ∈ Ioc (0 : ℝ) (δ^2/2) := ⟨half_pos (pow_pos hδ.1 _),
    div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one hδ.1.le hδ.2 (by dsimp only [Z]; omega : 2 ≤ Z)) (by norm_num)⟩
  have hCε : C * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_left hsmall.2 hC.le).trans_eq (mul_inv_cancel₀ hC.ne')
  have hCinv : C ≤ ε⁻¹ := by
    rw [← one_div ε]
    exact (le_div_iff₀ hε.1).mpr hCε
  have hAbsorb {Q : ℝ} (hQ : Q ≤ C) (p : ℕ) : Q/δ^p ≤ (ε^(25*p+1))⁻¹ := by
    rw [show δ^p = ε^(25*p) by simp only [δ, pow_mul], div_eq_mul_inv, pow_succ ε (25*p), mul_inv]
    calc
      _ ≤ ε⁻¹ * (ε^(25*p))⁻¹ :=
        mul_le_mul_of_nonneg_right (hQ.trans hCinv) (inv_nonneg.mpr (pow_nonneg hε.1.le _))
      _ = _ := mul_comm _ _
  have hPrice {Q : ℝ} {p : ℕ} (hQ : 0 ≤ Q) (hQG : Q ≤ G) (hp : p ≤ N) : Q/δ^p ≤ B :=
    late_lab_enlarge hδ hQ hQG hp
  have hJ' := hPrice (zero_le_one.trans hJ) (by dsimp only [G]; linarith)
    (show d ≤ N by dsimp only [N]; omega)
  have hT' := hPrice (zero_le_one.trans hT) (by dsimp only [G]; linarith)
    (show g ≤ N by dsimp only [N]; omega)
  have hH' : H/ρ^a ≤ B := by
    dsimp only [ρ]
    rw [div_pow, div_div_eq_mul_div, ← pow_mul]
    exact hPrice hH₂ (by dsimp only [G]; linarith)
      (show Z*a ≤ N by dsimp only [N]; omega)
  obtain ⟨hExact, P, R, hCut, hTransport, hExtension, hDifference⟩ := hBand δ hδ ρ hρ K hK
  have hChartPrice : (1+V*U)*B^8 ≤ (ε^(25*(N*8)+1))⁻¹ := by
    dsimp only [B]
    rw [div_pow, ← pow_mul, ← mul_div_assoc]
    exact hAbsorb (show Cchart ≤ C by dsimp only [C]; linarith) (N*8)
  have hBoundPrice : B^k ≤ (α^(25*(N*k)+1))⁻¹ := by
    have hAlpha := inv_anti₀ (pow_pos hα.1 (25*(N*k)+1))
      (pow_le_pow_left₀ hα.1.le hα.2 (25*(N*k)+1))
    dsimp only [B]
    rw [div_pow, ← pow_mul]
    exact (hAbsorb (show Cbound ≤ C by dsimp only [C]; linarith) (N*k)).trans hAlpha
  have hChart' := hChart hδ hρ.2 (le_rfl : (1 : ℝ) ≤ 1) hJ' hTransport (hExtension.mono hH')
  have hBound' := hBound hδ hρ.2 (le_rfl : (1 : ℝ) ≤ 1) hT' hTransport (hExtension.mono hH')
  refine ⟨hExact.measurable, P, ?_, hCut.forward, hCut.measurable, ⟨_, hChartPrice, hChart'⟩,
    Or.inl (hBound'.mono hBoundPrice)⟩
  intro D F hD hF hSize hSupport i j
  have hρL : 0 ≤ L*ρ/δ^b := div_nonneg (mul_nonneg hL hρ.1.le) (pow_nonneg hδ.1.le _)
  refine (hError hδ hD hρL hF hSize hSupport hExact hCut hDifference i j).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hδε : δ ≤ ε := pow_le_of_le_one hε.1.le hε.2 (by decide : 25 ≠ 0)
  have hδε₂ : δ ≤ ε^2 := pow_le_pow_of_le_one hε.1.le hε.2 (by decide : 2 ≤ 25)
  have hILC : I*L/2 ≤ C := by dsimp only [C]; linarith
  have hSmall : (I*L/2)*δ ≤ 1 := (mul_le_mul hILC hδε hδ.1.le hC.le).trans hCε
  calc
    _ = (I*L/2*δ)*δ*D^2 := by
      dsimp only [ρ, Z]
      rw [pow_add, pow_add]
      field_simp [hδ.1.ne']
    _ ≤ 1 * ε^2 * D^2 := mul_le_mul_of_nonneg_right (mul_le_mul hSmall hδε₂ hδ.1.le zero_le_one)
      (sq_nonneg _)
    _ = _ := by ring

end QG.Scalar.Scattering
