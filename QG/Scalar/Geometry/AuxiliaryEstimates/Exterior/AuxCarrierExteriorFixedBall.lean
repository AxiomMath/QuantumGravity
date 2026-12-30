import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorSignedReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorZoomSlab
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierEndCharge

/-! Fixed physical balls propagate the inverse-square rate before rescaling. -/

noncomputable section
open Metric Set QG.ScalarModel
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open ADM Gauge QG.Canonical.Lab
open private carrierExteriorField_contDiffOn from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCommuted

private theorem carrierExterior_line_segment {f : Function4} {τ : ℝ} {R D : ℝ}
    (hD : 0 ≤ D) (hR : 0 < R)
    (hf : ∀ y : Space3, DifferentiableAt ℝ f (τ,y))
    (hGrad : ∀ y ∈ ball (0 : Space3) R, ∀ k : Axis, ‖d4 f k.succ (τ,y)‖ ≤ D) :
    ∀ y ∈ ball (0 : Space3) R, ‖f (τ,y) - f (τ,0)‖ ≤ 3 * D * R := by
  let u (y : Space3) := f (τ,y)
  have hu (y : Space3) : DifferentiableAt ℝ u y := (hf y).comp y
    (((contDiffAt_const : ContDiffAt ℝ 1 (fun _ : Space3 => τ) y).prodMk contDiffAt_id).differentiableAt one_ne_zero)
  have hBound (y : Space3) (hy : y ∈ ball (0 : Space3) R) : ‖fderiv ℝ u y‖ ≤ 3 * D := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    let L := fderiv ℝ u y
    change ‖L w‖ ≤ _
    have hSum : L w = ∑ k : Axis, w k * L (axis k) := by
      conv_lhs => rw [← QG.Geometry.axis_sum w]
      simp only [map_sum,map_smul,smul_eq_mul]
    rw [hSum]
    calc
      _ ≤ ∑ k : Axis, ‖w k * L (axis k)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Axis, ‖w‖ * D := Finset.sum_le_sum fun k _ => by
        have hk : L (axis k) = d4 f k.succ (τ,y) := (d4_space (hf y) k).symm
        rw [norm_mul,hk]
        exact mul_le_mul (PiLp.norm_apply_le w k) (hGrad y hy k) (by positivity) (by positivity)
      _ = _ := by simp [Axis]; ring
  intro y hy
  have hh := (convex_ball (0 : Space3) R).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hu y) hBound (mem_ball_self hR) hy
  exact hh.trans (mul_le_mul_of_nonneg_left (by simpa using (mem_ball_zero_iff.mp hy).le) (by positivity))

private theorem carrierExterior_translate_word (F : Development) (x y : Space3)
    (t : ℝ) (j : ReducedComponent) (L : List Index) :
    exteriorD4Word L (carrierField (carrierExteriorZoom F 1 x) j) (t,y) =
      exteriorD4Word L (carrierField F j) (t,x+y) := by
  have hF : carrierField (carrierExteriorZoom F 1 x) j =
      fun p => carrierField F j ((0,x) + (1 : ℝ) • p) := by cases j <;> rfl
  rw [hF, exteriorD4Word_affine _ one_ne_zero]
  simp

/-- The order-three centred energy on fixed physical balls transfers the
entrance inverse-square bound for nonempty words through order four to
all first and second derivatives uniformly on the closed signed wait. -/
theorem exists_carrierExterior_inverseSquare_jets_at_order (c : Constants) (a b : ℝ) (m : ℕ) :
    ∃ ε > 0, ∀ {F : Development} {I : Set ℝ}, IsOpen I → Icc a b ⊆ I →
      (∀ i j, ContDiffOn ℝ ((m+3 : ℕ) : ℕ∞ω) (fun p => F.1 p i j) (I ×ˢ (univ : Set Space3))) →
      ContDiffOn ℝ ((m+3 : ℕ) : ℕ∞ω) F.2 (I ×ˢ (univ : Set Space3)) →
      (∀ p : Four, p.1 ∈ I → (F.1 p).IsSymm) →
      (∀ p : Four, p.1 ∈ I → waveGauge F.1 p) →
      (∀ p : Four, p.1 ∈ I → ReducedEinsteinScalar c F.1 F.2 p) →
      (∀ p : Four, p.1 ∈ I → ‖fun j => carrierField F j p‖ < ε) →
      ∀ {B C τ : ℝ}, 0 ≤ B → 0 ≤ C → τ ∈ Icc a b →
      (∀ t ∈ Icc a b, ∀ x j (L : List Index), L ≠ [] → L.length ≤ (m+3)/2 →
        ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ B) →
      (∀ x j (L : List Index), L ≠ [] → L.length ≤ m+2 →
        ‖exteriorD4Word L (carrierField F j) (τ,x)‖ ≤ C * endRateWeight x ^ 2) →
      ∃ A ≥ 0, ∀ t ∈ Icc a b, ∀ x j (L : List Index), L ≠ [] → L.length ≤ m →
        ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ A * endRateWeight x ^ 2 := by
  let T₀ := |b-a|
  let R := 2 + 5*T₀
  have hR : 0 < R := by dsimp [R,T₀]; positivity
  obtain ⟨ε,hε,hRead⟩ := exists_carrierExterior_signed_word_of_entrance c (m+1)
    (r₀ := R) (T₀ := T₀) (r := 1) zero_lt_one (by dsimp [R]; linarith)
  refine ⟨ε,hε,?_⟩
  intro F I hI hClosed hg hφ hSym hGauge hEq hSmall B C τ hB hC hτ hRaw hInitial
  obtain ⟨J,hJ,hSigned⟩ := hRead B hB
  let M := max 1 (3*R)
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left ..)
  refine ⟨J * (M * ((1+R)^2 * C)),by positivity,?_⟩
  intro t ht x j L hL hLen
  let Z := carrierExteriorZoom F 1 x
  have h₁ : ((fun t : ℝ => 1*t) ⁻¹' I) = I := by ext t; simp
  obtain ⟨hgZ,hφZ,hSymZ,hGaugeZ,hEqZ,hSmallZ⟩ :=
    h₁ ▸ carrierExteriorZoom_slab (c := c) (F := F) (ε := ε) (n := (m+3 : ℕ)) one_ne_zero x
      hg hφ hSym hGauge hEq hSmall
  let σ : ℝ := if τ ≤ t then 1 else -1
  let T : ℝ := |t-τ|
  have hT : 0 ≤ T := abs_nonneg _
  have hσ : σ = 1 ∨ σ = -1 := by by_cases h : τ ≤ t <;> simp [σ,h]
  have hEnd : σ*T+τ = t := by
    by_cases h : τ ≤ t
    · simp [σ,T,h,abs_of_nonneg (sub_nonneg.mpr h)]
    · have h' := le_of_not_ge h
      simp [σ,T,h,abs_of_nonpos (sub_nonpos.mpr h')]
  have hT₀ : T ≤ T₀ := by
    have hba : 0 ≤ b-a := sub_nonneg.mpr (hτ.1.trans hτ.2)
    change |t-τ| ≤ |b-a|
    rw [abs_of_nonneg hba]
    exact abs_le.mpr ⟨by linarith [ht.1,hτ.2],by linarith [ht.2,hτ.1]⟩
  have hSub : Icc (min τ (σ*T+τ)) (max τ (σ*T+τ)) ⊆ Icc a b := by
    rw [hEnd]
    exact Icc_subset_Icc (le_min hτ.1 ht.1) (max_le hτ.2 ht.2)
  let D := ((1+R)^2 * C) * endRateWeight x ^ 2
  have hD : 0 ≤ D := by dsimp [D,endRateWeight]; positivity
  have hIni (y : Space3) (hy : y ∈ ball (0 : Space3) R) (k : ReducedComponent)
      (W : List Index) (hW : W ≠ []) (hW₁ : W.length ≤ m+2) :
      ‖exteriorD4Word W (carrierField Z k) (τ,y)‖ ≤ D := by
    rw [carrierExterior_translate_word]
    have hR' := carrierExterior_radius_le_of_mem_closedBall (x := x) hR.le (ball_subset_closedBall hy)
    have hx : 0 < 1 + ‖x‖ := by positivity
    have hy' : 0 < 1 + ‖x+y‖ := by positivity
    have hInv : endRateWeight (x+y) ≤ (1+R) * endRateWeight x := by
      dsimp only [endRateWeight]
      have hDiv : (1 : ℝ) / (1+‖x+y‖) ≤ (1+R) / (1+‖x‖) :=
        (div_le_div_iff₀ hy' hx).mpr (by simpa using hR')
      simpa only [div_eq_mul_inv,one_mul] using hDiv
    calc
      _ ≤ C * endRateWeight (x+y)^2 := hInitial (x+y) k W hW hW₁
      _ ≤ C * ((1+R) * endRateWeight x)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold endRateWeight; positivity) hInv _) hC
      _ = D := by dsimp [D]; ring
  let centre (i : CarrierExteriorWord (m+1)) : ℝ :=
    if i.1.1.val = 0 then carrierField Z i.2 (τ,0) else 0
  have hValue (y : Space3) (hy : y ∈ ball (0 : Space3) R) (i : CarrierExteriorWord (m+1)) :
      ‖carrierExteriorCentredWordField Z (m+1) centre i (τ,y)‖ ≤ M * D := by
    by_cases hi : i.1.1.val = 0
    · have hW : List.ofFn i.1.2 = [] := List.length_eq_zero_iff.mp (by simp [hi])
      change ‖exteriorD4Word (List.ofFn i.1.2) (carrierField Z i.2) (τ,y) - centre i‖ ≤ _
      rw [hW]
      simp only [centre,hi,ite_true,exteriorD4Word]
      have hfDiff (y : Space3) : DifferentiableAt ℝ (carrierField Z i.2) (τ,y) := by
        have hp : (τ,y) ∈ I ×ˢ (univ : Set Space3) := ⟨hClosed hτ,mem_univ _⟩
        have h := (carrierExteriorField_contDiffOn hgZ hφZ i.2).contDiffAt
          ((hI.prod isOpen_univ).mem_nhds hp)
        exact h.differentiableAt (by norm_num)
      exact (carrierExterior_line_segment hD hR hfDiff
        (fun z hz k => hIni z hz i.2 [k.succ] (by simp) (by simp)) y hy).trans
        (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (le_max_right ..) hD)
    · have hW : (List.ofFn i.1.2) ≠ [] := fun he => hi (by simpa only [List.length_ofFn,List.length_nil] using congrArg List.length he)
      have hLen' : (List.ofFn i.1.2).length ≤ m+2 := by simpa only [List.length_ofFn] using (show i.1.1.val ≤ m+2 from by omega)
      simpa only [carrierExteriorCentredWordField,carrierExteriorWordField,centre,hi,ite_false,sub_zero] using
        (hIni y hy i.2 _ hW hLen').trans (le_mul_of_one_le_left hD (le_max_left ..))
  let i : CarrierExteriorWord (m+1) := (⟨⟨L.length,by omega⟩,L.get⟩,j)
  have hi : i.1.1.val < m+1 := by dsimp [i]; omega
  have hField : carrierExteriorCentredWordField Z (m+1) centre i (t,0) =
      exteriorD4Word L (carrierField F j) (t,x) := by
    have hL' : L.length ≠ 0 := by simpa using hL
    simp only [carrierExteriorCentredWordField,carrierExteriorWordField,centre,i,hL',ite_false,
      sub_zero,List.ofFn_get,Z,carrierExterior_translate_word,add_zero]
  have h := hSigned hI centre hgZ hφZ hSymZ hGaugeZ hEqZ hSmallZ hT hT₀ (mul_nonneg hM hD) hσ
    (hSub.trans hClosed)
    (fun s hs y _ k W hW hW₁ => by
      rw [carrierExterior_translate_word]
      exact hRaw s (hSub hs) (x+y) k W hW hW₁)
    hValue (fun y hy k W hW hW₁ => (hIni y hy k W hW hW₁).trans (le_mul_of_one_le_left hD (le_max_left ..)))
    T ⟨hT,le_rfl⟩ i hi
  rw [hEnd,hField] at h
  exact h.trans_eq (by dsimp [D]; ring)

theorem exists_carrierExterior_inverseSquare_jets (c : Constants) (a b : ℝ) :
    ∃ ε > 0, ∀ {F : Development} {I : Set ℝ}, IsOpen I → Icc a b ⊆ I →
      (∀ i j, ContDiffOn ℝ 5 (fun p => F.1 p i j) (I ×ˢ (univ : Set Space3))) →
      ContDiffOn ℝ 5 F.2 (I ×ˢ (univ : Set Space3)) →
      (∀ p : Four, p.1 ∈ I → (F.1 p).IsSymm) →
      (∀ p : Four, p.1 ∈ I → waveGauge F.1 p) →
      (∀ p : Four, p.1 ∈ I → ReducedEinsteinScalar c F.1 F.2 p) →
      (∀ p : Four, p.1 ∈ I → ‖fun j => carrierField F j p‖ < ε) →
      ∀ {B C τ : ℝ}, 0 ≤ B → 0 ≤ C → τ ∈ Icc a b →
      (∀ t ∈ Icc a b, ∀ x j (L : List Index), L ≠ [] → L.length ≤ 2 →
        ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ B) →
      (∀ x j (L : List Index), L ≠ [] → L.length ≤ 4 →
        ‖exteriorD4Word L (carrierField F j) (τ,x)‖ ≤ C * endRateWeight x ^ 2) →
      ∃ A ≥ 0, ∀ t ∈ Icc a b, ∀ x j (L : List Index), L ≠ [] → L.length ≤ 2 →
        ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ A * endRateWeight x ^ 2 := by
  exact exists_carrierExterior_inverseSquare_jets_at_order c a b 2

end QG.Scalar.Geometry.AuxiliaryPrice
