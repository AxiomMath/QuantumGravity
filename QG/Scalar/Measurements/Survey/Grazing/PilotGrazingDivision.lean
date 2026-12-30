import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingDivisionStep

/-! Iterated odd polarization division in the grazing regime. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set Metric QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission
open scoped SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Each step gains a factor of `(l*w)⁻¹`. Both the scalar aperture and
the normalized tensor remainder stay in one compact family at each depth. -/
theorem pilotGrazingDivision {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U)
    {R α : ℝ} (hR : 1 ≤ R) (hα : 0 < α) (n : ℕ) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∀ l : ℝ, 1 ≤ l →
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 1 ≤ l*w → ∀ y p : Space3,
    ‖y‖ ≤ R → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → α*w ≤ ‖grazingCross y p‖^2 →
    ∀ H : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, H i j ∈ U) →
    PilotGrazingOddTensor (fun i j => pilotGrazingModulate l y p (H i j)) →
    ∃ f ∈ V, ∀ i j : Axis, ∃ g ∈ V, ∀ x,
      pilotGrazingModulate l y p (H i j) x =
        grazingPolynomialTensor i j (pilotGrazingModulate l y p f) x +
        (((l:ℂ)*(w:ℂ))⁻¹)^n * pilotGrazingModulate l y p g x := by
  induction n generalizing U with
  | zero =>
    refine ⟨insert 0 U,hU.insert _,?_⟩
    intro l _ w _ _ _ y p _ _ _ _ H hH _
    refine ⟨0,mem_insert _ _,fun i j => ⟨H i j,mem_insert_of_mem _ (hH i j),fun x => ?_⟩⟩
    have h := pilotGrazingPolynomialModulate i j l y p 0 0 0 0 x
    simp only [zero_smul, add_zero, zero_mul] at h
    rw [h,zero_add,pow_zero,one_mul]
  | succ n ih =>
    obtain ⟨A,hA,step⟩ := pilotGrazingDivisionStep hU hR hα
    obtain ⟨B,hB,divide⟩ := ih hA
    let D := closedBall (0:ℂ) 1
    let sum (v : (ℂ × 𝓢(Space3, ℂ)) × (ℂ × 𝓢(Space3, ℂ))) :=
      v.1.1 • v.1.2 + v.2.1 • v.2.2
    have hs : Continuous sum :=
      (continuous_fst.fst.smul continuous_fst.snd).add (continuous_snd.fst.smul continuous_snd.snd)
    have hD := isCompact_closedBall (0:ℂ) 1
    refine ⟨sum '' ((D ×ˢ A) ×ˢ (D ×ˢ B)) ∪ B,
      (((hD.prod hA).prod (hD.prod hB)).image hs).union hB,?_⟩
    intro l hl w hw hw₁ hlw y p hy hp hp₂ hCross H hH hOdd
    obtain ⟨f,hf,G,hG,hOddG,hSplit⟩ := step l hl hw hw₁ y p hy hp hp₂ hCross H hH hOdd
    obtain ⟨f',hf',hRest⟩ := divide l hl hw hw₁ hlw y p hy hp hp₂ hCross G hG hOddG
    let t := ((l:ℂ)*(w:ℂ))⁻¹
    let a := (l:ℂ)⁻¹^5 * t
    have hl₀ := zero_lt_one.trans_le hl
    have ht : ‖t‖ ≤ 1 := by
      rw [show t = ((l*w:ℝ):ℂ)⁻¹ by simp [t],norm_inv,Complex.norm_real,
        Real.norm_of_nonneg (mul_pos hl₀ hw).le]
      exact inv_le_one_of_one_le₀ hlw
    have ha : ‖a‖ ≤ 1 := by
      rw [show a = (l:ℂ)⁻¹^5 * t from rfl,norm_mul,norm_pow,norm_inv,Complex.norm_real,
        Real.norm_of_nonneg hl₀.le]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl))).trans ht
    refine ⟨a • f + t • f',Or.inl ⟨((a,f),(t,f')),
      ⟨⟨mem_closedBall_zero_iff.mpr ha,hf⟩,⟨mem_closedBall_zero_iff.mpr ht,hf'⟩⟩,rfl⟩,?_⟩
    intro i j
    obtain ⟨g,hg,hEq⟩ := hRest i j
    refine ⟨g,Or.inr hg,fun x => ?_⟩
    have hScaled := pilotGrazingPolynomialModulate i j l y p f 0 ((l:ℂ)⁻¹^6) 0 x
    simp only [zero_smul,add_zero,zero_mul] at hScaled
    have hwc := Complex.ofReal_ne_zero.mpr hw.ne'
    have hwt : (w:ℂ)*t = (l:ℂ)⁻¹ := by
      rw [show t = ((l:ℂ)*(w:ℂ))⁻¹ from rfl,mul_inv_rev,← mul_assoc,
        mul_inv_cancel₀ hwc,one_mul]
    apply mul_left_cancel₀ hwc
    rw [hSplit,hScaled,hEq,pilotGrazingPolynomialModulate,pow_succ]
    change (l:ℂ)⁻¹^6 * _ + (l:ℂ)⁻¹ * (_ + t^n * _) =
      (w:ℂ) * (a * _ + t * _ + t^n * t * _)
    calc
      _ = (w:ℂ)*t * ((l:ℂ)⁻¹^5 * grazingPolynomialTensor i j (pilotGrazingModulate l y p f) x +
          grazingPolynomialTensor i j (pilotGrazingModulate l y p f') x +
          t^n * pilotGrazingModulate l y p g x) := by rw [hwt]; ring
      _ = _ := by dsimp only [a]; ring

end QG.Scalar.Measurements.Stations
