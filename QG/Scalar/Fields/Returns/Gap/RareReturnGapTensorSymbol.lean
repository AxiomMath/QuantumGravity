import QG.Boson.Symbol.PlaneJet
import QG.Boson.Symbol.Multilinear
import QG.Scalar.Fields.Returns.Gap.RareReturnGapVertexBlock

/-! Signed normalized pure-tensor cubic on the splitting plane. -/

noncomputable section

open MeasureTheory
open scoped Topology Matrix.Norms.Elementwise

namespace QG.Scalar.Fields

open ScalarModel Boson
open private SplitPlane from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private cutDyad cutDyad_pos gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

private def tensorSplitMomenta (z : SplitPlane) : Shell 3 :=
  ![-z.1, -z.2, z.1 + z.2]

private def tensorSplitSigns : Fin 3 → ℂ := ![1, 1, -1]

private theorem tensorSplitSigns_norm (j : Fin 3) : ‖tensorSplitSigns j‖ = 1 := by
  fin_cases j <;> simp [tensorSplitSigns]

private theorem tensorSplitSigns_product : (∏ j, tensorSplitSigns j) = -1 := by
  simp [tensorSplitSigns, Fin.prod_univ_three]

private def signedMomentumJet (η : ℂ) (J : CubicJet) : CubicJet :=
  (J.1, J.2.1, J.2.2.1, η • J.2.2.2)

private theorem signedMomentumJet_norm (η : ℂ) (hη : ‖η‖ = 1) (J : CubicJet) :
    ‖signedMomentumJet η J‖ = ‖J‖ := by
  simp [signedMomentumJet, Prod.norm_def, norm_smul, hη]

private theorem signedMomentumJet_measurable (η : ℂ) : Measurable (signedMomentumJet η) := by
  let _ : SecondCountableTopology MetricMatrix :=
    inferInstanceAs (SecondCountableTopology (Axis → Axis → ℂ))
  unfold signedMomentumJet
  fun_prop

private def tensorSplitJet := symmetrizedTrilinear cubicJetDifferential

private def tensorSplitLeg (k : Shell 3) (a : Spins 3) (j : Fin 3) : CubicJet :=
  normalizedLeg (momentumRadius k) (k j) (symbolUnit (a j))

private def tensorSplitJetValue (z : SplitPlane) (a : Spins 3) : ℂ :=
  let k := tensorSplitMomenta z
  let A := tensorSplitLeg k a
  tensorSplitJet (fun j => signedMomentumJet (tensorSplitSigns j) (A j)) +
    (rareSplitGap z / momentumRadius k : ℝ) * tensorSplitJet A

/-- The signed free derivative applies to the pure-tensor shear
configuration. With two creators and one annihilator its three
shear legs have sign product `-1`. -/
theorem rareReturn_tensorSplitJet_bracket (z : SplitPlane) (a : Spins 3) :
    let k := tensorSplitMomenta z
    let A := tensorSplitLeg k a
    tensorSplitJetValue z a =
      tensorSplitJet (fun j => signedMomentumJet (tensorSplitSigns j) (A j)) -
        (rareSplitGap z / momentumRadius k : ℝ) *
          tensorSplitJet (fun j => tensorSplitSigns j • A j) := by
  intro k A
  rw [tensorSplitJet.map_smul_univ, smul_eq_mul, tensorSplitSigns_product]
  unfold tensorSplitJetValue
  ring

private theorem tensorSplitMomenta_measurable : Measurable tensorSplitMomenta := by
  apply Measurable.of_eval
  intro j
  fin_cases j
  · exact measurable_fst.neg
  · exact measurable_snd.neg
  · exact measurable_fst.add measurable_snd

private theorem tensorSplitJetValue_measurable (a : Spins 3) :
    Measurable (fun z => tensorSplitJetValue z a) := by
  let _ : SecondCountableTopology MetricMatrix :=
    inferInstanceAs (SecondCountableTopology (Axis → Axis → ℂ))
  let _ : OpensMeasurableSpace (Fin 3 → CubicJet) :=
    @Pi.opensMeasurableSpace (Fin 3) (fun _ => CubicJet) _ _ _ _ (fun _ => inferInstance)
  have hLeg (j : Fin 3) : Measurable (fun z => tensorSplitLeg (tensorSplitMomenta z) a j) :=
    (measurable_normalizedLeg j (symbolUnit (a j))).comp tensorSplitMomenta_measurable
  have hδ : Measurable rareSplitGap := by
    unfold rareSplitGap
    fun_prop
  have hcont : Continuous (fun J : Fin 3 → CubicJet => tensorSplitJet J) := tensorSplitJet.cont
  have hjet : Measurable (fun J : Fin 3 → CubicJet => tensorSplitJet J) := hcont.measurable
  exact (hjet.comp (Measurable.of_eval fun j =>
    (signedMomentumJet_measurable _).comp (hLeg j))).add
    ((hδ.div (measurable_momentumRadius.comp tensorSplitMomenta_measurable)).complex_ofReal.mul
      (hjet.comp (Measurable.of_eval hLeg)))

private theorem tensorSplit_sum (z : SplitPlane) :
    momentumRadius (tensorSplitMomenta z) = ‖z.1‖ + ‖z.2‖ + ‖z.1+z.2‖ := by
  simp [momentumRadius, tensorSplitMomenta, Fin.sum_univ_three]

/-- The normalized signed jet and its shear bracket have one uniform
finite-dimensional bound on every positive radial scale. -/
theorem rareReturn_tensorSplitJet_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (z : SplitPlane) (a : Spins 3),
      0 < momentumRadius (tensorSplitMomenta z) → ‖tensorSplitJetValue z a‖ ≤ 2 * D := by
  obtain ⟨D, hD, hjet⟩ := tensorSplitJet.bound
  refine ⟨D, hD.le, ?_⟩
  intro z a hr
  let k := tensorSplitMomenta z
  let A := tensorSplitLeg k a
  let B := fun j => signedMomentumJet (tensorSplitSigns j) (A j)
  have hA (j : Fin 3) : ‖A j‖ ≤ 1 :=
    (norm_normalizedLeg_le hr j _).trans (symbolUnit_norm_le _)
  have hB (j : Fin 3) : ‖B j‖ ≤ 1 := by
    rw [signedMomentumJet_norm _ (tensorSplitSigns_norm j)]
    exact hA j
  have h (J : Fin 3 → CubicJet) (hJ : ∀ j, ‖J j‖ ≤ 1) : ‖tensorSplitJet J‖ ≤ D :=
    (hjet J).trans (mul_le_of_le_one_right hD.le
      (Finset.prod_le_one₀ (fun j _ => norm_nonneg (J j)) (fun j _ => hJ j)))
  have hg : 0 ≤ rareSplitGap z := sub_nonneg.mpr (norm_add_le _ _)
  have hδ : rareSplitGap z ≤ momentumRadius k := by
    rw [tensorSplit_sum]
    change ‖z.1‖ + ‖z.2‖ - ‖z.1+z.2‖ ≤ _
    linarith [norm_nonneg (z.1+z.2)]
  have hratio : ‖((rareSplitGap z / momentumRadius k : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hg hr.le)]
    exact (div_le_one hr).mpr hδ
  have hmul : ‖(((rareSplitGap z / momentumRadius k : ℝ) : ℂ) * tensorSplitJet A)‖ ≤ D := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hratio).trans (h A hA)
  change ‖tensorSplitJet B + ((rareSplitGap z / momentumRadius k : ℝ) : ℂ) * tensorSplitJet A‖ ≤ 2 * D
  rw [two_mul]
  exact (norm_add_le _ _).trans (add_le_add (h B hB) hmul)

private def tensorSplitNormalization (c : Constants) : ℝ :=
  c.kappa * (2 * Real.pi) ^ (-3 / 2 : ℝ) * Real.sqrt (c.hbar / 2)^3 / (12 * c.hbar)

private def tensorSplitRadialFactor (z : SplitPlane) : ℝ :=
  (momentumRadius (tensorSplitMomenta z))^2 / Real.sqrt (‖z.1‖ * ‖z.2‖ * ‖z.1+z.2‖)

/-- Ordered pure-tensor two-creation coefficient of the jet formula, in frequency units.
The polarized ADM kernel has the factor `1/36`; the three choices of annihilator give
`1/12` on the splitting row. -/
def rareReturn_tensorTensorVertex (c : Constants) (a : Spins 3) (z : SplitPlane) : ℂ :=
  (tensorSplitNormalization c * tensorSplitRadialFactor z : ℝ) * tensorSplitJetValue z a

theorem rareReturn_tensorTensorVertex_measurable (c : Constants) (a : Spins 3) :
    Measurable (rareReturn_tensorTensorVertex c a) := by
  have hR : Measurable tensorSplitRadialFactor :=
    ((measurable_momentumRadius.comp tensorSplitMomenta_measurable).pow_const 2).div
      ((measurable_fst.norm.mul measurable_snd.norm).mul
        (measurable_fst.add measurable_snd).norm).sqrt
  exact (measurable_const.mul hR).complex_ofReal.mul (tensorSplitJetValue_measurable a)

private theorem sorted_radial_bound {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : z ≤ x+y) :
    (x+y+z)^2 / Real.sqrt (x*y*z) ≤ 18*z / Real.sqrt x := by
  have hy : 0 < y := hx.trans_le hxy
  have hz' : 0 < z := hy.trans_le hyz
  have hmiddle : z / 2 ≤ y := by linarith
  have hsqrt : z/2 ≤ Real.sqrt (y*z) := by
    apply (Real.le_sqrt (by positivity) (mul_nonneg hy.le hz'.le)).mpr
    nlinarith only [sq_nonneg z, mul_le_mul_of_nonneg_right hmiddle hz'.le]
  rw [mul_assoc x, Real.sqrt_mul hx.le]
  have hn : (x+y+z)^2 ≤ 18*z * Real.sqrt (y*z) := by
    calc
      _ ≤ (3*z)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 18*z * (z/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt (by positivity)
  rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hx)]
  convert mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg x) using 1
  ring

private theorem tensorSplitRadialFactor_le (z : SplitPlane)
    (h₀ : 0 < ‖z.1‖) (h₁ : 0 < ‖z.2‖) (h₂ : 0 < ‖z.1+z.2‖) :
    tensorSplitRadialFactor z ≤
      18 * rareReturn_splitGreatestLeg z / Real.sqrt (rareReturn_splitLeastLeg z) := by
  let x := ‖z.1‖
  let y := ‖z.2‖
  let w := ‖z.1+z.2‖
  change 0 < x at h₀
  change 0 < y at h₁
  change 0 < w at h₂
  have hxy : w ≤ x+y := norm_add_le _ _
  have hxw : y ≤ x+w := by
    have h := norm_add_le (-z.1) (z.1+z.2)
    simpa only [neg_add_cancel_left, norm_neg, x, y, w] using h
  have hyw : x ≤ y+w := by
    have h := norm_add_le (-z.2) (z.2+z.1)
    rw [neg_add_cancel_left, norm_neg, add_comm z.2 z.1] at h
    exact h
  rw [tensorSplitRadialFactor, tensorSplit_sum]
  change (x+y+w)^2 / Real.sqrt (x*y*w) ≤ 18 * max x (max y w) / Real.sqrt (min x (min y w))
  rcases le_total x y with h | h <;> rcases le_total y w with h' | h'
  · simpa [max_eq_right h, max_eq_right h', max_eq_right (h.trans h'), min_eq_left h, min_eq_left h']
      using sorted_radial_bound h₀ h h' hxy
  · rcases le_total x w with h'' | h''
    · rw [max_eq_left h', max_eq_right h, min_eq_right h', min_eq_left h'']
      convert sorted_radial_bound h₀ h'' h' (by linarith) using 2 <;> ac_rfl
    · rw [max_eq_left h', max_eq_right h, min_eq_right h', min_eq_right h'']
      convert sorted_radial_bound h₂ h'' h (by linarith) using 2 <;> ac_rfl
  · rcases le_total x w with h'' | h''
    · rw [max_eq_right h', max_eq_right h'', min_eq_left h', min_eq_right h]
      convert sorted_radial_bound h₁ h h'' (by linarith) using 2 <;> ac_rfl
    · rw [max_eq_right h', max_eq_left h'', min_eq_left h', min_eq_right h]
      convert sorted_radial_bound h₁ h' h'' (by linarith) using 2 <;> ac_rfl
  · rw [max_eq_left h', max_eq_left h, min_eq_right h', min_eq_right (h'.trans h)]
    convert sorted_radial_bound h₂ h' h (by linarith) using 2 <;> ac_rfl

/-- The jet coefficient obeys the `C v/√u` estimate uniformly in the spins, the gap cutoff,
and the laboratory shell. -/
theorem rareReturn_tensorTensorVertex_bound (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (cut : ShearCut) (D : RareGapCut) (n : ℕ)
      (a : Spins 3) (z : SplitPlane), rareReturn_gapShell cut D n z ≠ 0 →
      ‖rareReturn_tensorTensorVertex c a z‖ ≤ C * rareReturn_splitGreatestLeg z /
        Real.sqrt (rareReturn_splitLeastLeg z) := by
  obtain ⟨A, hA, hj⟩ := rareReturn_tensorSplitJet_bound
  refine ⟨(2*A) * |tensorSplitNormalization c| * 18, by positivity, ?_⟩
  intro cut D n a z hz
  obtain ⟨_, hw, hlegs, _⟩ := rareReturn_gapShell_support cut D n z hz
  have hrad : 0 < (4 * cutDyad D.first n * gapStageWidth D (cutDyad D.first n))⁻¹ :=
    inv_pos.mpr (mul_pos (mul_pos (by norm_num) (cutDyad_pos _ _)) hw)
  have h₀ : 0 < ‖z.1‖ := hrad.trans (hlegs 0).1
  have h₁ : 0 < ‖z.2‖ := hrad.trans (hlegs 1).1
  have h₂ : 0 < ‖z.1 + z.2‖ := by
    have h := hrad.trans (hlegs 2).1
    change 0 < ‖-z.1-z.2‖ at h
    rw [show -z.1-z.2 = -(z.1+z.2) by abel, norm_neg] at h
    exact h
  have hR : 0 ≤ tensorSplitRadialFactor z := by
    unfold tensorSplitRadialFactor
    positivity
  rw [rareReturn_tensorTensorVertex, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hR]
  calc
    _ ≤ (|tensorSplitNormalization c| * tensorSplitRadialFactor z) * (2*A) :=
      mul_le_mul_of_nonneg_left (hj z a (by rw [tensorSplit_sum]; positivity)) (by positivity)
    _ ≤ (|tensorSplitNormalization c| *
        (18 * rareReturn_splitGreatestLeg z / Real.sqrt (rareReturn_splitLeastLeg z))) * (2*A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (tensorSplitRadialFactor_le z h₀ h₁ h₂) (abs_nonneg _)) (by positivity)
    _ = _ := by ring

end QG.Scalar.Fields
