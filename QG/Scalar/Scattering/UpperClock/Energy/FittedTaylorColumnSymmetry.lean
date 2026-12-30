import QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorColumnSymmetryAmplitude

/-! Physical covariance of the full localized Taylor coefficient, followed
by the exact reindexing and matrix law for its two signed tails. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Canonical
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
namespace FittedTaylorWickSymmetry

open QG.Scalar.Binding FittedCartesianSymmetry FittedGramSymmetry BH.RegularFlow CellRegion CellFrame
open BindingSourceRotation (spinEntry spinWeight)
open BindingInternalRotation (spatial)
open private spinEntry_inv spinWeight_mul spinWeight_one from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private trialStageTheta_prime_support from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageTaylor

private theorem spinEntry_real (Q : Space3 ≃ₗᵢ[ℝ] Space3) (a b : Component) :
    ((spinEntry Q a b).re : ℂ) = spinEntry Q a b := by
  rcases a with a | ⟨⟩ <;> rcases b with b | ⟨⟩ <;>
    simp [spinEntry, ← Complex.ofReal_mul]

private theorem scalarSign_real (a : Component) : ((scalarSign a).re : ℂ) = scalarSign a := by
  by_cases h : a = sc <;> simp [scalarSign, h]

private theorem spinWeight_rows (G : VacancySO3) {n : ℕ} (a b : Spins n) :
    (∑ d, spinWeight (spatial G) a d * spinWeight (spatial G) b d) =
      if a = b then 1 else 0 := by
  have hInv (d : Spins n) : spinWeight (spatial G⁻¹) d b = spinWeight (spatial G) b d := by
    simp only [spinWeight, spinEntry_inv]
    apply Finset.prod_congr rfl
    intro j _
    rw [← spinEntry_real (spatial G) (b j) (d j), Complex.conj_ofReal]
  simp_rw [← hInv, ← spinWeight_mul, mul_inv_cancel, spinWeight_one]

section FullCoefficient

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
    {R : ℝ} (hSupp : Function.support θ' ⊆ Metric.closedBall (0 : Space3) R)
    {n : ℕ} (A : TrialTaylorForm n) (hA : FormLaws R A) (c : Constants)

local notation "Y" => columnAmplitude g θ θ' c
local notation "T" => trialTaylorColumn hg hθm hθ'm hθ hθ' hS c
local notation "C" => trialLocalizedTaylorCoeff hg hθm hθ'm hθ hθ' hS A c

include hSupp hA in
private theorem fullCoeff_rotate (hgQ : Radial g) (hθQ : Radial θ) (hθ'Q : Radial θ')
    (G : VacancySO3) (d : Spins n) (k : Shell n) :
    (∑ e, spinWeight (spatial G) e d * C e (ShellMotion (spatial G) n k)) = C d k := by
  let Q := spatial G
  let y (j : Fin n) := Y (d j) (k j)
  have hX (j : Fin n) : X 2 (y j) := columnAmplitude_X hg hθm hθ'm hθ hθ' c hSupp 2 (d j) (k j)
  have hOut (j : Fin n) : ∀ᵐ p ∂(volume : Measure Space3),
      p ∉ Metric.closedBall (0 : Space3) R → y j p = 0 :=
    Eventually.of_forall fun _ hp => columnAmplitude_support c hSupp (d j) (k j) hp
  have h := hA.rotation y hX hOut G
  have hImage : (fun j => coordinates 0 (transformAmp (physicalRotationLorentz G) (y j))) =
      fun j => ∑ b, (spinEntry Q b (d j)).re • T b (Q (k j)) := by
    funext j
    change coordinates 0 (transformAmp (physicalRotationLorentz G) (Y (d j) (k j))) = _
    rw [coordinates_columnAmplitude_rotate hg hθm hθ'm hθ hθ' hS c hgQ hθQ hθ'Q]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← algebraMap_smul ℂ]
    exact congrArg (· • T b (Q (k j))) (spinEntry_real Q b (d j)).symm
  have hOrig : (fun j => coordinates 0 (y j)) = fun j => T (d j) (k j) :=
    funext fun j => coordinates_columnAmplitude hg hθm hθ'm hθ hθ' hS c (d j) (k j)
  rw [hImage, hOrig] at h
  change A.toMultilinearMap (fun j => ∑ b, (spinEntry Q b (d j)).re • T b (Q (k j))) = C d k at h
  rw [multilinear_sum_expansion] at h
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) h
  change spinWeight Q e d * C e (ShellMotion Q n k) =
    (∏ j, (spinEntry Q (e j) (d j)).re) • A (fun j => T (e j) (Q (k j)))
  rw [← Complex.coe_smul, smul_eq_mul, Complex.ofReal_prod]
  simp only [spinEntry_real, spinWeight, trialLocalizedTaylorCoeff]
  rfl

include hSupp hA in
private theorem fullCoeff_sign (d : Spins n) (k : Shell n) :
    RowSign.weight d * C d k = C d k := by
  let y (j : Fin n) := Y (d j) (k j)
  have hX (j : Fin n) : X 2 (y j) := columnAmplitude_X hg hθm hθ'm hθ hθ' c hSupp 2 (d j) (k j)
  have hOut (j : Fin n) : ∀ᵐ p ∂(volume : Measure Space3),
      p ∉ Metric.closedBall (0 : Space3) R → y j p = 0 :=
    Eventually.of_forall fun _ hp => columnAmplitude_support c hSupp (d j) (k j) hp
  have h := hA.sign y hX hOut
  have hImage : (fun j => coordinates 0 (signAmp (y j))) =
      fun j => (scalarSign (d j)).re • T (d j) (k j) := by
    funext j
    change coordinates 0 (signAmp (Y (d j) (k j))) = _
    rw [coordinates_columnAmplitude_sign hg hθm hθ'm hθ hθ' hS c, ← algebraMap_smul ℂ]
    exact congrArg (· • T (d j) (k j)) (scalarSign_real (d j)).symm
  have hOrig : (fun j => coordinates 0 (y j)) = fun j => T (d j) (k j) :=
    funext fun j => coordinates_columnAmplitude hg hθm hθ'm hθ hθ' hS c (d j) (k j)
  rw [hImage, hOrig] at h
  change A.toMultilinearMap (fun j => (scalarSign (d j)).re • T (d j) (k j)) = C d k at h
  rw [A.toMultilinearMap.map_smul_univ, ← Complex.coe_smul, smul_eq_mul, Complex.ofReal_prod] at h
  simp only [scalarSign_real] at h
  have hSign : (∏ j, scalarSign (d j)) = RowSign.weight d :=
    Finset.prod_congr rfl fun j _ => by by_cases he : d j = sc <;> simp [scalarSign, he]
  rw [hSign] at h
  exact h

include hSupp hA in
private theorem fullCoeff_mate (hθQ : Radial θ) (hθ'Q : Radial θ') (d : Spins n) (k : Shell n) :
    C d (-k) = conj (C d k) := by
  let y (j : Fin n) := Y (d j) (k j)
  have hX (j : Fin n) : X 2 (y j) := columnAmplitude_X hg hθm hθ'm hθ hθ' c hSupp 2 (d j) (k j)
  have hOut (j : Fin n) : ∀ᵐ p ∂(volume : Measure Space3),
      p ∉ Metric.closedBall (0 : Space3) R → y j p = 0 :=
    Eventually.of_forall fun _ hp => columnAmplitude_support c hSupp (d j) (k j) hp
  have hImage : (fun j => coordinates 0 (realMate (y j))) = fun j => T (d j) ((-k) j) :=
    funext fun j => coordinates_columnAmplitude_mate hg hθm hθ'm hθ hθ' hS c hθQ hθ'Q (d j) (k j)
  have hOrig : (fun j => coordinates 0 (y j)) = fun j => T (d j) (k j) :=
    funext fun j => coordinates_columnAmplitude hg hθm hθ'm hθ hθ' hS c (d j) (k j)
  have h := hA.mate y hX hOut
  rwa [hImage, hOrig] at h

end FullCoefficient

section SignedTail

variable {n : ℕ} (ε : Fin n → Bool)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)

private def signedSpinEquiv : Spins o × Spins i ≃ Spins n where
  toFun z := signedTail ε z.1 z.2
  invFun d := (fun j => d (trialSignedSlots ε (Sum.inl j)), fun j => d (trialSignedSlots ε (Sum.inr j)))
  left_inv z := by
    apply Prod.ext <;> funext j <;> simp [signedTail]
  right_inv d := by
    funext j
    obtain ⟨s,rfl⟩ := (trialSignedSlots ε).surjective j
    cases s <;> simp [signedTail]

private theorem signedTail_map {α β : Type*} (f : α → β)
    (a : Fin o → α) (b : Fin i → α) :
    signedTail ε (f ∘ a) (f ∘ b) = f ∘ signedTail ε a b := by
  funext j
  unfold signedTail
  simp only [Function.comp_apply]
  cases (trialSignedSlots ε).symm j <;> rfl

private theorem signedTail_prod {α β M : Type*} [CommMonoid M] (f : α → β → M)
    (a : Fin o → α) (b : Fin i → α) (c : Fin o → β) (d : Fin i → β) :
    (∏ j, f (signedTail ε a b j) (signedTail ε c d j)) =
      (∏ j, f (a j) (c j)) * (∏ j, f (b j) (d j)) := by
  rw [← (trialSignedSlots ε).prod_comp (fun j => f (signedTail ε a b j) (signedTail ε c d j)),
    Fintype.prod_sum_type]
  simp [signedTail]

private theorem signedTail_spinWeight (Q : Space3 ≃ₗᵢ[ℝ] Space3)
    (a c : Spins o) (b d : Spins i) :
    spinWeight Q (signedTail ε a b) (signedTail ε c d) = spinWeight Q a c * spinWeight Q b d :=
  signedTail_prod ε (spinEntry Q) a b c d

private theorem signedTail_signWeight (a : Spins o) (b : Spins i) :
    RowSign.weight (signedTail ε a b) = RowSign.weight a * RowSign.weight b :=
  signedTail_prod ε (fun (a : Component) (_ : Component) => if a = sc then (-1 : ℂ) else 1) a b a b

private theorem signWeight_sq {n : ℕ} (a : Spins n) : RowSign.weight a * RowSign.weight a = 1 := by
  unfold RowSign.weight
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => by by_cases h : a j = sc <;> simp [h]

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
    {R : ℝ} (hSupp : Function.support θ' ⊆ Metric.closedBall (0 : Space3) R)
    (A : TrialTaylorForm n) (hA : FormLaws R A) (c : Constants)

local notation "K" => tailKernel hg hθm hθ'm hθ hθ' hS ε A c
local notation "C" => trialLocalizedTaylorCoeff hg hθm hθ'm hθ hθ' hS A c

include hSupp hA in
set_option maxHeartbeats 1500000 in
private theorem tail_rotation (hgQ : Radial g) (hθQ : Radial θ) (hθ'Q : Radial θ')
    (G : VacancySO3) (k : Shell o) (l : Shell i) (a : Spins o) (b : Spins i) :
    (∑ d, K a d (ShellMotion (spatial G) o k) (ShellMotion (spatial G) i l) *
      spinWeight (spatial G) d b) = ∑ d, spinWeight (spatial G) a d * K d b k l := by
  let Q := spatial G
  let D (e : Spins o) := ∑ d, K e d (ShellMotion Q o k) (ShellMotion Q i l) * spinWeight Q d b
  have hRotate (d : Spins o) : K d b k l = ∑ e, spinWeight Q e d * D e := by
    have h := fullCoeff_rotate hg hθm hθ'm hθ hθ' hS hSupp A hA c hgQ hθQ hθ'Q G
      (signedTail ε d b) (signedTail ε k l)
    rw [← (signedSpinEquiv ε).sum_comp (fun e => spinWeight Q e (signedTail ε d b) *
      C e (ShellMotion Q n (signedTail ε k l))), Fintype.sum_prod_type] at h
    have hMap : ShellMotion Q n (signedTail ε k l) =
        signedTail ε (ShellMotion Q o k) (ShellMotion Q i l) := (signedTail_map ε Q k l).symm
    change (∑ u : Spins o, ∑ v : Spins i,
      spinWeight Q (signedTail ε u v) (signedTail ε d b) *
        C (signedTail ε u v) (ShellMotion Q n (signedTail ε k l))) = K d b k l at h
    simp only [hMap, signedTail_spinWeight ε] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro e _
    dsimp only [D]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by change _ * K e t _ _ = _; ring
  change D a = ∑ d, spinWeight Q a d * K d b k l
  simp_rw [hRotate, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hCollapse (e : Spins o) :
      (∑ d, spinWeight Q a d * (spinWeight Q e d * D e)) = if a = e then D e else 0 := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, spinWeight_rows G, ite_mul, one_mul, zero_mul]
  simp [hCollapse]

include hSupp hA in
/-- The simultaneous rotation of both signed tails acts by the outgoing
spin matrix and the transpose of the incoming spin matrix. -/
theorem tailKernel_rotate (hgQ : Radial g) (hθQ : Radial θ) (hθ'Q : Radial θ')
    (G : VacancySO3) (k : Shell o) (l : Shell i) (a : Spins o) (b : Spins i) :
    K a b (ShellMotion (spatial G) o k) (ShellMotion (spatial G) i l) =
      ∑ d, (∑ e, spinWeight (spatial G) a e * K e d k l) * spinWeight (spatial G) b d := by
  let Q := spatial G
  let K' (a : Spins o) (b : Spins i) := K a b (ShellMotion Q o k) (ShellMotion Q i l)
  change K' a b = ∑ d, (∑ e, spinWeight Q a e * K e d k l) * spinWeight Q b d
  have h (d : Spins i) : (∑ e, spinWeight Q a e * K e d k l) =
      ∑ e, K' a e * spinWeight Q e d :=
    (tail_rotation ε hg hθm hθ'm hθ hθ' hS hSupp A hA c hgQ hθQ hθ'Q G k l a d).symm
  simp_rw [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hCollapse (e : Spins i) :
      (∑ d, K' a e * spinWeight Q e d * spinWeight Q b d) = if e = b then K' a e else 0 := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, spinWeight_rows G, mul_ite, mul_one, mul_zero]
  simp [hCollapse]

include hSupp hA in
private theorem tail_sign (k : Shell o) (l : Shell i) (a : Spins o) (b : Spins i) :
    K a b k l * RowSign.weight b = RowSign.weight a * K a b k l := by
  have h := fullCoeff_sign hg hθm hθ'm hθ hθ' hS hSupp A hA c (signedTail ε a b) (signedTail ε k l)
  change RowSign.weight (signedTail ε a b) * K a b k l = K a b k l at h
  rw [signedTail_signWeight ε] at h
  calc
    K a b k l * RowSign.weight b = RowSign.weight a *
        ((RowSign.weight a * RowSign.weight b) * K a b k l) := by
      calc
        _ = (RowSign.weight a * RowSign.weight a) * (RowSign.weight b * K a b k l) := by
          rw [signWeight_sq, one_mul, mul_comm]
        _ = _ := by ring
    _ = _ := by rw [h]

include hSupp hA in
private theorem tail_mate (hθQ : Radial θ) (hθ'Q : Radial θ')
    (k : Shell o) (l : Shell i) (a : Spins o) (b : Spins i) :
    K a b (-k) (-l) = conj (K a b k l) := by
  have h := fullCoeff_mate hg hθm hθ'm hθ hθ' hS hSupp A hA c hθQ hθ'Q
    (signedTail ε a b) (signedTail ε k l)
  have hn : signedTail ε (-k) (-l) = -signedTail ε k l := signedTail_map ε Neg.neg k l
  exact (congrArg (C (signedTail ε a b)) hn).trans h

include hSupp hA in
/-- The three physical symmetries on compactly supported test amplitudes
give all signed-tail coefficient laws, with arbitrary degrees and split. -/
theorem tailLaws_of_formLaws (hgQ : Radial g) (hθQ : Radial θ) (hθ'Q : Radial θ') :
    TailLaws hg hθm hθ'm hθ hθ' hS ε A c :=
  ⟨tail_rotation ε hg hθm hθ'm hθ hθ' hS hSupp A hA c hgQ hθQ hθ'Q,
    tail_sign ε hg hθm hθ'm hθ hθ' hS hSupp A hA c,
    tail_mate ε hg hθm hθ'm hθ hθ' hS hSupp A hA c hθQ hθ'Q⟩

end SignedTail

/-- The literal stage position bump and both installed radial tapers meet
the column covariance hypotheses on the stage's original momentum ball. -/
theorem stageTailLaws_of_formLaws {c : Constants} (F : Profiles) (j : ℕ)
    {q : ℝ} (hq : 1 ≤ q) (L : ℝ) (ps : List TrialRealTaylorTerm)
    (h : ∀ p ∈ ps, ∀ t ∈ p.polarization, FormLaws (2 * bandScale j ^ 16 / c.length) t.2) :
    StageTailLaws (c := c) F j hq L ps := by
  intro p hp t ht
  apply tailLaws_of_formLaws (hA := h p hp t ht)
  · exact trialStageTheta_prime_support (c := c) j (trialPrimeThetaAtLowerEdge_support j hq)
  · intro Q k
    change trialPositionBump (L⁻¹ • Q k) = trialPositionBump (L⁻¹ • k)
    simp only [trialPositionBump, norm_smul, Q.norm_map]
  · intro Q k
    change trialThetaAtLowerEdge F j q (omega c 1 (Q k)) = trialThetaAtLowerEdge F j q (omega c 1 k)
    simp only [omega, Q.norm_map]
  · intro Q k
    change trialPrimeThetaAtLowerEdge j q (omega c 1 (Q k)) = trialPrimeThetaAtLowerEdge j q (omega c 1 k)
    simp only [omega, Q.norm_map]

end FittedTaylorWickSymmetry
end QG.Scalar.Scattering
