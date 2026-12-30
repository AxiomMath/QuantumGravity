import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexChart
import QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScalarBlock
import QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScreen

/-! Literal signed one-to-two vertices on independent momenta. -/

noncomputable section

open Set
open scoped Topology ContDiff InnerProductSpace Matrix.Norms.Elementwise

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.TensorTests

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 1024

open private wickVertexInput wickVertexWeight wickVertexScreen
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexChart
open private signedMomentumJet tensorSplitSigns tensorSplitJet tensorSplitNormalization
  tensorSplitMomenta tensorSplitLeg tensorSplitJetValue tensorSplitRadialFactor
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorSymbol
open private legJet phaseDirection from QG.Boson.Symbol.PlaneJet
open private plane tensorCoeff kronecker momentumSquare plane_symm
  from QG.Boson.TensorTests.Screen
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private splittingSum from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScalarBlock
open private project_apply from QG.Scalar.Fields.Returns.Laws.RareSymbol

private def wickVertexSignedPosition (a : WickVertexData) (j : Fin 3) : Space3 :=
  if j = 2 then (a j).1 else -(a j).1

private def wickVertexTensorLeg (a : WickVertexData) (j : Fin 3) (v : Fibre) : CubicJet :=
  let S := (wickVertexPerimeter a : ℂ)
  let k := wickVertexSignedPosition a j
  let B := tensorEntries v
  (B, (fun d => (phaseDirection k d / S) • B),
    (fun e d => ((phaseDirection k e / S) * (phaseDirection k d / S)) • B),
    (Complex.I * ((a j).2.1 / wickVertexPerimeter a : ℝ) : ℂ) • B)

private def wickVertexTensorBare (c : Constants) (b : Spins 3) (a : WickVertexData) : ℂ :=
  let J := fun j => wickVertexTensorLeg a j (symbolUnit (b j))
  ((c.hbar * tensorSplitNormalization c * wickVertexPerimeter a ^ 2 : ℝ) : ℂ) *
    (tensorSplitJet (fun j => signedMomentumJet (tensorSplitSigns j) (J j)) +
      ((wickVertexGap a / wickVertexPerimeter a : ℝ) : ℂ) * tensorSplitJet J)

private def wickVertexTensorRow (c : Constants) (i j : Axis) (b₀ b₁ : Component)
    (a : WickVertexData) : ℂ :=
  ∑ α : Axis × Axis, ∑ β : Axis × Axis,
    wickVertexTensorBare c ![tt α.1 α.2, tt β.1 β.2, tt i j] a *
      ((a 0).2.2 (tt α.1 α.2) b₀ * (a 1).2.2 (tt β.1 β.2) b₁)

private def wickVertexScalarContraction (a : WickVertexData) (t s r : Fin 3) (i j : Axis) : ℂ :=
  ∑ b : Axis, ∑ d : Axis, (((a s).1 b * (a r).1 d : ℝ) : ℂ) *
    (a t).2.2 (tt i j) (tt b d)

private def wickVertexMixedNorm (c : Constants) : ℝ :=
  -c.kappa * Real.sqrt c.hbar / (2 ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ))

private def wickVertexScalarIncident (c : Constants) (i j : Axis) (a : WickVertexData) : ℂ :=
  ((c.hbar * wickVertexMixedNorm c : ℝ) : ℂ) * wickVertexScalarContraction a 0 1 2 i j *
    ((1 - wickVertexGap a / wickVertexPerimeter a : ℝ) : ℂ)

private def wickVertexTensorIncident (c : Constants) (i j : Axis) (a : WickVertexData) : ℂ :=
  ((c.hbar * wickVertexMixedNorm c / 2 : ℝ) : ℂ) * (-wickVertexScalarContraction a 2 0 1 i j) *
    ((1 + wickVertexGap a / wickVertexPerimeter a : ℝ) : ℂ)

/-- The ordered energy cubic numerator. A scalar incident leg uses the
tensor-first ordered row. Exchange of its daughter slots is supplied by
the Bose symmetrization, as for the registered rare-return vertex. -/
def wickVertexPhysicalNumerator (c : Constants) (b₀ b₁ b₂ : Component)
    (a : WickVertexData) : ℂ :=
  match b₀, b₁, b₂ with
  | .inl ij, .inr _, .inr _ => wickVertexScalarIncident c ij.1 ij.2 a
  | .inr _, .inr _, .inl ij => wickVertexTensorIncident c ij.1 ij.2 a
  | .inl _, .inl _, .inl ij => wickVertexTensorRow c ij.1 ij.2 b₀ b₁ a
  | _, _, _ => 0

def relativeEntry_wickShell_physicalVertex (c : Constants) (b₀ b₁ b₂ : Component) :
    WickVertexMomenta → ℂ :=
  relativeEntry_wickShell_vertex (wickVertexPhysicalNumerator c b₀ b₁ b₂)

private theorem wickVertexPerimeter_smooth : ContDiff ℝ ∞ wickVertexPerimeter := by
  unfold wickVertexPerimeter
  exact ContDiff.sum (fun j _ => by fun_prop)

private theorem wickVertexGap_smooth : ContDiff ℝ ∞ wickVertexGap := by
  unfold wickVertexGap
  fun_prop

private theorem wickVertexTensorLeg_smooth (j : Fin 3) (v : Fibre)
    (a : WickVertexData) (hS : 0 < wickVertexPerimeter a) :
    ContDiffAt ℝ ∞ (fun y => wickVertexTensorLeg y j v) a := by
  have hp : ContDiffAt ℝ ∞ wickVertexPerimeter a := wickVertexPerimeter_smooth.contDiffAt
  have hk : ContDiffAt ℝ ∞ (fun y => wickVertexSignedPosition y j) a := by
    unfold wickVertexSignedPosition
    split <;> fun_prop
  have hs (d : Axis) : ContDiffAt ℝ ∞
      (fun y : WickVertexData => phaseDirection (wickVertexSignedPosition y j) d /
        (wickVertexPerimeter y : ℂ)) a := by
    have hd : ContDiffAt ℝ ∞ (fun y : WickVertexData => wickVertexSignedPosition y j d) a :=
      ContDiffAt.comp (g := fun k : Space3 => k d) a (contDiffAt_piLp_apply 2) hk
    have hdc : ContDiffAt ℝ ∞
        (fun y : WickVertexData => (wickVertexSignedPosition y j d : ℂ)) a :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp a hd
    have hpc : ContDiffAt ℝ ∞ (fun y : WickVertexData => Complex.ofReal ((wickVertexPerimeter y)⁻¹)) a :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp a (hp.inv hS.ne')
    simp only [phaseDirection, div_eq_mul_inv, ← Complex.ofReal_inv]
    exact ((contDiffAt_const (c := Complex.I)).mul hdc).mul hpc
  have hMomentum : ContDiffAt ℝ ∞ (fun y : WickVertexData =>
      (Complex.I * ((y j).2.1 / wickVertexPerimeter y : ℝ) : ℂ)) a := by
    have ha : ContDiffAt ℝ ∞ (fun y : WickVertexData => (y j).2.1) a := by fun_prop
    exact contDiffAt_const.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp a (ha.div hp hS.ne'))
  exact contDiffAt_const.prodMk
    ((contDiffAt_pi.mpr fun d => (hs d).smul contDiffAt_const).prodMk
      ((contDiffAt_pi.mpr fun e => contDiffAt_pi.mpr fun d =>
        ((hs e).mul (hs d)).smul contDiffAt_const).prodMk
          (hMomentum.smul contDiffAt_const)))

private theorem wickVertexTensorBare_smooth (c : Constants) (b : Spins 3)
    (a : WickVertexData) (hS : 0 < wickVertexPerimeter a) :
    ContDiffAt ℝ ∞ (wickVertexTensorBare c b) a := by
  let J := fun (y : WickVertexData) j => wickVertexTensorLeg y j (symbolUnit (b j))
  have hJ (j : Fin 3) : ContDiffAt ℝ ∞ (fun y => J y j) a := wickVertexTensorLeg_smooth j _ a hS
  have hSigned (j : Fin 3) : ContDiffAt ℝ ∞ (fun y => signedMomentumJet (tensorSplitSigns j) (J y j)) a := by
    let η := tensorSplitSigns j
    change ContDiffAt ℝ ∞ (fun y => signedMomentumJet η (J y j)) a
    unfold signedMomentumJet
    exact (hJ j).fst.prodMk ((hJ j).snd.fst.prodMk
      ((hJ j).snd.snd.fst.prodMk ((hJ j).snd.snd.snd.const_smul η)))
  have hT : ContDiff ℝ ∞ (fun x : Fin 3 → CubicJet => tensorSplitJet x) :=
    (tensorSplitJet.contDiff (n := ∞)).restrict_scalars ℝ
  have hFirst := hT.contDiffAt.comp a (contDiffAt_pi.mpr hSigned)
  have hSecond := hT.contDiffAt.comp a (contDiffAt_pi.mpr hJ)
  have hp := wickVertexPerimeter_smooth.contDiffAt (x := a)
  have hg := wickVertexGap_smooth.contDiffAt (x := a)
  have hRatio := Complex.ofRealCLM.contDiff.contDiffAt.comp a (hg.div hp hS.ne')
  have hWeight : ContDiffAt ℝ ∞ (fun y : WickVertexData =>
      ((c.hbar * tensorSplitNormalization c * wickVertexPerimeter y ^ 2 : ℝ) : ℂ)) a :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp a (contDiffAt_const.mul (hp.pow 2))
  exact hWeight.mul (hFirst.add (hRatio.mul hSecond))

private theorem wickVertexTensorRow_smooth (c : Constants) (i j : Axis) (b₀ b₁ : Component)
    (a : WickVertexData) (hS : 0 < wickVertexPerimeter a) :
    ContDiffAt ℝ ∞ (wickVertexTensorRow c i j b₀ b₁) a := by
  unfold wickVertexTensorRow
  refine ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ => ?_
  exact (wickVertexTensorBare_smooth c _ a hS).mul (by fun_prop)

private theorem wickVertexScalarContraction_smooth (t s r : Fin 3) (i j : Axis) :
    ContDiff ℝ ∞ (fun a => wickVertexScalarContraction a t s r i j) := by
  unfold wickVertexScalarContraction
  refine ContDiff.sum (fun b _ => ContDiff.sum fun d _ => ?_)
  have h : ContDiff ℝ ∞ (fun a : WickVertexData => (a s).1 b * (a r).1 d) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h).mul (by fun_prop)

theorem wickVertexPhysicalNumerator_smooth (c : Constants) (b₀ b₁ b₂ : Component)
    (a : WickVertexData) (hS : 0 < wickVertexPerimeter a) :
    ContDiffAt ℝ ∞ (wickVertexPhysicalNumerator c b₀ b₁ b₂) a := by
  have hp := wickVertexPerimeter_smooth.contDiffAt (x := a)
  have hg := wickVertexGap_smooth.contDiffAt (x := a)
  have hRatio := hg.div hp hS.ne'
  have hMinus : ContDiffAt ℝ ∞ (fun y => ((1 - wickVertexGap y / wickVertexPerimeter y : ℝ) : ℂ)) a :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp a (contDiffAt_const.sub hRatio)
  have hPlus : ContDiffAt ℝ ∞ (fun y => ((1 + wickVertexGap y / wickVertexPerimeter y : ℝ) : ℂ)) a :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp a (contDiffAt_const.add hRatio)
  rcases b₀ with b₀ | u₀ <;> rcases b₁ with b₁ | u₁ <;> rcases b₂ with b₂ | u₂
  · exact wickVertexTensorRow_smooth c b₂.1 b₂.2 (.inl b₀) (.inl b₁) a hS
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact (contDiffAt_const.mul (wickVertexScalarContraction_smooth 0 1 2 b₀.1 b₀.2).contDiffAt).mul hMinus
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact (contDiffAt_const.mul (wickVertexScalarContraction_smooth 2 0 1 b₂.1 b₂.2).neg.contDiffAt).mul hPlus
  · exact contDiffAt_const

/-- Uniform in the three fixed Cartesian spins and on the prescribed
positive active unit annuli, the literal mixed and pure vertex rows
have a polynomial all-fixed-order Cartesian derivative majorant. -/
theorem relativeEntry_wickShell_physicalVertexJet_bound (c : Constants)
    (b₀ b₁ b₂ : Component) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ℓ : ℝ}, 1 ≤ ℓ → ∀ q, WickShellActive ℓ q →
      ContDiffAt ℝ ∞ (relativeEntry_wickShell_physicalVertex c b₀ b₁ b₂) q ∧
      ∀ i ≤ N, ‖iteratedFDeriv ℝ i (relativeEntry_wickShell_physicalVertex c b₀ b₁ b₂) q‖ ≤
        C * ℓ^(N+2) :=
  relativeEntry_wickShell_vertexJet_bound (wickVertexPhysicalNumerator_smooth c b₀ b₁ b₂) N

private theorem wickVertexRankOne_screenProject (k x : Space3) (hk : k ≠ 0)
    (i j : Axis) :
    (∑ b : Axis, ∑ d : Axis, ((x b * x d : ℝ) : ℂ) *
      screenCoordinate (tt i j) k (tt b d)) =
      ((TTproject k (Matrix.of fun b d => x b * x d) i j : ℝ) : ℂ) := by
  let P := Project k
  let X := transverse k x
  have hP (i b : Axis) : plane k i b = P i b := by
    unfold P plane Project
    rw [show momentumSquare k = ‖k‖ ^ 2 from (EuclideanSpace.real_norm_sq_eq k).symm]
    change kronecker i b - k b * (k i / ‖k‖ ^ 2) = kr i b - k i * k b / ‖k‖ ^ 2
    have he : kronecker i b = kr i b := rfl
    rw [he]
    ring
  have hScreen (b d : Axis) : screenCoordinate (tt i j) k (tt b d) =
      (((P i b * P j d + P j b * P i d - P i j * P b d) / 2 : ℝ) : ℂ) := by
    simp only [tt, screenCoordinate, hk, ite_false, tensorCoeff, hP]
  have hX (l : Axis) : ∑ b, x b * P l b = X l := by
    simpa only [mul_comm, X, P] using project_apply k x l
  have hProd (l m : Axis) :
      ∑ b : Axis, ∑ d : Axis, x b * x d * (P l b * P m d) = X l * X m := by
    calc
      _ = ∑ b : Axis, ∑ d : Axis, (x b * P l b) * (x d * P m d) := by
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
      _ = _ := by simp_rw [← Finset.mul_sum, hX, ← Finset.sum_mul, hX]
  have hTrace : ∑ b : Axis, ∑ d : Axis, x b * x d * P b d = ‖X‖^2 := by
    calc
      _ = ∑ b : Axis, x b * X b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [mul_assoc, ← Finset.mul_sum, hX]
      _ = _ := by
        rw [← real_inner_sum]
        have he : x = X + (⟪k, x⟫_ℝ / ‖k‖ ^ 2) • k := by
          dsimp [X, transverse]
          abel
        conv_lhs => rw [he]
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        rw [show ⟪k, X⟫_ℝ = 0 from inner_transverse k x hk, mul_zero, add_zero]
  simp_rw [hScreen, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  apply congrArg Complex.ofReal
  rw [project_rank_one k x hk]
  change _ = X i * X j - ‖X‖ ^ 2 / 2 * P i j
  have hTerm (b d : Axis) :
      x b * x d * (P i b * P j d + P j b * P i d - P i j * P b d) =
      x b * x d * (P i b * P j d) + x b * x d * (P j b * P i d) -
        (x b * x d * P b d) * P i j := by ring
  calc
    _ = (∑ b : Axis, ∑ d : Axis,
        x b * x d * (P i b * P j d + P j b * P i d - P i j * P b d)) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun d _ => by ring
    _ = _ := by
      simp_rw [hTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hProd, hTrace]
      ring

private theorem wickVertexContract_axis_left (k y : Space3) (i j : Axis) :
    ∑ b : Axis, ∑ d : Axis, ((k b * y d : ℝ) : ℂ) *
      screenCoordinate (tt i j) k (tt b d) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d _ => ?_
  simp only [Complex.ofReal_mul]
  have h := (screenCoordinate_screen (tt i j) k).2.2 d
  have hFactor : (∑ b : Axis, (k b : ℂ) * (y d : ℂ) *
        screenCoordinate (tt i j) k (tt b d)) =
      (y d : ℂ) * ∑ b : Axis, (k b : ℂ) * screenCoordinate (tt i j) k (tt b d) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hFactor, h, mul_zero]

private theorem wickVertexContract_axis_right (k x : Space3) (i j : Axis) :
    ∑ b : Axis, ∑ d : Axis, ((x b * k d : ℝ) : ℂ) *
      screenCoordinate (tt i j) k (tt b d) = 0 := by
  rw [Finset.sum_comm]
  simp_rw [mul_comm (x _) (k _), (screenCoordinate_screen (tt i j) k).1]
  exact wickVertexContract_axis_left k x i j

private theorem wickVertexContract_scalar_out (k x : Space3) (i j : Axis) (hk : k ≠ 0) :
    (∑ b : Axis, ∑ d : Axis, ((x b * (k+x) d : ℝ) : ℂ) *
      screenCoordinate (tt i j) k (tt b d)) =
        ((TTproject k (Matrix.of fun b d => (k+x) b * (k+x) d) i j : ℝ) : ℂ) := by
  rw [← wickVertexRankOne_screenProject k (k+x) hk]
  simp only [PiLp.add_apply, add_mul, Complex.ofReal_add, Finset.sum_add_distrib]
  have h := wickVertexContract_axis_left k (k+x) i j
  simp only [PiLp.add_apply, mul_add, Complex.ofReal_add, add_mul,
    Finset.sum_add_distrib] at h ⊢
  rw [← add_assoc, h, zero_add]

private theorem wickVertexContract_tensor_out (x y : Space3) (i j : Axis) (hk : x+y ≠ 0) :
    -(∑ b : Axis, ∑ d : Axis, ((x b * y d : ℝ) : ℂ) *
      screenCoordinate (tt i j) (x+y) (tt b d)) =
        ((TTproject (x+y) (Matrix.of fun b d => x b * x d) i j : ℝ) : ℂ) := by
  rw [← wickVertexRankOne_screenProject (x+y) x hk]
  have h := wickVertexContract_axis_right (x+y) x i j
  simp only [PiLp.add_apply, mul_add, Complex.ofReal_add, add_mul, Finset.sum_add_distrib] at h
  linear_combination -h

/-- Restriction to the physical splitting plane with the two daughters first. -/
def wickVertexPlane (z : Space3 × Space3) : WickVertexMomenta :=
  (z.1, z.2, z.1 + z.2)

private theorem wickVertexPlane_momenta_perimeter (z : Space3 × Space3) :
    momentumRadius (tensorSplitMomenta z) = ‖z.1‖ + ‖z.2‖ + ‖z.1+z.2‖ := by
  rw [momentumRadius, Fin.sum_univ_three]
  change ‖-z.1‖ + ‖-z.2‖ + ‖z.1+z.2‖ = _
  simp only [norm_neg]

private theorem wickVertexPlane_perimeter (z : Space3 × Space3) :
    wickVertexPerimeter (wickVertexInput (wickVertexPlane z)) =
      momentumRadius (tensorSplitMomenta z) := by
  simp [wickVertexPerimeter, wickVertexInput, wickVertexPlane, wickVertexMomenta,
    momentumRadius, tensorSplitMomenta, Fin.sum_univ_three]

private theorem wickVertexPlane_gap (z : Space3 × Space3) :
    wickVertexGap (wickVertexInput (wickVertexPlane z)) = rareSplitGap z := rfl

private theorem wickVertexPlane_amp (z : Space3 × Space3) :
    (∏ j, wickVertexWeight (wickVertexMomenta (wickVertexPlane z) j)) =
      (Real.sqrt (‖z.1‖ * ‖z.2‖ * ‖z.1+z.2‖))⁻¹ := by
  rw [Fin.prod_univ_three]
  change ‖z.1‖ ^ (-(1/2) : ℝ) * ‖z.2‖ ^ (-(1/2) : ℝ) *
    ‖z.1+z.2‖ ^ (-(1/2) : ℝ) = _
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
  simp only [← Real.sqrt_eq_rpow]
  rw [Real.sqrt_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)), Real.sqrt_mul (norm_nonneg _),
    mul_inv_rev, mul_inv_rev]
  ring

private theorem wickVertexPlane_tensorLeg (z : Space3 × Space3) (j : Fin 3) (b : Spins 3) :
    wickVertexTensorLeg (wickVertexInput (wickVertexPlane z)) j (symbolUnit (b j)) =
      tensorSplitLeg (tensorSplitMomenta z) b j := by
  have hK : wickVertexSignedPosition (wickVertexInput (wickVertexPlane z)) j =
      tensorSplitMomenta z j := by
    fin_cases j <;> rfl
  have hNorm : ((wickVertexInput (wickVertexPlane z)) j).2.1 = ‖tensorSplitMomenta z j‖ := by
    fin_cases j <;> simp [wickVertexInput, wickVertexMomenta, wickVertexPlane, tensorSplitMomenta]
  simp only [wickVertexTensorLeg, hK, hNorm, wickVertexPlane_perimeter,
    tensorSplitLeg, normalizedLeg_apply, legJet, Complex.ofReal_div]

private theorem wickVertexPlane_tensorBare (c : Constants) (z : Space3 × Space3) (b : Spins 3) :
      ((∏ j, wickVertexWeight (wickVertexMomenta (wickVertexPlane z) j)) : ℝ) •
          wickVertexTensorBare c b (wickVertexInput (wickVertexPlane z)) =
        (c.hbar : ℂ) * rareReturn_tensorTensorVertex c b z := by
  rw [wickVertexPlane_amp]
  simp_rw [wickVertexTensorBare, wickVertexPlane_perimeter, wickVertexPlane_gap,
    wickVertexPlane_tensorLeg]
  simp only [rareReturn_tensorTensorVertex, tensorSplitRadialFactor, tensorSplitJetValue,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv]
  ring

/-- The screened tensor row agrees on the plane with the existing
two-daughter Cartesian symbol in energy units. -/
theorem relativeEntry_wickShell_physicalTensor_plane (c : Constants) (z : Space3 × Space3)
    (i j u v s t : Axis) :
    relativeEntry_wickShell_physicalVertex c (tt u v) (tt s t) (tt i j) (wickVertexPlane z) =
      (c.hbar : ℂ) * rareReturn_tensorTensorScreened c i j (tt u v) (tt s t) z := by
  simp only [relativeEntry_wickShell_physicalVertex, relativeEntry_wickShell_vertex,
    wickVertexPhysicalNumerator, tt, wickVertexTensorRow, rareReturn_tensorTensorScreened,
    Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  have hScale (A : ℝ) (u v : ℂ) : A • (u * v) = (A • u) * v := by
    simp only [Complex.real_smul]
    ring
  rw [hScale, wickVertexPlane_tensorBare, mul_assoc]
  rfl

/-- The tensor-first scalar incident coefficient agrees with the ordered gap vertex in
energy units. -/
theorem relativeEntry_wickShell_physicalScalarIncident_plane (c : Constants) (z : Space3 × Space3)
    (i j : Axis) (hz : z.1 ≠ 0) :
    relativeEntry_wickShell_physicalVertex c (tt i j) sc sc (wickVertexPlane z) =
      rareReturn_scalarSplitVertex c z i j := by
  have hTT := wickVertexContract_scalar_out z.1 z.2 i j hz
  have hRank : wickVertexScalarContraction (wickVertexInput (wickVertexPlane z)) 0 1 2 i j =
      ((TTproject z.1 (Matrix.of fun b d => (z.1+z.2) b * (z.1+z.2) d) i j : ℝ) : ℂ) := hTT
  rw [show relativeEntry_wickShell_physicalVertex c (tt i j) sc sc (wickVertexPlane z) =
    (∏ j, wickVertexWeight (wickVertexMomenta (wickVertexPlane z) j)) •
      wickVertexScalarIncident c i j (wickVertexInput (wickVertexPlane z)) by rfl]
  rw [wickVertexPlane_amp]
  simp only [wickVertexScalarIncident, hRank, wickVertexPlane_perimeter, wickVertexPlane_gap,
    rareReturn_scalarSplitVertex, rarePairPrefactor, wickVertexMixedNorm, rareSplitGap,
    wickVertexPlane_momenta_perimeter, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_one]
  ring

/-- The tensor incident coefficient agrees with the checked two-scalar
row in energy units. -/
theorem relativeEntry_wickShell_physicalTensorIncident_plane (c : Constants) (z : Space3 × Space3)
    (i j : Axis) (hz : z.1 + z.2 ≠ 0) :
    relativeEntry_wickShell_physicalVertex c sc sc (tt i j) (wickVertexPlane z) =
      (c.hbar : ℂ) * rareReturn_tensorScalarVertex c i j z := by
  have hTT := wickVertexContract_tensor_out z.1 z.2 i j hz
  have hRank : -wickVertexScalarContraction (wickVertexInput (wickVertexPlane z)) 2 0 1 i j =
      ((TTproject (z.1+z.2) (Matrix.of fun b d => z.1 b * z.1 d) i j : ℝ) : ℂ) := hTT
  rw [show relativeEntry_wickShell_physicalVertex c sc sc (tt i j) (wickVertexPlane z) =
    (∏ j, wickVertexWeight (wickVertexMomenta (wickVertexPlane z) j)) •
      wickVertexTensorIncident c i j (wickVertexInput (wickVertexPlane z)) by rfl]
  rw [wickVertexPlane_amp, rareReturn_tensorScalarVertex_energy, rareReturn_tensorSplitPrefactor_formula]
  simp only [wickVertexTensorIncident, hRank, wickVertexPlane_perimeter, wickVertexPlane_gap,
    wickVertexMixedNorm, rareSplitGap, wickVertexPlane_momenta_perimeter, splittingSum, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_inv, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

end QG.Scalar.Fields
