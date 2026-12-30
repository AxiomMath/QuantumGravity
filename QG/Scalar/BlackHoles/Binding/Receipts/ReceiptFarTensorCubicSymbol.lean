import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarTensorWickSymbol
import QG.Boson.WhiteSymbol.Scaling

/-! The tensor cubic in the retained two-leg momentum chart. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped Classical ComplexConjugate ContDiff FourierTransform Matrix.Norms.Elementwise SchwartzMap Topology

namespace QG.Scalar.Binding.ReceiptFarTensorCubicSymbol

open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Boson.TensorTests QG.Scalar.Fields
open ReceiptFarWickSymbol (Cartesian markedPlane markedPlane_pair nonzeroPlane AnnularCut annuli
  dyadicFactor dyadicFactor_smoothOn JetBound)
open ReceiptFarTensorWickSymbol (TensorIndex tensorAmplitude reflectedWave sum_cut_cartesian_kernel_operator)
open ReceiptFarSymbolSeries (cartesianPair)
open ReceiptFarKernelOperator (maskedKernel)
open ReceiptFarConvolution (WaveLp)
open private cubicKernel_eq_symbol shellSymbol tensorSymbol matterSymbol matterSymbol_apply radiusProduct
  symbolPrefactor tensorConstant polarizedJet from QG.Boson.Symbol
open private legJet phaseDirection from QG.Boson.Symbol.PlaneJet
open private legScale legScale_eq constantScale sqrt_mul_radius_div from QG.Boson.WhiteSymbol.Scaling
open private markedPlane_smooth norm_markedPlane_smooth isOpen_nonzeroPlane mem_cartesian_cube
  tensorLeg_pair scalarLeg_pair from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarWickSymbol
open private firstLeg_apply from QG.Boson.Removal.Spin
open private cutoff_weight_permute from QG.Scalar.Fields.Returns.Closing.RareReturnSupportedShear

private abbrev FibreTrilinear := ContinuousMultilinearMap ℂ (fun _ : Fin 3 => Fibre) ℂ

/-- The constant remaining after whitening the three legs. -/
def tensorNormalization (c : Constants) : ℂ := symbolPrefactor c * (constantScale c : ℂ)

private def radiusRatio (k : Shell 3) : ℝ := momentumRadius k / Real.sqrt (radiusProduct k)

/-- The whitened lab density with the three tensor fibres entered separately. -/
def labMap (c : Constants) (cut : ShearCut) (k : Shell 3) : FibreTrilinear :=
  (tensorNormalization c * (cut.weight k : ℂ) * (radiusRatio k : ℂ)) • tensorSymbol k

private theorem white_fibre (c : Constants) (f : Amp) (p : Space3) :
    white c.hbar f p = (Real.sqrt (c.hbar * ‖p‖ / 2) : ℂ) • f p := rfl

/-- On tensor amplitudes, the diagonal is the installed cut density, including its
actual lab weight and all three whitening factors. -/
theorem labMap_diagonal (c : Constants) (cut : ShearCut) (f : Amp)
    (hf : ∀ k, f k sc = 0) (p : Space3 × Space3) :
    cutDensity c cut (white c.hbar f) p =
      labMap c cut (planeTriple p) (fun j => f (planeTriple p j)) := by
  let k := planeTriple p
  change (cut.weight k : ℂ) * cubicKernel c (white c.hbar f) k = _
  by_cases hw : cut.weight k = 0
  · simp [labMap, hw, k]
  have hk := (weight_small cut k hw).2
  have hP : 0 < radiusProduct k := Finset.prod_pos fun j _ => norm_pos_iff.mpr (hk j)
  have hm : (matterSymbol k) (fun j => white c.hbar f (k j)) = 0 := by
    rw [matterSymbol_apply]
    simp [white, hf]
  rw [cubicKernel_eq_symbol c k (white c.hbar f) hk]
  simp only [shellSymbol, smul_apply, _root_.add_apply,
    smul_eq_mul, hm, add_zero]
  simp only [white_fibre, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  have hScale : (∏ j, (Real.sqrt (c.hbar * ‖k j‖ / 2) : ℂ)) = (legScale c k : ℂ) := by
    simp only [legScale, Complex.ofReal_prod]
  rw [hScale, legScale_eq]
  have hRatio := congrArg Complex.ofReal (sqrt_mul_radius_div (momentumRadius k) (radiusProduct k) hP)
  rw [Complex.ofReal_mul] at hRatio
  change _ = labMap c cut k _
  simp only [labMap, tensorNormalization, radiusRatio, smul_apply,
    smul_eq_mul, Complex.ofReal_mul]
  rw [show (∏ j, ‖k j‖) = radiusProduct k from rfl]
  calc
    _ = (symbolPrefactor c * (constantScale c : ℂ) * (cut.weight k : ℂ)) *
        ((Real.sqrt (radiusProduct k) : ℂ) * ((momentumRadius k / radiusProduct k : ℝ) : ℂ)) *
        tensorSymbol k (fun j => f (k j)) := by ring
    _ = _ := by rw [hRatio]

/-- The same pure tensor density is used for every simultaneous permutation of the
momenta and their tensor fibres. -/
theorem labMap_permute (c : Constants) (cut : ShearCut) (k : Shell 3) (u : Fin 3 → Fibre)
    (σ : Equiv.Perm (Fin 3)) : labMap c cut (k ∘ σ) (u ∘ σ) = labMap c cut k u := by
  have hR : momentumRadius (k ∘ σ) = momentumRadius k :=
    Equiv.sum_comp σ (fun j => ‖k j‖)
  have hP : radiusProduct (k ∘ σ) = radiusProduct k :=
    Equiv.prod_comp σ (fun j => ‖k j‖)
  simp only [labMap, radiusRatio, tensorSymbol, cutoff_weight_permute cut k σ, hR, hP,
    smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 2
  let z := fun j => normalizedLeg (momentumRadius k) (k j) (u j)
  change polarizedJet (z ∘ σ) = polarizedJet z
  calc
    _ = ∑ τ : Equiv.Perm (Fin 3), cubicJetDifferential ((z ∘ σ) ∘ τ) :=
      symmetrizedTrilinear_apply cubicJetDifferential (z ∘ σ)
    _ = ∑ τ : Equiv.Perm (Fin 3), cubicJetDifferential (z ∘ τ) :=
      Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin 3) => cubicJetDifferential (z ∘ τ))
    _ = _ := (symmetrizedTrilinear_apply cubicJetDifferential z).symm

private theorem momentumRadius_smul {r : ℝ} (hr : 0 < r) (k : Shell 3) :
    momentumRadius (fun j => r • k j) = r * momentumRadius k := by
  simp only [momentumRadius, norm_smul, Real.norm_of_nonneg hr.le, Finset.mul_sum]

private theorem radiusProduct_smul {r : ℝ} (hr : 0 < r) (k : Shell 3) :
    radiusProduct (fun j => r • k j) = r ^ 3 * radiusProduct k := by
  simp only [radiusProduct, norm_smul, Real.norm_of_nonneg hr.le, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem normalizedLeg_smul {r : ℝ} (hr : 0 < r) (R : ℝ) (p : Space3) (f : Fibre) :
    normalizedLeg (r * R) (r • p) f = normalizedLeg R p f := by
  have hratio (a : ℝ) : (↑(r * a) : ℂ) / ↑(r * R) = (a : ℂ) / R := by
    push_cast
    exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr.ne')
  have hp (d : Axis) : phaseDirection (r • p) d / (↑(r * R) : ℂ) =
      phaseDirection p d / (R : ℂ) := by
    simp only [phaseDirection, PiLp.smul_apply, smul_eq_mul]
    rw [mul_div_assoc, hratio, ← mul_div_assoc]
  have hn : (↑‖r • p‖ : ℂ) / ↑(r * R) = (↑‖p‖ : ℂ) / R := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hratio]
  simp only [normalizedLeg_apply, legJet, hp, hn]

private theorem tensorSymbol_smul {r : ℝ} (hr : 0 < r) (k : Shell 3) (u : Fin 3 → Fibre) :
    tensorSymbol (fun j => r • k j) u = tensorSymbol k u := by
  simp only [tensorSymbol, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, momentumRadius_smul hr, normalizedLeg_smul hr]

private theorem radiusRatio_smul {r : ℝ} (hr : 0 < r) (k : Shell 3) :
    radiusRatio (fun j => r • k j) = (Real.sqrt r)⁻¹ * radiusRatio k := by
  unfold radiusRatio
  rw [momentumRadius_smul hr, radiusProduct_smul hr,
    show r ^ 3 = r ^ 2 * r by ring, Real.sqrt_mul (mul_nonneg (sq_nonneg r) hr.le),
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  calc
    _ = (r * momentumRadius k) / (r * (Real.sqrt r * Real.sqrt (radiusProduct k))) := by ring
    _ = _ := by rw [mul_div_mul_left _ _ hr.ne', div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]; ring

private theorem dilation_factor {L : ℝ} (hL : 0 < L) :
    L ^ (-3/2 : ℝ) * (Real.sqrt L⁻¹)⁻¹ = L⁻¹ := by
  rw [Real.sqrt_inv, inv_inv, Real.sqrt_eq_rpow, ← Real.rpow_add hL,
    show (-3/2 : ℝ) + 1/2 = -1 by norm_num, Real.rpow_neg_one]

open private momentumSquare momentumSquare_ne plane tensorCoeff from QG.Boson.TensorTests.Screen

private theorem plane_smul {r : ℝ} (hr : 0 < r) {p : Space3} (hp : p ≠ 0) (a i : Axis) :
    plane (r • p) a i = plane p a i := by
  have hs : momentumSquare (r • p) = r ^ 2 * momentumSquare p := by
    unfold momentumSquare
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring
  unfold plane
  rw [hs]
  simp only [PiLp.smul_apply, smul_eq_mul]
  field_simp [hr.ne', momentumSquare_ne hp]

private theorem screenTensor_smul {r : ℝ} (hr : 0 < r) {p : Space3} (hp : p ≠ 0)
    (a : TensorIndex) :
    screenCoordinate (tt a.1 a.2) (r • p) = screenCoordinate (tt a.1 a.2) p := by
  funext b
  rcases b with ⟨i,j⟩ | b
  · simp only [tt, screenCoordinate, ite_eq_right (smul_ne_zero hr.ne' hp), ite_eq_right hp,
      tensorCoeff, plane_smul hr hp]
  · rfl

private def markedFibres (a b d : TensorIndex) (k : Shell 3) : Fin 3 → Fibre :=
  ![symbolUnit (tt a.1 a.2), screenCoordinate (tt b.1 b.2) (k 1),
    screenCoordinate (tt d.1 d.2) (k 2)]

/-- One Cartesian entry of the marked tensor, with both retained entries projected. -/
def markedLabCoefficient (c : Constants) (cut : ShearCut) (a b d : TensorIndex) (k : Shell 3) : ℂ :=
  labMap c cut k (markedFibres a b d k)

/-- Expanded ordered lab placement with the two retained screen coordinates. -/
theorem markedLabCoefficient_literal (c : Constants) (cut : ShearCut) (w : TensorIndex → Space3 → ℂ)
    (b d : TensorIndex) (k l : Space3) :
    labMap c cut ![-k-l,k,l]
      ![tensorAmplitude w (-k-l), screenCoordinate (tt b.1 b.2) k, screenCoordinate (tt d.1 d.2) l] =
      ∑ a : TensorIndex, firstLeg (tt a.1 a.2) (markedLabCoefficient c cut a b d) (tensorAmplitude w) (k,l) := by
  let u := screenCoordinate (tt b.1 b.2) k
  let v := screenCoordinate (tt d.1 d.2) l
  let m : Fin 3 → Fibre := ![0,u,v]
  let T := labMap c cut ![-k-l,k,l]
  have hsum : (∑ a : TensorIndex, w a (-k-l) • symbolUnit (tt a.1 a.2)) = tensorAmplitude w (-k-l) := by
    funext i
    rcases i with ⟨i,j⟩ | i
    · simp [tensorAmplitude, symbolUnit, tt, Finset.sum_apply, Pi.single_apply, mul_ite]
    · simp [tensorAmplitude, symbolUnit, tt, Finset.sum_apply]
  have hup (f : Fibre) : Function.update m 0 f = ![f,u,v] := by
    funext j
    fin_cases j <;> simp [m, Function.update]
  change T ![tensorAmplitude w (-k-l),u,v] = _
  rw [← hup, ← hsum]
  change T.toMultilinearMap (Function.update m 0 (∑ a : TensorIndex,
    w a (-k-l) • symbolUnit (tt a.1 a.2))) = _
  rw [T.toMultilinearMap.map_update_sum]
  apply Finset.sum_congr rfl
  intro a _
  change T (Function.update m 0 (w a (-k-l) • symbolUnit (tt a.1 a.2))) = _
  rw [T.map_update_smul, hup, firstLeg_apply]
  change w a (-k-l) * T ![symbolUnit (tt a.1 a.2),u,v] =
    T ![symbolUnit (tt a.1 a.2),u,v] * w a (-k-l)
  exact mul_comm _ _

/-- Shape with the lab weight, inverse length and marked wave stripped off. -/
def screenedFactor (a b d : TensorIndex) (x : Cartesian) : ℂ :=
  (radiusRatio (markedPlane x) : ℂ) * tensorSymbol (markedPlane x) (markedFibres a b d (markedPlane x))

/-- A single tensor-cubic entry in the comoving first-leg contraction. -/
def markedEntry (c : Constants) (cut : ShearCut) (L : ℝ) (a b d : TensorIndex) (w : Space3 → ℂ)
    (k l : Space3) : ℂ :=
  firstLeg (tt a.1 a.2) (rareReturn_dilatedShell L (markedLabCoefficient c cut a b d))
    (tensorAmplitude (fun _ => w)) (k,l)

/-- The sum over Cartesian entries of the same marked packet. -/
def markedContraction (c : Constants) (cut : ShearCut) (L : ℝ) (b d : TensorIndex)
    (w : TensorIndex → Space3 → ℂ) (k l : Space3) : ℂ :=
  ∑ a, markedEntry c cut L a b d (w a) k l

/-- All component contractions use the entries of one marked tensor packet. -/
theorem markedContraction_firstLeg (c : Constants) (cut : ShearCut) (L : ℝ) (b d : TensorIndex)
    (w : TensorIndex → Space3 → ℂ) (k l : Space3) :
    markedContraction c cut L b d w k l =
      ∑ a : TensorIndex, firstLeg (tt a.1 a.2)
        (rareReturn_dilatedShell L (markedLabCoefficient c cut a b d)) (tensorAmplitude w) (k,l) := by
  unfold markedContraction markedEntry
  apply Finset.sum_congr rfl
  intro a _
  simp only [firstLeg_apply]
  rfl

/-- The physical lab weight survives dilation and the remaining coefficient is exactly
of degree minus one half before the Jacobian factor is applied. -/
theorem markedEntry_factor (c : Constants) (cut : ShearCut) {L : ℝ} (hL : 0 < L)
    (a b d : TensorIndex) (w : Space3 → ℂ) (k l : Space3)
    (hk : k ≠ 0) (hl : l ≠ 0) :
    markedEntry c cut L a b d w k l =
      ((tensorNormalization c / (L : ℂ)) * w (-k-l)) *
        (screenedFactor a b d (cartesianPair k l) * dyadicFactor cut L (cartesianPair k l)) := by
  unfold markedEntry screenedFactor dyadicFactor
  rw [markedPlane_pair, firstLeg_apply]
  let p : Shell 3 := ![-k-l,k,l]
  let r : ℝ := L⁻¹
  have hr : 0 < r := inv_pos.mpr hL
  have hf : markedFibres a b d (fun j => r • p j) = markedFibres a b d p := by
    change ![symbolUnit (tt a.1 a.2), screenCoordinate (tt b.1 b.2) (r • k),
      screenCoordinate (tt d.1 d.2) (r • l)] = ![symbolUnit (tt a.1 a.2),
      screenCoordinate (tt b.1 b.2) k, screenCoordinate (tt d.1 d.2) l]
    rw [screenTensor_smul hr hk, screenTensor_smul hr hl]
  change (L ^ (-3/2 : ℝ) : ℝ) * markedLabCoefficient c cut a b d (fun j => r • p j) * w (-k-l) =
    ((tensorNormalization c / (L : ℂ)) * w (-k-l)) *
      (((radiusRatio p : ℝ) : ℂ) * tensorSymbol p (markedFibres a b d p) *
        (cut.weight (fun j => r • p j) : ℂ))
  simp only [markedLabCoefficient, labMap, smul_apply, smul_eq_mul, hf,
    tensorSymbol_smul hr, radiusRatio_smul hr, Complex.ofReal_mul]
  have hd := congrArg Complex.ofReal (dilation_factor hL)
  change (↑(L ^ (-3/2 : ℝ) * (Real.sqrt r)⁻¹) : ℂ) = (↑(L⁻¹) : ℂ) at hd
  push_cast at hd
  rw [div_eq_mul_inv (tensorNormalization c) (L : ℂ), ← hd, ← Complex.ofReal_inv]
  ring

/-- The conjugate momentum reflection of the same cubic placement. -/
theorem markedEntry_reflected (c : Constants) (cut : ShearCut) {L : ℝ} (hL : 0 < L)
    (a b d : TensorIndex) (w : TensorIndex → Space3 → ℂ) (k l : Space3)
    (hk : k ≠ 0) (hl : l ≠ 0) :
    markedEntry c cut L a b d (reflectedWave w a) k l =
      ((tensorNormalization c / (L : ℂ)) * conj (w a (k+l))) *
        (screenedFactor a b d (cartesianPair k l) * dyadicFactor cut L (cartesianPair k l)) := by
  rw [markedEntry_factor c cut hL _ _ _ _ _ _ hk hl, reflectedWave, show -(-k-l) = k+l by abel]

private theorem radius_smooth {x : Cartesian} (hx : x ∈ nonzeroPlane) :
    ContDiffAt ℝ ∞ (fun y => momentumRadius (markedPlane y)) x := by
  unfold momentumRadius
  exact ContDiffAt.sum fun j _ => norm_markedPlane_smooth hx j

private theorem radiusRatio_smooth {x : Cartesian} (hx : x ∈ nonzeroPlane) :
    ContDiffAt ℝ ∞ (fun y => radiusRatio (markedPlane y)) x := by
  have hp : 0 < radiusProduct (markedPlane x) :=
    Finset.prod_pos fun j _ => norm_pos_iff.mpr (hx j)
  have hprod : ContDiffAt ℝ ∞ (fun y => radiusProduct (markedPlane y)) x := by
    simp only [radiusProduct, Fin.prod_univ_three]
    exact ((norm_markedPlane_smooth hx 0).mul (norm_markedPlane_smooth hx 1)).mul
      (norm_markedPlane_smooth hx 2)
  exact (radius_smooth hx).div (hprod.sqrt hp.ne') (Real.sqrt_pos.mpr hp).ne'

private theorem normalizedLeg_smooth {x : Cartesian} (hx : x ∈ nonzeroPlane) (j : Fin 3)
    {u : Cartesian → Fibre} (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y => normalizedLeg (momentumRadius (markedPlane y)) (markedPlane y j) (u y)) x := by
  have hentry : ContDiffAt ℝ ∞ (fun y => tensorEntries (u y)) x := by
    change ContDiffAt ℝ ∞ (fun y => fun i l : Axis => u y (tt i l)) x
    exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun l => contDiffAt_pi.mp hu (tt i l)
  have hR : ContDiffAt ℝ ∞ (fun y => ((momentumRadius (markedPlane y))⁻¹ : ℝ)) x :=
    (radius_smooth hx).inv (momentumRadius_pos hx).ne'
  have hInv : ContDiffAt ℝ ∞ (fun y => (↑((momentumRadius (markedPlane y))⁻¹) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hR
  have hcoord (d : Axis) : ContDiffAt ℝ ∞ (fun y => (markedPlane y j d : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((EuclideanSpace.proj (𝕜 := ℝ) d).contDiff.contDiffAt.comp x (markedPlane_smooth ∞ j).contDiffAt)
  have hphase (d : Axis) : ContDiffAt ℝ ∞
      (fun y => phaseDirection (markedPlane y j) d / (momentumRadius (markedPlane y) : ℂ)) x := by
    have hI : ContDiffAt ℝ ∞ (fun _ : Cartesian => Complex.I) x := contDiffAt_const
    simpa only [phaseDirection, div_eq_mul_inv, ← Complex.ofReal_inv] using (hI.mul (hcoord d)).mul hInv
  have hnorm : ContDiffAt ℝ ∞
      (fun y => (‖markedPlane y j‖ : ℂ) / (momentumRadius (markedPlane y) : ℂ)) x := by
    have hN : ContDiffAt ℝ ∞ (fun y => (‖markedPlane y j‖ : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x (norm_markedPlane_smooth hx j)
    simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
    exact hN.mul hInv
  simp only [normalizedLeg_apply, legJet]
  exact hentry.prodMk ((contDiffAt_pi.mpr fun d => (hphase d).smul hentry).prodMk
    ((contDiffAt_pi.mpr fun e => contDiffAt_pi.mpr fun d => ((hphase e).mul (hphase d)).smul hentry).prodMk
      ((contDiffAt_const.mul hnorm).smul hentry)))

private theorem markedFibres_smooth {x : Cartesian} (hx : x ∈ nonzeroPlane) (a b d : TensorIndex)
    (j : Fin 3) : ContDiffAt ℝ ∞ (fun y => markedFibres a b d (markedPlane y) j) x := by
  have hs (e : TensorIndex) (i : Fin 3) :
      ContDiffAt ℝ ∞ (fun y => screenCoordinate (tt e.1 e.2) (markedPlane y i)) x :=
    contDiffAt_pi.mpr fun v => by
      have he : ContDiffAt ℝ ∞ (fun p => screenCoordinate (tt e.1 e.2) p v) (markedPlane x i) :=
        contDiffAt_screenCoordinate (tt e.1 e.2) v (hx i)
      exact he.comp x (markedPlane_smooth ∞ i).contDiffAt
  fin_cases j
  · exact contDiffAt_const
  · exact hs b 1
  · exact hs d 2

/-- The ordered tensor multiplier with both TT screens is smooth away from the zero sections. -/
theorem screenedFactor_smoothOn (a b d : TensorIndex) :
    ContDiffOn ℝ ∞ (screenedFactor a b d) nonzeroPlane := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  have hR := Complex.ofRealCLM.contDiff.contDiffAt.comp x (radiusRatio_smooth hx)
  have hz : ContDiffAt ℝ ∞ (fun y j => normalizedLeg (momentumRadius (markedPlane y))
      (markedPlane y j) (markedFibres a b d (markedPlane y) j)) x :=
    contDiffAt_pi.mpr fun j => normalizedLeg_smooth hx j (markedFibres_smooth hx a b d j)
  unfold screenedFactor tensorSymbol
  simp only [smul_apply, smul_eq_mul, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hJet := (polarizedJet.restrictScalars ℝ).contDiff (n := ∞)
  exact hR.mul (contDiffAt_const.mul (hJet.contDiffAt.comp x hz))

/-- The smooth annular symbol for one marked entry and two projected retained entries. -/
def cutSymbol {δ M P : ℝ} (χ : AnnularCut δ M P) (cut : ShearCut) (L : ℝ) (a b d : TensorIndex) :
    Cartesian → ℂ := fun x => χ.cutoff x • (screenedFactor a b d x * dyadicFactor cut L x)

theorem cutSymbol_support {δ M P : ℝ} (χ : AnnularCut δ M P) (cut : ShearCut) (L : ℝ)
    (a b d : TensorIndex) : tsupport (cutSymbol χ cut L a b d) ⊆ Metric.ball 0 (P / 2) :=
  fun _ hx => (χ.support_region (tsupport_smul_subset_left _ _ hx)).2

theorem cutSymbol_smooth {δ M P L : ℝ} (χ : AnnularCut δ M P) (cut : ShearCut) (hL : 0 < L)
    (a b d : TensorIndex) : ContDiff ℝ ∞ (cutSymbol χ cut L a b d) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ nonzeroPlane
  · have h := isOpen_nonzeroPlane.mem_nhds hx
    exact χ.smooth.contDiffAt.smul
      (((screenedFactor_smoothOn a b d).contDiffAt h).mul ((dyadicFactor_smoothOn cut hL).contDiffAt h))
  · have hout : x ∉ tsupport χ.cutoff := fun h => hx (χ.support_region h).1
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hout] with y hy
    simp [cutSymbol, hy]

theorem cutSymbol_boundedDerivatives {δ M P L : ℝ} (χ : AnnularCut δ M P) (cut : ShearCut) (hL : 0 < L)
    (a b d : TensorIndex) : ∃ D : ℝ, 0 ≤ D ∧ JetBound (cutSymbol χ cut L a b d) (fun _ => D) := by
  have hs : HasCompactSupport (cutSymbol χ cut L a b d) :=
    (isCompact_closedBall (0 : Cartesian) (P / 2)).of_isClosed_subset isClosed_closure
      ((cutSymbol_support χ cut L a b d).trans Metric.ball_subset_closedBall)
  exact hs.exists_bound_iteratedFDeriv (cutSymbol_smooth χ cut hL a b d) 7

theorem markedEntry_cutSymbol {δ M P L : ℝ} (χ : AnnularCut δ M P) (c : Constants)
    (cut : ShearCut) (hL : 0 < L) (a b d : TensorIndex) (w : Space3 → ℂ) (k l : Space3)
    (hkl : w (-k-l) ≠ 0 → cartesianPair k l ∈ annuli δ M) :
    markedEntry c cut L a b d w k l =
      ((tensorNormalization c / (L : ℂ)) * w (-k-l)) * cutSymbol χ cut L a b d (cartesianPair k l) := by
  by_cases hw : w (-k-l) = 0
  · have hzero : markedEntry c cut L a b d w k l = 0 := by
      rw [markedEntry, firstLeg_apply]
      change _ * w (-k-l) = 0
      rw [hw, mul_zero]
    simp [hzero, hw]
  · have hχ := χ.one_on _ (hkl hw)
    have hmem : cartesianPair k l ∈ Function.support χ.cutoff := by
      rw [Function.mem_support, hχ]
      exact one_ne_zero
    have hx := (χ.support_region (subset_tsupport _ hmem)).1
    have hp : ∀ j, (![-k-l,k,l] : Shell 3) j ≠ 0 := by
      change ∀ j, markedPlane (cartesianPair k l) j ≠ 0 at hx
      simpa only [markedPlane_pair] using hx
    have hk : k ≠ 0 := hp 1
    have hl : l ≠ 0 := hp 2
    rw [markedEntry_factor c cut hL a b d w k l hk hl, cutSymbol, hχ, one_smul]

/-- The retained Lebesgue operator for a pair of projected tensor coordinates. The
physical derivative and Fourier budgets are supplied separately for each marked entry. -/
theorem markedContraction_operator :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {δ M P L : ℝ}, 0 < P → M < P / 2 → 0 < L →
      ∀ (χ : AnnularCut δ M P) (c : Constants) (cut : ShearCut) (b d : TensorIndex) (B : TensorIndex → ℝ),
      (∀ a j, j ≤ 7 → ∀ x, P ^ j * ‖iteratedFDeriv ℝ j (cutSymbol χ cut L a b d) x‖ ≤ B a) →
      ∀ (w : TensorIndex → 𝓢(Space3, ℂ)) (C : TensorIndex → ℝ), (∀ a, 0 < C a) →
      (∀ a x, ‖(𝓕 (w a)) x‖ ≤ C a) →
      ∀ (U V : Set Space3), MeasurableSet U → MeasurableSet V →
      (∀ k ∈ U, ‖k‖ ≤ M) → (∀ l ∈ V, ‖l‖ ≤ M) →
      (∀ a, ∀ k ∈ U, ∀ l ∈ V, w a (-k-l) ≠ 0 → cartesianPair k l ∈ annuli δ M) →
      ∃ T : WaveLp →L[ℂ] WaveLp,
        ‖T‖ ≤ ∑ a, (‖tensorNormalization c / (L : ℂ)‖ * C a) * (A * B a) ∧
        ∀ v : WaveLp,
          (∀ k, Integrable (fun l => maskedKernel (markedContraction c cut L b d (fun a => w a)) U V k l * v l)
            (volume : Measure Space3)) ∧
          ⇑(T v) =ᵐ[volume] fun k => ∫ l,
            maskedKernel (markedContraction c cut L b d (fun a => w a)) U V k l * v l := by
  obtain ⟨A, hA, hOperator⟩ := sum_cut_cartesian_kernel_operator (ι := TensorIndex)
  refine ⟨A, hA, ?_⟩
  intro δ M P L hP hMP hL χ c cut b d B hB w C hC hw U V hU hV hUpperU hUpperV hRetained
  have hBands (k : Space3) (hk : k ∈ U) (l : Space3) (hl : l ∈ V) :
      cartesianPair k l ∈ Metric.ball 0 (P / 2) :=
    mem_cartesian_cube hP hMP (by simpa only [tensorLeg_pair] using hUpperU k hk)
      (by simpa only [scalarLeg_pair] using hUpperV l hl)
  exact hOperator hP (fun a => cutSymbol χ cut L a b d)
    (fun a => (cutSymbol_smooth χ cut hL a b d).of_le (by simp)) (fun a => cutSymbol_support χ cut L a b d)
    B hB w C hC hw (fun a => markedEntry c cut L a b d (w a)) (fun _ => tensorNormalization c / (L : ℂ))
    U V hU hV hBands (fun a k hk l hl => markedEntry_cutSymbol χ c cut hL a b d (w a) k l (hRetained a k hk l hl))

end QG.Scalar.Binding.ReceiptFarTensorCubicSymbol
