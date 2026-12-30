import QG.Scalar.Measurements.NullFaces.Operators.FacePassiveCoherentGraphs
import QG.Scalar.Measurements.NullFaces.Operators.FaceCubicGraphTransfer

/-! The original passive derivative is the signed sum of ordinary
system and auxiliary quadrature products on its entire spectral cut. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Witness

open private facePassiveTriple from QG.Scalar.Measurements.NullFaces.Operators.FacePassivePath
open private faceSelected_exp_sectors from QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryWeyl
open private faceSwap_pairTotal from QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock

/-- The two one-mode Stone directions, in momentum and position order. -/
def faceOrdinarySwapDirection (j : Bool) : ℂ :=
  if j then Complex.I / (Real.sqrt 2 : ℂ) else -(Real.sqrt 2 : ℂ)⁻¹

private def faceOrdinaryModeCoefficient (z a c : ℂ) : ℂ :=
  -Complex.I * (conj a * z - conj z * c)

private theorem faceOrdinarySwapDirection_cross (a b c d : ℂ) :
    faceOrdinaryModeCoefficient (faceOrdinarySwapDirection false) a c *
        faceOrdinaryModeCoefficient (faceOrdinarySwapDirection true) b d -
      faceOrdinaryModeCoefficient (faceOrdinarySwapDirection true) a c *
        faceOrdinaryModeCoefficient (faceOrdinarySwapDirection false) b d =
      -Complex.I * (conj b * c - conj a * d) := by
  have hq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  simp only [faceOrdinaryModeCoefficient, faceOrdinarySwapDirection, Bool.false_eq_true,
    ite_false, ite_true, map_neg, map_inv₀, map_div₀, Complex.conj_I, Complex.conj_ofReal]
  field_simp
  linear_combination -(conj a * d - conj b * c) * hq -
    2 * (conj a * d - conj b * c) * Complex.I_sq

variable {H Y : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}
  (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
  (J : Split H (faceSelectedFock F u s) Y)

private def faceOrdinaryPair (g : {g : Amp // Amplitude g}) (d : s → ℂ) : Y.E :=
  J.pair (F.expVec g) (faceSelectedExp F u s d)

private theorem faceOrdinaryPair_triple (g : {g : Amp // Amplitude g}) (d : s → ℂ) :
    faceOrdinaryPair F J g d =
      facePassiveTriple F hu hOrtho J (((fun i : s => pairAmp (u i) g), faceRemainderExp F u s g), d) :=
  congrArg (fun x => J.pair x (faceSelectedExp F u s d)) (faceSelectedSplit_coherent F hu hOrtho g)

private def faceOrdinaryProduct (A : Spectrum H) (i : s) (q : ℂ) : PartialOp Y :=
  (faceJointQuadratureSpectrum J A (faceAuxiliarySpectrum F hu i q)).mult faceQuadratureProduct

include hOrtho in
set_option maxHeartbeats 850000 in
private theorem faceOrdinaryProduct_coherent {i : s} {z q : ℂ} {A : Spectrum H}
    (hA : Stone A (fun t : ℝ => (faceFockSectors F).displacement (t • (z • u i))))
    (g : {g : Amp // Amplitude g}) (d : s → ℂ) :
    ∃ v, Graph (faceOrdinaryProduct F hu J A i q) (faceOrdinaryPair F J g d) v ∧
      ∀ (f : {f : Amp // Amplitude f}) (b : s → ℂ),
        ⟪faceOrdinaryPair F J f b,v⟫_ℂ =
          (faceOrdinaryModeCoefficient z (pairAmp (u i) f) (pairAmp (u i) g) *
            faceOrdinaryModeCoefficient q (b i) (d i)) *
          ⟪faceOrdinaryPair F J f b,faceOrdinaryPair F J g d⟫_ℂ := by
  obtain ⟨x, hx, hX⟩ := QG.Scalar.Fields.ordinary_graph (faceFockSectors F)
    (amplitude_smul z (hu i)) g.2 hA
  obtain ⟨y, hy, hY⟩ := faceAuxiliarySpectrum_coherent_graph F hu hOrtho i q d
  refine ⟨J.pair x y, ?_, fun f b => ?_⟩
  · exact faceJointQuadrature_pair_graph J A (faceAuxiliarySpectrum F hu i q)
      ((faceSelected_exp_sectors F g.2).symm ▸ hx) hy
  · simp only [faceOrdinaryPair, J.inner, faceSelected_exp_sectors F f.2]
    rw [hX f.2, hY b]
    rw [← faceSelected_exp_sectors F f.2, faceFock_exp_pair F f.2 g.2,
      faceSelectedExp_inner F hu hOrtho]
    simp only [faceOrdinaryModeCoefficient, pair_smul_left, pair_smul_right, pair_conj]
    ring

set_option maxHeartbeats 1800000 in
/-- On the cut, the derivative is the momentum-position product on the
original system and copy minus the product in the reverse orientation. -/
theorem facePassiveOrdinary_eq_signed_products
    (P O : Op Y) (A : Bool → s → Spectrum H) (T : Bool → s → Op Y)
    (hA : ∀ j i, Stone (A j i) (fun t : ℝ => (faceFockSectors F).displacement
      (t • (faceOrdinarySwapDirection j • u i))))
    (hDerivative : ∀ v, P v = v →
      HasDerivAt (fun t => facePassivePath F hu hOrtho J t v) (Complex.I • O v) 0)
    (hT : ∀ j i v, P v = v →
      Graph ((faceJointQuadratureSpectrum J (A j i)
        (faceAuxiliarySpectrum F hu i (faceOrdinarySwapDirection (!j)))).mult faceQuadratureProduct) v (T j i v)) :
    ∀ v, P v = v → O v = (∑ i, T false i v) - ∑ i, T true i v := by
  let U := facePassivePath F hu hOrtho J
  obtain ⟨S, hS⟩ := stone_exists U
    (fun t r x => DFunLike.congr_fun (facePassivePath_add F hu hOrtho J t r) x)
    (facePassivePath_continuous F hu hOrtho J)
  have hTotal := faceSwap_pairTotal J (faceFock_coherent_total F) (faceSelectedExp_total F u s)
  intro v hv
  have hOv : Graph S.operator v (O v) := (hS.2 v (O v)).mp (hDerivative v hv)
  apply eqByTotal hTotal
  rintro ⟨g,d⟩
  let x := faceOrdinaryPair F J g d
  let c (i : s) := pairAmp (u i) g
  let q := faceRemainderExp F u s g
  obtain ⟨v₀, hv₀, hV⟩ := facePassiveSpectrum_coherent_graph F hu hOrtho J hS c d q
  have hTri : x = facePassiveTriple F hu hOrtho J ((c,q),d) :=
    faceOrdinaryPair_triple F hu hOrtho J g d
  have hG₀ : Graph S.operator x v₀ := hTri ▸ hv₀
  have hEach (j : Bool) (i : s) := faceOrdinaryProduct_coherent F hu hOrtho J
    (q := faceOrdinarySwapDirection (!j)) (hA j i) g d
  choose z hz hZ using hEach
  have hEq : v₀ = (∑ i, z false i) - ∑ i, z true i := by
    apply eqByTotal hTotal
    rintro ⟨f,b⟩
    let y := faceOrdinaryPair F J f b
    let a (i : s) := pairAmp (u i) f
    let r := faceRemainderExp F u s f
    have hY : y = facePassiveTriple F hu hOrtho J ((a,r),b) :=
      faceOrdinaryPair_triple F hu hOrtho J f b
    change ⟪y,v₀⟫_ℂ = ⟪y,(∑ i, z false i) - ∑ i, z true i⟫_ℂ
    rw [show ⟪y,v₀⟫_ℂ = -Complex.I * (∑ i, (conj (b i) * c i - conj (a i) * d i)) * ⟪y,x⟫_ℂ by
      rw [hY,hTri]; exact hV a b r]
    simp only [inner_sub_right, inner_sum, y, hZ, Bool.not_false, Bool.not_true]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul]
    exact congrArg (fun k : ℂ => k * ⟪y,x⟫_ℂ)
      (faceOrdinarySwapDirection_cross (a i) (b i) (c i) (d i)).symm
  change ⟪x,O v⟫_ℂ = ⟪x,(∑ i, T false i v) - ∑ i, T true i v⟫_ℂ
  rw [← symmetricPair (realSymmetric S measurable_id) hG₀ hOv, hEq]
  simp only [inner_sub_left, sum_inner, inner_sub_right, inner_sum]
  have ht (j : Bool) (i : s) : ⟪z j i,v⟫_ℂ = ⟪x,T j i v⟫_ℂ := by
    let B := faceJointQuadratureSpectrum J (A j i)
      (faceAuxiliarySpectrum F hu i (faceOrdinarySwapDirection (!j)))
    have hSymm : (B.mult faceQuadratureProduct).IsFormalAdjoint (B.mult faceQuadratureProduct) := by
      rw [show faceQuadratureProduct = (fun p : ℝ × ℝ => ((p.1 * p.2 : ℝ) : ℂ)) by
        funext p
        exact (Complex.ofReal_mul p.1 p.2).symm]
      exact realSymmetric B (show Measurable (fun p : ℝ × ℝ => p.1 * p.2) by fun_prop)
    exact symmetricPair hSymm (hz j i) (hT j i v hv)
  simp only [ht]

end QG.Scalar.Laboratory
