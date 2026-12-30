import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarKernelOperator
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The scalar-marked mixed Wick placement in the retained two-leg momentum chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff FourierTransform SchwartzMap Topology

namespace QG.Scalar.Binding.ReceiptFarWickSymbol

open ScalarModel Boson Boson.Removal Boson.TensorTests QG.Scalar.Fields
open ReceiptWickExteriorSlice ReceiptFarSymbolSeries ReceiptFarKernelOperator
open ReceiptFarConvolution (WaveLp)
open private mixedNormalization from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice
open private firstLeg_apply from QG.Boson.Removal.Spin
open private cutoff_weight_permute from QG.Scalar.Fields.Returns.Closing.RareReturnSupportedShear
open private weight_eq weightTerm radialTerm radius scale rho_mem from QG.Boson.Dyadic

abbrev Cartesian := TwoLeg → ℝ

private def tensorLeg (x : Cartesian) : Space3 := WithLp.toLp 2 (fun i => x (.inl i))
private def scalarLeg (x : Cartesian) : Space3 := WithLp.toLp 2 (fun i => x (.inr i))

/-- Marked scalar, retained tensor, retained scalar, in the order of the first-leg contraction. -/
def markedPlane (x : Cartesian) : Shell 3 :=
  ![-tensorLeg x - scalarLeg x, tensorLeg x, scalarLeg x]

private theorem tensorLeg_pair (k l : Space3) : tensorLeg (cartesianPair k l) = k := by
  ext i
  rfl

private theorem scalarLeg_pair (k l : Space3) : scalarLeg (cartesianPair k l) = l := by
  ext i
  rfl

@[simp] theorem markedPlane_pair (k l : Space3) :
    markedPlane (cartesianPair k l) = ![-k-l, k, l] := by
  rw [markedPlane, tensorLeg_pair, scalarLeg_pair]

private theorem tensorLeg_smooth (n : ℕ∞ω) : ContDiff ℝ n tensorLeg := by
  let A := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)
  exact A.symm.contDiff.comp (contDiff_pi.mpr fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TwoLeg => ℝ) (Sum.inl i)).contDiff)

private theorem scalarLeg_smooth (n : ℕ∞ω) : ContDiff ℝ n scalarLeg := by
  let A := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)
  exact A.symm.contDiff.comp (contDiff_pi.mpr fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TwoLeg => ℝ) (Sum.inr i)).contDiff)

private theorem markedPlane_smooth (n : ℕ∞ω) (j : Fin 3) :
    ContDiff ℝ n (fun x => markedPlane x j) := by
  fin_cases j
  · exact (tensorLeg_smooth n).neg.sub (scalarLeg_smooth n)
  · exact tensorLeg_smooth n
  · exact scalarLeg_smooth n

/-- The region where none of the three momenta meets the zero section. -/
def nonzeroPlane : Set Cartesian := {x | ∀ j, markedPlane x j ≠ 0}

private theorem isOpen_nonzeroPlane : IsOpen nonzeroPlane := by
  have he : nonzeroPlane = ⋂ j : Fin 3, (fun x => markedPlane x j) ⁻¹' ({0}ᶜ : Set Space3) := by
    ext x
    simp [nonzeroPlane]
  rw [he]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_compl_singleton.preimage (markedPlane_smooth 0 j).continuous

/-- The dyadic shear weight, evaluated at the original lab momenta. -/
def dyadicFactor (cut : ShearCut) (L : ℝ) (x : Cartesian) : ℂ :=
  (cut.weight (fun j => L⁻¹ • markedPlane x j) : ℂ)

/-- The screened mixed ratio in the tensor coordinate `a`, before the dyadic and annular cuts. -/
def screenedFactor (a : Component) (x : Cartesian) : ℂ :=
  ∑ i, ∑ j, (screenedRatio (markedPlane x 0) (markedPlane x 2) i j : ℂ) *
    screenCoordinate a (markedPlane x 1) (tt i j)

/-- The marked scalar extracted from the original amplitude. -/
def scalarAmplitude (w : Space3 → ℂ) : Amp :=
  fun k => Sum.elim (fun _ => 0) (fun _ => w k)

/-- The literal whitened ordered mixed coefficient in marked-first lab coordinates. -/
def markedLabCoefficient (c : Constants) (cut : ShearCut) (i j : Axis) (p : Shell 3) : ℂ :=
  (mixedNormalization c * cut.weight p * screenedRatio (p 0) (p 2) i j : ℝ)

/-- The comoving scalar-marked contraction, with the tensor leg compressed to the projected
Cartesian coordinate `a`. -/
def markedContraction (c : Constants) (cut : ShearCut) (L : ℝ) (a : Component)
    (w : Space3 → ℂ) (k l : Space3) : ℂ :=
  ∑ i, ∑ j, firstLeg sc (rareReturn_dilatedShell L (markedLabCoefficient c cut i j))
    (scalarAmplitude w) (k,l) * screenCoordinate a k (tt i j)

private theorem markedLab_weight_eq (cut : ShearCut) (k l : Space3) :
    cut.weight (planeTriple (k,-k-l)) = cut.weight (markedPlane (cartesianPair k l)) := by
  rw [markedPlane_pair]
  have h : planeTriple (k,-k-l) = (![-k-l,k,l] : Shell 3) ∘ Equiv.swap 0 1 := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · change -k - (-k-l) = l
      abel
  rw [h, cutoff_weight_permute]

/-- In lab coordinates the marked-first coefficient is exactly one ordered placement of the
original whitened mixed density. The other scalar leg has unit scalar amplitude in this read. -/
theorem markedLabCoefficient_literal (c : Constants) (cut : ShearCut) (a : Component)
    (w : Space3 → ℂ) (k l : Space3) :
    rawMixedPlacement c cut
      (white c.hbar (fun q => screenCoordinate a q))
      (white c.hbar (scalarAmplitude w)) (white c.hbar (scalarAmplitude (fun _ => 1)))
      (k,-k-l) =
    ∑ i, ∑ j, firstLeg sc (markedLabCoefficient c cut i j) (scalarAmplitude w) (k,l) *
      screenCoordinate a k (tt i j) := by
  rw [white_mixedPlacement_screened c cut (fun q => screenCoordinate a q) (scalarAmplitude w)
    (scalarAmplitude (fun _ => 1)) k (-k-l) (screenCoordinate_screen a k)]
  rw [markedLab_weight_eq, show -k - (-k-l) = l by abel, markedPlane_pair]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [firstLeg_apply]
  change ↑(mixedNormalization c * cut.weight (![-k-l,k,l] : Shell 3) *
    screenedRatio (-k-l) l i j) * screenCoordinate a k (tt i j) * w (-k-l) * 1 =
    (↑(mixedNormalization c * cut.weight (![-k-l,k,l] : Shell 3) *
    screenedRatio (-k-l) l i j) * w (-k-l)) * screenCoordinate a k (tt i j)
  ring

/-- The original white dilation extracts exactly one inverse length, with the physical
normalization retained in the scale. -/
theorem markedContraction_factor (c : Constants) (cut : ShearCut) {L : ℝ} (hL : 0 < L)
    (a : Component) (w : Space3 → ℂ) (k l : Space3) :
    markedContraction c cut L a w k l =
      ((mixedNormalization c / L : ℝ) * w (-k-l)) *
        (screenedFactor a (cartesianPair k l) * dyadicFactor cut L (cartesianPair k l)) := by
  unfold markedContraction screenedFactor dyadicFactor
  simp only [markedPlane_pair, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [firstLeg_apply]
  unfold rareReturn_dilatedShell markedLabCoefficient
  change (L ^ (-3/2 : ℝ) : ℝ) *
      (↑(mixedNormalization c * cut.weight (fun j => L⁻¹ • (![-k-l,k,l] : Shell 3) j) *
        screenedRatio (L⁻¹ • (-k-l)) (L⁻¹ • l) i j) : ℂ) * w (-k-l) *
      screenCoordinate a k (tt i j) =
    ↑(mixedNormalization c / L) * w (-k-l) *
      ((screenedRatio (-k-l) l i j : ℂ) * screenCoordinate a k (tt i j) *
        ↑(cut.weight (fun j => L⁻¹ • (![-k-l,k,l] : Shell 3) j)))
  push_cast
  have hh := congrArg Complex.ofReal (orderedMixed_dilation c hL (-k-l) l i j)
  push_cast at hh
  calc
    _ = ((L ^ (-3/2 : ℝ) : ℝ) * ((mixedNormalization c : ℂ) *
        (screenedRatio (L⁻¹ • (-k-l)) (L⁻¹ • l) i j : ℝ))) *
        (cut.weight (fun j => L⁻¹ • (![-k-l,k,l] : Shell 3) j) : ℝ) * w (-k-l) *
        screenCoordinate a k (tt i j) := by
      ring
    _ = _ := by rw [hh]; ring

private theorem norm_markedPlane_smooth {x : Cartesian} (hx : x ∈ nonzeroPlane) (j : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => ‖markedPlane y j‖) x :=
  (contDiffAt_norm ℝ (hx j)).comp x (markedPlane_smooth ∞ j).contDiffAt

private theorem screenedRatio_smooth {x : Cartesian} (hx : x ∈ nonzeroPlane) (i j : Axis) :
    ContDiffAt ℝ ∞ (fun y => screenedRatio (markedPlane y 0) (markedPlane y 2) i j) x := by
  have he (y : Cartesian) : -markedPlane y 0 - markedPlane y 2 = markedPlane y 1 := by
    change -(-tensorLeg y - scalarLeg y) - scalarLeg y = tensorLeg y
    abel
  have hcoord (i : Axis) : ContDiffAt ℝ ∞ (fun y => markedPlane y 0 i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x (markedPlane_smooth ∞ 0).contDiffAt
  have hpos (i : Fin 3) : 0 < ‖markedPlane x i‖ := norm_pos_iff.mpr (hx i)
  have hnorm := norm_markedPlane_smooth hx
  have hprod := mul_pos (mul_pos (hpos 0) (hpos 2)) (hpos 1)
  have hsum := add_pos (add_pos (hpos 0) (hpos 2)) (hpos 1)
  have hroot : ContDiffAt ℝ ∞ (fun y => Real.sqrt
      (‖markedPlane y 0‖ * ‖markedPlane y 2‖ * ‖markedPlane y 1‖)) x :=
    (((hnorm 0).mul (hnorm 2)).mul (hnorm 1)).sqrt hprod.ne'
  have hden : ContDiffAt ℝ ∞ (fun y => Real.sqrt
      (‖markedPlane y 0‖ * ‖markedPlane y 2‖ * ‖markedPlane y 1‖) *
      (‖markedPlane y 0‖ + ‖markedPlane y 2‖ + ‖markedPlane y 1‖)) x :=
    hroot.mul (((hnorm 0).add (hnorm 2)).add (hnorm 1))
  unfold screenedRatio
  simp_rw [he]
  exact ((hcoord i).mul (hcoord j)).neg.div hden (mul_pos (Real.sqrt_pos.2 hprod) hsum).ne'

theorem screenedFactor_smoothOn (a : Component) : ContDiffOn ℝ ∞ (screenedFactor a) nonzeroPlane := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  unfold screenedFactor
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  have hscreen : ContDiffAt ℝ ∞ (fun y => screenCoordinate a (markedPlane y 1) (tt i j)) x := by
    have hs : ContDiffAt ℝ ∞ (fun q : Space3 => screenCoordinate a q (tt i j)) (markedPlane x 1) :=
      contDiffAt_screenCoordinate a (tt i j) (hx 1)
    exact hs.comp x (markedPlane_smooth ∞ 1).contDiffAt
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x (screenedRatio_smooth hx i j)).mul hscreen

/-- The literal sum in the lab weight is locally finite on the nonzero momentum plane. -/
theorem dyadicFactor_smoothOn (cut : ShearCut) {L : ℝ} (hL : 0 < L) :
    ContDiffOn ℝ ∞ (dyadicFactor cut L) nonzeroPlane := by
  intro x hx
  let lab (y : Cartesian) (i : Fin 3) := L⁻¹ • markedPlane y i
  let rad (y : Cartesian) := radius (lab y)
  have hne (i : Fin 3) : lab x i ≠ 0 := smul_ne_zero (inv_ne_zero hL.ne') (hx i)
  have hLab (i : Fin 3) : ContDiff ℝ ∞ (fun y => lab y i) := by
    change ContDiff ℝ ∞ (fun y => L⁻¹ • markedPlane y i)
    exact (markedPlane_smooth ∞ i).const_smul L⁻¹
  have hNorm (i : Fin 3) : ContDiffAt ℝ ∞ (fun y => ‖lab y i‖) x :=
    (contDiffAt_norm ℝ (hne i)).comp x (hLab i).contDiffAt
  have hq : 0 < ∑ i, ‖lab x i‖ ^ 2 := by
    exact (pow_pos (norm_pos_iff.mpr (hne 0)) 2).trans_le
      (Finset.single_le_sum (fun i _ => sq_nonneg ‖lab x i‖) (Finset.mem_univ 0))
  have hRad : ContDiffAt ℝ ∞ rad x := by
    refine (ContDiffAt.sum (fun i _ => (hNorm i).pow 2)).sqrt hq.ne'
  have hr : 0 < rad x := Real.sqrt_pos.2 hq
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / (rad x / 2)) (by norm_num : (1 : ℝ) < 2)
  have hneigh : ∀ᶠ y in 𝓝 x, rad x / 2 < rad y := hRad.continuousAt
    (isOpen_Ioi.mem_nhds (half_lt_self hr))
  have hf (j : ℕ) : ContDiffAt ℝ ∞ (fun y => weightTerm cut (lab y) j) x := by
    have hρ : ContDiff ℝ ∞ cut.rho := contDiff_infty.mpr (fun m => (cut.smooth m).1)
    have hμ : ContDiff ℝ ∞ cut.mu := contDiff_infty.mpr (fun m => (cut.smooth m).2)
    have hg (i : Fin 3) : ContDiffAt ℝ ∞
        (fun y => cut.mu (scale cut j * Real.sqrt (Real.log (2 + scale cut j)) * ‖lab y i‖)) x :=
      hμ.contDiffAt.comp x (contDiffAt_const.mul (hNorm i))
    unfold weightTerm radialTerm
    simp only [Fin.prod_univ_three]
    exact (hρ.contDiffAt.comp x (contDiffAt_const.mul hRad)).mul
      (((hg 0).mul (hg 1)).mul (hg 2))
  have hfin : (fun y => cut.weight (lab y)) =ᶠ[𝓝 x]
      (fun y => ∑ j ∈ Finset.range N, weightTerm cut (lab y) j) := by
    filter_upwards [hneigh] with y hy
    rw [weight_eq, tsum_eq_sum (s := Finset.range N)]
    intro j hj
    have hjN : N ≤ j := Nat.le_of_not_lt (fun hj' => hj (Finset.mem_range.mpr hj'))
    have hs : (2 : ℝ)^N ≤ scale cut j :=
      pow_le_pow_right₀ (by norm_num) (hjN.trans (Nat.le_add_right j cut.first))
    have h2 : 2 < scale cut j * rad y := by
      calc
        _ < (2 : ℝ)^N * (rad x / 2) := (div_lt_iff₀ (half_pos hr)).mp hN
        _ ≤ _ := mul_le_mul hs hy.le (half_pos hr).le (by unfold scale; positivity)
    have hz : cut.rho (scale cut j * rad y) = 0 := by
      by_contra hn
      exact h2.not_gt (rho_mem cut hn).2
    change cut.rho (scale cut j * rad y) * _ = 0
    rw [hz, zero_mul]
  have hweight : ContDiffAt ℝ ∞ (fun y => cut.weight (lab y)) x :=
    (ContDiffAt.sum fun j _ => hf j).congr_of_eventuallyEq hfin
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x hweight).contDiffWithinAt

/-- The three retained momentum norms lie in the same closed annulus. -/
def annuli (δ M : ℝ) : Set Cartesian := {x | ∀ j, ‖markedPlane x j‖ ∈ Icc δ M}

private theorem isClosed_annuli (δ M : ℝ) : IsClosed (annuli δ M) := by
  have he : annuli δ M = ⋂ j : Fin 3, (fun x => ‖markedPlane x j‖) ⁻¹' Icc δ M := by
    ext x
    simp [annuli]
  rw [he]
  exact isClosed_iInter fun j => isClosed_Icc.preimage (markedPlane_smooth 0 j).continuous.norm

private theorem mem_cartesian_cube {x : Cartesian} {B P : ℝ} (hP : 0 < P) (hBP : B < P / 2)
    (hk : ‖tensorLeg x‖ ≤ B) (hl : ‖scalarLeg x‖ ≤ B) : x ∈ Metric.ball 0 (P / 2) := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff (half_pos hP)]
  intro i
  cases i with
  | inl i =>
    exact ((PiLp.norm_apply_le (tensorLeg x) i).trans hk).trans_lt hBP
  | inr i =>
    exact ((PiLp.norm_apply_le (scalarLeg x) i).trans hl).trans_lt hBP

/-- A smooth annular cutoff, equal to one on the retained triples and supported inside
both the nonzero region and the periodization cube. -/
structure AnnularCut (δ M P : ℝ) where
  cutoff : Cartesian → ℝ
  smooth : ContDiff ℝ ∞ cutoff
  unit_range : range cutoff ⊆ Icc 0 1
  support_region : tsupport cutoff ⊆ nonzeroPlane ∩ Metric.ball 0 (P / 2)
  one_on : ∀ x ∈ annuli δ M, cutoff x = 1

/-- The annular cutoff exists whenever the outer endpoint fits strictly inside the cube. -/
theorem exists_annularCut {δ M P : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) (hMP : M < P / 2) :
    Nonempty (AnnularCut δ M P) := by
  have hP : 0 < P := by linarith
  obtain ⟨B, hMB, hBP⟩ := exists_between hMP
  let U : Set Cartesian := ⋂ j : Fin 3, (fun x => ‖markedPlane x j‖) ⁻¹' Ioo (δ / 2) B
  have hU : IsOpen U := isOpen_iInter_of_finite fun j =>
    isOpen_Ioo.preimage (markedPlane_smooth 0 j).continuous.norm
  have hsub : annuli δ M ⊆ U := by
    intro x hx
    refine mem_iInter.mpr fun j => ?_
    exact ⟨(half_lt_self hδ).trans_le (hx j).1, (hx j).2.trans_lt hMB⟩
  obtain ⟨χ, hχ, hrange, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hU (isClosed_annuli δ M) hsub
  have hcl : tsupport χ ⊆ annuli (δ / 2) B := by
    rw [tsupport, hsupp]
    apply closure_minimal _ (isClosed_annuli (δ / 2) B)
    exact fun x hx j => ⟨(mem_iInter.mp hx j).1.le, (mem_iInter.mp hx j).2.le⟩
  refine ⟨⟨χ, hχ, hrange, ?_, fun x hx => (hone x).mp hx⟩⟩
  intro x hx
  refine ⟨fun j => norm_pos_iff.mp ((half_pos hδ).trans_le (hcl hx j).1), ?_⟩
  exact mem_cartesian_cube hP hBP (hcl hx 1).2 (hcl hx 2).2

/-- The actual cut symbol after extracting the marked wave and inverse length. -/
def cutSymbol {δ M P : ℝ} (χ : AnnularCut δ M P) (cut : ShearCut) (L : ℝ) (a : Component) :
    Cartesian → ℂ := fun x => χ.cutoff x • (screenedFactor a x * dyadicFactor cut L x)

theorem cutSymbol_support {δ M P : ℝ} (χ : AnnularCut δ M P) (cut : ShearCut) (L : ℝ)
    (a : Component) : tsupport (cutSymbol χ cut L a) ⊆ Metric.ball 0 (P / 2) :=
  fun _ hx => (χ.support_region (tsupport_smul_subset_left _ _ hx)).2

/-- All derivatives exist across the annular boundaries and the excluded zero sections. -/
theorem cutSymbol_smooth {δ M P L : ℝ} (χ : AnnularCut δ M P) (cut : ShearCut) (hL : 0 < L)
    (a : Component) : ContDiff ℝ ∞ (cutSymbol χ cut L a) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ nonzeroPlane
  · have h := isOpen_nonzeroPlane.mem_nhds hx
    exact χ.smooth.contDiffAt.smul
      (((screenedFactor_smoothOn a).contDiffAt h).mul ((dyadicFactor_smoothOn cut hL).contDiffAt h))
  · have hout : x ∉ tsupport χ.cutoff := fun h => hx (χ.support_region h).1
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hout] with y hy
    simp [cutSymbol, hy]

/-- Derivative budget in Cartesian Fréchet operator norms, through order seven. -/
def JetBound (F : Cartesian → ℂ) (D : ℕ → ℝ) : Prop :=
  ∀ j ≤ 7, ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ D j

/-- At each fixed design a single finite bound controls all eight derivative orders. -/
theorem cutSymbol_boundedDerivatives {δ M P L : ℝ} (χ : AnnularCut δ M P) (cut : ShearCut)
    (hL : 0 < L) (a : Component) :
    ∃ D : ℝ, 0 ≤ D ∧ JetBound (cutSymbol χ cut L a) (fun _ => D) := by
  have hs : HasCompactSupport (cutSymbol χ cut L a) :=
    (isCompact_closedBall (0 : Cartesian) (P / 2)).of_isClosed_subset isClosed_closure
      ((cutSymbol_support χ cut L a).trans Metric.ball_subset_closedBall)
  exact hs.exists_bound_iteratedFDeriv (cutSymbol_smooth χ cut hL a) 7

/-- On the retained bands, the cut symbol reconstructs the literal marked contraction. -/
theorem markedContraction_cutSymbol {δ M P L : ℝ} (χ : AnnularCut δ M P) (c : Constants)
    (cut : ShearCut) (hL : 0 < L) (a : Component) (w : Space3 → ℂ) (k l : Space3)
    (hkl : w (-k-l) ≠ 0 → cartesianPair k l ∈ annuli δ M) :
    markedContraction c cut L a w k l =
      ((mixedNormalization c / L : ℝ) * w (-k-l)) * cutSymbol χ cut L a (cartesianPair k l) := by
  rw [markedContraction_factor c cut hL]
  by_cases hw : w (-k-l) = 0
  · simp only [hw, mul_zero, zero_mul]
  · rw [cutSymbol, χ.one_on _ (hkl hw), one_smul]

/-- The literal masked contraction on Cartesian Lebesgue L², with supplied derivative
and marked-wave Fourier budgets. The coefficient constant is independent of the design. -/
theorem markedContraction_operator :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {δ M P L : ℝ}, 0 < P → M < P / 2 → 0 < L →
      ∀ (χ : AnnularCut δ M P) (c : Constants) (cut : ShearCut) (a : Component) (D : ℕ → ℝ),
      JetBound (cutSymbol χ cut L a) D →
      ∀ (w : 𝓢(Space3, ℂ)) {C : ℝ}, 0 < C → (∀ k, ‖(𝓕 w) k‖ ≤ C) →
      ∀ (U V : Set Space3), MeasurableSet U → MeasurableSet V →
      (∀ k ∈ U, ‖k‖ ≤ M) → (∀ l ∈ V, ‖l‖ ≤ M) →
      (∀ k ∈ U, ∀ l ∈ V, w (-k-l) ≠ 0 → cartesianPair k l ∈ annuli δ M) →
      ∃ T : WaveLp →L[ℂ] WaveLp,
        ‖T‖ ≤ (‖(mixedNormalization c / L : ℝ)‖ * C) * (A * max (D 0) (P ^ 7 * D 7)) ∧
        ∀ v : WaveLp,
          (∀ k, Integrable (fun l => maskedKernel (markedContraction c cut L a w) U V k l * v l)
            (volume : Measure Space3)) ∧
          ⇑(T v) =ᵐ[volume] fun k => ∫ l, maskedKernel (markedContraction c cut L a w) U V k l * v l := by
  obtain ⟨A, hA, hOperator⟩ := cut_cartesian_kernel_operator
  refine ⟨A, hA, ?_⟩
  intro δ M P L hP hMP hL χ c cut a D hD w C hC hw U V hU hV hUpperU hUpperV hRetained
  have h0 (x : Cartesian) : ‖cutSymbol χ cut L a x‖ ≤ D 0 := by
    simpa only [norm_iteratedFDeriv_zero] using hD 0 (by decide) x
  have hBands (k : Space3) (hk : k ∈ U) (l : Space3) (hl : l ∈ V) :
      cartesianPair k l ∈ Metric.ball 0 (P / 2) :=
    mem_cartesian_cube hP hMP (by simpa only [tensorLeg_pair] using hUpperU k hk)
      (by simpa only [scalarLeg_pair] using hUpperV l hl)
  obtain ⟨T, hT, hIntegral⟩ := hOperator hP (cutSymbol χ cut L a)
    ((cutSymbol_smooth χ cut hL a).of_le (by simp)) (cutSymbol_support χ cut L a)
    h0 (hD 7 le_rfl) w hC hw (markedContraction c cut L a w)
    (mixedNormalization c / L : ℝ) U V hU hV hBands
    (fun k hk l hl => markedContraction_cutSymbol χ c cut hL a w k l (hRetained k hk l hl))
  exact ⟨T, by simpa only [Complex.norm_real] using hT, hIntegral⟩

/-- A sufficient family estimate for the periodized symbol: the zeroth through seventh
Cartesian derivatives, scaled by the corresponding cube-width power, grow subpolynomially. -/
def SubpowerDerivativeBound (P : ℝ → ℝ) (F : ℝ → Cartesian → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K > 0, ∃ R₀ ≥ 1, ∀ R ≥ R₀, ∀ j ≤ 7, ∀ x,
    P R ^ j * ‖iteratedFDeriv ℝ j (F R) x‖ ≤ K * R ^ ε

/-- Scaled Cartesian derivative bounds supply a single coefficient budget, including when
it comes from `SubpowerDerivativeBound` for a family of retained designs. -/
theorem markedContraction_operator_scaled :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {δ M P L : ℝ}, 0 < P → M < P / 2 → 0 < L →
      ∀ (χ : AnnularCut δ M P) (c : Constants) (cut : ShearCut) (a : Component) {B : ℝ},
      (∀ j : ℕ, j ≤ 7 → ∀ x, P ^ j * ‖iteratedFDeriv ℝ j (cutSymbol χ cut L a) x‖ ≤ B) →
      ∀ (w : 𝓢(Space3, ℂ)) {C : ℝ}, 0 < C → (∀ k, ‖(𝓕 w) k‖ ≤ C) →
      ∀ (U V : Set Space3), MeasurableSet U → MeasurableSet V →
      (∀ k ∈ U, ‖k‖ ≤ M) → (∀ l ∈ V, ‖l‖ ≤ M) →
      (∀ k ∈ U, ∀ l ∈ V, w (-k-l) ≠ 0 → cartesianPair k l ∈ annuli δ M) →
      ∃ T : WaveLp →L[ℂ] WaveLp,
        ‖T‖ ≤ (‖(mixedNormalization c / L : ℝ)‖ * C) * (A * B) ∧
        ∀ v : WaveLp,
          (∀ k, Integrable (fun l => maskedKernel (markedContraction c cut L a w) U V k l * v l)
            (volume : Measure Space3)) ∧
          ⇑(T v) =ᵐ[volume] fun k => ∫ l, maskedKernel (markedContraction c cut L a w) U V k l * v l := by
  obtain ⟨A, hA, hOperator⟩ := markedContraction_operator
  refine ⟨A, hA, ?_⟩
  intro δ M P L hP hMP hL χ c cut a B hB w C hC hw U V hU hV hUpperU hUpperV hRetained
  let D (j : ℕ) : ℝ := B / P ^ j
  have hD : JetBound (cutSymbol χ cut L a) D := by
    intro j hj x
    exact (le_div_iff₀ (pow_pos hP j)).mpr (by simpa only [mul_comm] using hB j hj x)
  obtain ⟨T, hT, hIntegral⟩ :=
    hOperator hP hMP hL χ c cut a D hD w hC hw U V hU hV hUpperU hUpperV hRetained
  have h0 : D 0 = B := by simp [D]
  have h7 : P ^ 7 * D 7 = B := by
    dsimp only [D]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hP.ne')]
  exact ⟨T, by simpa only [h0, h7, max_self] using hT, hIntegral⟩

end QG.Scalar.Binding.ReceiptFarWickSymbol
