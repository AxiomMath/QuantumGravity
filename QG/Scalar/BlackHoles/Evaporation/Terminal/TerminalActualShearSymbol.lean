import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedPhase
import QG.Scalar.Fields.Returns.Sharp.SharpReturnShearKernel

/-! An explicit smooth-chart symbol for the installed white shear. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff Matrix.Norms.Elementwise Topology
open QG.ScalarModel QG.Boson QG.Recognition

namespace QG.Scalar.Evaporation.TerminalActualShearSymbol

open WhiteSymbol TerminalContractedPhase TerminalMarkedKernel
open private symbolCoefficient measurable_symbolCoefficient cubicKernel_eq_symbol
  shellSymbol radiusProduct symbolPrefactor norm_tensorSymbol_le
  norm_matterSymbol_le tensorConstant tensorSymbol matterSymbol matterSymbol_apply
  matterCoefficient polarizedJet from QG.Boson.Symbol
open private phaseDirection legJet from QG.Boson.Symbol.PlaneJet
open private integral_diagonal_average from QG.Boson.WhiteSymbol
open private legScale legScale_eq constantScale from QG.Boson.WhiteSymbol.Scaling
open private trilinear_eq_of_diagonal from QG.Scalar.Fields.Returns.Sharp.SharpReturnShearKernel
open private radius from QG.Boson.Dyadic
open private translatedTriple_smooth from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedPhase

set_option maxHeartbeats 1000000

/-- The explicit plane-wave coefficient, whitened, cut and symmetrized in
all three physical legs. -/
def actualSymbol (c : Constants) (cut : ShearCut) : Shell 3 → Spins 3 → ℂ :=
  WhiteSymbol.average (WhiteSymbol.scaledSymbol c cut (symbolCoefficient c))

theorem actualSymbol_measurable (c : Constants) (cut : ShearCut) (a : Spins 3) :
    Measurable (fun k => actualSymbol c cut k a) :=
  measurable_average (measurable_scaledSymbol c cut (measurable_symbolCoefficient c)) a

theorem actualSymbol_zero_of_cut_zero (c : Constants) (cut : ShearCut) {k : Shell 3}
    (hk : cut.weight k = 0) (a : Spins 3) : actualSymbol c cut k a = 0 := by
  rw [actualSymbol, average_scaledSymbol_cut, hk, Complex.ofReal_zero, zero_mul]

private theorem symbolCoefficient_bound (c : Constants) :
    ∃ C > (0 : ℝ), ∀ k : Shell 3, (∀ j, k j ≠ 0) → ∀ a,
      ‖symbolCoefficient c k a‖ ≤ C * (∑ j, ‖k j‖) / ∏ j, ‖k j‖ := by
  obtain ⟨D, hD₀, hD⟩ := polarizedJet.bound
  let B := ‖tensorConstant‖ * D + 9
  let C := (‖symbolPrefactor c‖ + 1) * B
  have hB : 0 < B := by
    dsimp [B]
    positivity
  refine ⟨C, mul_pos (by positivity) hB, fun k hk a => ?_⟩
  have hr := momentumRadius_pos hk
  have hp : 0 ≤ radiusProduct k := Finset.prod_nonneg fun j _ => norm_nonneg (k j)
  have hratio : 0 ≤ momentumRadius k / radiusProduct k := div_nonneg hr.le hp
  have hb : ‖tensorSymbol k (fun j => symbolUnit (a j)) +
      matterSymbol k (fun j => symbolUnit (a j))‖ ≤ B :=
    (norm_add_le _ _).trans (add_le_add (norm_tensorSymbol_le hD₀.le hD hr a)
      (norm_matterSymbol_le hr a))
  simp only [symbolCoefficient, shellSymbol, smul_apply, _root_.add_apply, norm_smul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hratio]
  change ‖symbolPrefactor c‖ * (momentumRadius k / radiusProduct k) *
    ‖tensorSymbol k (fun j => symbolUnit (a j)) + matterSymbol k (fun j => symbolUnit (a j))‖ ≤
    C * momentumRadius k / radiusProduct k
  rw [mul_div_assoc, mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ hratio
  exact mul_le_mul (by linarith) hb (norm_nonneg _) (by positivity)

private theorem symbolCoefficient_diagonal (c : Constants) (k : Shell 3)
    (hk : ∀ j, k j ≠ 0) (f : Amp) :
    cubicKernel c f k = ∑ a, symbolCoefficient c k a * spinProduct f k a := by
  rw [cubicKernel_eq_symbol c k f hk]
  exact symbol_basis_expansion (shellSymbol c k) (fun j => f (k j))

/-- Changing to the explicit symbol preserves the installed real
polarization and its represented Hilbert tensor for every contracted
row and white basis. -/
theorem exists_actualShear {c : Constants} (A : Shear c) :
    ∃ B : Shear c, B.cut = A.cut ∧ B.K = actualSymbol c A.cut ∧ B.A = A.A ∧
      ∀ b x, shearKernel B b x = shearKernel A b x := by
  obtain ⟨C, hC, hCbound⟩ := symbolCoefficient_bound c
  obtain ⟨D, hD, hd⟩ := dyadic_bound
  obtain ⟨M, hM, hBound⟩ := scaledSymbol_bound c hC hD hCbound hd
  let G := scaledSymbol c A.cut (symbolCoefficient c)
  let K := actualSymbol c A.cut
  let m := fun k => M * shellMajorant A.cut.first k
  have hG (a : Spins 3) : Measurable (fun k => G k a) :=
    measurable_scaledSymbol c A.cut (measurable_symbolCoefficient c) a
  have hGM (k : Shell 3) (a : Spins 3) (i : Fin 3) : ‖G k a‖ ≤ m (k i) :=
    hBound A.cut k a i
  have hm : MemLp m 2 volume := (shellMajorant_mem A.cut.first).const_mul M
  obtain ⟨U, hU, hU₁, hU₂, hUbound⟩ :=
    spin_form (actualSymbol_measurable c A.cut) (average_invariant G) hm (average_bound hGM)
  have hDiag (u : realFrameSpace) : U u u u = A.A u u u := by
    let f := frameRep u
    have hf := (frameRep_real u).1
    have hI (a : Spins 3) :
        Integrable (spinTriple (a 0) (a 1) (a 2) (fun k => G k a) f f f) :=
      spinTriple_integrable (a 0) (a 1) (a 2) (hG a) hm (fun k => hGM k a 1) hf hf hf
    have hRot (σ : Equiv.Perm (Fin 3)) (a : Spins 3) :
        Integrable (spinTriple (a 0) (a 1) (a 2) (fun k => rotate G σ k a) f f f) :=
      spinTriple_integrable (a 0) (a 1) (a 2) (measurable_rotate hG σ a) hm
        (fun k => rotate_bound hGM σ k a 1) hf hf hf
    have hDensity : cutDensity c A.cut (white c.hbar f) = fun p => ∑ a : Spins 3,
        spinTriple (a 0) (a 1) (a 2) (fun k => G k a) f f f p :=
      funext (cutDensity_scaledSymbol c A.cut (symbolCoefficient_diagonal c) f)
    calc
      U u u u = (∑ a : Spins 3, ∫ p,
          spinTriple (a 0) (a 1) (a 2) (fun k => K k a) f f f p).re := hU u u u
      _ = (∑ a : Spins 3, ∫ p,
          spinTriple (a 0) (a 1) (a 2) (fun k => G k a) f f f p).re :=
        congrArg Complex.re (integral_diagonal_average G f hI hRot)
      _ = (∫ p, cutDensity c A.cut (white c.hbar f) p).re := by
        rw [hDensity, integral_finsetSum _ fun a _ => hI a]
      _ = A.A u u u := A.diagonal u
  have hForm : U = A.A := trilinear_eq_of_diagonal U A.A hDiag hU₁ hU₂ A.swap₁ A.swap₂
  have hSquare : (Fintype.card (Spins 3) : ℝ)^2 * (∫ k, m k ^ 2) =
      contractionCost M / 2 ^ A.cut.first := by
    simp only [m, mul_pow, integral_const_mul, shellMajorant_sq A.cut.first, contractionCost]
    ring
  let B : Shear c :=
    { cut := A.cut
      C := M
      pos := hM
      K := K
      measurable := actualSymbol_measurable c A.cut
      bound := average_bound hGM
      A := U
      eval := hU
      swap₁ := hU₁
      swap₂ := hU₂
      hs := by
        rw [← hSquare]
        exact hUbound
      integrable := A.integrable
      diagonal := fun x => (A.diagonal x).trans (hDiag x).symm }
  refine ⟨B, rfl, rfl, hForm, fun b x => ?_⟩
  apply shearKernel_unique A b x
  intro y z
  rw [shearKernel_pair]
  exact congrArg (fun D : RealTrilinear realFrameSpace => D x y z) hForm

private theorem shellNorm_contDiffAt {k : Shell 3} (j : Fin 3) (hk : k j ≠ 0) :
    ContDiffAt ℝ ∞ (fun l : Shell 3 => ‖l j‖) k :=
  (contDiffAt_norm ℝ hk).comp k (contDiffAt_apply ℝ Space3 j k)

private theorem shellCoordinate_contDiffAt (k : Shell 3) (j : Fin 3) (i : Axis) :
    ContDiffAt ℝ ∞ (fun l : Shell 3 => l j i) k :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp k (contDiffAt_apply ℝ Space3 j k)

private theorem momentumRadius_contDiffAt {k : Shell 3} (hk : ∀ j, k j ≠ 0) :
    ContDiffAt ℝ ∞ momentumRadius k :=
  ContDiffAt.sum fun j _ => shellNorm_contDiffAt j (hk j)

private theorem radiusProduct_contDiffAt {k : Shell 3} (hk : ∀ j, k j ≠ 0) :
    ContDiffAt ℝ ∞ radiusProduct k := by
  change ContDiffAt ℝ ∞ (fun l : Shell 3 => ∏ j, ‖l j‖) k
  simp only [Fin.prod_univ_three]
  exact ((shellNorm_contDiffAt 0 (hk 0)).mul (shellNorm_contDiffAt 1 (hk 1))).mul
    (shellNorm_contDiffAt 2 (hk 2))

private theorem normalizedLeg_contDiffAt {k : Shell 3} (hk : ∀ j, k j ≠ 0)
    (j : Fin 3) (v : Fibre) :
    ContDiffAt ℝ ∞ (fun l : Shell 3 => normalizedLeg (momentumRadius l) (l j) v) k := by
  have hR := momentumRadius_contDiffAt hk
  have hRne := (momentumRadius_pos hk).ne'
  have hEntry : ContDiffAt ℝ ∞ (fun _ : Shell 3 => tensorEntries v) k := contDiffAt_const
  have hI : ContDiffAt ℝ ∞ (fun _ : Shell 3 => Complex.I) k := contDiffAt_const
  have hRat (i : Axis) :
      ContDiffAt ℝ ∞ (fun l : Shell 3 => ((l j i / momentumRadius l : ℝ) : ℂ)) k :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp k
      ((shellCoordinate_contDiffAt k j i).div hR hRne)
  have hPhase (i : Axis) :
      ContDiffAt ℝ ∞ (fun l : Shell 3 => phaseDirection (l j) i / momentumRadius l) k := by
    simpa only [phaseDirection, Complex.ofReal_div, mul_div_assoc] using hI.mul (hRat i)
  have hNorm :
      ContDiffAt ℝ ∞ (fun l : Shell 3 => (‖l j‖ : ℂ) / (momentumRadius l : ℂ)) k := by
    have h : ContDiffAt ℝ ∞ (fun l : Shell 3 => ((‖l j‖ / momentumRadius l : ℝ) : ℂ)) k :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp k ((shellNorm_contDiffAt j (hk j)).div hR hRne)
    simpa only [Complex.ofReal_div] using h
  simp only [normalizedLeg_apply, legJet]
  exact hEntry.prodMk ((contDiffAt_pi.mpr fun d => (hPhase d).smul hEntry).prodMk
    ((contDiffAt_pi.mpr fun e => contDiffAt_pi.mpr fun d => ((hPhase e).mul (hPhase d)).smul hEntry).prodMk
      ((hI.mul hNorm).smul hEntry)))

private theorem symbolCoefficient_contDiffAt (c : Constants) (a : Spins 3)
    {k : Shell 3} (hk : ∀ j, k j ≠ 0) :
    ContDiffAt ℝ ∞ (fun l : Shell 3 => symbolCoefficient c l a) k := by
  let v : Fin 3 → Fibre := fun j => symbolUnit (a j)
  have hR := momentumRadius_contDiffAt hk
  have hP : 0 < radiusProduct k :=
    Finset.prod_pos fun j _ => norm_pos_iff.mpr (hk j)
  have hRatio : ContDiffAt ℝ ∞ (fun l : Shell 3 => ((momentumRadius l / radiusProduct l : ℝ) : ℂ)) k :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp k (hR.div (radiusProduct_contDiffAt hk) hP.ne')
  have hLeg : ContDiffAt ℝ ∞ (fun l : Shell 3 => fun j =>
      normalizedLeg (momentumRadius l) (l j) (v j)) k :=
    contDiffAt_pi.mpr fun j => normalizedLeg_contDiffAt hk j (v j)
  have hJet := (polarizedJet.restrictScalars ℝ).contDiff (n := ∞)
  have hTensor : ContDiffAt ℝ ∞ (fun l : Shell 3 => tensorSymbol l v) k := by
    simp only [tensorSymbol, smul_apply, smul_eq_mul, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact contDiffAt_const.mul (hJet.contDiffAt.comp k hLeg)
  have hMatterCoeff (i j : Axis) :
      ContDiffAt ℝ ∞ (fun l : Shell 3 => matterCoefficient l i j) k := by
    unfold matterCoefficient
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp k
      (((shellCoordinate_contDiffAt k 1 i).div hR (momentumRadius_pos hk).ne').mul
        ((shellCoordinate_contDiffAt k 2 j).div hR (momentumRadius_pos hk).ne'))
  have hMatter : ContDiffAt ℝ ∞ (fun l : Shell 3 => matterSymbol l v) k := by
    simp only [matterSymbol_apply]
    exact contDiffAt_const.mul (ContDiffAt.sum fun i _ =>
      ContDiffAt.sum fun j _ => (hMatterCoeff i j).mul contDiffAt_const)
  simp only [symbolCoefficient, shellSymbol, smul_apply, _root_.add_apply, smul_eq_mul]
  exact (contDiffAt_const.mul hRatio).mul (hTensor.add hMatter)

/-- Both the tensor and matter parts of the explicit white symbol are
smooth where the three physical legs have positive frequency. -/
theorem actualSymbol_contDiffAt (c : Constants) (cut : ShearCut) (a : Spins 3)
    {k : Shell 3} (hk : ∀ j, k j ≠ 0) :
    ContDiffAt ℝ ∞ (fun l : Shell 3 => actualSymbol c cut l a) k := by
  have hr : 0 < radius k := by
    apply Real.sqrt_pos.mpr
    exact (sq_pos_of_pos (norm_pos_iff.mpr (hk 0))).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖k j‖) (Finset.mem_univ (0 : Fin 3)))
  have hWeight : ContDiffAt ℝ ∞ (fun l : Shell 3 => (cut.weight l : ℂ)) k :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp k (dyadicWeight_smoothAt cut hr)
  let G (l : Shell 3) (a : Spins 3) : ℂ := (legScale c l : ℂ) * symbolCoefficient c l a
  have hScale {l : Shell 3} (hl : ∀ j, l j ≠ 0) :
      ContDiffAt ℝ ∞ (fun z : Shell 3 => (legScale c z : ℂ)) l := by
    have hp : 0 < radiusProduct l := Finset.prod_pos fun j _ => norm_pos_iff.mpr (hl j)
    simp only [legScale_eq]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp l
      (contDiffAt_const.mul ((radiusProduct_contDiffAt hl).sqrt hp.ne'))
  have hPerm (σ : Equiv.Perm (Fin 3)) :
      ContDiffAt ℝ ∞ (fun l : Shell 3 => l ∘ σ) k :=
    contDiffAt_pi.mpr fun i => contDiffAt_apply ℝ Space3 (σ i) k
  have hRot (σ : Equiv.Perm (Fin 3)) :
      ContDiffAt ℝ ∞ (fun l : Shell 3 => rotate G σ l a) k := by
    have hkσ : ∀ j, (k ∘ σ) j ≠ 0 := fun j => hk (σ j)
    exact ((hScale hkσ).mul (symbolCoefficient_contDiffAt c (a ∘ σ) hkσ)).comp k (hPerm σ)
  have hAverage : ContDiffAt ℝ ∞ (fun l : Shell 3 => WhiteSymbol.average G l a) k := by
    exact contDiffAt_const.mul (ContDiffAt.sum fun σ _ => hRot σ)
  simp only [actualSymbol, average_scaledSymbol_cut]
  exact hWeight.mul hAverage

/-- The same local regularity on the actual translated momentum chart. -/
theorem actualSymbol_translated_contDiffAt (c : Constants) (cut : ShearCut)
    (a : Spins 3) (p k : Space3) (hk : ∀ j, translatedTriple (k, p) j ≠ 0) :
    ContDiffAt ℝ ∞ (fun l : Space3 => actualSymbol c cut (translatedTriple (l, p)) a) k := by
  have hChart : ContDiffAt ℝ ∞ (fun l : Space3 => translatedTriple (l, p)) k :=
    translatedTriple_smooth.contDiffAt.comp k (contDiffAt_id.prodMk contDiffAt_const)
  exact ContDiffAt.comp (f := fun l : Space3 => translatedTriple (l, p))
    (g := fun l : Shell 3 => actualSymbol c cut l a) k
    (actualSymbol_contDiffAt c cut a hk) hChart

end QG.Scalar.Evaporation.TerminalActualShearSymbol
