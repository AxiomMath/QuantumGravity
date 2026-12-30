import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptCaughtBudgets
import QG.Spectral.Unbounded
import QG.Recognition.Transport
import QG.Scalar.Laboratory.Resets.ChangedWickCovariance

/-! Finite Gaussian cylinder readings and the Stone graph on the receipt kit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Recognition QG.Spectral QG.Boson

namespace QG.Scalar.Binding.ReceiptCaughtWickReadings

open SpectralBlockSum (blockSpectrum blockSpectrum_bounded blockSpectrum_graph)
open ReceiptCaughtBudgets (WickColumns WickSquareReadings)
open ReceiptFreeCharge (coordinates)
open ReceiptPrecursorChargeRate (occupationCoordinates)
open ReceiptWickGradient (linearPart)
open ReceiptPrecursorWeylRate (compactPositionAmp)
open QG.Scalar.Laboratory (wickReadMap wickPullback wickTrace)
open private norm_lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a₁ a₂ : ℝ} {l : Catch s R T a₁ a₂} {H : Harmonics}

private def mapFibreIso {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) : lp (fun _ : ι => E) 2 →ₗᵢ[ℂ] lp (fun _ : ι => E) 2 where
  toFun v := ⟨fun i => U (v i), (lp.memℓp v).mono' fun i => (U.norm_map (v i)).le⟩
  map_add' v w := lp.ext (funext fun i => U.map_add (v i) (w i))
  map_smul' a v := lp.ext (funext fun i => U.map_smul a (v i))
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [norm_lp_sq, norm_lp_sq]
    exact tsum_congr fun i => by
      change ‖U (v i)‖ ^ 2 = ‖v i‖ ^ 2
      rw [U.norm_map])

private def mapFibreEquiv {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) : lp (fun _ : ι => E) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι => E) 2 where
  __ := mapFibreIso U
  invFun := mapFibreIso U.symm
  left_inv v := lp.ext (funext fun i => U.symm_apply_apply (v i))
  right_inv v := lp.ext (funext fun i => U.apply_symm_apply (v i))

/-- The actual equipment occupation coordinates, with the ordinary Fock
chart on each field fibre. -/
def ordinaryCoordinates (W : Swap x H l) :
    W.kit.H.E ≃ₗᵢ[ℂ] lp (fun _ : Fin l.count → ℕ => x.H.E) 2 :=
  (occupationCoordinates W).trans (mapFibreEquiv x.J.symm)

/-- The actual white-coordinate cylinder resolution, keeping all occupations
and integrating out the equipment register. -/
def caughtCylinder (W : Swap x H l) (S : Sectors x.H) (b : WhiteBasis) (n : ℕ) :
    Spectral W.kit.H (Fin n → ℝ) :=
  blockSpectrum (ordinaryCoordinates W) (fun _ => S.joint b n)

open private left_coordinates from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorChargeRate
open private swapBasis from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge

/-- The caught cylinder is exactly the ordinary bounded field test pulled
back through the actual receipt split. -/
theorem caughtCylinder_bounded (W : Swap x H l) (S : Sectors x.H) (b : WhiteBasis)
    {n : ℕ} {f : (Fin n → ℝ) → ℂ} (hf : IsBoundedBorel f) :
    (caughtCylinder W S b n).bounded f =
      W.kit.split.left.pull (carry x.J ((S.joint b n).bounded f)) := by
  ext v
  apply (ordinaryCoordinates W).injective
  apply lp.ext
  funext i
  rw [caughtCylinder, blockSpectrum_bounded _ _ hf]
  change (S.joint b n).bounded f (x.J.symm (occupationCoordinates W v i)) =
    x.J.symm (occupationCoordinates W (W.kit.split.left.pull (carry x.J ((S.joint b n).bounded f)) v) i)
  change (S.joint b n).bounded f (x.J.symm (coordinates W.kit.split (swapBasis W) v i)) =
    x.J.symm (coordinates W.kit.split (swapBasis W)
      (W.kit.split.left.pull (carry x.J ((S.joint b n).bounded f)) v) i)
  rw [left_coordinates W.kit.split (swapBasis W), carryApply, x.J.symm_apply_apply]

private def caughtPrefix (W : Swap x H l) (S : Sectors x.H) (b : WhiteBasis)
    (P : WickForm) (n : ℕ) : Spectrum W.kit.H :=
  (marginal (caughtCylinder W S b n) (P.measurable b n)).spectral

private def caughtStone (W : Swap x H l) (S : Sectors x.H) (b : WhiteBasis)
    (P : WickForm) : Spectrum W.kit.H :=
  blockSpectrum (ordinaryCoordinates W) (fun _ => P.stoneSpectrum S b)

private theorem field_resolvent (S : Sectors x.H) (b : WhiteBasis) (P : WickForm) (u : x.H.E) :
    Tendsto (fun n => (S.joint b n).bounded (inverseShift id ∘ P.poly b n) u) atTop
      (𝓝 ((P.stoneSpectrum S b).bounded (inverseShift id) u)) := by
  let B (n : ℕ) := (marginal (S.joint b n) (P.measurable b n)).spectral
  let J : ℕ → Unitary x.H x.H := fun _ => LinearIsometryEquiv.refl ℂ _
  have h : CharLimits B (P.stoneSpectrum S b) J atTop := by
    intro v t
    have h₀ := (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) (P.tendsto S b t v)
    have hB (n : ℕ) : (B n).bounded (wave t) v = P.step S b t n v := by
      dsimp only [B]
      rw [marginalBounded _ _ (waveBB t)]
      exact S.cylinder_apply b _ t v |>.symm
    change Tendsto (fun n => charFun ((B n).law v) t) atTop
      (𝓝 (charFun ((P.stoneSpectrum S b).law v) t))
    have he (M : Spectrum x.H) : charFun (M.law v) t = ⟪v, M.bounded (wave t) v⟫_ℂ := by
      rw [boundedDiag _ (waveBB t), waveChar]
    have hAct : (P.stoneSpectrum S b).bounded (wave t) v = P.action S b t v :=
      ((P.stone_action S b).1 t v).symm
    simpa only [he, hB, hAct] using h₀
  have ht := calculusLimits h (inverseContinuous continuous_id) (inverseBB continuous_id) u
  simp only [carryApply, B, marginalBounded _ _ (inverseBB continuous_id)] at ht
  exact ht

private theorem block_single {K G : Hilbert} {ι Y : Type} [DecidableEq ι] [MeasurableSpace Y]
    (U : K.E ≃ₗᵢ[ℂ] lp (fun _ : ι => G.E) 2) (E : Spectral G Y)
    {f : Y → ℂ} (hf : IsBoundedBorel f) (i : ι) (u : G.E) :
    (blockSpectrum U (fun _ => E)).bounded f (U.symm (lp.single 2 i u)) =
      U.symm (lp.single 2 i (E.bounded f u)) := by
  apply U.injective
  apply lp.ext
  funext j
  rw [blockSpectrum_bounded _ _ hf, U.apply_symm_apply, U.apply_symm_apply]
  by_cases h : j = i
  · subst j
    simp only [lp.single_apply_self]
  · simp [lp.single_apply, h]

private theorem caught_resolvent (W : Swap x H l) (S : Sectors x.H) (b : WhiteBasis)
    (P : WickForm) (v : W.kit.H.E) :
    Tendsto (fun n => (caughtPrefix W S b P n).bounded (inverseShift id) v) atTop
      (𝓝 ((caughtStone W S b P).bounded (inverseShift id) v)) := by
  let U := ordinaryCoordinates W
  refine contractionsOnTotal (directSumTotal U) _ _ (fun n v => ?_) (fun v => ?_) ?_ v
  · exact ((caughtPrefix W S b P n).bounded _).le_of_opNorm_le
      (inverseAtI_norm (caughtPrefix W S b P n)) v |>.trans_eq (one_mul _)
  · exact ((caughtStone W S b P).bounded _).le_of_opNorm_le
      (inverseAtI_norm (caughtStone W S b P)) v |>.trans_eq (one_mul _)
  rintro ⟨i, u⟩
  let _ : DecidableEq (Fin l.count → ℕ) := Classical.decEq _
  have h := ((U.symm.continuous.comp (lp.isometry_single (p := 2)
    (E := fun _ : Fin l.count → ℕ => x.H.E) i).continuous).tendsto _).comp
      (field_resolvent S b P u)
  simp only [directSumVector]
  change Tendsto (fun n => (caughtPrefix W S b P n).bounded (inverseShift id)
    (U.symm (lp.single 2 i u))) atTop
    (𝓝 ((caughtStone W S b P).bounded (inverseShift id) (U.symm (lp.single 2 i u))))
  rw [caughtStone, block_single U _ (inverseBB continuous_id)]
  refine h.congr ?_
  intro n
  rw [caughtPrefix, marginalBounded _ _ (inverseBB continuous_id), caughtCylinder,
    block_single U _ (bb_comp (inverseBB continuous_id) (P.measurable b n))]
  rfl

private theorem square_le_one_add_fourth (a : ℝ) : a ^ 2 ≤ 1 + a ^ 4 := by
  nlinarith [sq_nonneg (a ^ 2 - 1), sq_nonneg (a ^ 2)]

private theorem norm_frequency (e : ℝ) : ‖(e : ℂ)‖ = ‖e‖ := Complex.norm_real _

/-- A uniform finite-cylinder fourth moment controls the graph limit of the
literal prefix Wick operators on the full caught carrier. The finite second
moment converges to the square of the aggregate Stone output. -/
theorem wick_prefix_square_limit (W : Swap x H l) (S : Sectors x.H) (b : WhiteBasis)
    (P : WickForm) (v : W.kit.H.E) {C : ℝ}
    (h₄ : ∀ n, Integrable (fun a => (P.poly b n a) ^ (4 : ℕ)) ((caughtCylinder W S b n).law v) ∧
      (∫ a, (P.poly b n a) ^ (4 : ℕ) ∂(caughtCylinder W S b n).law v) ≤ C) :
    ∃ w : lp (fun _ : Fin l.count → ℕ => x.H.E) 2,
      (∀ i, Graph (P.stoneSpectrum S b).operator (x.J.symm (occupationCoordinates W v i)) (w i)) ∧
      Tendsto (fun n => ∫ a, (P.poly b n a) ^ (2 : ℕ) ∂(caughtCylinder W S b n).law v)
        atTop (𝓝 (‖w‖ ^ 2)) := by
  let A := caughtPrefix W S b P
  let B := caughtStone W S b P
  let f : ℝ → ℂ := Complex.ofReal
  have hf : Continuous f := Complex.continuous_ofReal
  have hFour (n : ℕ) : Integrable (fun e => ‖f e‖ ^ (4 : ℕ)) ((A n).law v) ∧
      (∫ e, ‖f e‖ ^ (4 : ℕ) ∂(A n).law v) ≤ C := by
    have hm := P.measurable b n
    have he (e : ℝ) : ‖f e‖ ^ (4 : ℕ) = e ^ 4 := by
      change ‖(e : ℂ)‖ ^ (4 : ℕ) = e ^ 4
      rw [norm_frequency, Real.norm_eq_abs]
      calc
        _ = (|e| ^ 2) ^ 2 := by ring
        _ = _ := by rw [sq_abs]; ring
    simp_rw [he]
    change Integrable (fun e : ℝ => e ^ (4 : ℕ))
      (((caughtCylinder W S b n).law v).map (P.poly b n)) ∧
        (∫ e, e ^ (4 : ℕ) ∂((caughtCylinder W S b n).law v).map (P.poly b n)) ≤ C
    have hp : Measurable (fun e : ℝ => e ^ (4 : ℕ)) := measurable_id.pow_const 4
    constructor
    · exact (integrable_map_measure hp.aestronglyMeasurable hm.aemeasurable).mpr (h₄ n).1
    · rw [integral_map hm.aemeasurable hp.aestronglyMeasurable]
      exact (h₄ n).2
  have hTwo (n : ℕ) :
      Integrable (fun e => ‖f e‖ ^ (2 : ℕ)) ((A n).law v) := by
    let := (A n).finite v
    refine ((integrable_const (1 : ℝ)).add (hFour n).1).mono'
      (hf.measurable.norm.pow_const 2).aestronglyMeasurable ?_
    exact ae_of_all _ fun e => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact square_le_one_add_fourth _
  choose y hy using fun n => graphExists.mp (((A n).domain f hf.measurable v).mpr (hTwo n))
  have hQuad (n : ℕ) : ‖y n‖ ^ 2 =
      ∫ a, (P.poly b n a) ^ (2 : ℕ) ∂(caughtCylinder W S b n).law v := by
    rw [graphNorm (A n) hf.measurable (hy n)]
    change (∫ e, ‖f e‖ ^ (2 : ℕ) ∂((caughtCylinder W S b n).law v).map (P.poly b n)) = _
    rw [integral_map (P.measurable b n).aemeasurable (hf.measurable.norm.pow_const 2).aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ fun a => by
      change ‖(P.poly b n a : ℂ)‖ ^ 2 = (P.poly b n a) ^ 2
      rw [norm_frequency, Real.norm_eq_abs, sq_abs]
  have hm (n : ℕ) : ‖y n‖ ^ 2 ≤ ‖v‖ ^ 2 + C := by
    let := (A n).finite v
    rw [graphNorm (A n) hf.measurable (hy n)]
    calc
      _ ≤ ∫ e, 1 + ‖f e‖ ^ (4 : ℕ) ∂(A n).law v :=
        integral_mono_ae (hTwo n) ((integrable_const _).add (hFour n).1)
          (ae_of_all _ fun e => square_le_one_add_fourth _)
      _ ≤ _ := by
        rw [integral_add (integrable_const _) (hFour n).1, integral_const, smul_eq_mul, mul_one,
          lawMass (A n) v]
        exact add_le_add_right (hFour n).2 _
  have hGraph (n : ℕ) : ‖y n‖ ≤ Real.sqrt (‖v‖ ^ 2 + C) :=
    (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans (hm n))).mpr (hm n)
  obtain ⟨z, hz, _⟩ := unboundedLimitBound (caught_resolvent W S b P) hf
    (show Tendsto (fun _ : ℕ => v) atTop (𝓝 v) from tendsto_const_nhds)
    (Frequently.of_forall fun n => ⟨y n, hy n, hGraph n⟩)
  have ht := unboundedGraphLimitsOfFourthMoment (caught_resolvent W S b P) hf
    (tendsto_const_nhds (x := v)) (Eventually.of_forall hy) hz (Eventually.of_forall hFour)
  let U := ordinaryCoordinates W
  refine ⟨U z, (blockSpectrum_graph U _ hf.measurable v z).mp hz, ?_⟩
  rw [U.norm_map]
  exact (ht.norm.pow 2).congr hQuad


/-- One finite conditional Gaussian cylinder, including the white mean. -/
def affineRead {n : ℕ} (G : Fin n → Fin n → ℝ) (z t : Fin n → ℝ) : Fin n → ℝ :=
  wickReadMap G t + z

private def transformedLinear {n : ℕ} (P : WickForm) (b : WhiteBasis)
    (G : Fin n → Fin n → ℝ) (z : Fin n → ℝ) (a : Fin n) : ℝ :=
  ∑ i, (P.translated (Boson.assemble b z)).linear b i.val * G i a

private def transformedConstant {n : ℕ} (P : WickForm) (b : WhiteBasis)
    (G : Fin n → Fin n → ℝ) (z : Fin n → ℝ) : ℝ :=
  wickTrace G (fun i j => P.matrix b i.val j.val) + (P.translated (Boson.assemble b z)).r

/-- The contracted second moment of the original normal-ordered polynomial.
The deterministic term includes the trace correction and displacement. -/
def gaussianSquare {n : ℕ} (P : WickForm) (b : WhiteBasis)
    (G : Fin n → Fin n → ℝ) (z : Fin n → ℝ) : ℝ :=
  2 * (∑ a, ∑ d, (wickPullback G (fun i j => P.matrix b i.val j.val) a d) ^ 2) +
    (∑ a, transformedLinear P b G z a ^ 2) + transformedConstant P b G z ^ 2

private theorem affine_poly_eq {n : ℕ} (P : WickForm) (b : WhiteBasis)
    (G : Fin n → Fin n → ℝ) (z t : Fin n → ℝ) :
    P.poly b n (affineRead G z t) =
      wickPoly (wickPullback G (fun i j => P.matrix b i.val j.val))
        (transformedLinear P b G z) (transformedConstant P b G z) t := by
  let Q := P.translated (Boson.assemble b z)
  have hs := P.poly_translate b (wickReadMap G t) (Boson.assemble b z)
  simp only [Boson.project, readout_assemble] at hs
  change P.poly b n (affineRead G z t) = Q.poly b n (wickReadMap G t) at hs
  rw [hs]
  change wickPoly (fun i j : Fin n => P.matrix b i.val j.val) (fun i => Q.linear b i.val)
    Q.r (wickReadMap G t) = _
  have hl : wickLinear (fun i : Fin n => Q.linear b i.val) (wickReadMap G t) =
      wickLinear (transformedLinear P b G z) t := by
    simp only [wickLinear, wickReadMap, transformedLinear, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by dsimp [Q]; ring
  simp only [wickPoly, QG.Scalar.Laboratory.wickQuad_changed_eq, hl, transformedConstant]
  dsimp [Q]
  ring

/-- The finite Gaussian operator square is its full contraction, for an
arbitrary covariance factor, including a singular one. -/
theorem affine_gaussian_wick_square {n : ℕ} (P : WickForm) (b : WhiteBasis)
    (G : Fin n → Fin n → ℝ) (z : Fin n → ℝ) :
    (∫ t, (P.poly b n (affineRead G z t)) ^ (2 : ℕ) ∂gaussLaw 0) = gaussianSquare P b G z := by
  simp only [affine_poly_eq, gaussianSquare]
  exact wickPoly_sq _ _ _ (QG.Scalar.Laboratory.wickPullback_symmetric G _
    (fun i j => P.symm (b i.val) (b j.val)))

variable {Λ : Type} [MeasurableSpace Λ]

/-- The conditional Gaussian data for all real white prefixes of the same
caught vector. The law field identifies bounded cylinder tests, before
any unbounded Wick reading or limit is taken. The label measure can mix
different components without normalizing their individual occupations. -/
structure GaussianCylinders (μ : Measure Λ) (W : Swap x H l) (S : Sectors x.H)
    (b : WhiteBasis) (v : W.kit.H.E) where
  mean : ∀ n, Λ → Fin n → ℝ
  factor : ∀ n, Λ → Fin n → Fin n → ℝ
  measurable_read : ∀ n, Measurable
    (fun p : Λ × (Fin n → ℝ) => affineRead (factor n p.1) (mean n p.1) p.2)
  cylinder_law : ∀ n, (caughtCylinder W S b n).law v =
    (μ.prod (gaussLaw 0)).map
      (fun p : Λ × (Fin n → ℝ) => affineRead (factor n p.1) (mean n p.1) p.2)

/-- The Gaussian characteristic of the displaced cylinder, with the sign
of the actual white Weyl test. -/
def affineCharacteristic {n : ℕ} (a : Fin n → ℝ) (G : Fin n → Fin n → ℝ)
    (z : Fin n → ℝ) : ℂ :=
  Complex.exp (-Complex.I * (∑ i, a i * z i : ℝ) -
    ((∑ j, (∑ i, a i * G i j) ^ 2 : ℝ) : ℂ) / 2)

private theorem integral_affine_character {n : ℕ} (a : Fin n → ℝ) (G : Fin n → Fin n → ℝ)
    (z : Fin n → ℝ) :
    (∫ t, gaussChar a (affineRead G z t) ∂gaussLaw 0) = affineCharacteristic a G z := by
  let a' (j : Fin n) := ∑ i, a i * G i j
  have h (t : Fin n → ℝ) : gaussChar a (affineRead G z t) =
      gaussChar a' t * Complex.exp (-Complex.I * (∑ i, a i * z i : ℝ)) := by
    have hd : (∑ i, a i * (affineRead G z t) i) =
        (∑ i, a' i * t i) + ∑ i, a i * z i := by
      simp only [affineRead, Pi.add_apply, mul_add, Finset.sum_add_distrib, wickReadMap,
        Finset.mul_sum, a', Finset.sum_mul]
      rw [Finset.sum_comm]
      exact congrArg (· + ∑ i, a i * z i) (Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring)
    rw [gaussChar, hd, Complex.ofReal_add, mul_add, Complex.exp_add]
    rfl
  simp_rw [h]
  rw [integral_mul_const, gauss_integral, ← Complex.exp_add]
  unfold affineCharacteristic
  congr 1
  simp [a']
  ring

/-- Finite conditional mean and covariance readings can be installed using
only bounded ordinary Weyl tests on the exact caught joint vector. -/
def GaussianCylinders.of_characteristic (μ : Measure Λ) [IsFiniteMeasure μ]
    (W : Swap x H l) (S : Sectors x.H) (b : WhiteBasis) (v : W.kit.H.E)
    (z : ∀ n, Λ → Fin n → ℝ) (G : ∀ n, Λ → Fin n → Fin n → ℝ)
    (hm : ∀ n, Measurable (fun p : Λ × (Fin n → ℝ) => affineRead (G n p.1) (z n p.1) p.2))
    (h : ∀ n (a : Fin n → ℝ),
      ev v (W.kit.split.left.pull (carry x.J (unitaryOp (S.M (Boson.assemble b a))))) =
        ∫ t, affineCharacteristic a (G n t) (z n t) ∂μ) :
    GaussianCylinders μ W S b v := by
  refine ⟨z, G, hm, ?_⟩
  intro n
  let E := caughtCylinder W S b n
  let ν := μ.prod (gaussLaw (0 : Fin n → ℝ))
  let g := fun p : Λ × (Fin n → ℝ) => affineRead (G n p.1) (z n p.1) p.2
  let := E.finite v
  change E.law v = ν.map g
  apply gaussDetermines n
  intro a
  have hTest : E.bounded (gaussChar a) =
      W.kit.split.left.pull (carry x.J (unitaryOp (S.M (Boson.assemble b a)))) := by
    rw [caughtCylinder_bounded W S b (gaussBB a)]
    congr 2
    ext u
    exact S.joint_M b n a u
  rw [← boundedDiag E (gaussBB a), hTest]
  change ev v _ = _
  rw [h n a, integral_map (hm n).aemeasurable (gaussBB a).1.aestronglyMeasurable]
  have hi : Integrable (gaussChar a ∘ g) ν :=
    bbInt ν (bb_comp (f := gaussChar a) (g := g) (gaussBB a) (hm n))
  change _ = ∫ p, (gaussChar a ∘ g) p ∂ν
  rw [integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ fun t => (integral_affine_character a (G n t) (z n t)).symm)

variable {μ : Measure Λ}

/-- This control concerns degree at most eight at finite cylinder level.
It tests the supplied mixture before taking any Stone graph limit. -/
def GaussianFourthControl {W : Swap x H l} {S : Sectors x.H} {b : WhiteBasis} {v : W.kit.H.E}
    (G : GaussianCylinders μ W S b v) (P : WickForm) (C : ℝ) : Prop :=
  ∀ n, let g := fun p : Λ × (Fin n → ℝ) =>
      P.poly b n (affineRead (G.factor n p.1) (G.mean n p.1) p.2) ^ (4 : ℕ)
    Integrable g (μ.prod (gaussLaw 0)) ∧ (∫ p, g p ∂μ.prod (gaussLaw 0)) ≤ C

private theorem GaussianCylinders.fourth {W : Swap x H l} {S : Sectors x.H}
    {b : WhiteBasis} {v : W.kit.H.E} (G : GaussianCylinders μ W S b v)
    (P : WickForm) {C : ℝ} (h : GaussianFourthControl G P C) (n : ℕ) :
    Integrable (fun a => (P.poly b n a) ^ (4 : ℕ)) ((caughtCylinder W S b n).law v) ∧
      (∫ a, (P.poly b n a) ^ (4 : ℕ) ∂(caughtCylinder W S b n).law v) ≤ C := by
  rw [G.cylinder_law n]
  have hm := (P.measurable b n).pow_const 4
  exact ⟨(integrable_map_measure hm.aestronglyMeasurable (G.measurable_read n).aemeasurable).mpr
      (h n).1,
    (integral_map (G.measurable_read n).aemeasurable hm.aestronglyMeasurable).trans_le (h n).2⟩

private theorem integrable_square_of_fourth {Y : Type} [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {g : Y → ℝ} (hg : Measurable g)
    (h₄ : Integrable (fun a => g a ^ (4 : ℕ)) ν) :
    Integrable (fun a => g a ^ (2 : ℕ)) ν :=
  ((integrable_const (1 : ℝ)).add h₄).mono'
    (hg.pow_const 2).aestronglyMeasurable (ae_of_all _ fun a => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact square_le_one_add_fourth _)

variable [SFinite μ]

private theorem integral_map_prod_of_fourth
    {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {β : Measure Y} {τ : Measure Z} [SFinite β] [IsFiniteMeasure τ]
    {g : Λ × Y → Z} (hg : Measurable g) (p : Z → ℝ) (hp : Measurable p)
    (hLaw : τ = (μ.prod β).map g)
    (h₄ : Integrable (fun a => p a ^ (4 : ℕ)) τ) :
    (∫ a, p a ^ (2 : ℕ) ∂τ) = ∫ z, ∫ t, p (g (z, t)) ^ (2 : ℕ) ∂β ∂μ := by
  have hi := integrable_square_of_fourth hp h₄
  rw [hLaw] at hi ⊢
  rw [integral_map hg.aemeasurable (hp.pow_const 2).aestronglyMeasurable]
  exact integral_prod _ (hi.comp_measurable hg)

private theorem GaussianCylinders.second {W : Swap x H l} {S : Sectors x.H}
    {b : WhiteBasis} {v : W.kit.H.E} (G : GaussianCylinders μ W S b v)
    (P : WickForm) {C : ℝ} (h : GaussianFourthControl G P C) (n : ℕ) :
    (∫ a, (P.poly b n a) ^ (2 : ℕ) ∂(caughtCylinder W S b n).law v) =
      ∫ z, gaussianSquare P b (G.factor n z) (G.mean n z) ∂μ := by
  let ν := (caughtCylinder W S b n).law v
  let _ : IsFiniteMeasure ν := (caughtCylinder W S b n).finite v
  change (∫ a, (P.poly b n a) ^ (2 : ℕ) ∂ν) = _
  calc
    _ = ∫ z, ∫ t, (P.poly b n (affineRead (G.factor n z) (G.mean n z) t)) ^ (2 : ℕ)
          ∂gaussLaw 0 ∂μ :=
      integral_map_prod_of_fourth (μ := μ) (τ := ν) (G.measurable_read n) (P.poly b n)
        (P.measurable b n) (G.cylinder_law n) (G.fourth P h n).1
    _ = _ := integral_congr_ae (ae_of_all _ fun z =>
      affine_gaussian_wick_square P b (G.factor n z) (G.mean n z))

/-- Finite covariance factors and the fourth-moment control determine the
Stone square reading on the caught occupation fibres. This uses the same
conditional mixture for the two Wick generators. -/
theorem wickSquareReadings_of_caught_gaussian (W : Swap x H l) (A : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (f : Amp) {v : W.kit.H.E} (G : GaussianCylinders μ W S b v)
    {Cq Cr : ℝ}
    (hq : GaussianFourthControl G (A.form (shift f)).quadraticPart Cq)
    (hr : GaussianFourthControl G (linearPart (A.form (shift f))) Cr) :
    let Q := (A.form (shift f)).quadraticPart
    let L := linearPart (A.form (shift f))
    ∃ q r, WickSquareReadings W A S b f v q r ∧
      Tendsto (fun n => ∫ z, gaussianSquare Q b (G.factor n z) (G.mean n z) ∂μ) atTop (𝓝 q) ∧
      Tendsto (fun n => ∫ z, gaussianSquare L b (G.factor n z) (G.mean n z) ∂μ) atTop (𝓝 r) := by
  intro Q L
  obtain ⟨q, hqGraph, hqLim⟩ := wick_prefix_square_limit W S b Q v (G.fourth Q hq)
  obtain ⟨r, hrGraph, hrLim⟩ := wick_prefix_square_limit W S b L v (G.fourth L hr)
  exact ⟨‖q‖ ^ 2, ‖r‖ ^ 2, ⟨⟨q, r, hqGraph, hrGraph⟩, rfl, rfl⟩,
    hqLim.congr (G.second Q hq), hrLim.congr (G.second L hr)⟩

/-- At the canonical dates the finite conditional Gaussian supplier is tied
to the exact launch and receipt instrument at time `T * R^3`. -/
theorem dated_wickSquareReadings_of_caught_gaussian
    {w : Field x} {f : Factors x} {J : ℝ} (B : Canonical.BH.System w f J F)
    (W : Swap x B.H l) (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    {θ : ℝ} (hθ : 0 < θ) (hR : 0 < R) (pulse physical : Bool) (hdate : T = 100 ∨ T = 120)
    (hG : (T = 100 ∨ T = 120) →
      GaussianCylinders μ W S b (W.finish physical (Canonical.BH.actual B.pair w pulse R (T * R ^ 3)))) :
    let v := W.finish physical (Canonical.BH.actual B.pair w pulse R (T * R ^ 3))
    let f := compactPositionAmp c B.H hθ hR
    let G := hG hdate
    let Q := (A.form (shift f)).quadraticPart
    let L := linearPart (A.form (shift f))
    ∀ {Cq Cr q r : ℝ}, GaussianFourthControl G Q Cq → GaussianFourthControl G L Cr →
      Tendsto (fun n => ∫ z, gaussianSquare Q b (G.factor n z) (G.mean n z) ∂μ) atTop (𝓝 q) →
      Tendsto (fun n => ∫ z, gaussianSquare L b (G.factor n z) (G.mean n z) ∂μ) atTop (𝓝 r) →
      WickSquareReadings W A S b f v q r := by
  intro v f G Q L Cq Cr q r hq hr hqLim hrLim
  obtain ⟨q', r', h, hq', hr'⟩ := wickSquareReadings_of_caught_gaussian W A S b f G hq hr
  rwa [tendsto_nhds_unique hqLim hq', tendsto_nhds_unique hrLim hr']

end QG.Scalar.Binding.ReceiptCaughtWickReadings
