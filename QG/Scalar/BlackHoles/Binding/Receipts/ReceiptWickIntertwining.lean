import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickPhase

/-! Translation and strong intertwining for the literal receipt Wick prefixes. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Binding.ReceiptWickIntertwining

open ScalarModel ScalarModel.BH ScalarModel.BH.Body ScalarModel.Null Boson QG.Scalar.Laboratory
open QG.Recognition (wave waveBB boundedMul boundedOne bbMul)
open ReceiptCubicSquare (difference)

private abbrev White := ↥realFrameSpace

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

private theorem linear_square_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (b : HilbertBasis ℕ ℝ E) (L : E →L[ℝ] ℝ) :
    (∑' i, L (b i) ^ 2) = ‖L‖ ^ 2 := by
  let v := (InnerProductSpace.toDual ℝ E).symm L
  have hv (i : ℕ) : ⟪v, b i⟫_ℝ = L (b i) := InnerProductSpace.toDual_symm_apply
  have hn : ‖v‖ = ‖L‖ := LinearIsometryEquiv.norm_map _ _
  calc
    _ = ∑' i, ⟪v, b i⟫_ℝ * ⟪b i, v⟫_ℝ := by
      apply tsum_congr
      intro i
      have hv' : ⟪b i, v⟫_ℝ = L (b i) := (real_inner_comm _ _).trans (hv i)
      simp only [hv i, hv', pow_two]
    _ = ⟪v, v⟫_ℝ := b.tsum_inner_mul_inner v v
    _ = ‖L‖ ^ 2 := by rw [real_inner_self_eq_norm_sq, hn]

private theorem right_square_contraction (b : WhiteBasis) (B : WhiteBilinear)
    (Q : White →L[ℝ] White) (hQ : ‖Q‖ ≤ 1)
    (hB : Summable (fun ij : ℕ × ℕ => B (b ij.1) (b ij.2) ^ 2)) :
    Summable (fun ij : ℕ × ℕ => B (b ij.1) (Q (b ij.2)) ^ 2) ∧
      (∑' ij : ℕ × ℕ, B (b ij.1) (Q (b ij.2)) ^ 2) ≤
        ∑' ij : ℕ × ℕ, B (b ij.1) (b ij.2) ^ 2 := by
  let F (i j : ℕ) := B (b i) (b j) ^ 2
  let G (i j : ℕ) := B (b i) (Q (b j)) ^ 2
  have hF : Summable (fun p : ℕ × ℕ => F p.1 p.2) := hB
  have hRows (i : ℕ) : Summable (G i) := (linear_square ((B (b i)).comp Q) b).1
  have hRow (i : ℕ) : (∑' j, G i j) ≤ ∑' j, F i j := by
    have hcomp : ‖(B (b i)).comp Q‖ ≤ ‖B (b i)‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hQ (norm_nonneg (B (b i))))
    calc
      (∑' j, G i j) = ‖(B (b i)).comp Q‖ ^ 2 := linear_square_eq b ((B (b i)).comp Q)
      _ ≤ ‖B (b i)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg ((B (b i)).comp Q)) hcomp 2
      _ = ∑' j, F i j := (linear_square_eq b (B (b i))).symm
  obtain ⟨hFr, hFsum⟩ := (summable_prod_of_nonneg (fun p : ℕ × ℕ => sq_nonneg
    (B (b p.1) (b p.2)))).mp hF
  have hGsum := Summable.of_nonneg_of_le (fun i => tsum_nonneg fun j => sq_nonneg
    (B (b i) (Q (b j)))) hRow hFsum
  have hG : Summable (fun p : ℕ × ℕ => G p.1 p.2) :=
    (summable_prod_of_nonneg (fun p : ℕ × ℕ => sq_nonneg (B (b p.1) (Q (b p.2))))).mpr
      ⟨hRows, hGsum⟩
  refine ⟨hG, ?_⟩
  change (∑' p : ℕ × ℕ, G p.1 p.2) ≤ ∑' p : ℕ × ℕ, F p.1 p.2
  rw [hG.tsum_prod' hRows, hF.tsum_prod' hFr]
  exact hGsum.tsum_le_tsum hRow hFsum

private theorem square_contraction (P : WickForm) (b : WhiteBasis)
    (Q : White →L[ℝ] White) (hQ : ‖Q‖ ≤ 1) :
    Summable (fun ij : ℕ × ℕ => P.B (Q (b ij.1)) (Q (b ij.2)) ^ 2) ∧
      (∑' ij : ℕ × ℕ, P.B (Q (b ij.1)) (Q (b ij.2)) ^ 2) ≤
        ∑' ij : ℕ × ℕ, P.matrix b ij.1 ij.2 ^ 2 := by
  obtain ⟨hR, hRle⟩ := right_square_contraction b P.B Q hQ (P.hs b)
  let R : ℕ × ℕ → ℝ := fun p => P.B (b p.1) (Q (b p.2)) ^ 2
  let flip := Equiv.prodComm ℕ ℕ
  have hFlip : Summable (fun ij : ℕ × ℕ => (P.B.comp Q) (b ij.1) (b ij.2) ^ 2) := by
    simp only [ContinuousLinearMap.comp_apply, P.symm (Q (b _)) (b _)]
    change Summable (R ∘ flip)
    exact flip.summable_iff.mpr hR
  obtain ⟨hBoth, hBothle⟩ := right_square_contraction b (P.B.comp Q) Q hQ hFlip
  refine ⟨hBoth, hBothle.trans ?_⟩
  change (∑' ij : ℕ × ℕ, P.B (Q (b ij.1)) (b ij.2) ^ 2) ≤ _
  simp_rw [P.symm (Q (b _)) (b _)]
  exact (flip.tsum_eq R).le.trans hRle

private def pullback (Q : White →L[ℝ] White) (hQ : ‖Q‖ ≤ 1) (P : WickForm) : WickForm where
  B := P.B.bilinearComp Q Q
  L := P.L.comp Q
  r := P.r
  symm x y := P.symm (Q x) (Q y)
  hs b := (square_contraction P b Q hQ).1

private theorem pullback_poly (Q : White →L[ℝ] White) (hQ : ‖Q‖ ≤ 1) (P : WickForm)
    (b : WhiteBasis) {n : ℕ} (x : Fin n → ℝ) :
    (pullback Q hQ P).poly b n x =
      P.B (Q (Boson.assemble b x)) (Q (Boson.assemble b x)) + P.L (Q (Boson.assemble b x)) + P.r -
        ∑ j : Fin n, P.B (Q (b j.val)) (Q (b j.val)) := (pullback Q hQ P).poly_eq b x

private theorem pullback_moment_le (Q : White →L[ℝ] White) (hQ : ‖Q‖ ≤ 1)
    (P : WickForm) (b : WhiteBasis) : (pullback Q hQ P).moment b ≤ P.moment b := by
  have hL : ‖P.L.comp Q‖ ≤ ‖P.L‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hQ (norm_nonneg P.L))
  have hB := mul_le_mul_of_nonneg_left (square_contraction P b Q hQ).2 (by norm_num : 0 ≤ (2 : ℝ))
  have hLsq := pow_le_pow_left₀ (norm_nonneg (P.L.comp Q)) hL 2
  exact add_le_add_left (add_le_add hB hLsq) (P.r ^ 2)

private theorem pullback_sub (Q : White →L[ℝ] White) (hQ : ‖Q‖ ≤ 1) (U V : WickForm) :
    (pullback Q hQ U).sub (pullback Q hQ V) = pullback Q hQ (U.sub V) := rfl

private theorem pullback_form_tendsto {c : Constants} (A : Shear c) (b : WhiteBasis)
    (Q : White →L[ℝ] White) (hQ : ‖Q‖ ≤ 1) {d : ℕ → White}
    (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => ((pullback Q hQ (A.form (d n))).sub
      (pullback Q hQ (A.form 0))).moment b) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => WickForm.moment_nonneg _ _) (fun n => ?_) (A.form_tendsto b hd)
  rw [pullback_sub]
  exact pullback_moment_le Q hQ _ b

open private center center_eq_wick from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickPhase
open private wickCubic_sub from QG.Scalar.Laboratory.Resets.FiniteResetPolynomial

variable {c : Constants} (A : Shear c) (b : WhiteBasis)

private theorem center_eq_trace {n : ℕ} (u : Fin n → White) (x : Fin n → ℝ) :
    center A u x =
      let v := ∑ j, x j • u j
      A.A v v v - ∑ j, 3 * A.A v (u j) (u j) := by
  unfold center
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [A.even]
  ring

private theorem mapped_center_increment (Q : White →L[ℝ] White) (hQ : ‖Q‖ ≤ 1)
    {n : ℕ} (x y : Fin n → ℝ) :
    let B (i j k : Fin n) := A.A (Q (b i.val)) (Q (b j.val)) (Q (b k.val))
    wickCubic B (x + y) - wickCubic B x =
      (pullback Q hQ (A.form (Q (Boson.assemble b y)))).poly b n x := by
  dsimp only
  rw [← center_eq_wick, ← center_eq_wick, center_eq_trace, center_eq_trace, pullback_poly]
  let u := Q (Boson.assemble b x)
  let d := Q (Boson.assemble b y)
  have hmap (a : Fin n → ℝ) : (∑ j : Fin n, a j • Q (b j.val)) = Q (Boson.assemble b a) := by
    simp only [Boson.assemble, map_sum, map_smul]
  have hxy : (∑ j : Fin n, (x + y) j • Q (b j.val)) = u + d :=
    (hmap (x + y)).trans ((congrArg Q (assemble_add b x y)).trans (Q.map_add _ _))
  dsimp only
  simp only [hxy, hmap x]
  change A.A (u + d) (u + d) (u + d) - (∑ j : Fin n, 3 * A.A (u + d) (Q (b j.val)) (Q (b j.val))) -
    (A.A u u u - ∑ j : Fin n, 3 * A.A u (Q (b j.val)) (Q (b j.val))) =
      (A.form d).B u u + (A.form d).L u + (A.form d).r -
        ∑ j : Fin n, (A.form d).B (Q (b j.val)) (Q (b j.val))
  rw [A.expand]
  simp only [A.form_B, A.form_L, A.form_r, map_add, add_apply, mul_add, Finset.sum_add_distrib]
  ring

private theorem center_increment {n : ℕ} (x y : Fin n → ℝ) :
    let B (i j k : Fin n) := A.A (b i.val) (b j.val) (b k.val)
    wickCubic B (x + y) - wickCubic B x = (A.form (Boson.assemble b y)).poly b n x := by
  have hId : ‖ContinuousLinearMap.id ℝ White‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h := mapped_center_increment A b (ContinuousLinearMap.id ℝ White) hId x y
  dsimp only at h ⊢
  rw [pullback_poly] at h
  rw [(A.form (Boson.assemble b y)).poly_eq]
  simpa only [ContinuousLinearMap.id_apply] using h

private def contractedPrefix (Q : White →L[ℝ] White) (n : ℕ) : (Fin n → ℝ) → ℝ :=
  wickCubicPrefix (fun i j k => A.A (b i) (b j) (b k) - A.A (Q (b i)) (Q (b j)) (Q (b k))) n

private theorem contractedPrefix_measurable (Q : White →L[ℝ] White) (n : ℕ) :
    Measurable (contractedPrefix A b Q n) := wickCubic_measurable _

/-- Exact increment on one original Gaussian cylinder. The translated
complementary polynomial sees the projected white shift at that prefix. -/
theorem contractedPrefix_increment (Q : White →L[ℝ] White) (hQ : ‖Q‖ ≤ 1)
    {n : ℕ} (x : Fin n → ℝ) (d : White) :
    contractedPrefix A b Q n (x + readout b n d) - contractedPrefix A b Q n x =
      (A.form (Boson.project b n d)).poly b n x -
        (pullback Q hQ (A.form (Q (Boson.project b n d)))).poly b n x := by
  let C (i j k : Fin n) := A.A (b i.val) (b j.val) (b k.val)
  let D (i j k : Fin n) := A.A (Q (b i.val)) (Q (b j.val)) (Q (b k.val))
  change wickCubic (C - D) (x + readout b n d) - wickCubic (C - D) x = _
  have hsub (z : Fin n → ℝ) : wickCubic (C - D) z = wickCubic C z - wickCubic D z :=
    (wickCubic_sub C D z).symm
  rw [hsub (x + readout b n d), hsub x]
  rw [show ∀ a b c d : ℝ, a - b - (c - d) = (a - c) - (b - d) by intros; ring]
  exact congrArg₂ (· - ·) (center_increment A b x (readout b n d))
    (mapped_center_increment A b Q hQ x (readout b n d))

private def prefixUnitary {H : Hilbert} (S : Sectors H)
    (Q : White →L[ℝ] White) (t : ℝ) (n : ℕ) : Unitary H H :=
  S.cylinder b (contractedPrefix_measurable A b Q n) t

private theorem prefix_intertwines {H : Hilbert} (S : Sectors H)
    (Q : White →L[ℝ] White) (hQ : ‖Q‖ ≤ 1) {f : Amp} (hf : Amplitude f)
    (t : ℝ) (n : ℕ) (v : H.E) :
    let d := Boson.project b n (shift f)
    prefixUnitary A b S Q t n (S.displacement f v) =
      S.displacement f ((A.form d).step S b t n
        ((pullback Q hQ (A.form (Q d))).step S b (-t) n (prefixUnitary A b S Q t n v))) := by
  dsimp only
  let d := Boson.project b n (shift f)
  let D := A.form d
  let E := pullback Q hQ (A.form (Q d))
  let p := contractedPrefix A b Q n
  have hp := contractedPrefix_measurable A b Q n
  have hD := D.measurable b n
  have hE := E.measurable b n
  simp only [prefixUnitary, WickForm.step, S.cylinder_apply]
  rw [S.joint_translate b hf (bb_comp (waveBB t) hp)]
  apply congrArg (S.displacement f)
  rw [boundedMul _ (bb_comp (waveBB (-t)) hE) (bb_comp (waveBB t) hp)]
  rw [boundedMul _ (bb_comp (waveBB t) hD)
    (bbMul (bb_comp (waveBB (-t)) hE) (bb_comp (waveBB t) hp))]
  apply congrArg (fun g => (S.joint b n).bounded g v)
  funext x
  have hinc := contractedPrefix_increment A b Q hQ x (shift f)
  change p (x + readout b n (shift f)) - p x = D.poly b n x - E.poly b n x at hinc
  simp only [Function.comp_apply, Pi.mul_apply, wave, ← Complex.exp_add]
  congr 1
  change Complex.I * ((t * p (x + readout b n (shift f)) : ℝ) : ℂ) =
    Complex.I * ((t * D.poly b n x : ℝ) : ℂ) +
      (Complex.I * ((-t * E.poly b n x : ℝ) : ℂ) + Complex.I * ((t * p x : ℝ) : ℂ))
  rw [show p (x + readout b n (shift f)) = D.poly b n x - E.poly b n x + p x from
    by linarith only [hinc]]
  push_cast
  ring

private theorem pullback_zero_poly (Q : White →L[ℝ] White) (hQ : ‖Q‖ ≤ 1)
    {n : ℕ} (x : Fin n → ℝ) : (pullback Q hQ (A.form 0)).poly b n x = 0 := by
  rw [pullback_poly]
  simp only [A.form_B, A.form_L, A.form_r, map_zero, zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, sub_zero]

private theorem complement_project_tendsto (Q : White →L[ℝ] White) {d : White} (hd : Q d = 0) :
    Tendsto (fun n => Q (Boson.project b n d)) atTop (𝓝 0) := by
  change Tendsto ((⇑Q) ∘ (fun n => Boson.project b n d)) atTop (𝓝 0)
  rw [← hd]
  exact (Q.continuous.tendsto d).comp (project_tendsto b d)

/-- The complementary increment tends to zero in the variance-one Gaussian
second moment on the original cylinders. -/
theorem complementary_second_moment_tendsto (Q : White →L[ℝ] White) (hQ : ‖Q‖ ≤ 1)
    {d : White} (hd : Q d = 0) :
    Tendsto (fun n => ∫ z, ((pullback Q hQ (A.form (Q (Boson.project b n d)))).poly b n z)^2
      ∂gaussLaw 0) atTop (𝓝 0) := by
  let E (n : ℕ) := pullback Q hQ (A.form (Q (Boson.project b n d)))
  let E₀ := pullback Q hQ (A.form 0)
  refine squeeze_zero (fun n => integral_nonneg (fun z => sq_nonneg ((E n).poly b n z)))
    (fun n => ?_) (pullback_form_tendsto A b Q hQ (complement_project_tendsto b Q hd))
  have h := ((E n).sub E₀).bound b n
  simpa only [WickForm.poly_sub, E₀, pullback_zero_poly, sub_zero] using h

private theorem pullback_zero_action {H : Hilbert} (S : Sectors H)
    (Q : White →L[ℝ] White) (hQ : ‖Q‖ ≤ 1) (t : ℝ) (v : H.E) :
    (pullback Q hQ (A.form 0)).action S b t v = v := by
  apply tendsto_nhds_unique ((pullback Q hQ (A.form 0)).tendsto S b t v)
  apply tendsto_const_nhds.congr
  intro n
  rw [WickForm.step, S.cylinder_apply]
  simp only [Function.comp_def, pullback_zero_poly, wave, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  exact (boundedOne _ _).symm

/-- Every strong limit of the literal contracted prefixes intertwines all
displacements whose white shifts are killed by the complementary projection. -/
theorem intertwines_of_prefix_limit {H : Hilbert} (S : Sectors H)
    (Q : White →L[ℝ] White) (hQ : ‖Q‖ ≤ 1) {V : Unitary H H}
    (hV : ∀ v, Tendsto (fun n => prefixUnitary A b S Q (-1 / c.hbar) n v) atTop (𝓝 (V v)))
    {f : Amp} (hf : Amplitude f) (hs : Q (shift f) = 0) (v : H.E) :
    V (S.displacement f v) = A.W S b f (V v) := by
  let t := -1 / c.hbar
  let d := fun n => Boson.project b n (shift f)
  let E := fun n => pullback Q hQ (A.form (Q (d n)))
  let E₀ := pullback Q hQ (A.form 0)
  have hd : Tendsto d atTop (𝓝 (shift f)) := project_tendsto b (shift f)
  have hQd : Tendsto (fun n => Q (d n)) atTop (𝓝 0) := complement_project_tendsto b Q hs
  have hE (w : H.E) : Tendsto (fun n => (E n).step S b (-t) n w) atTop
      (𝓝 (E₀.action S b (-t) w)) :=
    E₀.step_tendsto S b (pullback_form_tendsto A b Q hQ hQd) (-t) w
  have h₁ := unitary_tendsto_apply hE (hV v)
  rw [show E₀.action S b (-t) (V v) = V v from pullback_zero_action A b S Q hQ (-t) (V v)] at h₁
  have hD (w : H.E) : Tendsto (fun n => (A.form (d n)).step S b t n w) atTop
      (𝓝 ((A.form (shift f)).action S b t w)) :=
    (A.form (shift f)).step_tendsto S b (A.form_tendsto b hd) t w
  have h₂ := unitary_tendsto_apply hD h₁
  have h₃ := ((S.displacement f).continuous.tendsto _).comp h₂
  refine tendsto_nhds_unique (hV (S.displacement f v)) (h₃.congr ?_)
  exact fun n => (prefix_intertwines A b S Q hQ hf t n v).symm

open ReceiptWhiteProjection (whiteSpan)
open private orthogonalCut from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickPhase

private def complement {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - P

private theorem complement_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (u : E) : complement P u = u - P u := rfl

private theorem complement_norm_le {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Submodule ℝ E) [K.HasOrthogonalProjection] :
    ‖complement K.starProjection‖ ≤ 1 := by
  rw [complement, ← Submodule.starProjection_orthogonal K]
  exact Kᗮ.starProjection_norm_le

variable {x : Realized c} {F : Barrier} {s : Span F} {R T a₀ a₁ : ℝ}

/-- The canonical receipt phase intertwines ordinary and cut Weyl action on
the receipt white span, with the original basis and the literal Wick limit. -/
theorem phase_intertwines (S : Sectors x.H)
    (hCut : x.θ.boundary.cut.cut = A.cut) (hBasis : x.θ.boundary.cut.basis = Boson.frame b)
    (hJoint : ∀ n, x.θ.boundary.cut.joint n = S.joint b n)
    (L : Catch s R T a₀ a₁) (H : Harmonics) (hR : 0 < R) {phase : Unitary x.H x.H}
    (hPhase : ∀ v, Tendsto (fun n : ℕ => x.J ((x.θ.boundary.cut.joint n).bounded
      (fun z => forward c.hbar 1 (wickAction x (ReceiptWhiteProjection.project L c H hR) z))
      (ordinary x v))) atTop (𝓝 (phase v)))
    {f : Amp} (hf : Amplitude f) (hs : shift f ∈ whiteSpan L c H hR) (v : x.H.E) :
    phase (x.J (S.displacement f (ordinary x v))) =
      x.J (A.W S b f (ordinary x (phase v))) := by
  let P := orthogonalCut (c := c) L H hR
  let Q := complement P
  have hQ : ‖Q‖ ≤ 1 := complement_norm_le (whiteSpan L c H hR)
  let V : Unitary x.H x.H := (x.J.trans phase).trans x.J.symm
  have hV (w : x.H.E) : Tendsto (fun n => prefixUnitary A b S Q (-1 / c.hbar) n w)
      atTop (𝓝 (V w)) := by
    apply ((x.J.symm.continuous.tendsto (phase (x.J w))).comp (hPhase (x.J w))).congr
    intro n
    simp only [Function.comp_apply, x.J.symm_apply_apply, hJoint, ordinary, prefixUnitary,
      S.cylinder_apply]
    have hfun : (fun z : Fin n → ℝ => forward c.hbar 1
        (wickAction x (ReceiptWhiteProjection.project L c H hR) z)) =
        wave (-1 / c.hbar) ∘ contractedPrefix A b Q n := by
      funext z
      rw [ReceiptWickPhase.wickAction_eq_prefix A b hCut hBasis L H hR]
      have hpoly :
          wickCubicPrefix (fun i j k => difference A P (b i) (b j) (b k)) n =
            contractedPrefix A b Q n := rfl
      rw [hpoly]
      unfold forward wave
      simp only [one_mul, Function.comp_apply]
      congr 1
      push_cast
      ring
    rw [hfun]
  have hzero : Q (shift f) = 0 := (complement_apply P (shift f)).trans
    (sub_eq_zero.mpr (((whiteSpan L c H hR).starProjection_eq_self_iff).mpr hs).symm)
  have h := intertwines_of_prefix_limit A b S Q hQ hV hf hzero (ordinary x v)
  simpa only [V, ordinary, LinearIsometryEquiv.trans_apply, x.J.apply_symm_apply] using congrArg x.J h

/-- A receipt swap with the canonical white projection conjugates the
ordinary Weyl action to the cut action on the entire retained white span. -/
theorem swap_phase_conjugates (S : Sectors x.H)
    (hCut : x.θ.boundary.cut.cut = A.cut) (hBasis : x.θ.boundary.cut.basis = Boson.frame b)
    (hJoint : ∀ n, x.θ.boundary.cut.joint n = S.joint b n)
    {L : Catch s R T a₀ a₁} {H : Harmonics} (hR : 0 < R) (W : Swap x H L)
    (hP : W.P = ReceiptWhiteProjection.project L c H hR)
    {f : Amp} (hf : Amplitude f) (hs : shift f ∈ whiteSpan L c H hR) (v : x.H.E) :
    W.phase (x.J (S.displacement f (ordinary x (W.phase.symm v)))) =
      x.J (A.W S b f (ordinary x v)) := by
  have h := phase_intertwines A b S hCut hBasis hJoint L H hR
    (by simpa only [hP] using W.wick) hf hs (W.phase.symm v)
  simpa only [W.phase.apply_symm_apply] using h

open private whiteVector from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWhiteProjection
open private negative_whiteAxis from QG.Scalar.Geometry.Normalization.RecenterShear

private theorem packet_quadrature_shift_mem (L : Catch s R T a₀ a₁) (H : Harmonics)
    (hR : 0 < R) (j : Fin L.count × Bool) :
    shift (if j.2 then Complex.I • L.packet c H j.1 else L.packet c H j.1) ∈
      whiteSpan L c H hR := by
  let f : Amp := if j.2 then Complex.I • L.packet c H j.1 else L.packet c H j.1
  let u := whiteVector L c H hR j
  have hf : Amplitude f := by
    dsimp only [f]
    split
    · exact amplitude_smul _ (ReceiptFrame.packet_valid L c H hR j.1)
    · exact ReceiptFrame.packet_valid L c H hR j.1
  have hu : u ∈ whiteSpan L c H hR := Submodule.subset_span (Set.mem_range_self j)
  have hneg : -u = shift f := by
    apply Subtype.ext
    refine frameRep_ext (u := (-u : White)) (v := shift f) ?_
    have huRep : frameRep u =ᵐ[volume] Body.whiteAxis f :=
      realFrameOfAmp_rep _ (ReceiptWhiteProjection.axis_real L c H hR j)
    calc
      frameRep (-u) =ᵐ[volume] -frameRep u := by
        have huNeg : frameRep ((-1 : ℝ) • u : White) = frameRep (-u : White) :=
          congrArg (fun w : White => frameRep w) (neg_one_smul ℝ u)
        exact (EventuallyEq.of_eq huNeg.symm).trans ((frameRep_real_smul (-1) u).trans
          (EventuallyEq.of_eq (neg_one_smul ℝ (frameRep u))))
      _ =ᵐ[volume] -Body.whiteAxis f := huRep.neg
      _ =ᵐ[volume] shiftAmp f := EventuallyEq.of_eq (negative_whiteAxis f)
      _ =ᵐ[volume] frameRep (shift f) := (shift_rep hf).symm
  exact hneg ▸ (whiteSpan L c H hR).neg_mem hu

/-- Both quadratures of every captured packet generate the retained shift
of an arbitrary complex packet combination. -/
theorem packetSum_shift_mem (L : Catch s R T a₀ a₁) (H : Harmonics) (hR : 0 < R)
    (a : Fin L.count → ℂ) :
    Amplitude (∑ i, a i • L.packet c H i) ∧
      shift (∑ i, a i • L.packet c H i) ∈ whiteSpan L c H hR := by
  classical
  have hsingle (i : Fin L.count) :
      shift (a i • L.packet c H i) ∈ whiteSpan L c H hR := by
    let f := L.packet c H i
    have hf : Amplitude f := ReceiptFrame.packet_valid L c H hR i
    have hi := amplitude_smul Complex.I hf
    have hreal : shift f ∈ whiteSpan L c H hR := packet_quadrature_shift_mem L H hR (i, false)
    have himag : shift (Complex.I • f) ∈ whiteSpan L c H hR :=
      packet_quadrature_shift_mem L H hR (i, true)
    change shift (a i • f) ∈ whiteSpan L c H hR
    rw [← Complex.re_add_im (a i), add_smul, mul_smul,
      shift_add (amplitude_smul _ hf) (amplitude_smul _ hi), shift_smul _ hf, shift_smul _ hi]
    exact (whiteSpan L c H hR).add_mem
      ((whiteSpan L c H hR).smul_mem _ hreal) ((whiteSpan L c H hR).smul_mem _ himag)
  let valid (S : Finset (Fin L.count)) :=
    Amplitude (∑ i ∈ S, a i • L.packet c H i) ∧
      shift (∑ i ∈ S, a i • L.packet c H i) ∈ whiteSpan L c H hR
  have h (S : Finset (Fin L.count)) : valid S := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [valid, Finset.sum_empty, shift_zero]
      exact ⟨zero_amplitude, (whiteSpan L c H hR).zero_mem⟩
    | @insert i S hi hS =>
      have hAi := amplitude_smul (a i) (ReceiptFrame.packet_valid L c H hR i)
      simp only [valid, Finset.sum_insert hi] at hS ⊢
      exact ⟨amplitude_add hAi hS.1,
        by
          rw [shift_add hAi hS.1]
          exact (whiteSpan L c H hR).add_mem (hsingle i) hS.2⟩
  exact h Finset.univ

end QG.Scalar.Binding.ReceiptWickIntertwining
