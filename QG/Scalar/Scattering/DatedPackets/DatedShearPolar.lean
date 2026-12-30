import QG.Scalar.Scattering.DatedPackets.FastShearPrice
import QG.Scalar.Scattering.Products.OrderedAxis
import QG.Scalar.Scattering.Products.OrderedRemovalLinear

/-! Complex polarization of the physical shear on three ordered single-particle inputs. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private orderedInsert_add orderedInsert_smul
  from QG.Scalar.Scattering.Products.OrderedRemovalLinear

private def datedShearValue (K : Shell 3 → Spins 3 → ℂ) (f g h : Amp) : ℂ :=
  ∑ a : Spins 3, ∫ z, spinTriple (a 0) (a 1) (a 2) (fun k => K k a) f g h z

private theorem datedShearValue_congr (K : Shell 3 → Spins 3 → ℂ) {f f' g g' h h' : Amp}
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') (hh : h =ᵐ[volume] h') :
    datedShearValue K f g h = datedShearValue K f' g' h' :=
  Finset.sum_congr rfl fun a _ =>
    integral_congr_ae (spinTriple_congr_ae (a 0) (a 1) (a 2) (fun k => K k a) hf hg hh)

private theorem datedShear_plane_neg (z : Space3 × Space3) : planeTriple (-z) = -planeTriple z := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · change -(-z.1) - -z.2 = -(-z.1 - z.2)
    abel

private theorem datedShearValue_reflect (K : Shell 3 → Spins 3 → ℂ) (f g h : Amp) :
    datedShearValue (fun k a => conj (K (-k) a)) f g h =
      conj (datedShearValue K (realMate f) (realMate g) (realMate h)) := by
  let R := MeasurableEquiv.neg (Space3 × Space3)
  have hR : MeasurePreserving R volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure Space3)).prod
      (Measure.measurePreserving_neg (volume : Measure Space3))
  simp only [datedShearValue, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_conj, ← hR.integral_comp' (fun z => conj (spinTriple (a 0) (a 1) (a 2)
    (fun k => K k a) (realMate f) (realMate g) (realMate h) z))]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  change _ = conj (spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
    (realMate f) (realMate g) (realMate h) (-z))
  simp only [spinTriple, datedShear_plane_neg, Prod.fst_neg, Prod.snd_neg, map_mul,
    realMate, Complex.conj_conj, neg_neg]
  congr 3
  abel

private theorem datedShearValue_average {K J : Shell 3 → Spins 3 → ℂ} {f g h : Amp}
    (hK : ∀ a : Spins 3, Integrable (spinTriple (a 0) (a 1) (a 2) (fun k => K k a) f g h))
    (hJ : ∀ a : Spins 3, Integrable (spinTriple (a 0) (a 1) (a 2) (fun k => J k a) f g h)) :
    datedShearValue (fun k a => (K k a + J k a) / 2) f g h =
      (datedShearValue K f g h + datedShearValue J f g h) / 2 := by
  unfold datedShearValue
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_add (hK a) (hJ a), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [spinTriple]
  ring

private theorem datedShearValue_linear (K : Shell 3 → Spins 3 → ℂ)
    (hInt : ∀ {f g h : Amp}, Amplitude f → Amplitude g → Amplitude h → ∀ a : Spins 3,
      Integrable (spinTriple (a 0) (a 1) (a 2) (fun k => K k a) f g h))
    {f g h w : Amp} (hf : Amplitude f) (hg : Amplitude g) (hh : Amplitude h) (hw : Amplitude w) :
    (datedShearValue K (Complex.I • w + f) g h =
        Complex.I * datedShearValue K w g h + datedShearValue K f g h) ∧
    (datedShearValue K f (Complex.I • w + g) h =
        Complex.I * datedShearValue K f w h + datedShearValue K f g h) ∧
    (datedShearValue K f g (Complex.I • w + h) =
        Complex.I * datedShearValue K f g w + datedShearValue K f g h) := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold datedShearValue <;>
    rw [Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl fun a _ => ?_
  · rw [← integral_const_mul, ← integral_add ((hInt hw hg hh a).const_mul _) (hInt hf hg hh a)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [spinTriple, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [← integral_const_mul, ← integral_add ((hInt hf hw hh a).const_mul _) (hInt hf hg hh a)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [spinTriple, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [← integral_const_mul, ← integral_add ((hInt hf hg hw a).const_mul _) (hInt hf hg hh a)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [spinTriple, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem datedShear_frame_sum {f : Amp} (hf : Amplitude f) :
    ∃ r i : realFrameSpace, f =ᵐ[volume] Complex.I • frameRep i + frameRep r := by
  let r := (2 : ℝ)⁻¹ • shift (undoScalar (Complex.I • f))
  let i := (2 : ℝ)⁻¹ • shift (undoScalar f)
  have hr := (frameRep_real_smul ((2 : ℝ)⁻¹) (shift (undoScalar (Complex.I • f)))).trans
    ((shift_rep (undo_valid (amplitude_smul Complex.I hf))).const_smul ((2 : ℝ)⁻¹))
  have hi := (frameRep_real_smul ((2 : ℝ)⁻¹) (shift (undoScalar f))).trans
    ((shift_rep (undo_valid hf)).const_smul ((2 : ℝ)⁻¹))
  refine ⟨r, i, EventuallyEq.trans ?_ (((hi.const_smul Complex.I).add hr).symm)⟩
  refine ae_of_all _ fun k => ?_
  funext a
  simp only [Pi.add_apply, Pi.smul_apply, shiftAmp, rotate_undo, mate_smul_apply, Complex.conj_I,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_eq_mul, Pi.sub_apply]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem datedShear_zero_of_frame (F : Amp → ℂ)
    (hCongr : ∀ {a b : Amp}, Amplitude a → Amplitude b → a =ᵐ[volume] b → F a = F b)
    (hLinear : ∀ {a b : Amp}, Amplitude a → Amplitude b →
      F (Complex.I • a + b) = Complex.I * F a + F b)
    (hFrame : ∀ u : realFrameSpace, F (frameRep u) = 0) {a : Amp} (ha : Amplitude a) :
    F a = 0 := by
  obtain ⟨r, i, hRep⟩ := datedShear_frame_sum ha
  have hr := (frameRep_real r).1
  have hi := (frameRep_real i).1
  rw [hCongr ha (amplitude_add (amplitude_smul _ hi) hr) hRep, hLinear hi hr,
    hFrame, hFrame, mul_zero, zero_add]

variable {c : Constants} {x : Realized c}

set_option maxHeartbeats 900000 in
/-- The ordered join on three complex packets uses the reflected real shear kernel. -/
theorem datedShear_polar (p : Packets x) {S : Sectors x.H} {A : Shear c} {T : Op x.H}
    (hT : OrderedVertex S A T) (hF : x.F = S.fock c.hbar) {f g u : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (hu : Amplitude u) :
    ⟪p.single u, (orderedOpening S T).adjoint (orderedPure (p.single f) (p.single g))⟫_ℂ =
      6/(c.hbar : ℂ) * ∑ a : Spins 3, ∫ z, spinTriple (a 0) (a 1) (a 2)
        (fun k => (fastShear_kernel c A.cut k a + conj (fastShear_kernel c A.cut (-k) a))/2)
        (rotateScalar f) (rotateScalar g) (realMate (rotateScalar u)) z := by
  obtain ⟨B, _, hPhysical⟩ := fastShear_physical c
  obtain ⟨hKm, hKb, hEval⟩ := hPhysical A
  let K := fastShear_kernel c A.cut
  let J (k : Shell 3) (a : Spins 3) := conj (K (-k) a)
  let M (k : Shell 3) (a : Spins 3) := (K k a + J k a) / 2
  have hJm (a : Spins 3) : Measurable (fun k => J k a) :=
    Complex.continuous_conj.measurable.comp ((hKm a).comp measurable_neg)
  have hJb (k : Shell 3) (a : Spins 3) (i : Fin 3) :
      ‖J k a‖ ≤ B * shellMajorant A.cut.first (k i) := by
    simpa only [J, Complex.norm_conj, Pi.neg_apply, shellMajorant, norm_neg] using hKb (-k) a i
  have hMajorant := (shellMajorant_mem A.cut.first).const_mul B
  have hKInt {a b d : Amp} (ha : Amplitude a) (hb : Amplitude b) (hd : Amplitude d)
      (s : Spins 3) : Integrable (spinTriple (s 0) (s 1) (s 2) (fun k => K k s) a b d) :=
    spinTriple_integrable _ _ _ (hKm s) hMajorant (fun k => hKb k s 1) ha hb hd
  have hJInt {a b d : Amp} (ha : Amplitude a) (hb : Amplitude b) (hd : Amplitude d)
      (s : Spins 3) : Integrable (spinTriple (s 0) (s 1) (s 2) (fun k => J k s) a b d) :=
    spinTriple_integrable _ _ _ (hJm s) hMajorant (fun k => hJb k s 1) ha hb hd
  have hInt {a b d : Amp} (ha : Amplitude a) (hb : Amplitude b) (hd : Amplitude d)
      (s : Spins 3) : Integrable (spinTriple (s 0) (s 1) (s 2) (fun k => M k s) a b d) := by
    refine (((hKInt ha hb hd s).add (hJInt ha hb hd s)).const_mul (2 : ℂ)⁻¹).congr ?_
    refine ae_of_all _ fun z => ?_
    simp only [Pi.add_apply, M, spinTriple, div_eq_mul_inv]
    ring
  let P (a : Amp) := p.single (undoScalar a)
  let C : ℂ := 6/(c.hbar : ℂ)
  let D (a b d : Amp) :=
    ⟪P (realMate d), (orderedOpening S T).adjoint (orderedPure (P a) (P b))⟫_ℂ -
      C * datedShearValue M a b d
  have hP {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) (he : a =ᵐ[volume] b) :
      P a = P b :=
    (single_eq_iff p (undo_valid ha) (undo_valid hb)).mpr (undo_congr he)
  have hCongr {a a' b b' d d' : Amp} (ha : Amplitude a) (ha' : Amplitude a')
      (hb : Amplitude b) (hb' : Amplitude b') (hd : Amplitude d) (hd' : Amplitude d')
      (hₐ : a =ᵐ[volume] a') (hᵦ : b =ᵐ[volume] b') (h𝒹 : d =ᵐ[volume] d') :
      D a b d = D a' b' d' := by
    simp only [D, hP ha ha' hₐ, hP hb hb' hᵦ, hP (mate_valid hd) (mate_valid hd') (realMate_congr h𝒹),
      datedShearValue_congr M hₐ hᵦ h𝒹]
  have hPLinear {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) (γ : ℂ) :
      P (γ • a + b) = γ • P a + P b := by
    simp only [P, undo_add, undo_smul, single_linear p (undo_valid ha) (undo_valid hb)]
  have hLinear {a b d w : Amp} (ha : Amplitude a) (hb : Amplitude b)
      (hd : Amplitude d) (hw : Amplitude w) :
      (D (Complex.I • w + a) b d = Complex.I * D w b d + D a b d) ∧
      (D a (Complex.I • w + b) d = Complex.I * D a w d + D a b d) ∧
      (D a b (Complex.I • w + d) = Complex.I * D a b w + D a b d) := by
    obtain ⟨h₁, h₂, h₃⟩ := datedShearValue_linear M (fun ha hb hd => hInt ha hb hd) ha hb hd hw
    refine ⟨?_, ?_, ?_⟩
    · simp only [D, hPLinear hw ha, ← orderedInsert_apply, orderedInsert_add, orderedInsert_smul,
        add_apply, smul_apply, map_add, map_smul,
        inner_add_right, inner_smul_right, h₁]
      ring
    · simp only [D, hPLinear hw hb, ← orderedInsert_apply, map_add, map_smul, inner_add_right,
        inner_smul_right, h₂]
      ring
    · simp only [D, mate_add_apply, mate_smul_apply, hPLinear (mate_valid hw) (mate_valid hd),
        inner_add_left, inner_smul_left, Complex.conj_conj, h₃]
      ring
  have hFrame (a b d : realFrameSpace) : D (frameRep a) (frameRep b) (frameRep d) = 0 := by
    have hA : P (frameRep a) = orderedPower S 1 a := (orderedPower_single p S hF a).symm
    have hB : P (frameRep b) = orderedPower S 1 b := (orderedPower_single p S hF b).symm
    have hD : P (realMate (frameRep d)) = orderedPower S 1 d :=
      (hP (mate_valid (frameRep_real d).1) (frameRep_real d).1 (frameRep_real d).2).trans
        (orderedPower_single p S hF d).symm
    have hVal : datedShearValue M (frameRep a) (frameRep b) (frameRep d) = (A.A a b d : ℂ) := by
      have ha := frameRep_real a
      have hb := frameRep_real b
      have hd := frameRep_real d
      change datedShearValue (fun k s => (K k s + J k s) / 2) _ _ _ = _
      rw [datedShearValue_average (hKInt ha.1 hb.1 hd.1) (hJInt ha.1 hb.1 hd.1)]
      change (_ + datedShearValue (fun k s => conj (K (-k) s)) _ _ _) / 2 = _
      rw [datedShearValue_reflect, datedShearValue_congr K ha.2 hb.2 hd.2]
      exact (Complex.re_eq_add_conj _).symm.trans (congrArg Complex.ofReal (hEval a b d).symm)
    dsimp only [D]
    rw [hA, hB, hD, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
      hT.opening, A.swap₁ d a b, A.swap₂ a d b, hVal]
    simp only [C, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, sub_self]
  have hFirst {a : Amp} (ha : Amplitude a) (b d : realFrameSpace) :
      D a (frameRep b) (frameRep d) = 0 :=
    datedShear_zero_of_frame (D · (frameRep b) (frameRep d))
      (fun ha ha' he => hCongr ha ha' (frameRep_real b).1 (frameRep_real b).1
        (frameRep_real d).1 (frameRep_real d).1 he EventuallyEq.rfl EventuallyEq.rfl)
      (fun hw ha => (hLinear ha (frameRep_real b).1 (frameRep_real d).1 hw).1)
      (fun a => hFrame a b d) ha
  have hSecond {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) (d : realFrameSpace) :
      D a b (frameRep d) = 0 :=
    datedShear_zero_of_frame (D a · (frameRep d))
      (fun hb hb' he => hCongr ha ha hb hb' (frameRep_real d).1 (frameRep_real d).1
        EventuallyEq.rfl he EventuallyEq.rfl)
      (fun hw hb => (hLinear ha hb (frameRep_real d).1 hw).2.1)
      (fun b => hFirst ha b d) hb
  have hThird {a b d : Amp} (ha : Amplitude a) (hb : Amplitude b) (hd : Amplitude d) :
      D a b d = 0 :=
    datedShear_zero_of_frame (D a b)
      (fun hd hd' he => hCongr ha ha hb hb hd hd' EventuallyEq.rfl EventuallyEq.rfl he)
      (fun hw hd => (hLinear ha hb hd hw).2.2) (fun d => hSecond ha hb d) hd
  have he := sub_eq_zero.mp
    (hThird (rotate_valid hf) (rotate_valid hg) (mate_valid (rotate_valid hu)))
  simpa only [P, mate_involutive (rotateScalar u), undo_rotate, C, datedShearValue, M, J, K]
    using he

end QG.Scalar.Scattering
