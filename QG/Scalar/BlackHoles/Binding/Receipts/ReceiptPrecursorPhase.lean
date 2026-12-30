import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursor
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickIntertwining
import QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
import QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual receipt phase leaves a separated ordinary oscillator as a spectator. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null
open QG.Boson QG.Recognition QG.Witness QG.Scalar.Laboratory
open QG.Scalar.Microscopic (RemainderAmplitude physicalCoherent physicalCoherent_total)

namespace QG.Scalar.Binding.ReceiptPrecursorPhase

open ReceiptPrecursor
open ReceiptCubicSquare (difference difference_swap₁ difference_swap₂)
open ReceiptWhiteProjection (whiteSpan)
open private orthogonalCut from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickPhase
open private pullback pullback_moment_le pullback_sub contractedPrefix prefixUnitary
  prefix_intertwines complement complement_apply complement_norm_le
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickIntertwining

private abbrev White := ↥realFrameSpace

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 512

private theorem wickForm_eq_of_coefficients {P Q : WickForm}
    (hB : P.B = Q.B) (hL : P.L = Q.L) (hr : P.r = Q.r) : P = Q := by
  cases P
  cases Q
  simp_all only

private theorem matching_forms {c : Constants} (A : Shear c) (P : White →L[ℝ] White)
    (hQ : ‖complement P‖ ≤ 1) (d : White)
    (hd : ∀ u v, difference A P d u v = 0) :
    A.form d = pullback (complement P) hQ (A.form (complement P d)) := by
  apply wickForm_eq_of_coefficients
  · ext u v
    change 3 * A.A d u v = 3 * A.A (complement P d) (complement P u) (complement P v)
    rw [show A.A d u v = A.A (complement P d) (complement P u) (complement P v) from
      sub_eq_zero.mp (hd u v)]
  · ext u
    change 3 * A.A d d u = 3 * A.A (complement P d) (complement P d) (complement P u)
    exact congrArg (3 * ·) (sub_eq_zero.mp (hd d u))
  · exact sub_eq_zero.mp (hd d d)

private theorem opposite_actions {H : Hilbert} (S : Sectors H) (b : WhiteBasis)
    (G : WickForm) (t : ℝ) (v : H.E) : G.action S b t (G.action S b (-t) v) = v := by
  apply tendsto_nhds_unique (unitary_tendsto_apply (G.tendsto S b t) (G.tendsto S b (-t) v))
  apply tendsto_const_nhds.congr
  intro n
  simp only [WickForm.step, ← S.cylinder_symm, LinearIsometryEquiv.apply_symm_apply]

/-- If the full contracted tensor annihilates a white shift, its literal
prefix phases commute with the corresponding displacement in the strong
limit. The finite translations use the projected shift on each prefix. -/
theorem displacement_commutes_of_tensor {c : Constants} {H : Hilbert}
    (A : Shear c) (b : WhiteBasis) (S : Sectors H) (P : White →L[ℝ] White)
    (hQ : ‖complement P‖ ≤ 1) {t : ℝ} {V : Unitary H H}
    (hV : ∀ v, Tendsto (fun n => prefixUnitary A b S (complement P) t n v)
      atTop (𝓝 (V v))) {f : Amp} (hf : Amplitude f)
    (hAnn : ∀ u v, difference A P (shift f) u v = 0) (v : H.E) :
    V (S.displacement f v) = S.displacement f (V v) := by
  let Q := complement P
  let d (n : ℕ) := Boson.project b n (shift f)
  let E (n : ℕ) := pullback Q hQ (A.form (Q (d n)))
  let G := A.form (shift f)
  have hEq : pullback Q hQ (A.form (Q (shift f))) = G :=
    (matching_forms A P hQ (shift f) hAnn).symm
  have hd : Tendsto d atTop (𝓝 (shift f)) := project_tendsto b (shift f)
  have hQd : Tendsto (fun n => Q (d n)) atTop (𝓝 (Q (shift f))) :=
    (Q.continuous.tendsto _).comp hd
  have hE : Tendsto (fun n => ((E n).sub G).moment b) atTop (𝓝 0) := by
    rw [← hEq]
    refine squeeze_zero (fun _ => WickForm.moment_nonneg _ _) (fun n => ?_) (A.form_tendsto b hQd)
    change ((pullback Q hQ (A.form (Q (d n)))).sub
      (pullback Q hQ (A.form (Q (shift f))))).moment b ≤ _
    rw [pullback_sub]
    exact pullback_moment_le Q hQ _ b
  have hLeft (w : H.E) :
      Tendsto (fun n => (A.form (d n)).step S b t n w) atTop (𝓝 (G.action S b t w)) :=
    G.step_tendsto S b (A.form_tendsto b hd) t w
  have hRight (w : H.E) :
      Tendsto (fun n => (E n).step S b (-t) n w) atTop (𝓝 (G.action S b (-t) w)) :=
    G.step_tendsto S b hE (-t) w
  have hh := unitary_tendsto_apply hLeft (unitary_tendsto_apply hRight (hV v))
  rw [opposite_actions] at hh
  refine tendsto_nhds_unique (hV (S.displacement f v))
    (((S.displacement f).continuous.tendsto _).comp hh |>.congr ?_)
  intro n
  exact (prefix_intertwines A b S Q hQ hf t n v).symm


section Slot

open QG.Scalar.Microscopic (portSum portSum_valid)
open QG.Scalar.Evaporation.SortedSlotAlgebra (slotFock slotSplit generated_slot)
open private slotCoherent slotCoherent_total slotSplit_coherent from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private remainderCoherent from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private axis Selected modeWave_eq modeSplit modeAction spectrum_pair
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursor
open QG.Scalar.Integration (splitUnitary_pair)

private abbrev oscSelector : Finset (Fin 1) := Finset.univ

private abbrev slotAxis (a : Amp) : Unit → Amp := fun _ => a

private theorem portSum_unit (a : Amp) (z : Unit →₀ ℂ) : portSum (slotAxis a) z = z () • a := by
  have h : z = Finsupp.single () (z ()) := by
    apply Finsupp.ext
    intro i
    cases i
    simp
  conv_lhs => rw [h, Finsupp.linearCombination_single]

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) (a : Amp)
  (ha : Amplitude a) (hn : pairAmp a a = 1)

private theorem sector_expVec_eq (F : Fock H hbar) {f : Amp} (hf : Amplitude f) :
    (faceFockSectors F).expVec f = F.expVec f := by
  apply (faceFockSectors F).ext
  intro n
  exact ((faceFockSectors F).exponential hf n).trans (F.exponential f hf n).symm

include ha in
private theorem sameSlot_exists :
    ∃ U : Unitary (slotFock (faceFockSectors F) (slotAxis a)) (Selected F a),
      ∀ z : Unit →₀ ℂ, U (slotCoherent (faceFockSectors F) (slotAxis a) z) =
        faceSelectedExp F (axis a) oscSelector (fun _ => z ()) := by
  have hTotal : Total (fun z : Unit →₀ ℂ => faceSelectedExp F (axis a) oscSelector (fun _ => z ())) := by
    have honto : Function.Surjective
        (fun (z : Unit →₀ ℂ) (_ : ↥oscSelector) => z ()) := by
      intro f
      refine ⟨Finsupp.single () (f ⟨0, Finset.mem_univ _⟩), ?_⟩
      funext j
      change Finsupp.single () (f ⟨0, Finset.mem_univ _⟩) () = f j
      rw [Finsupp.single_eq_same, Subsingleton.elim j ⟨0, Finset.mem_univ _⟩]
    have hRange : Set.range (fun z : Unit →₀ ℂ =>
        faceSelectedExp F (axis a) oscSelector (fun _ => z ())) =
        Set.range (faceSelectedExp F (axis a) oscSelector) :=
      honto.range_comp (faceSelectedExp F (axis a) oscSelector)
    rw [totalSpan, hRange]
    exact (totalSpan _).mp (faceSelectedExp_total F (axis a) oscSelector)
  apply totalEquiv (slotCoherent_total (faceFockSectors F) (slotAxis a)) hTotal
  ext z w
  simp only [Matrix.gram_apply]
  change ⟪(faceFockSectors F).expVec (portSum (slotAxis a) z),
      (faceFockSectors F).expVec (portSum (slotAxis a) w)⟫_ℂ =
    ⟪F.expVec (faceModeWave (axis a) oscSelector (fun _ => z ())),
      F.expVec (faceModeWave (axis a) oscSelector (fun _ => w ()))⟫_ℂ
  rw [portSum_unit, portSum_unit, sector_expVec_eq F (amplitude_smul _ ha),
    sector_expVec_eq F (amplitude_smul _ ha), modeWave_eq, modeWave_eq]

include ha hn in
private theorem precursor_in_slot_algebra :
    unitaryOp (precursor F a ha hn) ∈ generated
      (Set.range fun p : Unit × ℂ => unitaryOp ((faceFockSectors F).displacement (p.2 • slotAxis a p.1))) := by
  let S := faceFockSectors F
  let e := slotAxis a
  have he : ∀ i, Amplitude (e i) := fun _ => ha
  let J := slotSplit S e he
  let D := modeSplit F a ha hn
  obtain ⟨U, hU⟩ := sameSlot_exists F a ha
  have hPair (r : RemainderAmplitude e) (w : (slotFock S e).E) :
      J.pair w (remainderCoherent e S r) =
        D.pair (U w) (faceRemainderExp F (axis a) oscSelector r.val) := by
    have hh : pairWith J (remainderCoherent e S r) =
        (pairWith D (faceRemainderExp F (axis a) oscSelector r.val)).comp U.toContinuousLinearEquiv.toContinuousLinearMap := by
      apply onTotal (slotCoherent_total S e)
      intro z
      change J.pair (slotCoherent S e z) (remainderCoherent e S r) =
        D.pair (U (slotCoherent S e z)) (faceRemainderExp F (axis a) oscSelector r.val)
      rw [slotSplit_coherent S e he, hU]
      change (faceFockSectors F).expVec (portSum e z + r.val.val) = _
      rw [portSum_unit a z, sector_expVec_eq F (amplitude_add (amplitude_smul _ ha) r.val.property)]
      exact spectrum_pair F a ha hn r.val.property (r.property ()) (z ())
    exact DFunLike.congr_fun hh w
  rw [generated_slot S e he]
  let B := (U.trans (modeAction F a ha hn)).trans U.symm
  refine ⟨unitaryOp B, ?_⟩
  apply onTotal (physicalCoherent_total e he S)
  rintro ⟨z, r⟩
  rw [← slotSplit_coherent S e he, J.first]
  change J.pair (B (slotCoherent S e z)) (remainderCoherent e S r) =
    precursor F a ha hn (J.pair (slotCoherent S e z) (remainderCoherent e S r))
  rw [hPair, hPair, precursor, splitUnitary_pair]
  simp only [B, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The full oscillator acts on exactly the same tensor factor as both of
its Weyl quadratures. The complementary factor is unrestricted. -/
theorem precursor_commutes_of_displacements (V : Unitary H H)
    (h : ∀ z : ℂ, Function.Commute V ((faceFockSectors F).displacement (z • a))) :
    Function.Commute V (precursor F a ha hn) := by
  let S := faceFockSectors F
  let e := slotAxis a
  let M := Set.range fun p : Unit × ℂ => unitaryOp (S.displacement (p.2 • e p.1))
  have hW (z : ℂ) : Commute (unitaryOp V) (unitaryOp (S.displacement (z • a))) := by
    apply ContinuousLinearMap.ext
    exact h z
  have hV : unitaryOp V ∈ commutant (M ∪ (fun A : Op H => A.adjoint) '' M) := by
    rintro _ (⟨⟨i, z⟩, rfl⟩ | ⟨_, ⟨⟨i, z⟩, rfl⟩, rfl⟩)
    · exact hW z
    · change Commute _ (unitaryOp (S.displacement (z • a))).adjoint
      have hh : (unitaryOp (S.displacement (z • a))).adjoint =
          unitaryOp (S.displacement (z • a)).symm := (S.displacement (z • a)).adjoint_eq_symm
      rw [hh, S.displacement_symm (amplitude_smul z ha), ← neg_smul]
      exact hW (-z)
  have hp := precursor_in_slot_algebra F a ha hn
  change unitaryOp (precursor F a ha hn) ∈ generated M at hp
  intro v
  exact DFunLike.congr_fun (hp _ hV).symm.eq v

end Slot

section Receipt

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a₀ a₁ : ℝ} {l : Catch s R T a₀ a₁} {H : Harmonics}
  (A : Shear c) (b : WhiteBasis) (hR : 0 < R) (W : Swap x H l)
  (hCut : x.θ.boundary.cut.cut = A.cut) (hBasis : x.θ.boundary.cut.basis = Boson.frame b)
  (hJoint : ∀ n, x.θ.boundary.cut.joint n = (faceFockSectors x.F).joint b n)
  (hP : W.P = ReceiptWhiteProjection.project l c H hR)
  (a : Amp) (ha : Amplitude a) (hn : pairAmp a a = 1)

include b hCut hBasis hJoint hP in
/-- Exact strong commutation for the canonical physical receipt, from
annihilation by the actual projected cubic on both selected quadratures. -/
theorem phase_commutes_of_tensor
    (hAnn : ∀ z : ℂ, ∀ u v,
      difference A (orthogonalCut (c := c) l H hR) (shift (z • a)) u v = 0) :
    Function.Commute W.phase (fieldPrecursor x a ha hn) := by
  let S := faceFockSectors x.F
  let P := orthogonalCut (c := c) l H hR
  let Q := complement P
  have hQ : ‖Q‖ ≤ 1 := complement_norm_le (whiteSpan l c H hR)
  let V : Unitary x.H x.H := (x.J.trans W.phase).trans x.J.symm
  have hV (v : x.H.E) : Tendsto (fun n => prefixUnitary A b S Q (-1 / c.hbar) n v)
      atTop (𝓝 (V v)) := by
    apply ((x.J.symm.continuous.tendsto (W.phase (x.J v))).comp (W.wick (x.J v))).congr
    intro n
    simp only [Function.comp_apply, x.J.symm_apply_apply, hJoint, ordinary, prefixUnitary,
      S.cylinder_apply, hP]
    have hfun : (fun z : Fin n → ℝ => forward c.hbar 1
        (wickAction x (ReceiptWhiteProjection.project l c H hR) z)) =
        wave (-1 / c.hbar) ∘ contractedPrefix A b Q n := by
      funext z
      rw [ReceiptWickPhase.wickAction_eq_prefix A b hCut hBasis l H hR]
      change forward c.hbar 1 (contractedPrefix A b Q n z) =
        wave (-1 / c.hbar) (contractedPrefix A b Q n z)
      simp only [forward, wave, one_mul]
      congr 1
      push_cast
      ring
    rw [hfun]
  have hW (z : ℂ) : Function.Commute V (S.displacement (z • a)) := by
    intro v
    exact displacement_commutes_of_tensor A b S P hQ hV (amplitude_smul z ha) (hAnn z) v
  have hC := precursor_commutes_of_displacements x.F a ha hn V hW
  intro v
  simpa only [V, fieldPrecursor, LinearIsometryEquiv.trans_apply,
    x.J.apply_symm_apply] using congrArg x.J (hC (x.J.symm v))

include b hCut hBasis hJoint hP in
/-- Exact undo on the full physical field-memory carrier from the same
contracted tensor criterion. -/
theorem physical_finish_restore_of_tensor
    (hap : ∀ j, pairAmp a (l.packet c H j) = 0)
    (hAnn : ∀ z : ℂ, ∀ u v,
      difference A (orthogonalCut (c := c) l H hR) (shift (z • a)) u v = 0)
    (v : x.H.E) :
    W.kit.split.left.pull (unitaryOp (fieldPrecursor x a ha hn))
      (W.finish true (fieldPrecursor x a ha hn v)) = W.finish true v :=
  physical_finish_restore W a ha hn (ReceiptFrame.packet_valid l c H hR) hap
    (phase_commutes_of_tensor A b hR W hCut hBasis hJoint hP a ha hn hAnn) v

end Receipt


section Support

open private shear_contraction_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnShearKernel
open private shift_preserves_zeros local_pair_zero from QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick
open private whiteVector frameRep_sum from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWhiteProjection
open private negative_whiteAxis from QG.Scalar.Geometry.Normalization.RecenterShear
open private physicalLength_pos from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFrame

/-- A nonzero term of the literal relative cutoff cannot meet a leg at
radius at most δ and another at radius at least η under this separation. -/
theorem cutoff_zero_of_separation (cut : ShearCut) {δ η : ℝ}
    (hη : 0 < η) (hscale : (2 / η) * Real.sqrt (Real.log (2 + 2 / η)) * δ ≤ 1)
    (k : Shell 3) (hlow : ‖k 0‖ ≤ δ) (hhigh : η ≤ ‖k 1‖) : cut.weight k = 0 := by
  by_contra hw
  let v := Real.sqrt (∑ i : Fin 3, ‖k i‖ ^ 2)
  let term (j : ℕ) :=
    let r := (2 : ℝ) ^ (j + cut.first)
    cut.rho (r * v) * ∏ i : Fin 3, cut.mu (r * Real.sqrt (Real.log (2 + r)) * ‖k i‖)
  have he : ∃ j, term j ≠ 0 := by
    by_contra! hz
    exact hw (show (∑' j, term j) = 0 by simp only [hz, tsum_zero])
  obtain ⟨j, hj⟩ := he
  let r := (2 : ℝ) ^ (j + cut.first)
  have hr : 0 < r := by positivity
  have hρ : cut.rho (r * v) ≠ 0 := fun hz => hj (show cut.rho (r * v) * _ = 0 by rw [hz, zero_mul])
  have hrad := cut.support (subset_tsupport cut.rho (Function.mem_support.mpr hρ))
  have hv : ‖k 1‖ ≤ v := (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr
    (Finset.single_le_sum (f := fun i : Fin 3 => ‖k i‖ ^ 2)
      (fun i _ => sq_nonneg ‖k i‖) (Finset.mem_univ 1))
  have hR : r ≤ 2 / η := (le_div_iff₀ hη).mpr (by
    exact (mul_le_mul_of_nonneg_left (hhigh.trans hv) hr.le).trans hrad.2.le)
  have hm : r * Real.sqrt (Real.log (2 + r)) ≤ 2 / η * Real.sqrt (Real.log (2 + 2 / η)) :=
    mul_le_mul hR (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (add_le_add_right hR 2)))
      (Real.sqrt_nonneg _) (by positivity)
  have hs : r * Real.sqrt (Real.log (2 + r)) * ‖k 0‖ ≤ 1 :=
    (mul_le_mul hm hlow (norm_nonneg _) (by positivity)).trans hscale
  have hz : (∏ i : Fin 3, cut.mu (r * Real.sqrt (Real.log (2 + r)) * ‖k i‖)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ 0) (cut.step.2.1 _ hs)
  exact hj (show cut.rho (r * v) * _ = 0 by rw [hz, mul_zero])

private theorem packet_vanishes_above
    {c : Constants} {F : Barrier} {s : Span F} {R T a₀ a₁ : ℝ}
    (l : Catch s R T a₀ a₁) (H : Harmonics) (hR : 0 < R)
    {δ : ℝ} (j : Fin l.count) (hedge : (s.edges (l.address j).1).B ≤ length c R * δ)
    (k : Space3) (hk : δ < ‖k‖) : l.packet c H j k = 0 := by
  let q := l.address j
  let u := ‖length c R • k‖
  have hl : 0 < length c R := physicalLength_pos c hR
  have hu : (s.edges q.1).B < u := hedge.trans_lt (by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos hl]
    exact mul_lt_mul_of_pos_left hk hl)
  have hI : closure (s.edges q.1).range ⊆ Set.Iic (s.edges q.1).B :=
    closure_minimal (fun _ h => h.2.le) isClosed_Iic
  have hz : (s.g q.1).g u = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hu.not_ge (hI ((s.supports q.1).1 h)))
  funext i
  change ((length c R) ^ (3 / 2 : ℝ) : ℝ) *
    (bandWave (s.g q.1) q.2 u * angularFiber H (s.tags q.1) (u⁻¹ • (length c R • k)) i / u) = 0
  simp only [bandWave, hz, Complex.ofReal_zero, mul_zero, zero_mul, zero_div]

private theorem selected_shift_vanishes_below {a : Amp} (ha : Amplitude a) {η : ℝ}
    (hs : ∀ᵐ k ∂volume, ‖k‖ < η → a k = 0) (z : ℂ) :
    ∀ᵐ k ∂volume, ‖k‖ < η → frameRep (shift (z • a)) k = 0 :=
  shift_preserves_zeros (amplitude_smul z ha) (V := {k : Space3 | ‖k‖ < η})
    (fun k => by simp only [Set.mem_ofPred_eq, norm_neg])
    (hs.mono fun k hk h => by rw [Pi.smul_apply, hk h, smul_zero])

private theorem whiteSpan_vanishes_above {c : Constants} {F : Barrier} {s : Span F}
    {R T a₀ a₁ : ℝ} (l : Catch s R T a₀ a₁) (H : Harmonics) (hR : 0 < R)
    {δ : ℝ} (hedge : ∀ j : Fin l.count, (s.edges (l.address j).1).B ≤ length c R * δ)
    {u : White} (hu : u ∈ whiteSpan l c H hR) :
    ∀ᵐ k ∂volume, δ < ‖k‖ → frameRep u k = 0 := by
  have hAxis (j : Fin l.count × Bool) :
      ∀ᵐ k ∂volume, δ < ‖k‖ → frameRep (whiteVector l c H hR j) k = 0 := by
    let f : Amp := if j.2 then Complex.I • l.packet c H j.1 else l.packet c H j.1
    have hf : Amplitude f := by
      dsimp only [f]
      split
      · exact amplitude_smul _ (ReceiptFrame.packet_valid l c H hR j.1)
      · exact ReceiptFrame.packet_valid l c H hR j.1
    have hfzero : ∀ᵐ k ∂volume, δ < ‖k‖ → f k = 0 := ae_of_all _ fun k hk => by
      have hz := packet_vanishes_above l H hR j.1 (hedge j.1) k hk
      unfold f
      split <;> simp [hz]
    have hs := shift_preserves_zeros hf (V := {k : Space3 | δ < ‖k‖})
      (fun k => by simp only [Set.mem_ofPred_eq, norm_neg]) hfzero
    have hrep : frameRep (whiteVector l c H hR j) =ᵐ[volume] whiteAxis f :=
      realFrameOfAmp_rep _ (ReceiptWhiteProjection.axis_real l c H hR j)
    filter_upwards [hs, hrep, shift_rep hf] with k hsk hr hShift hk
    have he : whiteAxis f = -shiftAmp f := by
      rw [← negative_whiteAxis, neg_neg]
    rw [hr, he, Pi.neg_apply, ← hShift, hsk hk, neg_zero]
  obtain ⟨w, hw⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hu
  rw [← hw]
  have he := frameRep_sum Finset.univ w (whiteVector l c H hR)
  filter_upwards [he, eventually_all.mpr hAxis] with k hk hzero hout
  rw [hk, Finset.sum_apply]
  simp only [Pi.smul_apply, fun j => hzero j hout, smul_zero, Finset.sum_const_zero]

/-- The cutoff support and the physical packet edges annihilate both
quadratures of an axis above the meeting annulus. -/
theorem tensor_annihilation_of_support {c : Constants} {F : Barrier} {s : Span F}
    {R T a₀ a₁ : ℝ} (l : Catch s R T a₀ a₁) (H : Harmonics) (hR : 0 < R)
    (A : Shear c) {δ η : ℝ} (hsep : δ < η) (hη : 0 < η)
    (hscale : (2 / η) * Real.sqrt (Real.log (2 + 2 / η)) * δ ≤ 1)
    (hedge : ∀ j : Fin l.count, (s.edges (l.address j).1).B ≤ length c R * δ)
    {a : Amp} (ha : Amplitude a) (hs : ∀ᵐ k ∂volume, ‖k‖ < η → a k = 0)
    (z : ℂ) (u v : White) :
    difference A (orthogonalCut (c := c) l H hR) (shift (z • a)) u v = 0 := by
  let K := whiteSpan l c H hR
  let P := K.starProjection
  let d := shift (z • a)
  have hd : ∀ᵐ k ∂volume, ‖k‖ < η → frameRep d k = 0 := selected_shift_vanishes_below ha hs z
  have hp (w : White) : ∀ᵐ k ∂volume, δ < ‖k‖ → frameRep (P w) k = 0 :=
    whiteSpan_vanishes_above l H hR hedge (K.starProjection_apply_mem w)
  have hPd : P d = 0 := by
    apply (Submodule.starProjection_apply_eq_zero_iff K).mpr
    apply (K.mem_orthogonal d).mpr
    intro w hw
    apply Complex.ofReal_injective
    rw [← realFrame_pair_rep, Complex.ofReal_zero]
    exact local_pair_zero (V := {k : Space3 | ‖k‖ ≤ δ})
      ((whiteSpan_vanishes_above l H hR hedge hw).mono fun k hk h => hk (lt_of_not_ge h))
      (hd.mono fun k hk h => hk (h.trans_lt hsep))
  have hAnn (w q : White) : A.A (P w) d q = 0 := by
    apply shear_contraction_support A (P := {k : Space3 | ‖k‖ ≤ δ})
      (Q := {k : Space3 | ‖k‖ < η}) _ (P w) d q _ hd
    · intro k hk hlo
      exact lt_of_not_ge fun hhi => hk (cutoff_zero_of_separation A.cut hη hscale k hlo hhi)
    · exact (hp w).mono fun k hk h => hk (lt_of_not_ge h)
  have h₂ (w q : White) : A.A d (P w) q = 0 :=
    (A.swap₁ _ _ _).trans (hAnn w q)
  have h₃ (w q : White) : A.A d q (P w) = 0 :=
    (A.swap₂ _ _ _).trans (h₂ w q)
  have hProj (w : White) : A.A d (u - P u) w = A.A d u w := by
    rw [map_sub, sub_apply, h₂, sub_zero]
  change A.A d u v - A.A (d - P d) (u - P u) (v - P v) = 0
  rw [hPd, sub_zero, hProj, map_sub, h₃, sub_zero, sub_self]

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a₀ a₁ : ℝ} {l : Catch s R T a₀ a₁} {H : Harmonics}
  (A : Shear c) (b : WhiteBasis) (hR : 0 < R) (W : Swap x H l)
  (hCut : x.θ.boundary.cut.cut = A.cut) (hBasis : x.θ.boundary.cut.basis = Boson.frame b)
  (hJoint : ∀ n, x.θ.boundary.cut.joint n = (faceFockSectors x.F).joint b n)
  (hP : W.P = ReceiptWhiteProjection.project l c H hR)
  (a : Amp) (ha : Amplitude a) (hn : pairAmp a a = 1)
  {δ η : ℝ} (hsep : δ < η) (hη : 0 < η)
  (hscale : (2 / η) * Real.sqrt (Real.log (2 + 2 / η)) * δ ≤ 1)
  (hedge : ∀ j : Fin l.count, (s.edges (l.address j).1).B ≤ length c R * δ)
  (hs : ∀ᵐ k ∂volume, ‖k‖ < η → a k = 0)

include A b hR hCut hBasis hJoint hP hsep hη hscale hedge hs in
/-- Above the meeting annulus the physical phase keeps this exact
oscillator as a spectator, in the literal original-basis limit. -/
theorem phase_commutes_of_support : Function.Commute W.phase (fieldPrecursor x a ha hn) :=
  phase_commutes_of_tensor A b hR W hCut hBasis hJoint hP a ha hn
    (tensor_annihilation_of_support l H hR A hsep hη hscale hedge ha hs)

include A b hR hCut hBasis hJoint hP hsep hη hscale hedge hs in
/-- Undoing the precursor restores the full field-memory output whenever
the literal captured edges and the selected axis obey the cutoff separation. -/
theorem physical_finish_restore_of_support (v : x.H.E) :
    W.kit.split.left.pull (unitaryOp (fieldPrecursor x a ha hn))
      (W.finish true (fieldPrecursor x a ha hn v)) = W.finish true v := by
  apply physical_finish_restore W a ha hn (ReceiptFrame.packet_valid l c H hR) _
    (phase_commutes_of_support A b hR W hCut hBasis hJoint hP a ha hn hsep hη hscale hedge hs)
  intro j
  apply local_pair_zero (V := {k : Space3 | η ≤ ‖k‖})
  · exact hs.mono fun k hk h => hk (lt_of_not_ge h)
  · exact ae_of_all _ fun k hk => packet_vanishes_above l H hR j (hedge j) k (hsep.trans_le hk)

end Support


/-- The power bands satisfy the cutoff separation at sufficiently large radius for any
fixed conversion from dimensionless frequency to the original momentum coordinates. -/
theorem separation_eventually (L : ℝ) (hL : 0 < L) :
    ∀ᶠ R : ℝ in atTop,
      let δ := R ^ (-(7 / 8) : ℝ) / L
      let η := R ^ (-(4 / 5) : ℝ) / L
      δ < η ∧ 0 < η ∧ (2 / η) * Real.sqrt (Real.log (2 + 2 / η)) * δ ≤ 1 := by
  let C := 2 + 2 * L
  have hC : 0 < C := by dsimp [C]; positivity
  let M := 32 * C ^ (1 / 8 : ℝ)
  have hSmall : ∀ᶠ R : ℝ in atTop, M * R ^ (-(1 / 20) : ℝ) < 1 := by
    have ht : Tendsto (fun R : ℝ => M * R ^ (-(1 / 20) : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := M)).mul
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20))
    exact ht.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hSmall] with R hR hSmallR
  have hR₀ : 0 < R := zero_lt_one.trans hR
  let δ := R ^ (-(7 / 8) : ℝ) / L
  let η := R ^ (-(4 / 5) : ℝ) / L
  have hη : 0 < η := div_pos (Real.rpow_pos_of_pos hR₀ _) hL
  have hδ : 0 < δ := div_pos (Real.rpow_pos_of_pos hR₀ _) hL
  have hsep : δ < η := div_lt_div_of_pos_right
    ((Real.rpow_lt_rpow_left_iff hR).mpr (by norm_num)) hL
  refine ⟨hsep, hη, ?_⟩
  change (2 / η) * Real.sqrt (Real.log (2 + 2 / η)) * δ ≤ 1
  have hInv : 2 / η = 2 * L * R ^ (4 / 5 : ℝ) := by
    dsimp [η]
    rw [Real.rpow_neg hR₀.le]
    field_simp
  have hProduct : (2 / η) * δ = 2 * R ^ (-(3 / 40) : ℝ) := by
    rw [hInv]
    dsimp [δ]
    calc
      _ = 2 * (R ^ (4 / 5 : ℝ) * R ^ (-(7 / 8) : ℝ)) := by field_simp
      _ = _ := by rw [← Real.rpow_add hR₀]; norm_num
  have ht : 2 + 2 / η ≤ C * R ^ (4 / 5 : ℝ) := by
    rw [hInv]
    have hOne : 1 ≤ R ^ (4 / 5 : ℝ) := Real.one_le_rpow hR.le (by norm_num)
    dsimp [C]
    linarith
  have hlog : Real.log (2 + 2 / η) ≤ 8 * C ^ (1 / 8 : ℝ) * R ^ (1 / 10 : ℝ) := by
    calc
      _ ≤ (2 + 2 / η) ^ (1 / 8 : ℝ) / (1 / 8 : ℝ) :=
        Real.log_le_rpow_div (by positivity) (by norm_num)
      _ ≤ (C * R ^ (4 / 5 : ℝ)) ^ (1 / 8 : ℝ) / (1 / 8 : ℝ) :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) ht (by norm_num)) (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow hC.le (Real.rpow_nonneg hR₀.le _), ← Real.rpow_mul hR₀.le]
        norm_num
        ring
  have hlog₀ : 0 ≤ Real.log (2 + 2 / η) := Real.log_nonneg (by
    have : 0 ≤ 2 / η := by positivity
    linarith)
  apply (sq_le_sq₀ (by positivity) zero_le_one).mp
  have hPow : (R ^ (-(3 / 40) : ℝ)) ^ 2 = R ^ (-(3 / 20) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR₀.le]
    norm_num
  calc
    ((2 / η) * Real.sqrt (Real.log (2 + 2 / η)) * δ) ^ 2 =
        4 * R ^ (-(3 / 20) : ℝ) * Real.log (2 + 2 / η) := by
      rw [show (2 / η) * Real.sqrt (Real.log (2 + 2 / η)) * δ =
        ((2 / η) * δ) * Real.sqrt (Real.log (2 + 2 / η)) by ring, hProduct,
        mul_pow, mul_pow, Real.sq_sqrt hlog₀, hPow]
      norm_num
    _ ≤ 4 * R ^ (-(3 / 20) : ℝ) * (8 * C ^ (1 / 8 : ℝ) * R ^ (1 / 10 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = M * R ^ (-(1 / 20) : ℝ) := by
      dsimp [M]
      rw [show 4 * R ^ (-(3 / 20) : ℝ) * (8 * C ^ (1 / 8 : ℝ) * R ^ (1 / 10 : ℝ)) =
          (32 * C ^ (1 / 8 : ℝ)) * (R ^ (-(3 / 20) : ℝ) * R ^ (1 / 10 : ℝ)) by ring,
        ← Real.rpow_add hR₀]
      norm_num
    _ ≤ 1 ^ 2 := by simpa using hSmallR.le

end QG.Scalar.Binding.ReceiptPrecursorPhase
