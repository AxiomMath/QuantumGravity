import QG.Scalar.Fields.Slices.ADMCompactWaveSolve
import QG.Scalar.Fields.Slices.ADMCompactGradientConstraint
import QG.Scalar.Fields.Slices.ADMGradientDefect

/-! Recovery of the actual scalar wave equation from the framed ADM system. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Fields
open ScalarModel
namespace ADMCompactExtension

variable {G : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {K : Set Four}

private theorem d4_germ {u v : Function4} {p : Four} (h : u =ᶠ[𝓝 p] v) (k : Index) :
    d4 u k =ᶠ[𝓝 p] d4 v k :=
  h.fderiv.mono fun _ e => congrArg (fun D : Four →L[ℝ] ℝ => D (unit4 k)) e

private theorem stateD_germ {U W : Four → ADMFirstOrderState} {p : Four}
    (h : U =ᶠ[𝓝 p] W) (k : Index) : admWaveStateD U k p = admWaveStateD W k p := by
  refine Prod.ext ((d4_germ (h.mono fun _ e => congrArg Prod.fst e) k).eq_of_nhds) (Prod.ext ?_ ?_)
  · exact funext fun j => (d4_germ (h.mono fun _ e => congrArg (fun z => z.2.1 j) e) k).eq_of_nhds
  · exact (d4_germ (h.mono fun _ e => congrArg (fun z => z.2.2) e) k).eq_of_nhds

private theorem box_germ (g : Metric4) {u v : Function4} {p : Four} (h : u =ᶠ[𝓝 p] v) :
    box g u p = box g v p := by
  have h₁ (k : Index) := (d4_germ h k).eq_of_nhds
  have h₂ (i j : Index) := (d4_germ (d4_germ h j) i).eq_of_nhds
  simp only [box, h₁, h₂]

private def unframe (A : ADMCompactExtension G N V K)
    (z : Four → ADMWaveSlot → ℝ) (p : Four) : ADMFirstOrderState :=
  admUnframeState (A.frame p) (z p)

private theorem unframe_smooth (A : ADMCompactExtension G N V K)
    {z : Four → ADMWaveSlot → ℝ} {S : Set Four}
    (hz : ∀ j, ContDiffOn ℝ ∞ (fun p => z p j) S) :
    ∀ j, ContDiffOn ℝ ∞ (fun p => (A.unframe z p).2.1 j) S := by
  intro j
  change ContDiffOn ℝ ∞ (fun p => ∑ k, (A.frame p)⁻¹ j k * z p (some (some k))) S
  exact ContDiffOn.sum fun k _ => (A.frameInverse_smooth j k).contDiffOn.mul (hz (some (some k)))

private theorem unframe_equation (A : ADMCompactExtension G N V K) {F : Function4}
    {z : Four → ADMWaveSlot → ℝ} {S : Set Four}
    (hS : IsOpen S) (hz : ∀ j, ContDiffOn ℝ ∞ (fun p => z p j) S)
    {p : Four} (hp : p ∈ S) (he : A.FramedScalarEquation F z p) :
    let U := A.unframe z
    admWaveStateD U 0 p + (∑ k : Axis, admWaveSymbol ((A.inverseSpatial p)⁻¹)
      (A.lapse p) (A.shift p) (fun j => axis k j) (admWaveStateD U k.succ p)) =
      admScalarLower A.metric A.lapse A.shift p (U p) + admScalarForcing (A.lapse p) (F p) := by
  intro U
  have hd : IsUnit (A.frame p).det := isUnit_iff_ne_zero.mpr (A.frame_det_pos p).ne'
  have hR : (A.frame p)ᵀ * A.frame p = ((A.inverseSpatial p)⁻¹)⁻¹ := by
    rw [A.frame_transpose_mul, Matrix.nonsing_inv_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (A.inverseSpatial_pos p).det_pos.ne')]
  have hU (j) : DifferentiableAt ℝ (fun q => (U q).2.1 j) p :=
    ((A.unframe_smooth hz j).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hZ : (fun q => admFrameState (A.frame q) (U q)) = z :=
    funext fun q => admFrameState_unframe (isUnit_iff_ne_zero.mpr (A.frame_det_pos q).ne') _
  apply (admFrameLower_equation_iff hR hd (fun j k => (A.frame_smooth j k).differentiable (by simp) p)
    hU (F p)).mp
  dsimp only
  have hZp (q : Four) : admFrameState (A.frame q) (U q) = z q := congrFun hZ q
  have hDeriv (k : Index) : admFrameStateD A.frame U k p = fun j => d4 (fun q => z q j) k p := by
    unfold admFrameStateD
    simp only [hZp]
  simp only [hDeriv, hZp]
  exact he

private theorem unframe_value_gradient (A : ADMCompactExtension G N V K) {F : Function4}
    {z : Four → ADMWaveSlot → ℝ} {S : Set Four}
    (hS : IsOpen S) (hz : ∀ j, ContDiffOn ℝ ∞ (fun p => z p j) S)
    {p : Four} (hp : p ∈ S) (he : A.FramedScalarEquation F z p) :
    let U := A.unframe z
    let u : Function4 := fun q => (U q).2.2
    let b : Function4 := fun q => (U q).1
    let w : Axis → Function4 := fun j q => (U q).2.1 j
    admNormalD A.shift u p = A.lapse p * b p ∧
      ∀ j, admNormalD A.shift (w j) p = A.lapse p * d4 b j.succ p +
        d4 A.lapse j.succ p * b p + ∑ k, d4 (fun q => A.shift q k) j.succ p * w k p := by
  intro U u b w
  have h := A.unframe_equation hS hz hp he
  have hδ (k : Axis) (v : Axis → ℝ) : (fun j => axis k j) ⬝ᵥ v = v k := by simp [dotProduct, axis]
  have hAxes (j : Axis) : (∑ k : Axis, (A.lapse p * d4 b k.succ p) * axis k j) =
      A.lapse p * d4 b j.succ p := by simp [axis, mul_ite]
  dsimp only at h
  rw [admScalarLower_apply] at h
  constructor
  · have hv := congrArg (fun Z : ADMFirstOrderState => Z.2.2) h
    simp only [Prod.snd_add, Prod.snd_sum, admWaveStateD, admWaveSymbol, hδ,
      neg_mul, Finset.sum_neg_distrib, admScalarForcing, add_zero] at hv
    exact hv
  · intro j
    have hw := congrArg (fun Z : ADMFirstOrderState => Z.2.1 j) h
    simp only [Prod.snd_add, Prod.snd_sum, Prod.fst_add, Prod.fst_sum, Finset.sum_apply,
      Pi.add_apply, admWaveStateD, admWaveSymbol, hδ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, admScalarForcing, Pi.zero_apply, add_zero] at hw
    change d4 (w j) 0 p + (-(∑ k, A.shift p k * d4 (w j) k.succ p) -
      ∑ k : Axis, (A.lapse p * d4 b k.succ p) * axis k j) =
      d4 A.lapse j.succ p * b p + ∑ k, d4 (fun q => A.shift q k) j.succ p * w k p at hw
    rw [hAxes] at hw
    unfold admNormalD
    linarith only [hw]

/-- On any closed subslab strictly inside the solver interval, a zero
collar propagates the exact gradient relation in either time orientation.
The recovered field solves the second-order covariant wave equation. -/
theorem framedScalarEquation_box_of_zero (A : ADMCompactExtension G N V K)
    {F : Function4} {z : Four → ADMWaveSlot → ℝ} {lo a b hi : ℝ}
    (forward : Bool) (hla : lo < a) (hbh : b < hi)
    (hz : ∀ j, ContDiffOn ℝ ∞ (fun p => z p j) (Ioo lo hi ×ˢ univ))
    (he : ∀ p ∈ Ioo lo hi ×ˢ (univ : Set Space3), A.FramedScalarEquation F z p)
    (hzero : ∀ x, z ((if forward then a else b),x) = 0)
    (hgrad : ∀ x (j : Axis), d4 (fun p => z p none) j.succ ((if forward then a else b),x) = 0) :
    ∀ p ∈ Ioo a b ×ˢ (univ : Set Space3),
      box A.metric (fun q => z q none) p = F p ∧
        admUnframeState (A.frame p) (z p) = admScalarWaveState A.lapse A.shift (fun q => z q none) p := by
  let S : Set Four := Ioo lo hi ×ˢ univ
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  let U := A.unframe z
  let u : Function4 := fun q => z q none
  let b₀ : Function4 := fun q => z q (some none)
  let w : Axis → Function4 := fun j q => (U q).2.1 j
  let D : Axis → Function4 := fun j q => w j q - d4 u j.succ q
  have hD (j : Axis) : ContDiffOn ℝ ∞ (D j) S :=
    (A.unframe_smooth hz j).sub (contDiffOn_d4_of_isOpen hS (hz none) _)
  have hSub (p : Four) (hp : p.1 ∈ Icc a b) : p ∈ S :=
    ⟨⟨hla.trans_le hp.1, hp.2.trans_lt hbh⟩, mem_univ _⟩
  have hTrans (p : Four) (hp : p.1 ∈ Icc a b) (j : Axis) :
      admNormalD A.shift (D j) p = ∑ k, d4 (fun r => A.shift r k) j.succ p * D k p := by
    have hn := hS.mem_nhds (hSub p hp)
    have hValue : admNormalD A.shift u =ᶠ[𝓝 p] fun q => A.lapse q * b₀ q := by
      filter_upwards [hn] with q hq
      exact (A.unframe_value_gradient hS hz hq (he q hq)).1
    exact admGradientDefect_transport (fun k => (A.shift_smooth k).differentiable (by simp) p)
      (A.lapse_smooth.differentiable (by simp) p)
      (((hz (some none)).contDiffAt hn).differentiableAt (by simp))
      (((hz none).contDiffAt hn).of_le (by simp))
      (fun k => ((A.unframe_smooth hz k).contDiffAt hn).differentiableAt (by simp))
      hValue
      (A.unframe_value_gradient hS hz (hSub p hp) (he p (hSub p hp))).2 j
  have hD₀ (x : Space3) (j : Axis) : D j ((if forward then a else b),x) = 0 := by
    simp [D, w, U, u, unframe, admUnframeState, hzero x, hgrad x j, mulVec, dotProduct]
  have hExact (p : Four) (hp : p.1 ∈ Icc a b) : U p = admScalarWaveState A.lapse A.shift u p := by
    have hD' := A.gradientDefect_zero forward hla hbh (fun j => (hD j).of_le (by simp)) hD₀ hTrans hp
    refine Prod.ext ?_ (Prod.ext (funext fun j => sub_eq_zero.mp (hD' j)) rfl)
    have hb := (A.unframe_value_gradient hS hz (hSub p hp) (he p (hSub p hp))).1
    change admNormalD A.shift u p = A.lapse p * b₀ p at hb
    change b₀ p = admNormalD A.shift u p / A.lapse p
    rw [hb, mul_div_cancel_left₀ _ (A.lapse_pos p).ne']
  intro p hp
  have hpS := hSub p (Ioo_subset_Icc_self hp.1)
  obtain ⟨v,hv,_,_,hvu⟩ := exists_admCompactScalarSource hS isCompact_singleton
    (singleton_subset_iff.mpr hpS) (hz none)
  have hUV : U =ᶠ[𝓝 p] admScalarWaveState A.lapse A.shift v := by
    have hG := hvu p (by simp)
    have hj (j : Index) := d4_germ hG j
    have hsj : ∀ᶠ q in 𝓝 p, ∀ j : Index, d4 v j q = d4 u j q := eventually_all.mpr hj
    filter_upwards [isOpen_Ioo.preimage continuous_fst |>.mem_nhds hp.1, hG, hsj] with q hq hqv hd
    rw [hExact q (Ioo_subset_Icc_self hq)]
    simp only [admScalarWaveState, admUnitNormalD, admNormalD, hqv, hd, u]
  have h := A.unframe_equation hS hz hpS (he p hpS)
  change admWaveStateD U 0 p + (∑ k : Axis, admWaveSymbol ((A.inverseSpatial p)⁻¹)
      (A.lapse p) (A.shift p) (fun j => axis k j) (admWaveStateD U k.succ p)) =
      admScalarLower A.metric A.lapse A.shift p (U p) + admScalarForcing (A.lapse p) (F p) at h
  simp only [stateD_germ hUV, hUV.eq_of_nhds] at h
  have h' := admScalarWaveState_equation_lower (h := fun q => (A.inverseSpatial q)⁻¹)
    (fun q => (A.inverseSpatial_pos q).inv)
    (fun j => (A.shift_smooth j).of_le (by simp)) (A.lapse_smooth.of_le (by simp))
    A.lapse_pos (hv.of_le (by simp)) p
  change _ = _ + admScalarForcing (A.lapse p) (box A.metric v p) at h'
  have hF := add_left_cancel (h'.symm.trans h)
  have hb := congrArg (fun Z : ADMFirstOrderState => Z.1) hF
  exact ⟨(box_germ A.metric (hvu p (by simp))).symm.trans
    (mul_left_cancel₀ (neg_ne_zero.mpr (A.lapse_pos p).ne') hb), hExact p (Ioo_subset_Icc_self hp.1)⟩

/-- Existence for the covariant scalar wave on a compact ADM extension,
with zero data on the indicated interior slice outside the forcing. -/
theorem exists_scalarWave_of_zeroCollar (A : ADMCompactExtension G N V K)
    {lo a b hi : ℝ} (forward : Bool) (hla : lo < a) (hab : a ≤ b) (hbh : b < hi)
    (F : Function4) (hF : ContDiff ℝ ∞ F) (hFK : HasCompactSupport F)
    (hF₀ : ∀ t ∈ (if forward then Icc lo a else Icc b hi), ∀ x, F (t,x) = 0) :
    ∃ u : Function4, ContDiffOn ℝ ∞ u (Ioo lo hi ×ˢ univ) ∧
      (∀ x, u ((if forward then a else b),x) = 0) ∧
      ∀ p ∈ Ioo a b ×ˢ (univ : Set Space3), box A.metric u p = F p := by
  obtain ⟨z,_,_,hs,he,hZ⟩ := A.exists_framedScalarState
    (hla.le.trans (hab.trans hbh.le)) forward (fun _ => 0) F
    (fun _ => contDiff_const) (fun _ => HasCompactSupport.zero) hF hFK
  let t₀ := if forward then a else b
  have hclosed : t₀ ∈ Icc lo hi := by
    cases forward <;> simp [t₀, hla.le, hbh.le, hla.le.trans hab, hab.trans hbh.le]
  have hOpen : t₀ ∈ Ioo lo hi := by
    cases forward <;> simp [t₀, hla, hbh, hla.trans_le hab, hab.trans_lt hbh]
  have hside : t₀ ∈ (if forward then Icc lo t₀ else Icc t₀ hi) := by
    cases forward
    · exact left_mem_Icc.mpr hclosed.2
    · exact right_mem_Icc.mpr hclosed.1
  have hzero (x : Space3) : z (t₀,x) = 0 := by
    apply hZ t₀ hclosed (by simp) _ t₀ hside x
    cases forward <;> exact hF₀
  have hgrad (x : Space3) (j : Axis) : d4 (fun p => z p none) j.succ (t₀,x) = 0 := by
    have h : DifferentiableAt ℝ (fun p => z p none) (t₀,x) :=
      ((hs none).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨hOpen, mem_univ x⟩)).differentiableAt (by simp)
    rw [QG.Scalar.Geometry.ADM.d4_space h j]
    have hz : (fun y => z (t₀,y) none) = 0 := funext fun y => congrFun (hzero y) none
    rw [hz]
    simp [partialD]
  exact ⟨fun q => z q none,hs none,fun x => congrFun (hzero x) none,
    fun p hp => (A.framedScalarEquation_box_of_zero forward hla hbh hs he hzero hgrad p hp).1⟩

end ADMCompactExtension
end QG.Scalar.Fields
