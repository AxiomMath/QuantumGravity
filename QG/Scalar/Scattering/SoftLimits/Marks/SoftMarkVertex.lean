import QG.Scalar.Scattering.Trees.Expansion.FastTreeVertex
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkFilter

/-! The full rescaled vertex along sequences of displaced momenta. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests Fields

open private planeTriple_ne_zero_ae rarePlane_continuous rarePlane_smul rareSplitGap_continuous
  rareTripleRadius rareTripleRadius_pos rareTripleRadius_continuous rareTripleRadius_smul
  cutDyad cutDyad_pos gapStageWidth activeDyads_eventually scaledTail_eventually dyadicTail_one
  from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private fastShear_coefficient_diagonal fastShear_diagonal_extract fastShear_rotate_diagonal
  from QG.Scalar.Scattering.DatedPackets.FastShearScale
open private trialRawEinsteinCubic from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private symbolCoefficient shellSymbol cubicKernel_eq_symbol tensorSymbol tensorConstant
  polarizedJet matterSymbol matterSymbol_apply matterCoefficient radiusProduct symbolPrefactor from QG.Boson.Symbol
open private legJet phaseDirection from QG.Boson.Symbol.PlaneJet
open private legScale from QG.Boson.WhiteSymbol.Scaling
open private wickVertexInput wickVertexWeight wickVertexScreen wickVertexMomenta_smooth
  wickVertexWeight_smooth wickVertexScreen_smooth
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexChart

private theorem softMarkVertex_parent_ne {z : Space3 × Space3}
    (hz : ∀ i, planeTriple z i ≠ 0) : z.1 + z.2 ≠ 0 := by
  have h := hz 2
  change -z.1 - z.2 ≠ 0 at h
  rwa [show -z.1 - z.2 = -(z.1 + z.2) by abel, neg_ne_zero] at h

private theorem softMarkVertex_shear_coefficient (c : Constants) (k : Shell 3)
    (hk : ∀ j, k j ≠ 0) (a : Spins 3) :
    trialEinsteinCubicCoefficient c k a = WhiteSymbol.average (symbolCoefficient c) k a := by
  let δ (b : Spins 3) := trialEinsteinCubicCoefficient c k b -
    WhiteSymbol.average (symbolCoefficient c) k b
  refine sub_eq_zero.mp (show δ a = 0 from fastShear_diagonal_extract k a δ ?_ ?_)
  · intro σ hσ
    simpa only [δ, trialEinsteinCubicCoefficient, hσ] using congrArg₂ (· - ·)
      (WhiteSymbol.average_invariant (trialRawEinsteinCubic c) k a σ)
      (WhiteSymbol.average_invariant (symbolCoefficient c) k a σ)
  · intro f
    simp only [δ, sub_mul, Finset.sum_sub_distrib, fastShear_coefficient_diagonal c k hk]
    apply sub_eq_zero.mpr
    simp only [WhiteSymbol.average, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by
      rw [fastShear_rotate_diagonal, cubicKernel_eq_symbol c (k ∘ σ) f (fun j => hk (σ j))]
      exact symbol_basis_expansion _ _

private theorem softMarkVertex_symbol_continuousAt (c : Constants) (a : Spins 3)
    {k : Shell 3} (hk : ∀ j, k j ≠ 0) :
    ContinuousAt (fun q => symbolCoefficient c q a) k := by
  have hR : Continuous momentumRadius := continuous_finsetSum _ fun j _ => (continuous_apply j).norm
  have hP : Continuous radiusProduct := continuous_finsetProd _ fun j _ => (continuous_apply j).norm
  have hR₀ := (momentumRadius_pos hk).ne'
  have hP₀ : radiusProduct k ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => norm_ne_zero_iff.mpr (hk j)
  have hCoord (j : Fin 3) (d : Axis) : Continuous (fun q : Shell 3 => q j d) :=
    (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) d).comp (continuous_apply j)
  have hLeg (j : Fin 3) : ContinuousAt
      (fun q : Shell 3 => normalizedLeg (momentumRadius q) (q j) (symbolUnit (a j))) k := by
    have hRC := (Complex.continuous_ofReal.comp hR).continuousAt (x := k)
    have hRC₀ := Complex.ofReal_ne_zero.mpr hR₀
    have hD (i : Axis) : ContinuousAt (fun q : Shell 3 =>
        phaseDirection (q j) i / (momentumRadius q : ℂ)) k :=
      (continuousAt_const.mul ((Complex.continuous_ofReal.comp (hCoord j i)).continuousAt)).div
        hRC hRC₀
    have hN : ContinuousAt (fun q : Shell 3 =>
        Complex.I * ((‖q j‖ : ℂ) / (momentumRadius q : ℂ))) k :=
      continuousAt_const.mul
        (((Complex.continuous_ofReal.comp (continuous_apply j).norm).continuousAt).div hRC hRC₀)
    simp only [normalizedLeg_apply, legJet]
    exact continuousAt_const.prodMk ((continuousAt_pi.mpr fun i => (hD i).smul continuousAt_const).prodMk
      ((continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun l =>
        ((hD i).mul (hD l)).smul continuousAt_const).prodMk (hN.smul continuousAt_const)))
  have hTensor : ContinuousAt (fun q : Shell 3 => tensorSymbol q (fun j => symbolUnit (a j))) k := by
    simp only [tensorSymbol, smul_apply, smul_eq_mul,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact (polarizedJet.cont.continuousAt.comp (continuousAt_pi.mpr hLeg)).const_mul _
  have hMatter : ContinuousAt (fun q : Shell 3 => matterSymbol q (fun j => symbolUnit (a j))) k := by
    simp only [matterSymbol_apply]
    apply ContinuousAt.const_mul
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ => ?_
    apply ContinuousAt.mul_const
    unfold matterCoefficient
    exact Complex.continuous_ofReal.continuousAt.comp
      (((hCoord 1 i).continuousAt.div hR.continuousAt hR₀).mul
        ((hCoord 2 l).continuousAt.div hR.continuousAt hR₀))
  have hRatio : ContinuousAt (fun q => (↑(momentumRadius q / radiusProduct q) : ℂ)) k :=
    Complex.continuous_ofReal.continuousAt.comp (hR.continuousAt.div hP.continuousAt hP₀)
  simp only [symbolCoefficient, shellSymbol, smul_apply, _root_.add_apply, smul_eq_mul]
  exact (hRatio.const_mul _).mul (hTensor.add hMatter)

private theorem softMarkVertex_uncut_continuousAt (c : Constants) (a : Spins 3)
    {k : Shell 3} (hk : ∀ j, k j ≠ 0) : ContinuousAt (fun q => fastShear_uncut c q a) k := by
  have hCoeff : ContinuousAt (fun q => WhiteSymbol.average (symbolCoefficient c) q a) k := by
    unfold WhiteSymbol.average
    refine ContinuousAt.const_mul (tendsto_finsetSum _ fun σ _ => ?_) _
    exact (softMarkVertex_symbol_continuousAt c (a ∘ σ) (fun j => hk (σ j))).comp
      (continuous_pi fun j => continuous_apply (σ j)).continuousAt
  have hEq : (fun q => WhiteSymbol.average (symbolCoefficient c) q a) =ᶠ[𝓝 k]
      (fun q => trialEinsteinCubicCoefficient c q a) := by
    have h := eventually_all.mpr fun j : Fin 3 =>
      (continuous_apply j).continuousAt.eventually (isOpen_ne.mem_nhds (hk j))
    filter_upwards [h] with q hq
    exact (softMarkVertex_shear_coefficient c q hq a).symm
  have hScale : Continuous (legScale c) :=
    continuous_finsetProd _ fun j _ => Real.continuous_sqrt.comp
      ((continuous_const.mul (continuous_apply j).norm).div_const 2)
  exact (Complex.continuous_ofReal.comp hScale).continuousAt.mul (hCoeff.congr_of_eventuallyEq hEq.symm)

private theorem softMarkVertex_shear_continuousAt (c : Constants) (x y d : Component)
    {z : Space3 × Space3} (hz : ∀ i, planeTriple z i ≠ 0) :
    ContinuousAt (fastTreeShear c x y d) z := by
  have hParent := softMarkVertex_parent_ne hz
  unfold fastTreeShear
  apply ContinuousAt.const_mul
  refine tendsto_finsetSum _ fun a _ => ?_
  have hp : ContinuousAt (fun w => fastShear_uncut c (planeTriple w) a) z :=
    (softMarkVertex_uncut_continuousAt c a hz).comp (f := planeTriple) rarePlane_continuous.continuousAt
  have hm : ContinuousAt (fun w => fastShear_uncut c (-planeTriple w) a) z :=
    (softMarkVertex_uncut_continuousAt c a (k := -planeTriple z)
      (fun j => neg_ne_zero.mpr (hz j))).comp (f := fun w => -planeTriple w)
        rarePlane_continuous.neg.continuousAt
  have hconj : ContinuousAt (fun w => conj (fastShear_uncut c (planeTriple w) a)) z :=
    Complex.continuous_conj.continuousAt.comp hp
  have hw : ContinuousAt (fastTreeWhite c a) z := by
    unfold fastTreeWhite
    exact ((((hconj.add hm).div_const 2).mul_const _).mul_const _).mul_const _
  have hx : ContinuousAt (fun w : Space3 × Space3 => screenCoordinate x w.1 (a 0)) z :=
    (contDiffAt_screenCoordinate x (a 0) (show z.1 ≠ 0 from hz 0)).continuousAt.comp
      (f := Prod.fst) continuous_fst.continuousAt
  have hy : ContinuousAt (fun w : Space3 × Space3 => screenCoordinate y w.2 (a 1)) z :=
    (contDiffAt_screenCoordinate y (a 1) (show z.2 ≠ 0 from hz 1)).continuousAt.comp
      (f := Prod.snd) continuous_snd.continuousAt
  have hd : ContinuousAt (fun w : Space3 × Space3 => screenCoordinate d (w.1 + w.2) (a 2)) z :=
    (contDiffAt_screenCoordinate d (a 2) hParent).continuousAt.comp
      (f := fun w : Space3 × Space3 => w.1 + w.2) (continuous_fst.add continuous_snd).continuousAt
  exact ((hw.mul hx).mul hy).mul hd

private theorem softMarkVertex_gap_continuousAt (c : Constants) (x y d : Component)
    {z : Space3 × Space3} (hz : ∀ i, planeTriple z i ≠ 0) (hg : 0 < rareSplitGap z) :
    ContinuousAt (fastTreeGap c x y d) z := by
  let q := wickVertexPlane z
  have hParent := softMarkVertex_parent_ne hz
  have hLeg (j : Fin 3) : wickVertexMomenta q j ≠ 0 := by
    fin_cases j
    · exact hz 0
    · exact hz 1
    · exact hParent
  have hQ : Continuous wickVertexPlane :=
    continuous_fst.prodMk (continuous_snd.prodMk (continuous_fst.add continuous_snd))
  have hS : 0 < wickVertexPerimeter (wickVertexInput q) := by
    change 0 < ∑ j, ‖wickVertexMomenta q j‖
    exact Finset.sum_pos (fun j _ => norm_pos_iff.mpr (hLeg j)) Finset.univ_nonempty
  have hInput : ContinuousAt wickVertexInput q := by
    apply continuousAt_pi.mpr
    intro j
    have hj := (wickVertexMomenta_smooth j).continuous.continuousAt (x := q)
    exact hj.prodMk (hj.norm.prodMk ((wickVertexScreen_smooth (hLeg j)).continuousAt.comp
      (f := fun w => wickVertexMomenta w j) hj))
  have hWeight : ContinuousAt (fun w : WickVertexMomenta =>
      ∏ j, wickVertexWeight (wickVertexMomenta w j)) q := by
    refine tendsto_finsetProd _ fun j _ => ?_
    exact (wickVertexWeight_smooth (hLeg j)).continuousAt.comp (f := fun w => wickVertexMomenta w j)
      (wickVertexMomenta_smooth j).continuous.continuousAt
  unfold fastTreeGap
  apply ContinuousAt.const_mul
  refine tendsto_finsetSum _ fun t _ => ?_
  have hV : ContinuousAt (relativeEntry_wickShell_physicalVertex c x y t) q := by
    unfold relativeEntry_wickShell_physicalVertex relativeEntry_wickShell_vertex
    exact hWeight.smul ((wickVertexPhysicalNumerator_smooth c x y t _ hS).continuousAt.comp hInput)
  exact (((hV.comp (f := wickVertexPlane) hQ.continuousAt).div
    (Complex.continuous_ofReal.comp rareSplitGap_continuous).continuousAt
    (Complex.ofReal_ne_zero.mpr hg.ne')).mul
    ((contDiffAt_screenCoordinate d t hParent).continuousAt.comp
      (f := fun w : Space3 × Space3 => w.1 + w.2) (continuous_fst.add continuous_snd).continuousAt))

private theorem softMarkVertex_shear_plateau (cut : ShearCut)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) {z : Space3 × Space3}
    (hz : ∀ i, planeTriple z i ≠ 0) {w : ℕ → Space3 × Space3} (hw : Tendsto w atTop (𝓝 z)) :
    ∀ᶠ j in atTop, rareShearFilter cut (a j)⁻¹ (w j) = 1 := by
  let R (p : Space3 × Space3) := rareTripleRadius (planeTriple p)
  let U := 2 * R z
  have hRpos : 0 < R z := rareTripleRadius_pos _ (hz 0)
  have hU : 0 < U := by dsimp only [U]; positivity
  have hR : Tendsto (fun j => R (w j)) atTop (𝓝 (R z)) :=
    ((rareTripleRadius_continuous.comp rarePlane_continuous).tendsto z).comp hw
  have hRbounds : ∀ᶠ j in atTop, R (w j) ∈ Ioo 0 U :=
    hR.eventually (Ioo_mem_nhds hRpos (by dsimp only [U]; linarith))
  let δ (i : Fin 3) := ‖planeTriple z i‖ / 2
  have hδ (i : Fin 3) : 0 < δ i := half_pos (norm_pos_iff.mpr (hz i))
  have hlegs : ∀ᶠ j in atTop, ∀ i, δ i < ‖planeTriple (w j) i‖ := by
    refine eventually_all.mpr fun i => ?_
    exact ((((continuous_apply i).comp rarePlane_continuous).norm.tendsto z).comp hw).eventually
      (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr (hz i))))
  let L (j : ℕ) := (a j)⁻¹
  have hL := tendsto_inv_nhdsGT_zero.comp ha
  have haPos : ∀ᶠ j in atTop, 0 < a j := ha.eventually self_mem_nhdsWithin
  have hplus : Tendsto (fun t : ℝ => 2 + t) atTop atTop :=
    tendsto_atTop_mono (fun t : ℝ => le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)) tendsto_id
  have hlog : Tendsto (fun t : ℝ => Real.sqrt (Real.log (2 + t))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hplus)
  have hwidth : ∀ᶠ t : ℝ in atTop, ∀ i : Fin 3, 4 * U / δ i ≤ Real.sqrt (Real.log (2 + t)) :=
    eventually_all.mpr fun i => hlog.eventually_ge_atTop _
  filter_upwards [haPos, hRbounds, hlegs,
    scaledTail_eventually L hL (radius := U) (by norm_num : (0 : ℝ) < 1/2) cut.first,
    activeDyads_eventually L hL (by norm_num : (0 : ℝ) < 1/2) hU cut.first hwidth]
    with j hj hRj hl htail hwid
  rw [show (L j)⁻¹ = a j by exact inv_inv _] at htail hwid
  let t := a j * R (w j)
  have ht : 0 < t := mul_pos hj hRj.1
  have htr : (2 : ℝ) ^ cut.first * t ≤ 2 * (1 / 2 : ℝ) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRj.2.le hj.le) (by positivity)).trans htail
  have hlo (u : ℝ) (hu : cut.rho u ≠ 0) : (1 / 2 : ℝ) < u :=
    (cut.support (subset_tsupport _ (Function.mem_support.mpr hu))).1
  have hsum := dyadicTail_one cut.first (cut.partition t ht) hlo ht htr
  simp only [rareShearFilter, inv_inv]
  refine Eq.trans (tsum_congr fun n => ?_) hsum
  have hrad : rareTripleRadius (planeTriple (a j • w j)) = t := by
    rw [rarePlane_smul, rareTripleRadius_smul hj.le]
  change cut.rho (cutDyad cut.first n * rareTripleRadius (planeTriple (a j • w j))) *
      (∏ i, cut.mu (cutDyad cut.first n * Real.sqrt (Real.log (2 + cutDyad cut.first n)) *
        ‖planeTriple (a j • w j) i‖)) = cut.rho (cutDyad cut.first n * t)
  rw [hrad]
  by_cases hn : cut.rho (cutDyad cut.first n * t) = 0
  · rw [hn, zero_mul]
  · have hactive := hlo _ hn
    have hwide := hwid n (hactive.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hRj.2.le hj.le) (cutDyad_pos _ _).le))
    have hμ (i : Fin 3) : cut.mu (cutDyad cut.first n * Real.sqrt (Real.log (2 + cutDyad cut.first n)) *
        ‖planeTriple (a j • w j) i‖) = 1 := by
      apply cut.step.2.2
      have hbound : 4 * R (w j) ≤ Real.sqrt (Real.log (2 + cutDyad cut.first n)) *
          ‖planeTriple (w j) i‖ :=
        ((mul_le_mul_of_nonneg_left hRj.2.le (by norm_num)).trans
          ((div_le_iff₀ (hδ i)).mp (hwide i))).trans
        (mul_le_mul_of_nonneg_left (hl i).le (Real.sqrt_nonneg _))
      rw [rarePlane_smul, norm_smul, Real.norm_of_nonneg hj.le]
      calc
        2 = 4 * (1 / 2 : ℝ) := by norm_num
        _ ≤ 4 * (cutDyad cut.first n * t) := mul_le_mul_of_nonneg_left hactive.le (by norm_num)
        _ = (cutDyad cut.first n * a j) * (4 * R (w j)) := by dsimp only [t]; ring
        _ ≤ (cutDyad cut.first n * a j) *
            (Real.sqrt (Real.log (2 + cutDyad cut.first n)) * ‖planeTriple (w j) i‖) :=
          mul_le_mul_of_nonneg_left hbound (mul_nonneg (cutDyad_pos _ _).le hj.le)
        _ = _ := by ring
    simp only [hμ, Finset.prod_const_one, mul_one]

/-- The full rescaled vertex converges along any converging sequence of
momentum pairs at almost every limit point after one subsequence selection. -/
theorem FastTreeVertex.soft_subseq (V : FastTreeVertex) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (x y d : Component)
    (s : ℕ → ℕ) (hs : StrictMono s) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ g : Space3 × Space3 → ℂ,
      ∀ᵐ z ∂volume, ∀ y' : ℕ → Space3 × Space3, Tendsto y' atTop (𝓝 z) →
        Tendsto (fun j => V.value c cut D (s (r j)) (a (s (r j))) x y d (y' j))
          atTop (𝓝 (g z)) := by
  cases V with
  | shear =>
    refine ⟨id, strictMono_id, fastTreeShear c x y d, ?_⟩
    filter_upwards [planeTriple_ne_zero_ae] with z hz y' hy'
    have hp := softMarkVertex_shear_plateau cut (ha.comp hs.tendsto_atTop) hz hy'
    refine ((softMarkVertex_shear_continuousAt c x y d hz).tendsto.comp hy').congr' ?_
    filter_upwards [hp] with j hj
    change rareShearFilter cut (a (s j))⁻¹ (y' j) = 1 at hj
    simp only [FastTreeVertex.value, id_eq, hj, Complex.ofReal_one, one_mul, Function.comp_apply]
  | gap I =>
    obtain ⟨r, hr, g, hg⟩ := softMark_filter_subseq cut D (I ∘ s) (ha.comp hs.tendsto_atTop)
    refine ⟨r, hr, fun z => (g z : ℂ) * fastTreeGap c x y d z, ?_⟩
    filter_upwards [planeTriple_ne_zero_ae, rareSplitGap_pos_ae, hg] with z hz hgap hfilter y' hy'
    exact (hfilter y' hy').ofReal.mul ((softMarkVertex_gap_continuousAt c x y d hz hgap).tendsto.comp hy')

/-- The value used at displaced momenta is Borel measurable, including
on the exceptional sets of the uncut kernels. -/
theorem FastTreeVertex.value_measurable (V : FastTreeVertex) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (j : ℕ) (b : ℝ) (x y d : Component) :
    Measurable (V.value c cut D j b x y d) := by
  classical
  cases V with
  | shear =>
    exact (rareShearFilter_measurable cut b⁻¹).complex_ofReal.mul (fastTreeShear_measurable c x y d)
  | gap I =>
    let A : Set (Space3 × Space3) := {z | 0 < rareSplitGap z ∧ ∀ i, planeTriple z i ≠ 0}
    have hA : MeasurableSet A := by
      rw [show A = {z | 0 < rareSplitGap z} ∩
          (⋂ i : Fin 3, {z | planeTriple z i ≠ 0}) from by ext z; simp [A]]
      exact (measurableSet_lt measurable_const rareSplitGap_continuous.measurable).inter
        (MeasurableSet.iInter fun i => (measurableSet_eq_fun
          ((continuous_apply i).comp rarePlane_continuous).measurable measurable_const).compl)
    have hCont : ContinuousOn (fastTreeGap c x y d) A := fun z hz =>
      (softMarkVertex_gap_continuousAt c x y d hz.2 hz.1).continuousWithinAt
    have hMeas := hCont.measurable_piecewise (continuousOn_const (c := (0 : ℂ))) hA
    have hZero (z : Space3 × Space3) (hz : z ∉ A) : fastTreeFilter cut D (I j) b z = 0 := by
      unfold fastTreeFilter
      apply Finset.sum_eq_zero
      intro n _
      by_contra hn
      obtain ⟨_, hwidth, hlegs, hgap⟩ := rareReturn_gapShell_support cut D n (b • z) hn
      have hδ : 0 < (4 * cutDyad D.first n * gapStageWidth D (cutDyad D.first n))⁻¹ :=
        inv_pos.mpr (mul_pos (mul_pos (by norm_num) (cutDyad_pos _ _)) hwidth)
      have hscale : rareSplitGap (b • z) = |b| * rareSplitGap z := by
        unfold rareSplitGap
        simp only [Prod.smul_fst, Prod.smul_snd, ← smul_add, norm_smul, Real.norm_eq_abs]
        ring
      apply hz
      refine ⟨pos_of_mul_pos_right (hscale ▸ hδ.trans hgap) (abs_nonneg b), fun i hi => ?_⟩
      have hk : 0 < ‖planeTriple (b • z) i‖ := hδ.trans (hlegs i).1
      simp only [rarePlane_smul, hi, smul_zero, norm_zero, lt_self_iff_false] at hk
    change Measurable (fun z => (fastTreeFilter cut D (I j) b z : ℂ) * fastTreeGap c x y d z)
    convert ((fastTreeFilter_measurable cut D (I j) b).complex_ofReal.mul hMeas) using 1
    funext z
    change _ = (fastTreeFilter cut D (I j) b z : ℂ) * A.piecewise (fastTreeGap c x y d) 0 z
    by_cases hz : z ∈ A
    · simp only [Set.piecewise, ite_eq_left hz]
    · simp only [hZero z hz, Complex.ofReal_zero, zero_mul]

end QG.Scalar.Scattering
