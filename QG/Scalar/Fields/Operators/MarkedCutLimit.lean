import QG.Scalar.Fields.Operators.MarkedCentering
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
import QG.Scalar.Fields.Operators.CutGraph

/-! At an untransported mark, the Wick correction to a dilated physical
probe vanishes on every Hilbert input after undoing the free dilation. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

/-- The comoving twist converges strongly to identity on the entire cut
Hilbert space. The proof uses the vanishing Wick moment on the vacuum and
commutation with the total orbit of the configuration translations. -/
theorem marked_cut_twist_strong {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) {f : Amp} (hf : Amplitude f) (v : H.E) :
    Tendsto (fun L => (S.scaling L).symm
      (A.twist S B (shift (dilate L f)) (S.scaling L v))) atTop (𝓝 v) := by
  let V (L : ℝ) := ((S.scaling L).trans (A.twist S B (shift (dilate L f)))).trans
    (S.scaling L).symm
  change Tendsto (fun L => V L v) atTop (𝓝 (LinearIsometryEquiv.refl ℂ H.E v))
  apply unitary_tendsto_of_total S.M_total
  intro u
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (marked_amplitude_wick_moment A B hf).sqrt.mul_const |(-1 / c.hbar)|
  rw [Real.sqrt_zero,zero_mul] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  change dist ((S.scaling L).symm
    (A.twist S B (shift (dilate L f)) (S.scaling L (S.M u S.vac)))) (S.M u S.vac) ≤ _
  rw [← (S.scaling L).dist_map, LinearIsometryEquiv.apply_symm_apply,
    S.scaling_M hL, S.scaling_vac hL]
  change dist ((A.form (shift (dilate L f))).action S B (-1 / c.hbar)
      (S.M (dilationFrame hL u) S.vac)) (S.M (dilationFrame hL u) S.vac) ≤ _
  rw [(A.form (shift (dilate L f))).action_M, LinearIsometryEquiv.dist_map, dist_eq_norm]
  exact (A.form _).vac_bound S B _

/-- The actual cut displacement of a dilated physical probe converges to
the ordinary Weyl operator, on every fixed comoving input. -/
theorem marked_cut_displacement_strong {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) {f : Amp} (hf : Amplitude f) (v : H.E) :
    Tendsto (fun L => (S.scaling L).symm (A.W S B (dilate L f) (S.scaling L v))) atTop
      (𝓝 (S.displacement f v)) := by
  refine (((S.displacement f).continuous.tendsto v).comp
    (marked_cut_twist_strong A S B hf v)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  dsimp only [Function.comp_apply]
  rw [A.W_apply]
  apply (S.scaling L).injective
  rw [S.scaling_displacement hL hf, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- On the empty physical prefix the measured mean is exactly zero. In the
cut coordinates of the same registered field the centered Weyl letter
has the ordinary limit without any fitted-wait hypothesis. -/
theorem marked_empty_cut_strong {c : Constants} {x : Realized c} (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hJ : x.J S.vac = S.vac)
    {f : Amp} (hf : Amplitude f) (v : x.H.E) :
    Tendsto (fun L => (S.scaling L).symm
      (x.J.symm (fluctuation w L ([], f) (x.J (S.scaling L v))))) atTop
      (𝓝 (S.displacement f v)) := by
  refine (marked_cut_displacement_strong A S B hf v).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hd := dilate_valid hL hf
  have hm := (fieldAt_ground x A S B hx w hJ (line_valid hd L⁻¹)).2
  change rawMean (w.Φ (responseProbe L f)) x.o = 0 at hm
  have hW := field_action x A S B hx w hd (S.scaling L v)
  change (S.scaling L).symm (A.W S B (dilate L f) (S.scaling L v)) =
    (S.scaling L).symm
      (x.J.symm (cis (-L * rawMean (w.Φ (responseProbe L f)) x.o) •
        w.W (dilate L f) (x.J (S.scaling L v))))
  rw [hm, mul_zero]
  simp only [cis, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
    hW, LinearIsometryEquiv.symm_apply_apply]

/-- The full bounded word has its ordinary limit at the empty mark on
the common cut Hilbert space, in the stated order on every input. -/
theorem marked_empty_cut_word {c : Constants} {x : Realized c} (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hJ : x.J S.vac = S.vac)
    (s : List Amp) (hs : ∀ f ∈ s, Amplitude f) (v : x.H.E) :
    let V (L : ℝ) := (S.scaling L).trans x.J
    Tendsto (fun L => (V L).symm
      ((s.map (fun f => fluctuation w L ([],f))).prod (V L v))) atTop
        (𝓝 ((s.map (fun f => unitaryOp (S.displacement f))).prod v)) := by
  let V (L : ℝ) := (S.scaling L).trans x.J
  let U (L : ℝ) (f : Amp) := ((V L).trans (w.W (dilate L f))).trans (V L).symm
  have hEq {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) (u : x.H.E) :
      (V L).symm (fluctuation w L ([], f) (V L u)) = U L f u := by
    have hm := (fieldAt_ground x A S B hx w hJ (line_valid (dilate_valid hL hf) L⁻¹)).2
    change rawMean (w.Φ (responseProbe L f)) x.o = 0 at hm
    change (V L).symm (cis (-L * rawMean (w.Φ (responseProbe L f)) x.o) •
      w.W (dilate L f) (V L u)) = U L f u
    rw [hm, mul_zero]
    simp only [cis,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_smul]
    rfl
  change Tendsto (fun L => (V L).symm
      ((s.map (fun f => fluctuation w L ([],f))).prod (V L v))) atTop _
  induction s with
  | nil =>
    simp only [List.map_nil,List.prod_nil,one_apply_eq_self,
      LinearIsometryEquiv.symm_apply_apply]
    exact tendsto_const_nhds
  | cons f s ih =>
    have hf := hs f List.mem_cons_self
    have ht : ∀ g ∈ s, Amplitude g := fun g hg => hs g (List.mem_cons_of_mem _ hg)
    have hU (u : x.H.E) : Tendsto (fun L => U L f u) atTop (𝓝 (S.displacement f u)) := by
      refine (marked_empty_cut_strong w A S B hx hJ hf u).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      exact hEq hL hf u
    simp only [List.map_cons,List.prod_cons,mul_apply_eq_comp]
    refine (unitary_tendsto_apply hU (ih ht)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [← hEq hL hf,LinearIsometryEquiv.apply_symm_apply]

/-- The finite centered vacuum law at the empty prefix evaluates to the
same ordered Gaussian used by the marked characteristic contract. -/
theorem marked_empty_cut_characteristic {c : Constants} {x : Realized c} (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hJ : x.J S.vac = S.vac)
    (s : List Amp) (hs : ∀ f ∈ s, Amplitude f) :
    Tendsto (fun L => ev x.o (s.map (fun f => fluctuation w L ([],f))).prod) atTop
      (𝓝 (gaussianWord s)) := by
  have ho : x.o = S.vac := by
    have h := x.Q.vacuum
    change x.o = x.θ.boundary.fock.o at h
    rwa [hx] at h
  have h := marked_empty_cut_word w A S B hx hJ s hs S.vac
  have hG := ((innerSL ℂ S.vac).continuous.tendsto _).comp h
  change Tendsto _ atTop (𝓝 (ev S.vac (s.map (fun f => unitaryOp (S.displacement f))).prod)) at hG
  rw [ordinary_gaussian_word S s (fun f hf => hs f hf)] at hG
  refine hG.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  let V := (S.scaling L).trans x.J
  have hv : V S.vac = x.o := by
    change x.J (S.scaling L S.vac) = x.o
    rw [S.scaling_vac hL,hJ,ho]
  change ⟪S.vac,V.symm ((s.map (fun f => fluctuation w L ([],f))).prod (V S.vac))⟫_ℂ = _
  rw [← V.inner_map_map, hv, V.apply_symm_apply]
  rfl

/-- The vacuum graph for a dilated physical probe converges to the ordinary
Stone column in the same comoving cut frame. -/
theorem marked_cut_vacuum_graph_limit {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) {f : Amp} (hf : Amplitude f)
    {X : Spectrum H} (hX : Stone X (fun t => S.displacement (t • f))) :
    ∃ y : H.E, Graph X.operator S.vac y ∧
      ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∃ z : H.E,
        Graph ((generators A S B (dilate L f)).1).operator S.vac z ∧
        ‖z - S.scaling L y‖ < ε := by
  obtain ⟨y,hy,-⟩ := ordinary_vacuum_graph S hf hX
  refine ⟨y,hy,fun ε hε => ?_⟩
  have ht := (marked_amplitude_wick_moment A B hf).sqrt.mul_const |(-1 / c.hbar)|
  rw [Real.sqrt_zero,zero_mul] at ht
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (gt_mem_nhds hε)] with L hL hεL
  let F := dilate L f
  let K := Real.sqrt ((A.form (shift F)).moment B) * |(-1 / c.hbar)|
  have hF : Amplitude F := dilate_valid hL hf
  have hStone := (generators_spec A S B hF).1
  obtain ⟨z,hz,-⟩ := cut_graph A S B hF hStone 0
  rw [S.expVec_congr (config_valid 0) zero_amplitude config_zero] at hz
  change Graph _ S.vac z at hz
  let q (t : ℝ) := A.W S B (t • F) S.vac - S.scaling L (S.displacement (t • f) S.vac)
  have hOrd : HasDerivAt (fun t : ℝ => S.scaling L (S.displacement (t • f) S.vac))
      (Complex.I • S.scaling L y) 0 := by
    have h := ((S.scaling L).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)
      |>.hasFDerivAt.comp_hasDerivAt 0 ((hX.2 _ _).mpr hy)
    change HasDerivAt (fun t : ℝ => S.scaling L (S.displacement (t • f) S.vac))
      (S.scaling L (Complex.I • y)) 0 at h
    rwa [map_smul] at h
  have hq : HasDerivAt q (Complex.I • (z - S.scaling L y)) 0 := by
    rw [smul_sub]
    exact ((hStone.2 S.vac z).mpr hz).sub hOrd
  have hq₀ : q 0 = 0 := by
    dsimp only [q]
    rw [zero_smul,zero_smul,S.displacement_zero,S.scaling_vac hL,A.W_apply,
      S.displacement_zero, shift_zero, A.twist_zero]
    exact sub_self _
  have hqBound (t : ℝ) (ht : |t| ≤ 1) : ‖q t‖ ≤ K * |t| := by
    have hfScale : dilate L (t • f) = t • F := by
      funext k i
      simp only [F,dilate,Pi.smul_apply,Complex.real_smul]
      ring
    have hm := A.moment_small B ht (shift F)
    change ‖A.W S B (t • F) S.vac - S.scaling L (S.displacement (t • f) S.vac)‖ ≤ _
    rw [S.scaling_displacement hL (line_valid hf t), hfScale, S.scaling_vac hL, A.W_apply,
      ← map_sub, LinearIsometryEquiv.norm_map]
    calc
      _ ≤ Real.sqrt ((A.form (shift (t • F))).moment B) * |(-1 / c.hbar)| :=
        (A.form _).vac_bound S B _
      _ ≤ Real.sqrt ((A.form (shift F)).moment B * t^2) * |(-1 / c.hbar)| := by
        have hShift : shift (t • F) = t • shift F := shift_smul t hF
        rw [hShift]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hm) (abs_nonneg _)
      _ = _ := by
        rw [Real.sqrt_mul (WickForm.moment_nonneg _ _),Real.sqrt_sq_eq_abs]
        dsimp [K]
        ring
  rw [hasDerivAt_iff_tendsto_slope_zero] at hq
  simp only [hq₀,sub_zero,zero_add] at hq
  have hn := hq.norm
  rw [norm_smul,Complex.norm_I,one_mul] at hn
  have hle : ‖z - S.scaling L y‖ ≤ K := by
    apply le_of_tendsto hn
    have hh : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |t| < 1 :=
      (continuous_abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))
    filter_upwards [hh, self_mem_nhdsWithin] with t ht ht₀
    have ha := abs_pos.mpr (show t ≠ 0 from ht₀)
    rw [norm_smul,norm_inv,Real.norm_eq_abs,inv_mul_le_iff₀ ha]
    simpa only [mul_comm] using hqBound t ht.le
  exact ⟨z,hz,hle.trans_lt hεL⟩

end QG.Scalar.Fields
