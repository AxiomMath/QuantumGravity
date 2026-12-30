import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkDouble
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkEnergy
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkOscillation

/-! Strong decay after transfer of one hard leg between the two ends.
The common dilation acts on both copies of the integral and their shared
soft label. The covariance error may retain the full angular average. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open private crossLeg crossLeg_surjective crossLeg_witness
  from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkPhase
open private softMarkOscillation_phase_diff from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkOscillation
open private split_conj_phase from QG.Scalar.Scattering.Clustering.FieldSplitSector

private def transferAngle (w : ℝ × ℝ) (z : Shell 4) : ℝ :=
  softMarkAngle true w.1 w.2 ![z 0,z 1] (z 2) - softMarkAngle true w.1 w.2 ![z 0,z 1] (z 3)

private theorem transferAngle_ne_zero {w : ℝ × ℝ} (hw : w ≠ 0) :
    ∀ᵐ z ∂volume, transferAngle w z ≠ 0 := by
  let v : Fin 6 → ℝ := ![-w.1,w.1-w.2,-w.2,w.1,w.2-w.1,w.2]
  have hv : v ≠ 0 := fun he => hw (Prod.ext (congrFun he 3) (congrFun he 5))
  filter_upwards [fastTree_energy_ae crossLeg crossLeg_surjective v (crossLeg_witness hv)] with z hz
  have he : transferAngle w z = ∑ i, v i * ‖crossLeg i z‖ := by
    rw [transferAngle, softMarkOscillation_phase_diff, Fin.sum_univ_six]
    change (-w.1 * (‖z 2 + z 1‖ - ‖z 2‖) - w.2 * (‖z 2‖ + ‖z 0 - z 2‖)) -
      (-w.1 * (‖z 3 + z 1‖ - ‖z 3‖) - w.2 * (‖z 3‖ + ‖z 0 - z 3‖)) =
        -w.1 * ‖z 2 + z 1‖ + (w.1 - w.2) * ‖z 2‖ + -w.2 * ‖z 0 - z 2‖ +
          w.1 * ‖z 3 + z 1‖ + (w.2 - w.1) * ‖z 3‖ + w.2 * ‖z 0 - z 3‖
    ring
  rwa [he]

private theorem transferAngle_continuous : Continuous (Function.uncurry transferAngle) := by
  change Continuous (fun x : (ℝ × ℝ) × Shell 4 => transferAngle x.1 x.2)
  simp only [transferAngle,softMarkAngle,↓reduceIte]
  fun_prop

private theorem transfer_product {f g F G : ℕ → ℂ} {r s : ℕ → ℝ} {C t : ℝ}
    (hf : ∀ᶠ j in atTop, ‖f j‖ ≤ C ∧ ‖g j‖ ≤ C ∧ ‖G j‖ ≤ C)
    (hr : Tendsto (fun j => r j - s j) atTop (𝓝 t))
    (hF : Tendsto (fun j => F j - cis (r j) * f j) atTop (𝓝 0))
    (hG : Tendsto (fun j => G j - cis (s j) * g j) atTop (𝓝 0)) :
    Tendsto (fun j => F j * conj (G j) - cis t * (f j * conj (g j))) atTop (𝓝 0) := by
  have h₁ : IsBoundedUnder (· ≤ ·) atTop (fun j => ‖conj (G j)‖) :=
    ⟨C,show ∀ᶠ j in atTop, ‖conj (G j)‖ ≤ C from hf.mono fun _ h => by
      rw [Complex.norm_conj]; exact h.2.2⟩
  have h₂ : IsBoundedUnder (· ≤ ·) atTop (fun j => ‖cis (r j) * f j‖) :=
    ⟨C,show ∀ᶠ j in atTop, ‖cis (r j) * f j‖ ≤ C from hf.mono fun _ h => by
      rw [norm_mul,cis,Complex.norm_exp_I_mul_ofReal,one_mul]; exact h.1⟩
  have h₃ : IsBoundedUnder (· ≤ ·) atTop (fun j => ‖f j * conj (g j)‖) :=
    ⟨C*C,show ∀ᶠ j in atTop, ‖f j * conj (g j)‖ ≤ C*C from hf.mono fun j h => by
      rw [norm_mul,Complex.norm_conj]
      exact mul_le_mul h.1 h.2.1 (norm_nonneg _) ((norm_nonneg _).trans h.1)⟩
  have h₄ := (Complex.continuous_conj.tendsto 0).comp hG
  rw [map_zero] at h₄
  have hc : Continuous cis := by unfold cis; fun_prop
  have h₅ := ((hc.tendsto t).comp hr).sub (tendsto_const_nhds (x := cis t))
  rw [sub_self] at h₅
  have h := ((hF.zero_mul_isBoundedUnder_le h₁).add
    (isBoundedUnder_le_mul_tendsto_zero h₂ h₄)).add (h₅.zero_mul_isBoundedUnder_le h₃)
  rw [add_zero,add_zero] at h
  refine h.congr fun j => ?_
  simp only [Function.comp_apply, map_sub, map_mul, ← split_conj_phase]
  ring

/-- Dilation covariance at increments of order the reciprocal of the
larger scaled date suffices for strong convergence on the mixed ball. -/
theorem softMark_transfer_limit {r s : ℕ → ℝ}
    (hT : Tendsto (fun j => max |r j| |s j|) atTop atTop)
    (f : ℕ → Shell 1 × Shell 2 → Space3 → ℂ) {C R : ℝ}
    (hf : ∀ᶠ j in atTop, SoftMarkBox (f j) C R)
    (hd : ∀ u : ℕ → ℕ, StrictMono u → ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ b : ℝ, 0 < b →
      ∀ᵐ y : Shell 2 × Space3 ∂volume, ∀ k : Shell 1,
        Tendsto (fun n =>
          let j := u (v n)
          let a := b / max |r j| |s j|
          f j ((1+a) • k,(1+a) • y.1) ((1+a) • y.2) -
            cis (a * softMarkAngle true (r j) (s j) y.1 y.2) * f j (k,y.1) y.2)
          atTop (𝓝 0)) :
    SoftMarkSmall (fun j x => ∫ p, f j x p) := by
  refine ⟨hf.mono fun _ h => h.square.1, ?_⟩
  let T j := max |r j| |s j|
  let W j := (r j,s j)
  let V (j : ℕ) := (T j)⁻¹ • W j
  have hunit : ∀ᶠ j in atTop, ‖V j‖ = 1 := by
    filter_upwards [hT.eventually (eventually_gt_atTop 0)] with j hj
    have hn : ‖W j‖ = T j := by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    rw [show V j = ‖W j‖⁻¹ • W j by rw [hn]]
    exact norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp (hn.symm ▸ show 0 < T j from hj))
  apply tendsto_of_subseq_tendsto
  intro p hp
  obtain ⟨l,_,hl⟩ := strictMono_subseq_of_tendsto_atTop hp
  have hball : ∀ᶠ j in atTop, V (p (l j)) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
    filter_upwards [hl.tendsto_atTop.eventually hunit] with j hj
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hj.le
  obtain ⟨w,_,u,hu,hv⟩ :=
    (isCompact_closedBall (0 : ℝ × ℝ) 1).tendsto_subseq' hball.frequently
  have hwn : ‖w‖ = 1 :=
    tendsto_nhds_unique_of_eventuallyEq hv.norm tendsto_const_nhds
      ((hl.comp hu).tendsto_atTop.eventually hunit)
  have hw : w ≠ 0 := by intro he; simp [he] at hwn
  obtain ⟨v,hm,hstep⟩ := hd _ (hl.comp hu)
  let m := (p ∘ l) ∘ u ∘ v
  have htop : Tendsto m atTop atTop := (hl.comp (hu.comp hm)).tendsto_atTop
  have hV : Tendsto (V ∘ m) atTop (𝓝 w) := hv.comp hm.tendsto_atTop
  let : (volume : Measure (Shell 4 × Shell 1)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Shell 4)) (volume : Measure (Shell 1))
  let φ (x : Shell 4 × Shell 1) := transferAngle w x.1
  have hφ : Measurable φ :=
    transferAngle_continuous.measurable.comp (measurable_const.prodMk measurable_fst)
  have hne : ∀ᵐ x ∂volume, φ x ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (transferAngle_ne_zero hw)
  have hbox : ∀ᶠ j in atTop, SoftMarkBox (f (m j)) C R := htop.eventually hf
  have hdecay : Tendsto (fun j => ∫ x, softMarkTwin (f (m j)) x) atTop (𝓝 0) := by
    refine softMark_slow_dilation (T ∘ m) (hT.comp htop) φ hφ hne _
      (hbox.mono fun j h => h.twin.1) (hbox.mono fun j h => h.twin.2) ?_
    intro b hb
    have hfst : Measure.QuasiMeasurePreserving
        (Prod.fst : Shell 4 × Shell 1 → Shell 4) volume volume := Measure.quasiMeasurePreserving_fst
    filter_upwards [hfst.ae ((softMark_slot_pull 2 (.inl rfl)).ae (hstep b hb)),
      hfst.ae ((softMark_slot_pull 3 (.inr rfl)).ae (hstep b hb))] with x h₂ h₃
    let y : Shell 2 := ![x.1 0,x.1 1]
    let a j := b / T (m j)
    let angle (i : Fin 4) (j : ℕ) := a j * softMarkAngle true (r (m j)) (s (m j)) y (x.1 i)
    have hangle : Tendsto (fun j => angle 2 j - angle 3 j) atTop (𝓝 (b * φ x)) := by
      have h := ((transferAngle_continuous.tendsto (w,x.1)).comp
        (hV.prodMk_nhds (tendsto_const_nhds (x := x.1)))).const_mul b
      refine h.congr fun j => ?_
      simp only [Function.comp_apply, Function.uncurry, transferAngle,V,W,Prod.smul_fst,
        Prod.smul_snd,smul_eq_mul,angle,a,y,softMarkAngle,↓reduceIte,div_eq_mul_inv]
      ring
    have hvec (t : ℝ) : (![t • x.1 0,t • x.1 1] : Shell 2) = t • y := by
      funext i; fin_cases i <;> rfl
    simp only [softMarkTwin,softMarkSquare,Prod.smul_snd,Prod.smul_fst,Pi.smul_apply,hvec]
    refine transfer_product (C := C) ?_ hangle (h₂ x.2) (h₃ x.2)
    filter_upwards [hbox] with j hj
    exact ⟨(hj.2 _ _).1,(hj.2 _ _).1,(hj.2 _ _).1⟩
  refine ⟨l ∘ u ∘ v,?_⟩
  have hr := (Complex.continuous_re.tendsto 0).comp hdecay
  rw [Complex.zero_re] at hr
  refine hr.congr' ?_
  filter_upwards [hbox] with j hj
  exact congrArg Complex.re hj.square.2

end QG.Scalar.Scattering
