import QG.Scalar.Geometry.Spacetime.WaveJetJoin
import QG.Scalar.Geometry.Spacetime.WaveClosedTimeJets
import QG.Scalar.Fields.Reconstruction.WaveSignedSolve

/-! Smooth compact Cauchy data may be specified at an interior date of
the symmetric first-order wave system. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Geometry
open ScalarModel Fields

private structure OneSidedWaveJets {ι : Type*} [Fintype ι] (s : WaveSmoothSystem ι)
    (f : ι → Four → ℂ) (a b : ℝ) where
  val : List Axis → ι → Four → ℂ
  rate : List Axis → ι → Four → ℂ
  continuous_val : ∀ w i, ContinuousOn (val w i) (Icc a b ×ˢ univ)
  continuous_rate : ∀ w i, ContinuousOn (rate w i) (Icc a b ×ˢ univ)
  diff_val : ∀ t ∈ Icc a b, ∀ w i, Differentiable ℝ (fun x => val w i (t,x))
  diff_rate : ∀ t ∈ Icc a b, ∀ w i, Differentiable ℝ (fun x => rate w i (t,x))
  space_val : ∀ t ∈ Icc a b, ∀ w i j x, fderiv ℝ (fun z => val w i (t,z)) x (axis j) =
    val (w ++ [j]) i (t,x)
  space_rate : ∀ t ∈ Icc a b, ∀ w i j x, fderiv ℝ (fun z => rate w i (t,z)) x (axis j) =
    rate (w ++ [j]) i (t,x)
  time_val : ∀ t ∈ Ioo a b, ∀ w i x, HasDerivAt (fun z => val w i (z,x)) (rate w i (t,x)) t
  equation : ∀ i p, p ∈ Icc a b ×ˢ (univ : Set Space3) →
    rate [] i p = s.pointRhs f val i p

private theorem exists_forwardWaveJets {ι : Type*} [Fintype ι] (s : WaveSmoothSystem ι)
    {a b : ℝ} (hab : a ≤ b) (g f : ι → Function4)
    (hA : ∀ k i j, ContDiff ℝ ∞ (fun p : Four => (s.principal k i j).point [] p.1 p.2))
    (hB : ∀ i j, ContDiff ℝ ∞ (fun p : Four => (s.lower i j).point [] p.1 p.2))
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hgK : ∀ i, HasCompactSupport (g i)) (hfK : ∀ i, HasCompactSupport (f i)) :
    ∃ U : OneSidedWaveJets s (fun i p => (f i p : ℂ)) a b,
      ∀ i x, U.val [] i (a,x) = g i (a,x) := by
  let d := WaveSmoothData.ofCompact a g f hg hf hgK hfK
  have hc (t : ℝ) (i : ι) (G : ι → Function4) (h : ∀ i, ContDiff ℝ ∞ (G i)) :
      Continuous (fun x : Space3 => (G i (t,x) : ℂ)) :=
    Complex.continuous_ofReal.comp ((h i).continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨v,r,hI,hcV,_,hs,hx,hrs,hrx,ht,he,_⟩ :=
    s.exists_pointwiseJetEvolution d hab (fun i x => (g i (a,x) : ℂ)) (fun i p => (f i p : ℂ))
      (fun i => hc a i g hg) (WaveSmoothData.ofCompact_initial_ae a g f hg hf hgK hfK)
      (fun t _ => WaveSmoothData.ofCompact_forcing_ae a g f hg hf hgK hfK t)
      (fun t _ i => hc t i f hf)
  have hv (t : ℝ) (ht : t ∈ Icc a b) (w : List Axis) (i : ι) :
      Differentiable ℝ (fun x => v w i (t,x)) := (hs t ht w i).differentiable (by simp)
  have hcr := wave_timeJets_continuousOn s (fun i p => (f i p : ℂ)) v r
    (fun k i j => Complex.ofRealCLM.contDiff.comp (hA k i j))
    (fun i j => Complex.ofRealCLM.contDiff.comp (hB i j))
    (fun i => Complex.ofRealCLM.contDiff.comp (hf i)) hcV hv hx hrx he
  exact ⟨⟨v,r,hcV,hcr,hv,fun t ht w i => (hrs t ht w i).differentiable (by simp),
    hx,hrx,ht,fun i p hp => he p.1 hp.1 i p.2⟩,hI⟩

private def waveReflect : Four ≃ₜ Four :=
  (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl Space3)

private theorem waveReflect_apply (p : Four) : waveReflect p = (-p.1,p.2) := rfl

private theorem waveReflect_smooth : ContDiff ℝ ∞ waveReflect := by
  change ContDiff ℝ ∞ (fun p : Four => (-p.1,p.2))
  exact contDiff_fst.neg.prodMk contDiff_snd

private theorem reflect_memIcc {a b : ℝ} {p : Four} (hp : p.1 ∈ Icc a b) :
    (waveReflect p).1 ∈ Icc (-b) (-a) := ⟨neg_le_neg hp.2, neg_le_neg hp.1⟩

private def OneSidedWaveJets.reflect {ι : Type*} [Fintype ι] {s : WaveSmoothSystem ι}
    {f f' : ι → Four → ℂ} {a b : ℝ}
    (U : OneSidedWaveJets s.timeReverse f' (-b) (-a))
    (hF : ∀ i p, f' i p = -f i (waveReflect p)) :
    OneSidedWaveJets s f a b where
  val w i := U.val w i ∘ waveReflect
  rate w i := -(U.rate w i ∘ waveReflect)
  continuous_val w i :=
    (U.continuous_val w i).comp waveReflect.continuous.continuousOn
      (fun _ hp => ⟨reflect_memIcc hp.1,mem_univ _⟩)
  continuous_rate w i :=
    (U.continuous_rate w i).neg.comp waveReflect.continuous.continuousOn
      (fun _ hp => ⟨reflect_memIcc hp.1,mem_univ _⟩)
  diff_val t ht w i := U.diff_val (-t) ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩ w i
  diff_rate t ht w i := (U.diff_rate (-t) ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩ w i).neg
  space_val t ht w i j x := U.space_val (-t) ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩ w i j x
  space_rate t ht w i j x := by
    change fderiv ℝ (fun y => -U.rate w i (-t,y)) x (axis j) = -U.rate (w ++ [j]) i (-t,x)
    rw [fderiv_fun_neg, neg_apply,
      U.space_rate (-t) ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩ w i j x]
  time_val t ht w i x := by
    have hd₀ : HasDerivAt (fun z : ℝ => -z) (-1) t := (hasDerivAt_id t).neg
    have hd := (U.time_val (-t) ⟨neg_lt_neg ht.2,neg_lt_neg ht.1⟩ w i x).scomp t
      hd₀
    simpa only [waveReflect_apply, Function.comp_def, Pi.neg_apply, id_eq, neg_smul,
      one_smul] using hd
  equation i p hp := by
    have he := congrArg Neg.neg (U.equation i (waveReflect p) ⟨reflect_memIcc hp.1,mem_univ _⟩)
    simpa only [WaveSmoothSystem.pointRhs, WaveSmoothSystem.timeReverse,
      WaveSmoothMultiplier.timeReverse, Function.comp_def, waveReflect_apply, Pi.neg_apply,
      neg_neg, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib, ← neg_add, hF] using he

/-- From an interior marked slice, the same system has a jointly smooth
solution on both sides with the prescribed data and exact time equation. -/
theorem exists_smoothWave_interiorCauchy {ι : Type*} [Fintype ι] (s : WaveSmoothSystem ι)
    {a t b : ℝ} (hat : a < t) (htb : t < b) (g f : ι → Function4)
    (hA : ∀ k i j, ContDiff ℝ ∞ (fun p : Four => (s.principal k i j).point [] p.1 p.2))
    (hB : ∀ i j, ContDiff ℝ ∞ (fun p : Four => (s.lower i j).point [] p.1 p.2))
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hgK : ∀ i, HasCompactSupport (g i)) (hfK : ∀ i, HasCompactSupport (f i)) :
    ∃ v : List Axis → ι → Four → ℝ,
      (∀ i x, v [] i (t,x) = g i (t,x)) ∧
      (∀ w i, ContDiffOn ℝ ∞ (v w i) (Ioo a b ×ˢ univ)) ∧
      (∀ u ∈ Ioo a b, ∀ w i j x, fderiv ℝ (fun y => v w i (u,y)) x (axis j) =
        v (w ++ [j]) i (u,x)) ∧
      ∀ u ∈ Ioo a b, ∀ i x, HasDerivAt (fun z => v [] i (z,x))
        ((∑ k : Axis, ∑ j, (s.principal k i j).point [] u x * v [k] j (u,x)) +
          (∑ j, (s.lower i j).point [] u x * v [] j (u,x)) + f i (u,x)) u := by
  let g' (i : ι) := g i ∘ waveReflect
  let f' (i : ι) := -(f i ∘ waveReflect)
  obtain ⟨L',hL'⟩ := exists_forwardWaveJets s.timeReverse (neg_le_neg hat.le) g' f'
    (fun k i j => ((hA k i j).comp waveReflect_smooth).neg)
    (fun i j => ((hB i j).comp waveReflect_smooth).neg)
    (fun i => (hg i).comp waveReflect_smooth) (fun i => ((hf i).comp waveReflect_smooth).neg)
    (fun i => (hgK i).comp_homeomorph waveReflect)
    (fun i => ((hfK i).comp_homeomorph waveReflect).neg)
  let L : OneSidedWaveJets s (fun i p => (f i p : ℂ)) a t := L'.reflect fun i p => by simp only [f', Pi.neg_apply, Function.comp_apply, Complex.ofReal_neg]
  obtain ⟨R,hR⟩ := exists_forwardWaveJets s htb.le g f hA hB hg hf hgK hfK
  have hdata (i : ι) (x : Space3) : L.val [] i (t,x) = R.val [] i (t,x) := by
    rw [hR]
    simpa only [L, OneSidedWaveJets.reflect, waveReflect_apply, g', Function.comp_apply,
      neg_neg] using hL' i x
  obtain ⟨U,hI,hS,hX,hT⟩ := join_wave_spacetime_jets hat htb s (fun i p => (f i p : ℂ))
    L.val L.rate R.val R.rate
    (fun k i j => (Complex.ofRealCLM.contDiff.comp (hA k i j)).contDiffOn)
    (fun i j => (Complex.ofRealCLM.contDiff.comp (hB i j)).contDiffOn)
    (fun i => (Complex.ofRealCLM.contDiff.comp (hf i)).contDiffOn)
    L.continuous_val R.continuous_val L.continuous_rate R.continuous_rate
    L.diff_val R.diff_val L.diff_rate R.diff_rate L.space_val R.space_val L.space_rate R.space_rate
    L.time_val R.time_val L.equation R.equation hdata
  let v (w : List Axis) (i : ι) (p : Four) : ℝ := (U w i p).re
  refine ⟨v,fun i x => congrArg Complex.re ((hI i x).trans (hR i x)),
    fun w i => Complex.reCLM.contDiff.contDiffOn.comp (hS w i) (mapsTo_univ _ _), ?_, ?_⟩
  · intro u hu w i j x
    have hD : DifferentiableAt ℝ (fun y => U w i (u,y)) x :=
      (((hS w i).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (u,x) ∈ Ioo a b ×ˢ (univ : Set Space3) from ⟨hu,mem_univ _⟩))).differentiableAt
        (by simp)).comp x ((differentiableAt_const (c := u)).prodMk differentiableAt_id)
    have h := Complex.reCLM.hasFDerivAt.comp x hD.hasFDerivAt
    change (fderiv ℝ (Complex.reCLM ∘ fun y => U w i (u,y)) x) (axis j) = _
    rw [h.fderiv]
    exact congrArg Complex.re (hX u hu w i j x)
  · intro u hu i x
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hT u hu i x)
    simpa only [WaveSmoothSystem.pointRhs, Complex.reCLM_apply, Function.comp_def, Complex.add_re,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re, v] using h

end QG.Scalar.Geometry
