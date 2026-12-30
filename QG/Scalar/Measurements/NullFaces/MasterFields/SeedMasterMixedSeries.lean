import QG.Scalar.Measurements.NullFaces.Charts.SeedMasterDiagonalSeries
import QG.ScalarModel.NullFace

/-! The continuous Volterra solution for the coupled mixed equations on a diagonal chart. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped ContDiff Interval Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.Dirichlet (contDiffOn_signedParameterIntegral)
open private diagonalWave_box from QG.Scalar.Measurements.NullFaces.Charts.SeedMasterDiagonalSeries

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Store the second field in swapped coordinates so both integrals have the
same endpoints and each recursion step exchanges the two components. -/
private def mixedSeriesStep (C : Bool → QuotientPoint → E →L[ℝ] E)
    (W : Bool → QuotientPoint → E) (i : Bool) (p : QuotientPoint) : E :=
  ∫ t in p.1..p.2, C i (p.1,t) (W (!i) (t,p.1))

private def mixedSeriesTerm (C : Bool → QuotientPoint → E →L[ℝ] E)
    (F : Bool → ℝ → E) : ℕ → Bool → QuotientPoint → E
  | 0 => fun i p => F i p.1
  | n+1 => mixedSeriesStep C (mixedSeriesTerm C F n)

private theorem mixedSeriesStep_continuous {C : Bool → QuotientPoint → E →L[ℝ] E}
    {W : Bool → QuotientPoint → E} (hC : ∀ i, Continuous (C i))
    (hW : ∀ i, Continuous (W i)) (i : Bool) : Continuous (mixedSeriesStep C W i) := by
  apply (contDiff_zero (𝕜 := ℝ)).mp
  rw [← contDiffOn_univ]
  apply contDiffOn_signedParameterIntegral (J := (univ : Set ℝ))
    (f := fun q : QuotientPoint × ℝ => C i (q.1.1,q.2) (W (!i) (q.2,q.1.1)))
    (s := Prod.fst) (t := Prod.snd) isOpen_univ isOpen_univ ordConnected_univ
  · have hPair : Continuous (fun q : QuotientPoint × ℝ => (q.1.1,q.2)) :=
      continuous_fst.fst.prodMk continuous_snd
    have hSwap : Continuous (fun q : QuotientPoint × ℝ => (q.2,q.1.1)) :=
      continuous_snd.prodMk continuous_fst.fst
    exact (contDiff_zero.mpr (((hC i).comp hPair).clm_apply ((hW (!i)).comp hSwap))).contDiffOn
  · exact contDiff_fst.contDiffOn
  · exact contDiff_snd.contDiffOn
  · exact mapsTo_univ _ _
  · exact mapsTo_univ _ _

private theorem mixedSeriesTerm_continuous {C : Bool → QuotientPoint → E →L[ℝ] E}
    {F : Bool → ℝ → E} (hC : ∀ i, Continuous (C i)) (hF : ∀ i, Continuous (F i)) :
    ∀ n i, Continuous (mixedSeriesTerm C F n i)
  | 0, i => (hF i).comp continuous_fst
  | n+1, i => mixedSeriesStep_continuous hC (mixedSeriesTerm_continuous hC hF n) i

private theorem mixedSeriesTerm_bound {C : Bool → QuotientPoint → E →L[ℝ] E}
    {F : Bool → ℝ → E} {l r K M : ℝ}
    (hC : ∀ i, Continuous (C i)) (hF : ∀ i, Continuous (F i))
    (hK : 0 ≤ K)
    (hCoef : ∀ i p, p ∈ Icc l r ×ˢ Icc l r → ‖C i p‖ ≤ K)
    (hData : ∀ i x, x ∈ Icc l r → ‖F i x‖ ≤ M)
    (n : ℕ) (i : Bool) (p : QuotientPoint) (hp : p ∈ Icc l r ×ˢ Icc l r) :
    ‖mixedSeriesTerm C F n i p‖ ≤ M * K^n * |p.2-p.1|^n / n.factorial := by
  induction n generalizing i p with
  | zero => simpa [mixedSeriesTerm] using hData i p.1 hp.1
  | succ n ih =>
      let c := M * K^(n+1) / n.factorial
      let G (t : ℝ) := C i (p.1,t) (mixedSeriesTerm C F n (!i) (t,p.1))
      have ht (t : ℝ) (ht : t ∈ uIoc p.1 p.2) : t ∈ Icc l r :=
        ordConnected_Icc.uIcc_subset hp.1 hp.2 (uIoc_subset_uIcc ht)
      have hLocal (t : ℝ) (ht' : t ∈ uIoc p.1 p.2) : ‖G t‖ ≤ c * |t-p.1|^n := by
        calc
          _ ≤ ‖C i (p.1,t)‖ * ‖mixedSeriesTerm C F n (!i) (t,p.1)‖ :=
            (C i (p.1,t)).le_opNorm _
          _ ≤ K * (M * K^n * |p.1-t|^n / n.factorial) :=
            mul_le_mul (hCoef i _ ⟨hp.1,ht t ht'⟩) (ih _ _ ⟨ht t ht',hp.1⟩) (norm_nonneg _) hK
          _ = c * |t-p.1|^n := by
            dsimp only [c]
            rw [abs_sub_comm p.1 t,pow_succ]
            ring
      have hG : Continuous G :=
        ((hC i).comp (continuous_const.prodMk continuous_id)).clm_apply
          ((mixedSeriesTerm_continuous hC hF n (!i)).comp (continuous_id.prodMk continuous_const))
      have hc : Continuous (fun t : ℝ => c * |t-p.1|^n) :=
        continuous_const.mul ((continuous_id.sub continuous_const).abs.pow _)
      change ‖∫ t in p.1..p.2, G t‖ ≤ _
      refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
        ((setIntegral_mono_on (hG.norm.intervalIntegrable p.1 p.2).def'
          (hc.intervalIntegrable p.1 p.2).def' measurableSet_uIoc hLocal).trans_eq ?_)
      rw [integral_const_mul,integral_pow_abs_sub_uIoc,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      dsimp only [c]
      field_simp

private theorem mixedSeries_majorant {C : Bool → QuotientPoint → E →L[ℝ] E}
    {F : Bool → ℝ → E} (hC : ∀ i, Continuous (C i)) (hF : ∀ i, Continuous (F i))
    {l r : ℝ} :
    ∃ K ≥ 0, (∀ i p, p ∈ Icc l r ×ˢ Icc l r → ‖C i p‖ ≤ K) ∧
      ∃ w : ℕ → ℝ, Summable w ∧
        ∀ n i p, p ∈ Icc l r ×ˢ Icc l r → ‖mixedSeriesTerm C F n i p‖ ≤ w n := by
  let Q := Icc l r ×ˢ Icc l r
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K₀,hK₀⟩ := hQ.bddAbove_image ((hC false).norm.max (hC true).norm).continuousOn
  obtain ⟨M₀,hM₀⟩ := (isCompact_Icc (a := l) (b := r)).bddAbove_image
    ((hF false).norm.max (hF true).norm).continuousOn
  let K := max 0 K₀
  let M := max 0 M₀
  have hK : 0 ≤ K := le_max_left _ _
  have hM : 0 ≤ M := le_max_left _ _
  have hCoef (i : Bool) (p : QuotientPoint) (hp : p ∈ Q) : ‖C i p‖ ≤ K := by
    have hb : max ‖C false p‖ ‖C true p‖ ≤ K := (hK₀ ⟨p,hp,rfl⟩).trans (le_max_right _ _)
    cases i
    · exact (le_max_left _ _).trans hb
    · exact (le_max_right _ _).trans hb
  have hData (i : Bool) (x : ℝ) (hx : x ∈ Icc l r) : ‖F i x‖ ≤ M := by
    have hb : max ‖F false x‖ ‖F true x‖ ≤ M := (hM₀ ⟨x,hx,rfl⟩).trans (le_max_right _ _)
    cases i
    · exact (le_max_left _ _).trans hb
    · exact (le_max_right _ _).trans hb
  let w (n : ℕ) := M * ((K*(r-l))^n/n.factorial)
  refine ⟨K,hK,hCoef,w,(Real.summable_pow_div_factorial (K*(r-l))).mul_left M,?_⟩
  intro n i p hp
  have h₁ : p.1 ∈ Icc l r := hp.1
  have h₂ : p.2 ∈ Icc l r := hp.2
  have hlen : |p.2-p.1| ≤ r-l := abs_le.mpr
    ⟨by linarith only [h₂.1,h₁.2],by linarith only [h₂.2,h₁.1]⟩
  refine (mixedSeriesTerm_bound hC hF hK hCoef hData n i p hp).trans ?_
  dsimp only [w]
  rw [mul_pow]
  calc
    _ ≤ M*K^n*(r-l)^n/n.factorial :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hlen n) (by positivity))
        (by positivity)
    _ = _ := by ring

omit [CompleteSpace E] in
private theorem mixedSeries_interval_tsum {f : ℕ → ℝ → E} {w : ℕ → ℝ} {a b : ℝ}
    (hc : ∀ n, Continuous (f n)) (hw : Summable w)
    (hb : ∀ n x, x ∈ uIoc a b → ‖f n x‖ ≤ w n) :
    (∫ x in a..b, ∑' n, f n x) = ∑' n, ∫ x in a..b, f n x := by
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  rw [tsum_const_smul'']
  congr 1
  refine (integral_tsum_of_summable_integral_norm (μ := volume.restrict (uIoc a b)) (F := f)
    (fun n => ((hc n).intervalIntegrable a b).def') ?_).symm
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
    (hw.mul_left (volume.real (uIoc a b)))
  intro n
  rw [← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on ((hc n).norm.intervalIntegrable a b).def'
    (intervalIntegrable_const (c := w n)).def' measurableSet_uIoc (hb n)

private def mixedSeriesSum (C : Bool → QuotientPoint → E →L[ℝ] E)
    (F : Bool → ℝ → E) (i : Bool) (p : QuotientPoint) : E :=
  ∑' n, mixedSeriesTerm C F n i p

private theorem mixedSeriesSum_continuous {C : Bool → QuotientPoint → E →L[ℝ] E}
    {F : Bool → ℝ → E} (hC : ∀ i, Continuous (C i)) (hF : ∀ i, Continuous (F i))
    (i : Bool) : Continuous (mixedSeriesSum C F i) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨l,r,_,hp⟩ := diagonalWave_box p
  obtain ⟨_,_,_,w,hw,hbound⟩ := mixedSeries_majorant (l := l) (r := r) hC hF
  have hlim := tendstoUniformlyOn_tsum_nat hw (fun n q hq => hbound n i q hq)
  have hc := hlim.continuousOn (Eventually.of_forall fun n =>
    continuousOn_finsetSum (Finset.range n) fun j _ => (mixedSeriesTerm_continuous hC hF j i).continuousOn).frequently
  exact hc.continuousAt (mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

private theorem mixedSeriesSum_equation {C : Bool → QuotientPoint → E →L[ℝ] E}
    {F : Bool → ℝ → E} (hC : ∀ i, Continuous (C i)) (hF : ∀ i, Continuous (F i))
    (i : Bool) (p : QuotientPoint) :
    mixedSeriesSum C F i p = F i p.1 + mixedSeriesStep C (mixedSeriesSum C F) i p := by
  obtain ⟨l,r,_,hp⟩ := diagonalWave_box p
  have hp' : p ∈ Icc l r ×ˢ Icc l r := ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  obtain ⟨K,hK,hCoef,w,hw,hbound⟩ := mixedSeries_majorant (l := l) (r := r) hC hF
  have hsum (j : Bool) (q : QuotientPoint) (hq : q ∈ Icc l r ×ˢ Icc l r) :
      Summable (fun n => mixedSeriesTerm C F n j q) :=
    Summable.of_norm_bounded hw fun n => hbound n j q hq
  let J (n : ℕ) (t : ℝ) := C i (p.1,t) (mixedSeriesTerm C F n (!i) (t,p.1))
  have ht (t : ℝ) (ht : t ∈ uIcc p.1 p.2) : t ∈ Icc l r :=
    ordConnected_Icc.uIcc_subset hp'.1 hp'.2 ht
  have hIntegrate : (∫ t in p.1..p.2, ∑' n, J n t) =
      ∑' n, ∫ t in p.1..p.2, J n t := by
    refine mixedSeries_interval_tsum (w := fun n => K*w n) (fun n => ?_) (hw.mul_left K) ?_
    · exact ((hC i).comp (continuous_const.prodMk continuous_id)).clm_apply
        ((mixedSeriesTerm_continuous hC hF n (!i)).comp (continuous_id.prodMk continuous_const))
    · intro n t ht'
      have ht' := ht t (uIoc_subset_uIcc ht')
      exact ((C i (p.1,t)).le_opNorm _).trans
        (mul_le_mul (hCoef i _ ⟨hp'.1,ht'⟩) (hbound n (!i) _ ⟨ht',hp'.1⟩) (norm_nonneg _) hK)
  change (∑' n, mixedSeriesTerm C F n i p) = _
  rw [(hsum i p hp').tsum_eq_zero_add]
  congr 1
  change (∑' n, ∫ t in p.1..p.2, J n t) =
    ∫ t in p.1..p.2, C i (p.1,t) (mixedSeriesSum C F (!i) (t,p.1))
  rw [← hIntegrate]
  refine intervalIntegral.integral_congr fun t ht' => ?_
  exact ((C i (p.1,t)).map_tsum (hsum (!i) (t,p.1) ⟨ht t ht',hp'.1⟩)).symm

omit [CompleteSpace E] in
private theorem mixedSeriesSum_zero {C : Bool → QuotientPoint → E →L[ℝ] E}
    {F : Bool → ℝ → E} {l r : ℝ} (hF : ∀ i t, t ∈ Icc l r → F i t = 0)
    (i : Bool) (p : QuotientPoint) (hp : p ∈ Icc l r ×ˢ Icc l r) :
    mixedSeriesSum C F i p = 0 := by
  have hTerm (n : ℕ) (j : Bool) (q : QuotientPoint) (hq : q ∈ Icc l r ×ˢ Icc l r) :
      mixedSeriesTerm C F n j q = 0 := by
    induction n generalizing j q with
    | zero => exact hF j q.1 hq.1
    | succ n ih =>
      change (∫ t in q.1..q.2, C j (q.1,t) (mixedSeriesTerm C F n (!j) (t,q.1))) = 0
      rw [← intervalIntegral.integral_zero (a := q.1) (b := q.2)]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [ih _ _ ⟨ordConnected_Icc.uIcc_subset hq.1 hq.2 ht,hq.1⟩,map_zero]
  unfold mixedSeriesSum
  simp only [hTerm _ i p hp,tsum_zero]

/-- The mixed first-order equations have continuous signed Volterra
solutions. Vanishing diagonal data on a closed interval give vanishing
solutions on the square of that interval. -/
theorem seedMasterMixedSeries {A B : QuotientPoint → E →L[ℝ] E} {f g : ℝ → E}
    (hA : Continuous A) (hB : Continuous B) (hf : Continuous f) (hg : Continuous g) :
    ∃ U V : QuotientPoint → E, Continuous U ∧ Continuous V ∧
      (∀ x y : ℝ, U (x,y) = f x + ∫ t in x..y, A (x,t) (V (x,t))) ∧
      (∀ x y : ℝ, V (x,y) = g y + ∫ t in y..x, B (t,y) (U (t,y))) ∧
      ∀ l r : ℝ, (∀ t ∈ Icc l r, f t = 0 ∧ g t = 0) →
        ∀ p ∈ Icc l r ×ˢ Icc l r, U p = 0 ∧ V p = 0 := by
  let C (i : Bool) (p : QuotientPoint) := if i then B (p.2,p.1) else A p
  let F (i : Bool) := if i then g else f
  let W := mixedSeriesSum C F
  have hSwap : Continuous (fun p : QuotientPoint => (p.2,p.1)) :=
    continuous_snd.prodMk continuous_fst
  have hC (i : Bool) : Continuous (C i) := by
    cases i
    · exact hA
    · exact hB.comp hSwap
  have hF (i : Bool) : Continuous (F i) := by
    cases i
    · exact hf
    · exact hg
  refine ⟨W false,fun p => W true (p.2,p.1),mixedSeriesSum_continuous hC hF false,
    (mixedSeriesSum_continuous hC hF true).comp hSwap,?_,?_,?_⟩
  · intro x y
    exact mixedSeriesSum_equation hC hF false (x,y)
  · intro x y
    exact mixedSeriesSum_equation hC hF true (y,x)
  · intro l r hZero p hp
    have hZ (i : Bool) (t : ℝ) (ht : t ∈ Icc l r) : F i t = 0 := by
      cases i
      · exact (hZero t ht).1
      · exact (hZero t ht).2
    exact ⟨mixedSeriesSum_zero hZ false p hp,
      mixedSeriesSum_zero hZ true (p.2,p.1) ⟨hp.2,hp.1⟩⟩

end QG.Scalar.Laboratory
