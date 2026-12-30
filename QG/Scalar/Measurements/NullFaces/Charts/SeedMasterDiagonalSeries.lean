import QG.Scalar.BlackHoles.Barriers.RadialWaves.InteriorWaveSeries

/-! Signed Volterra iteration from the spacelike diagonal in two null coordinates. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel.BH
open scoped ContDiff Interval Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.Dirichlet (contDiffOn_signedParameterIntegral)

set_option autoImplicit false
set_option maxHeartbeats 1400000

def diagonalInner (F : Plane → ℝ) (p : Plane) : ℝ := ∫ v in p.1..p.2, F (p.1,v)

def diagonalOuter (F : Plane → ℝ) (p : Plane) : ℝ := ∫ t in p.2..p.1, F (t,p.2)

theorem diagonalInner_smooth (m : ℕ) {F : Plane → ℝ} (hF : ContDiff ℝ m F) :
    ContDiff ℝ m (diagonalInner F) := by
  rw [← contDiffOn_univ]
  apply contDiffOn_signedParameterIntegral (J := (univ : Set ℝ))
    (f := fun q : Plane × ℝ => F (q.1.1,q.2)) (s := Prod.fst) (t := Prod.snd)
    isOpen_univ isOpen_univ ordConnected_univ
  exact (hF.comp (contDiff_fst.fst.prodMk contDiff_snd)).contDiffOn
  exact contDiff_fst.contDiffOn
  exact contDiff_snd.contDiffOn
  exact mapsTo_univ _ _
  exact mapsTo_univ _ _

theorem diagonalOuter_smooth (m : ℕ) {F : Plane → ℝ} (hF : ContDiff ℝ m F) :
    ContDiff ℝ m (diagonalOuter F) := by
  rw [← contDiffOn_univ]
  apply contDiffOn_signedParameterIntegral (J := (univ : Set ℝ))
    (f := fun q : Plane × ℝ => F (q.2,q.1.2)) (s := Prod.snd) (t := Prod.fst)
    isOpen_univ isOpen_univ ordConnected_univ
  exact (hF.comp (contDiff_snd.prodMk contDiff_fst.snd)).contDiffOn
  exact contDiff_snd.contDiffOn
  exact contDiff_fst.contDiffOn
  exact mapsTo_univ _ _
  exact mapsTo_univ _ _

private def diagonalWaveTerm (V W₀ : Plane → ℝ) : ℕ → Plane → ℝ
  | 0 => W₀
  | n+1 => diagonalOuter (diagonalInner fun p => V p * diagonalWaveTerm V W₀ n p)

/-- The ordered series for `∂ₛ∂ᵧ W = V W`, with both initial data supplied on `s = y`. -/
def seedDiagonalWave (V W₀ : Plane → ℝ) (p : Plane) : ℝ :=
  ∑' n, diagonalWaveTerm V W₀ n p

private theorem diagonalWaveTerm_continuous {V W₀ : Plane → ℝ}
    (hV : Continuous V) (h₀ : Continuous W₀) : ∀ n, Continuous (diagonalWaveTerm V W₀ n)
  | 0 => h₀
  | n+1 => (diagonalOuter_smooth 0 (diagonalInner_smooth 0
      (contDiff_zero.mpr (hV.mul (diagonalWaveTerm_continuous hV h₀ n))))).continuous

private theorem abs_sub_endpoint {a b t : ℝ} (ht : t ∈ uIcc a b) : |t - b| ≤ |a - b| := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at ht
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [ht.1]
  · rw [uIcc_of_ge h] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [ht.2]

private theorem diagonalWaveTerm_bound {V W₀ : Plane → ℝ} {l r A B : ℝ}
    (hV : Continuous V) (h₀ : Continuous W₀)
    (hlr : l ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hVB : ∀ p ∈ Icc l r ×ˢ Icc l r, ‖V p‖ ≤ A)
    (h₀B : ∀ p ∈ Icc l r ×ˢ Icc l r, ‖W₀ p‖ ≤ B)
    (n : ℕ) (p : Plane) (hp : p ∈ Icc l r ×ˢ Icc l r) :
    ‖diagonalWaveTerm V W₀ n p‖ ≤ B * (A * (r-l))^n * |p.1-p.2|^n / n.factorial := by
  let L := A * (r-l)
  have hL : 0 ≤ L := mul_nonneg hA (sub_nonneg.mpr hlr)
  induction n generalizing p with
  | zero => simpa [diagonalWaveTerm] using h₀B p hp
  | succ n ih =>
      let F (q : Plane) := V q * diagonalWaveTerm V W₀ n q
      let C := B * L^(n+1) / n.factorial
      have ht : uIoc p.2 p.1 ⊆ Icc l r := uIoc_subset_uIcc.trans
        (ordConnected_Icc.uIcc_subset hp.2 hp.1)
      have hLocal (t : ℝ) (ht' : t ∈ uIoc p.2 p.1) :
          ‖diagonalInner F (t,p.2)‖ ≤ C * |t-p.2|^n := by
        have hv : uIoc t p.2 ⊆ Icc l r := uIoc_subset_uIcc.trans
          (ordConnected_Icc.uIcc_subset (ht ht') hp.2)
        have hWidth : |p.2-t| ≤ r-l := abs_le.mpr
          ⟨by linarith only [hp.2.1,(ht ht').2],by linarith only [hp.2.2,(ht ht').1]⟩
        have hi : ‖∫ v in t..p.2, F (t,v)‖ ≤
            (A*(B*L^n*|t-p.2|^n/n.factorial))*|p.2-t| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro v hv'
          have hq : (t,v) ∈ Icc l r ×ˢ Icc l r := ⟨ht ht',hv hv'⟩
          have hLength : |t-v| ≤ |t-p.2| := by
            rw [abs_sub_comm t v, abs_sub_comm t p.2]
            exact abs_sub_endpoint (uIcc_comm t p.2 ▸ uIoc_subset_uIcc hv')
          calc
            ‖F (t,v)‖ = ‖V (t,v)‖ * ‖diagonalWaveTerm V W₀ n (t,v)‖ := norm_mul _ _
            _ ≤ A * (B * L^n * |t-v|^n/n.factorial) :=
              mul_le_mul (hVB _ hq) (ih _ hq) (norm_nonneg _) hA
            _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hLength n) (by positivity))
              (by positivity)) hA
        calc
          _ ≤ (A*(B*L^n*|t-p.2|^n/n.factorial))*|p.2-t| := hi
          _ ≤ (A*(B*L^n*|t-p.2|^n/n.factorial))*(r-l) :=
            mul_le_mul_of_nonneg_left hWidth (by positivity)
          _ = C * |t-p.2|^n := by
            dsimp [C]
            rw [pow_succ,show L = A*(r-l) from rfl]
            ring
      have hC : Continuous (fun t : ℝ => C*|t-p.2|^n) :=
        continuous_const.mul ((continuous_id.sub continuous_const).abs.pow _)
      change ‖∫ t in p.2..p.1, diagonalInner F (t,p.2)‖ ≤ _
      refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
        ((setIntegral_mono_on ?_ (hC.intervalIntegrable p.2 p.1).def' measurableSet_uIoc hLocal).trans_eq ?_)
      · have hF : Continuous F := hV.mul (diagonalWaveTerm_continuous hV h₀ n)
        have hrad := (diagonalInner_smooth 0 (contDiff_zero.mpr hF)).continuous
        exact ((hrad.comp (continuous_id.prodMk continuous_const)).norm.intervalIntegrable p.2 p.1).def'
      · rw [integral_const_mul,integral_pow_abs_sub_uIoc,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
        dsimp [C,L]
        field_simp

private theorem diagonalWave_majorant {V W₀ : Plane → ℝ} (hV : Continuous V) (h₀ : Continuous W₀)
    {l r : ℝ} (hlr : l ≤ r) :
    ∃ A ≥ 0, (∀ p ∈ Icc l r ×ˢ Icc l r, ‖V p‖ ≤ A) ∧
      ∃ w : ℕ → ℝ, Summable w ∧ (∀ n, 0 ≤ w n) ∧
        ∀ n p, p ∈ Icc l r ×ˢ Icc l r → ‖diagonalWaveTerm V W₀ n p‖ ≤ w n := by
  let K := Icc l r ×ˢ Icc l r
  obtain ⟨A₀,hA₀⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).bddAbove_image hV.norm.continuousOn
  obtain ⟨B₀,hB₀⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).bddAbove_image h₀.norm.continuousOn
  let A := max 0 A₀
  let B := max 0 B₀
  let L := A*(r-l)
  have hA : 0 ≤ A := le_max_left _ _
  have hB : 0 ≤ B := le_max_left _ _
  have hL : 0 ≤ L := mul_nonneg hA (sub_nonneg.mpr hlr)
  have hWidth : 0 ≤ r-l := sub_nonneg.mpr hlr
  have hVB (p : Plane) (hp : p ∈ K) : ‖V p‖ ≤ A :=
    (hA₀ ⟨p,hp,rfl⟩).trans (le_max_right _ _)
  have h₀B (p : Plane) (hp : p ∈ K) : ‖W₀ p‖ ≤ B :=
    (hB₀ ⟨p,hp,rfl⟩).trans (le_max_right _ _)
  let w (n : ℕ) := B * ((L*(r-l))^n/n.factorial)
  refine ⟨A,hA,hVB,w,(Real.summable_pow_div_factorial (L*(r-l))).mul_left B,
    fun n => by dsimp [w]; positivity,fun n p hp => ?_⟩
  have h₁ : p.1 ∈ Icc l r := hp.1
  have h₂ : p.2 ∈ Icc l r := hp.2
  have hlen : |p.1-p.2| ≤ r-l := abs_le.mpr
    ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₁.2,h₂.1]⟩
  refine (diagonalWaveTerm_bound hV h₀ hlr hA hB hVB h₀B n p hp).trans ?_
  change _ ≤ B*((L*(r-l))^n/n.factorial)
  rw [mul_pow L (r-l)]
  calc
    _ ≤ B*L^n*(r-l)^n/n.factorial := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hlen n) (by positivity)) (by positivity)
    _ = _ := by ring

private theorem diagonalWave_box (p : Plane) :
    ∃ l r, l < r ∧ p ∈ Ioo l r ×ˢ Ioo l r := by
  let l := min p.1 p.2 - 1
  let r := max p.1 p.2 + 1
  exact ⟨l,r,by dsimp [l,r]; linarith [min_le_left p.1 p.2,le_max_left p.1 p.2],
    ⟨⟨by dsimp [l]; linarith [min_le_left p.1 p.2],by dsimp [r]; linarith [le_max_left p.1 p.2]⟩,
      ⟨by dsimp [l]; linarith [min_le_right p.1 p.2],by dsimp [r]; linarith [le_max_right p.1 p.2]⟩⟩⟩

theorem diagonalWave_continuous {V W₀ : Plane → ℝ}
    (hV : Continuous V) (h₀ : Continuous W₀) : Continuous (seedDiagonalWave V W₀) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨l,r,hlr,hp⟩ := diagonalWave_box p
  obtain ⟨_,_,_,w,hw,_,hbound⟩ := diagonalWave_majorant hV h₀ hlr.le
  have hlim := tendstoUniformlyOn_tsum_nat hw hbound
  have hc := hlim.continuousOn (Eventually.of_forall fun n =>
    continuousOn_finsetSum (Finset.range n) fun j _ => (diagonalWaveTerm_continuous hV h₀ j).continuousOn).frequently
  exact hc.continuousAt (mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

private theorem diagonal_interval_tsum {f : ℕ → ℝ → ℝ} {w : ℕ → ℝ} {a b : ℝ}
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

theorem diagonalWave_equation {V W₀ : Plane → ℝ}
    (hV : Continuous V) (h₀ : Continuous W₀) (p : Plane) :
    seedDiagonalWave V W₀ p = W₀ p + diagonalOuter
      (diagonalInner fun q => V q * seedDiagonalWave V W₀ q) p := by
  let f := diagonalWaveTerm V W₀
  obtain ⟨l,r,hlr,hp⟩ := diagonalWave_box p
  have hp' : p ∈ Icc l r ×ˢ Icc l r := ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  obtain ⟨A,hA,hVB,w,hw,hw₀,hb⟩ := diagonalWave_majorant hV h₀ hlr.le
  have hsum : Summable (fun n => f n p) := Summable.of_norm_bounded hw (fun n => hb n p hp')
  have ht : uIoc p.2 p.1 ⊆ Icc l r := uIoc_subset_uIcc.trans
    (ordConnected_Icc.uIcc_subset hp'.2 hp'.1)
  let J (n : ℕ) := diagonalInner (fun q => V q * f n q)
  have hfn (n : ℕ) : Continuous (f n) := diagonalWaveTerm_continuous hV h₀ n
  have hJn (n : ℕ) : Continuous (J n) :=
    (diagonalInner_smooth 0 (contDiff_zero.mpr (hV.mul (hfn n)))).continuous
  have hInner (t : ℝ) (ht' : t ∈ uIcc p.2 p.1) :
      diagonalInner (fun q => V q * seedDiagonalWave V W₀ q) (t,p.2) = ∑' n, J n (t,p.2) := by
    have ht'' := ordConnected_Icc.uIcc_subset hp'.2 hp'.1 ht'
    have hv := uIoc_subset_uIcc.trans (ordConnected_Icc.uIcc_subset ht'' hp'.2)
    simp only [diagonalInner,J,seedDiagonalWave,← tsum_mul_left]
    refine diagonal_interval_tsum (w := fun n => A*w n)
      (fun n => (hV.mul (hfn n)).comp (continuous_const.prodMk continuous_id)) (hw.mul_left A) ?_
    intro n v hv'
    have hq : (t,v) ∈ Icc l r ×ˢ Icc l r := ⟨ht'',hv hv'⟩
    rw [norm_mul]
    exact mul_le_mul (hVB _ hq) (hb n _ hq) (norm_nonneg _) hA
  have hOuter : (∫ t in p.2..p.1, ∑' n, J n (t,p.2)) =
      ∑' n, ∫ t in p.2..p.1, J n (t,p.2) := by
    refine diagonal_interval_tsum (w := fun n => (A*(r-l))*w n)
      (fun n => (hJn n).comp (continuous_id.prodMk continuous_const)) (hw.mul_left _) ?_
    intro n t ht'
    have hv := uIoc_subset_uIcc.trans (ordConnected_Icc.uIcc_subset (ht ht') hp'.2)
    have hlen : |p.2-t| ≤ r-l := abs_le.mpr
      ⟨by linarith only [hp'.2.1,(ht ht').2],by linarith only [hp'.2.2,(ht ht').1]⟩
    calc
      ‖J n (t,p.2)‖ ≤ (A*w n)*|p.2-t| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro v hv'
        have hq : (t,v) ∈ Icc l r ×ˢ Icc l r := ⟨ht ht',hv hv'⟩
        rw [norm_mul]
        exact mul_le_mul (hVB _ hq) (hb n _ hq) (norm_nonneg _) hA
      _ ≤ (A*w n)*(r-l) := mul_le_mul_of_nonneg_left hlen (mul_nonneg hA (hw₀ n))
      _ = _ := by ring
  change (∑' n, f n p) = W₀ p + _
  rw [hsum.tsum_eq_zero_add]
  congr 1
  change (∑' n, ∫ t in p.2..p.1, J n (t,p.2)) =
    ∫ t in p.2..p.1, diagonalInner (fun q => V q * seedDiagonalWave V W₀ q) (t,p.2)
  rw [← hOuter]
  exact intervalIntegral.integral_congr fun t ht' => (hInner t ht' ▸ rfl)

/-- Every iterate at `p` depends only on the square spanned by the two
null labels at `p`. In particular a zero free wave on that square gives
a zero interacting wave at `p`. -/
theorem seedDiagonalWave_zero_on_square {V W₀ : Plane → ℝ} {l r : ℝ}
    (h₀ : ∀ p ∈ Icc l r ×ˢ Icc l r, W₀ p = 0)
    (p : Plane) (hp : p ∈ Icc l r ×ˢ Icc l r) : seedDiagonalWave V W₀ p = 0 := by
  have hTerm (n : ℕ) : ∀ p ∈ Icc l r ×ˢ Icc l r, diagonalWaveTerm V W₀ n p = 0 := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
        intro q hq
        change (∫ t in q.2..q.1, ∫ v in t..q.2, V (t,v) * diagonalWaveTerm V W₀ n (t,v)) = 0
        rw [← intervalIntegral.integral_zero (a := q.2) (b := q.1)]
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' := ordConnected_Icc.uIcc_subset hq.2 hq.1 ht
        rw [← intervalIntegral.integral_zero (a := t) (b := q.2)]
        apply intervalIntegral.integral_congr
        intro v hv
        have hv' := ordConnected_Icc.uIcc_subset ht' hq.2 hv
        change V (t,v) * diagonalWaveTerm V W₀ n (t,v) = 0
        rw [ih (t,v) ⟨ht',hv'⟩, mul_zero]
  unfold seedDiagonalWave
  simp only [hTerm _ p hp, tsum_zero]

end QG.Scalar.Laboratory
