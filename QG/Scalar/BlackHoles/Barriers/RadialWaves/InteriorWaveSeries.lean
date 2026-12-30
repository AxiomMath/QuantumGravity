import QG.ScalarModel.BlackHoles.Radial
import QG.Scalar.Geometry.Flow.SignedParameterIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The time-ordered series for the mixed wave equation in characteristic
coordinates, with a moving lower limit for the radial integration. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel.BH
open scoped ContDiff Interval Topology

namespace QG.Scalar.Barriers

/-- Signed integration in the second coordinate from the moving cut. -/
def interiorWaveRadial (g : ℝ → ℝ) (H : Plane → ℂ) (p : Plane) : ℂ :=
  ∫ v in g p.1..p.2, H (p.1,v)

/-- Signed integration in time with the outgoing label held fixed. -/
def interiorWaveTemporal (a : ℝ) (H : Plane → ℂ) (p : Plane) : ℂ :=
  ∫ s in a..p.1, H (s,p.2)

theorem interiorWaveRadial_contDiff (n : ℕ) {g : ℝ → ℝ} {H : Plane → ℂ}
    (hg : ContDiff ℝ n g) (hH : ContDiff ℝ n H) :
    ContDiff ℝ n (interiorWaveRadial g H) := by
  rw [← contDiffOn_univ]
  apply QG.Scalar.Geometry.Dirichlet.contDiffOn_signedParameterIntegral
    (J := (univ : Set ℝ)) (f := fun q : Plane × ℝ => H (q.1.1,q.2))
    (s := fun p => g p.1) (t := Prod.snd) isOpen_univ isOpen_univ ordConnected_univ
  · exact (hH.comp (contDiff_fst.fst.prodMk contDiff_snd)).contDiffOn
  · exact (hg.comp contDiff_fst).contDiffOn
  · exact contDiff_snd.contDiffOn
  · exact mapsTo_univ _ _
  · exact mapsTo_univ _ _

theorem interiorWaveTemporal_contDiff (n : ℕ) (a : ℝ) {H : Plane → ℂ}
    (hH : ContDiff ℝ n H) : ContDiff ℝ n (interiorWaveTemporal a H) := by
  rw [← contDiffOn_univ]
  apply QG.Scalar.Geometry.Dirichlet.contDiffOn_signedParameterIntegral
    (J := (univ : Set ℝ)) (f := fun q : Plane × ℝ => H (q.2,q.1.2))
    (s := fun _ => a) (t := Prod.fst) isOpen_univ isOpen_univ ordConnected_univ
  · exact (hH.comp (contDiff_snd.prodMk contDiff_fst.snd)).contDiffOn
  · exact contDiff_const.contDiffOn
  · exact contDiff_fst.contDiffOn
  · exact mapsTo_univ _ _
  · exact mapsTo_univ _ _

private def interiorWaveApply (a : ℝ) (g : ℝ → ℝ) (V : Radial) (W : Plane → ℂ) : Plane → ℂ :=
  interiorWaveTemporal a (interiorWaveRadial g (fun p => V p • W p))

def interiorWaveTerm (a : ℝ) (g : ℝ → ℝ) (V : Radial) (W₀ : Plane → ℂ) :
    ℕ → Plane → ℂ
  | 0 => W₀
  | n+1 => interiorWaveApply a g V (interiorWaveTerm a g V W₀ n)

/-- Ordered Volterra series for the inhomogeneous characteristic
integral equation. -/
def interiorWaveSeries (a : ℝ) (g : ℝ → ℝ) (V : Radial) (W₀ : Plane → ℂ) (p : Plane) : ℂ :=
  ∑' n : ℕ, interiorWaveTerm a g V W₀ n p

private theorem interiorWaveApply_continuous {a : ℝ} {g : ℝ → ℝ} {V : Radial}
    {W : Plane → ℂ} (hg : Continuous g) (hV : Continuous V) (hW : Continuous W) :
    Continuous (interiorWaveApply a g V W) :=
  (interiorWaveTemporal_contDiff 0 a (interiorWaveRadial_contDiff 0
    (contDiff_zero.mpr hg) (contDiff_zero.mpr (hV.smul hW)))).continuous

private theorem interiorWaveTerm_continuous {a : ℝ} {g : ℝ → ℝ} {V : Radial}
    {W₀ : Plane → ℂ} (hg : Continuous g) (hV : Continuous V) (h₀ : Continuous W₀) :
    ∀ n, Continuous (interiorWaveTerm a g V W₀ n)
  | 0 => h₀
  | n+1 => interiorWaveApply_continuous hg hV (interiorWaveTerm_continuous hg hV h₀ n)

theorem interiorWaveTerm_bound {α β l r a A B : ℝ}
    {g : ℝ → ℝ} {V : Radial} {W₀ : Plane → ℂ}
    (hgc : Continuous g) (hVc : Continuous V) (h₀c : Continuous W₀)
    (ha : a ∈ Icc α β) (hlr : l ≤ r)
    (hgRange : MapsTo g (Icc α β) (Icc l r))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hV : ∀ p ∈ Icc α β ×ˢ Icc l r, ‖V p‖ ≤ A)
    (h₀ : ∀ p ∈ Icc α β ×ˢ Icc l r, ‖W₀ p‖ ≤ B)
    (n : ℕ) (p : Plane) (hp : p ∈ Icc α β ×ˢ Icc l r) :
    ‖interiorWaveTerm a g V W₀ n p‖ ≤ B*(A*(r-l))^n * |p.1-a|^n/n.factorial := by
  let D := A*(r-l)
  have hD : 0 ≤ D := mul_nonneg hA (sub_nonneg.mpr hlr)
  induction n generalizing p with
  | zero => simpa [interiorWaveTerm] using h₀ p hp
  | succ n ih =>
      let F := fun q => V q • interiorWaveTerm a g V W₀ n q
      let c := B*D^(n+1)/n.factorial
      have ht : uIoc a p.1 ⊆ Icc α β := uIoc_subset_uIcc.trans
        (ordConnected_Icc.uIcc_subset ha hp.1)
      have hBound (t : ℝ) (ht' : t ∈ uIoc a p.1) :
          ‖interiorWaveRadial g F (t,p.2)‖ ≤ c * |t-a|^n := by
        have hcl := hgRange (ht ht')
        have hv : uIoc (g t) p.2 ⊆ Icc l r := uIoc_subset_uIcc.trans
          (ordConnected_Icc.uIcc_subset hcl hp.2)
        have hwidth : |p.2-g t| ≤ r-l := abs_le.mpr
          ⟨by linarith only [hp.2.1,hcl.2], by linarith only [hp.2.2,hcl.1]⟩
        have hi : ‖∫ v in g t..p.2, F (t,v)‖ ≤
            (A*(B*D^n*|t-a|^n/n.factorial))*|p.2-g t| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro v hv'
          have hq : (t,v) ∈ Icc α β ×ˢ Icc l r := ⟨ht ht',hv hv'⟩
          exact (norm_smul _ _).le.trans
            (mul_le_mul (hV _ hq) (ih (t,v) hq) (norm_nonneg _) hA)
        calc
          _ ≤ (A*(B*D^n*|t-a|^n/n.factorial))*|p.2-g t| := hi
          _ ≤ (A*(B*D^n*|t-a|^n/n.factorial))*(r-l) :=
            mul_le_mul_of_nonneg_left hwidth (by positivity)
          _ = c*|t-a|^n := by
            dsimp [c]
            rw [pow_succ, show D = A*(r-l) by rfl]
            ring
      have hc : Continuous (fun t : ℝ => c * |t-a|^n) :=
        continuous_const.mul ((continuous_id.sub continuous_const).abs.pow _)
      change ‖∫ t in a..p.1, interiorWaveRadial g F (t,p.2)‖ ≤ _
      refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
        ((setIntegral_mono_on ?_ (hc.intervalIntegrable a p.1).def' measurableSet_uIoc
          hBound).trans_eq ?_)
      · have hF : Continuous F := hVc.smul (interiorWaveTerm_continuous hgc hVc h₀c n)
        have hrad := (interiorWaveRadial_contDiff 0 (contDiff_zero.mpr hgc)
          (contDiff_zero.mpr hF)).continuous
        exact ((hrad.comp (continuous_id.prodMk continuous_const)).norm.intervalIntegrable
          a p.1).def'
      · rw [integral_const_mul, integral_pow_abs_sub_uIoc, Nat.factorial_succ, Nat.cast_mul,
          Nat.cast_succ]
        dsimp [c,D]
        field_simp

private theorem interiorWave_rectangle {a : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (p : Plane) :
    ∃ α β l r, a ∈ Icc α β ∧ p ∈ Ioo α β ×ˢ Ioo l r ∧
      MapsTo g (Icc α β) (Icc l r) := by
  let α := min a p.1 - 1
  let β := max a p.1 + 1
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := α) (b := β)).bddAbove_image hg.abs.continuousOn
  let R := max K |p.2| + 1
  refine ⟨α,β,-R,R,⟨?_,?_⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩
  · dsimp [α]; linarith only [min_le_left a p.1]
  · dsimp [β]; linarith only [le_max_left a p.1]
  · dsimp [α]; linarith only [min_le_right a p.1]
  · dsimp [β]; linarith only [le_max_right a p.1]
  · dsimp [R]; linarith only [le_max_right K |p.2|, neg_abs_le p.2]
  · dsimp [R]; linarith only [le_max_right K |p.2|, le_abs_self p.2]
  · intro t ht
    exact abs_le.mp ((hK ⟨t,ht,rfl⟩).trans
      ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)))

private theorem interiorWave_majorant {a α β l r : ℝ} {g : ℝ → ℝ} {V : Radial}
    {W₀ : Plane → ℂ} (hg : Continuous g) (hV : Continuous V) (h₀ : Continuous W₀)
    (ha : a ∈ Icc α β) (hlr : l ≤ r) (hgRange : MapsTo g (Icc α β) (Icc l r)) :
    ∃ A ≥ 0, (∀ q ∈ Icc α β ×ˢ Icc l r, ‖V q‖ ≤ A) ∧
    ∃ w : ℕ → ℝ, Summable w ∧ (∀ n, 0 ≤ w n) ∧
      ∀ n q, q ∈ Icc α β ×ˢ Icc l r → ‖interiorWaveTerm a g V W₀ n q‖ ≤ w n := by
  let K := Icc α β ×ˢ Icc l r
  obtain ⟨A₀,hA₀⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).bddAbove_image
    hV.norm.continuousOn
  obtain ⟨B₀,hB₀⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).bddAbove_image
    h₀.norm.continuousOn
  let A := max 0 A₀
  let B := max 0 B₀
  let D := A*(r-l)
  have hA : 0 ≤ A := le_max_left _ _
  have hB : 0 ≤ B := le_max_left _ _
  have hD : 0 ≤ D := mul_nonneg hA (sub_nonneg.mpr hlr)
  have hT : 0 ≤ β-α := sub_nonneg.mpr (ha.1.trans ha.2)
  have hV' (q : Plane) (hq : q ∈ K) : ‖V q‖ ≤ A :=
    (hA₀ ⟨q,hq,rfl⟩).trans (le_max_right _ _)
  have h₀' (q : Plane) (hq : q ∈ K) : ‖W₀ q‖ ≤ B :=
    (hB₀ ⟨q,hq,rfl⟩).trans (le_max_right _ _)
  let w (n : ℕ) := B*((D*(β-α))^n/n.factorial)
  refine ⟨A,hA,hV',w,(Real.summable_pow_div_factorial (D*(β-α))).mul_left B,
    fun n => by dsimp [w]; positivity, fun n q hq => ?_⟩
  have hq₁ : q.1 ∈ Icc α β := hq.1
  have hlen : |q.1-a| ≤ β-α := abs_le.mpr
    ⟨by linarith only [hq₁.1,ha.2],by linarith only [hq₁.2,ha.1]⟩
  refine (interiorWaveTerm_bound hg hV h₀ ha hlr hgRange hA hB hV' h₀' n q hq).trans ?_
  change _ ≤ B*((D*(β-α))^n/n.factorial)
  rw [mul_pow D (β-α)]
  have hpw := pow_le_pow_left₀ (abs_nonneg (q.1-a)) hlen n
  calc
    _ ≤ B*D^n*(β-α)^n/n.factorial := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpw (by positivity)) (by positivity)
    _ = _ := by ring

theorem interiorWaveSeries_continuous {a : ℝ} {g : ℝ → ℝ} {V : Radial} {W₀ : Plane → ℂ}
    (hg : Continuous g) (hV : Continuous V) (h₀ : Continuous W₀) :
    Continuous (interiorWaveSeries a g V W₀) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨α,β,l,r,ha,hp,hgr⟩ := interiorWave_rectangle (a := a) hg p
  obtain ⟨_,_,_,w,hw,_,hbound⟩ := interiorWave_majorant hg hV h₀ ha
    (hp.2.1.trans hp.2.2).le hgr
  have hlim := tendstoUniformlyOn_tsum_nat hw hbound
  have hc := hlim.continuousOn (Eventually.of_forall fun n =>
    continuousOn_finsetSum (Finset.range n) fun j _ =>
      (interiorWaveTerm_continuous hg hV h₀ j).continuousOn).frequently
  exact hc.continuousAt (mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

private theorem interiorWave_interval_tsum {f : ℕ → ℝ → ℂ} {w : ℕ → ℝ} {a b : ℝ}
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
  rw [← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on ((hc n).norm.intervalIntegrable a b).def'
    (intervalIntegrable_const (c := w n)).def' measurableSet_uIoc (hb n)

/-- The ordered sum solves the signed Volterra equation at every point.
On each finite rectangle the time-ordered estimates are uniform. -/
theorem interiorWaveSeries_equation {a : ℝ} {g : ℝ → ℝ} {V : Radial} {W₀ : Plane → ℂ}
    (hg : Continuous g) (hV : Continuous V) (h₀ : Continuous W₀) (p : Plane) :
    interiorWaveSeries a g V W₀ p = W₀ p +
      interiorWaveTemporal a (interiorWaveRadial g
        (fun q => V q • interiorWaveSeries a g V W₀ q)) p := by
  let f := interiorWaveTerm a g V W₀
  obtain ⟨α,β,l,r,ha,hp,hgr⟩ := interiorWave_rectangle (a := a) hg p
  have hlr : l ≤ r := (hp.2.1.trans hp.2.2).le
  have hp' : p ∈ Icc α β ×ˢ Icc l r :=
    ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  obtain ⟨A,hA,hVA,w,hw,hw₀,hb⟩ := interiorWave_majorant hg hV h₀ ha hlr hgr
  have hsum : Summable (fun n => f n p) := Summable.of_norm_bounded hw (fun n => hb n p hp')
  have hu : uIoc a p.1 ⊆ Icc α β :=
    uIoc_subset_uIcc.trans (ordConnected_Icc.uIcc_subset ha hp'.1)
  let J (n : ℕ) := interiorWaveRadial g (fun q => V q • f n q)
  have hfn (n : ℕ) : Continuous (f n) := interiorWaveTerm_continuous hg hV h₀ n
  have hJn (n : ℕ) : Continuous (J n) :=
    (interiorWaveRadial_contDiff 0 (contDiff_zero.mpr hg) (contDiff_zero.mpr (hV.smul (hfn n)))).continuous
  have hinner (t : ℝ) (ht : t ∈ uIoc a p.1) :
      interiorWaveRadial g (fun q => V q • interiorWaveSeries a g V W₀ q) (t,p.2) =
        ∑' n, J n (t,p.2) := by
    have hv : uIoc (g t) p.2 ⊆ Icc l r := uIoc_subset_uIcc.trans
      (ordConnected_Icc.uIcc_subset (hgr (hu ht)) hp'.2)
    simp only [interiorWaveRadial, J, interiorWaveSeries, ← tsum_const_smul'']
    apply interiorWave_interval_tsum (w := fun n => A*w n)
      (fun n => (hV.smul (hfn n)).comp (continuous_const.prodMk continuous_id)) (hw.mul_left A)
    intro n x hx
    have hx' : (t,x) ∈ Icc α β ×ˢ Icc l r := ⟨hu ht,hv hx⟩
    change ‖V (t,x) • f n (t,x)‖ ≤ A*w n
    rw [norm_smul]
    exact mul_le_mul (hVA _ hx') (hb n _ hx') (norm_nonneg _) hA
  have houter : (∫ t in a..p.1, ∑' n, J n (t,p.2)) =
      ∑' n, ∫ t in a..p.1, J n (t,p.2) := by
    apply interiorWave_interval_tsum (w := fun n => (A*(r-l))*w n)
      (fun n => (hJn n).comp (continuous_id.prodMk continuous_const)) (hw.mul_left _)
    intro n t ht
    have ht' := hgr (hu ht)
    have hv : uIoc (g t) p.2 ⊆ Icc l r := uIoc_subset_uIcc.trans
      (ordConnected_Icc.uIcc_subset ht' hp'.2)
    have hlen : |p.2-g t| ≤ r-l := abs_le.mpr
      ⟨by linarith only [hp'.2.1,ht'.2], by linarith only [hp'.2.2,ht'.1]⟩
    calc
      ‖J n (t,p.2)‖ ≤ (A*w n)*|p.2-g t| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro v hv'
        have hq : (t,v) ∈ Icc α β ×ˢ Icc l r := ⟨hu ht,hv hv'⟩
        rw [norm_smul]
        exact mul_le_mul (hVA _ hq) (hb n _ hq) (norm_nonneg _) hA
      _ ≤ (A*w n)*(r-l) := mul_le_mul_of_nonneg_left hlen (mul_nonneg hA (hw₀ n))
      _ = _ := by ring
  change (∑' n, f n p) = W₀ p + _
  rw [hsum.tsum_eq_zero_add]
  congr 1
  change (∑' n, ∫ t in a..p.1, J n (t,p.2)) =
    ∫ t in a..p.1, interiorWaveRadial g (fun q => V q • interiorWaveSeries a g V W₀ q) (t,p.2)
  rw [← houter]
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  congr 1
  exact setIntegral_congr_fun measurableSet_uIoc (fun t ht => (hinner t ht).symm)

end QG.Scalar.Barriers
