import QG.Scalar.Fields.Peierls.WaitFlatGaugeCausal
import QG.Scalar.Fields.Peierls.WaitLegendreMomentum
import QG.Scalar.Geometry.Dirichlet.PerturbSmooth

/-! The Legendre momentum trace of a spacetime metric direction. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Scalar.Geometry.ADM
open private matrix_det_smooth matrix_inv_smooth matrix_mul_smooth
  from QG.Scalar.Geometry.Dirichlet.PerturbSmooth

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private def directionShift (h : ScalarModel.Four → Mat3) (V : Axis → Function4) (m : Metric4)
    (i : Axis) (p : ScalarModel.Four) : ℝ :=
  ∑ j, (h p)⁻¹ i j * (m p 0 j.succ - ∑ k : Axis, m p j.succ k.succ * V k p)

private def directionLapse (N : Function4) (V : Axis → Function4) (m : Metric4)
    (p : ScalarModel.Four) : ℝ :=
  (-(m p 0 0) + 2 * (∑ j : Axis, V j p * m p 0 j.succ) -
    ∑ j : Axis, ∑ k : Axis, V j p * m p j.succ k.succ * V k p) / (2 * N p)

private abbrev Param := ℝ × ScalarModel.Four

private def affineH (h : ScalarModel.Four → Mat3) (m : Metric4) (z : Param) : Mat3 :=
  Matrix.of fun i j => h z.2 i j + z.1 * m z.2 i.succ j.succ

private def affineN (N : Function4) (V : Axis → Function4) (m : Metric4) (z : Param) : ℝ :=
  N z.2 + z.1 * directionLapse N V m z.2

private def affineV (h : ScalarModel.Four → Mat3) (V : Axis → Function4) (m : Metric4)
    (i : Axis) (z : Param) : ℝ := V i z.2 + z.1 * directionShift h V m i z.2

/-- The flat trace of the Legendre momentum of the affine ADM path
whose metric, lapse and shift are the first-order ADM components. -/
def affineGaugeMomentumTrace (c : Constants) (h : ScalarModel.Four → Mat3) (N : Function4)
    (V : Axis → Function4) (m : Metric4) (z : Param) : ℝ :=
  let H := affineH h m
  let A := affineN N V m
  let U := affineV h V m
  let K := Matrix.of fun i j => secondForm (fun p => H (z.1,p))
    (fun p => A (z.1,p)) (fun k p => U k (z.1,p)) z.2 i j
  (legendreMomentum c.gamma (H z) K).trace

/-- The causal defect uses the parameter derivative of the geometric
Legendre trace on each slice, with the background ADM fields fixed. -/
def gaugeLegendreTraceRate (c : Constants) (h : ScalarModel.Four → Mat3) (N : Function4)
    (V : Axis → Function4) (m : Metric4) (p : ScalarModel.Four) : ℝ :=
  deriv (fun s : ℝ => affineGaugeMomentumTrace c h N V m (s,p)) 0

section SmoothTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem derivativeOnProduct {O : Set (E × ScalarModel.Four)} (hO : IsOpen O) {f : (E × ScalarModel.Four) → ℝ}
    (hf : ContDiffOn ℝ ∞ f O) (j : Index) {z : E × ScalarModel.Four} (hz : z ∈ O) :
    d4 (fun p => f (z.1,p)) j z.2 = fderiv ℝ f z (0,unit4 j) := by
  let B := ContinuousLinearMap.inr ℝ E ScalarModel.Four
  have hB : HasFDerivAt (fun p => (z.1,p)) B z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hD := (((hf.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z.2 hB).fderiv
  exact (congrArg (fun L : ScalarModel.Four →L[ℝ] ℝ => L (unit4 j)) hD).trans rfl

private theorem traceSmoothAt {O : Set (E × ScalarModel.Four)} (hO : IsOpen O)
    {H : (E × ScalarModel.Four) → Mat3} {A : (E × ScalarModel.Four) → ℝ} {U : Axis → (E × ScalarModel.Four) → ℝ}
    (hH : ∀ i j, ContDiffOn ℝ ∞ (fun z => H z i j) O)
    (hA : ContDiffOn ℝ ∞ A O) (hU : ∀ k, ContDiffOn ℝ ∞ (U k) O)
    (c : Constants) {z : E × ScalarModel.Four} (hz : z ∈ O) (hdet : 0 < (H z).det) (hAz : A z ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => (legendreMomentum c.gamma (H z)
      (Matrix.of fun i j => secondForm (fun p => H (z.1,p)) (fun p => A (z.1,p))
        (fun k p => U k (z.1,p)) z.2 i j)).trace) z := by
  let K (z : E × ScalarModel.Four) := Matrix.of fun i j => secondForm (fun p => H (z.1,p))
    (fun p => A (z.1,p)) (fun k p => U k (z.1,p)) z.2 i j
  let B (z : E × ScalarModel.Four) := (H z)⁻¹
  have hH₀ (i j : Axis) := (hH i j).contDiffAt (hO.mem_nhds hz)
  have hB (i j : Axis) : ContDiffAt ℝ ∞ (fun z => B z i j) z := matrix_inv_smooth hH₀ hdet.ne' i j
  have hK (i j : Axis) : ContDiffAt ℝ ∞ (fun z => K z i j) z := by
    have hD {f : (E × ScalarModel.Four) → ℝ} (hf : ContDiffOn ℝ ∞ f O) (k : Index) :
        ContDiffAt ℝ ∞ (fun z : E × ScalarModel.Four => d4 (fun p => f (z.1,p)) k z.2) z := by
      have h := ((hf.fderiv_of_isOpen (m := ∞) hO (by simp)).clm_apply
        (contDiffOn_const (c := (0,unit4 k)))).contDiffAt (hO.mem_nhds hz)
      exact h.congr_of_eventuallyEq (Filter.mem_of_superset (hO.mem_nhds hz)
        (fun q hq => derivativeOnProduct hO hf k hq))
    have hShift (a b : Axis) : ContDiffAt ℝ ∞ (fun z => ∑ k : Axis,
        H z a k * d4 (fun p => U k (z.1,p)) b.succ z.2) z :=
      ContDiffAt.sum fun k _ => (hH₀ a k).mul (hD (hU k) b.succ)
    change ContDiffAt ℝ ∞ (fun z => secondForm (fun p => H (z.1,p))
      (fun p => A (z.1,p)) (fun k p => U k (z.1,p)) z.2 i j) z
    simp only [secondForm,lapseCurvature,normalD,shiftLower]
    exact (((((hD (hH i j) 0).sub (ContDiffAt.sum fun k _ =>
      ((hU k).contDiffAt (hO.mem_nhds hz)).mul (hD (hH i j) k.succ))).sub
      (hShift j i)).sub (hShift i j)).div_const 2).div (hA.contDiffAt (hO.mem_nhds hz)) hAz
  have hKB := matrix_mul_smooth hB hK
  have hTr : ContDiffAt ℝ ∞ (fun p => (B p * K p).trace) z :=
    ContDiffAt.sum fun j _ => hKB j j
  have hvol := ((matrix_det_smooth hH₀).sqrt hdet.ne').div_const c.gamma
  unfold legendreMomentum
  change ContDiffAt ℝ ∞ (fun p => ((Real.sqrt (H p).det / c.gamma) •
    (B p * K p * B p - (B p * K p).trace • B p)).trace) z
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum]
  exact hvol.mul (ContDiffAt.sum fun j _ => (matrix_mul_smooth hKB hB j j).sub (hTr.mul (hB j j)))

end SmoothTrace

/-- Smooth metric directions give a jointly smooth first Legendre trace
on the open region with positive spatial determinant and lapse. -/
theorem contDiffOn_gaugeLegendreTraceRate {S : Set ScalarModel.Four} (hS : IsOpen S)
    (c : Constants) {h : ScalarModel.Four → Mat3} {N : Function4} {V : Axis → Function4} {m : Metric4}
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun p => h p i j) S)
    (hN : ContDiffOn ℝ ∞ N S) (hV : ∀ k, ContDiffOn ℝ ∞ (V k) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun p => m p i j) S)
    (hp : ∀ p ∈ S, 0 < (h p).det ∧ 0 < N p) :
    ContDiffOn ℝ ∞ (gaugeLegendreTraceRate c h N V m) S := by
  let O : Set Param := Prod.snd ⁻¹' S
  have hO : IsOpen O := hS.preimage continuous_snd
  have hMaps : MapsTo Prod.snd O S := fun _ h => h
  have hShift (i : Axis) : ContDiffOn ℝ ∞ (directionShift h V m i) S := by
    unfold directionShift
    exact ContDiffOn.sum fun j _ => (inv_contDiffOn_entries hh (fun p h => (hp p h).1.ne') i j).mul
      ((hm 0 j.succ).sub (ContDiffOn.sum fun k _ => (hm j.succ k.succ).mul (hV k)))
  have hLapse : ContDiffOn ℝ ∞ (directionLapse N V m) S := by
    unfold directionLapse
    exact ((((hm 0 0).neg.add (contDiffOn_const.mul (ContDiffOn.sum fun j _ => (hV j).mul (hm 0 j.succ)))).sub
      (ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => ((hV j).mul (hm j.succ k.succ)).mul (hV k))).div
      (contDiffOn_const.mul hN) (fun p h => mul_ne_zero (by norm_num) (hp p h).2.ne'))
  have hH' (i j : Axis) : ContDiffOn ℝ ∞ (fun z => affineH h m z i j) O :=
    ((hh i j).comp contDiff_snd.contDiffOn hMaps).add
      (contDiff_fst.contDiffOn.mul ((hm i.succ j.succ).comp contDiff_snd.contDiffOn hMaps))
  have hA' : ContDiffOn ℝ ∞ (affineN N V m) O :=
    (hN.comp contDiff_snd.contDiffOn hMaps).add
      (contDiff_fst.contDiffOn.mul (hLapse.comp contDiff_snd.contDiffOn hMaps))
  have hU' (i : Axis) : ContDiffOn ℝ ∞ (affineV h V m i) O :=
    ((hV i).comp contDiff_snd.contDiffOn hMaps).add
      (contDiff_fst.contDiffOn.mul ((hShift i).comp contDiff_snd.contDiffOn hMaps))
  intro p hpt
  have h₀ : ((0,p) : Param) ∈ O := hpt
  have hdet : (affineH h m (0,p)).det = (h p).det := by
    have e : affineH h m (0,p) = h p := by ext i j; simp [affineH]
    rw [e]
  have hAz : affineN N V m (0,p) = N p := by simp [affineN]
  have hT : ContDiffAt ℝ ∞ (affineGaugeMomentumTrace c h N V m) (0,p) :=
    traceSmoothAt hO hH' hA' hU' c h₀ (hdet.symm ▸ (hp p hpt).1) (hAz.symm ▸ (hp p hpt).2.ne')
  have hT' := hT.fderiv_right (m := ∞) (by simp)
  let E (p : ScalarModel.Four) : Param := (0,p)
  have hE : ContDiff ℝ ∞ E := contDiff_const.prodMk contDiff_id
  have hDiff : ContDiffAt ℝ ∞ (fun q : ScalarModel.Four =>
      fderiv ℝ (affineGaugeMomentumTrace c h N V m) (E q) (1,0)) p :=
    (hT'.comp p hE.contDiffAt).clm_apply contDiffAt_const
  apply hDiff.congr_of_eventuallyEq ?_ |>.contDiffWithinAt
  have hNear : ∀ᶠ q : ScalarModel.Four in 𝓝 p, DifferentiableAt ℝ (affineGaugeMomentumTrace c h N V m) (E q) :=
    hE.continuous.continuousAt.eventually
      (((hT.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
        (fun _ h => h.differentiableAt (by simp)))
  filter_upwards [hNear] with q hq
  have hLine : HasDerivAt (fun s : ℝ => (s,q)) ((1,0) : Param) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 q)
  exact (hq.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hLine).deriv

/-- The Legendre trace variation depends only on the metric direction
near the slice point. Its first variation vanishes on the zero germ. -/
theorem gaugeLegendreTraceRate_zero_of_germ (c : Constants) {h : ScalarModel.Four → Mat3}
    {N : Function4} {V : Axis → Function4} {m : Metric4} {p : ScalarModel.Four}
    (hm : m =ᶠ[𝓝 p] 0) : gaugeLegendreTraceRate c h N V m p = 0 := by
  let K := Matrix.of (secondForm h N V p)
  have hTrace (s : ℝ) :
      affineGaugeMomentumTrace c h N V m (s,p) = (legendreMomentum c.gamma (h p) K).trace := by
    have hH : (fun q => affineH h m (s,q)) =ᶠ[𝓝 p] h := hm.mono fun q hq => by
      ext i j
      simp [affineH, show m q = 0 from hq]
    have hN : (fun q => affineN N V m (s,q)) =ᶠ[𝓝 p] N := hm.mono fun q hq => by
      simp [affineN,directionLapse,show m q = 0 from hq]
    have hV (k : Axis) : (fun q => affineV h V m k (s,q)) =ᶠ[𝓝 p] V k :=
      hm.mono fun q hq => by simp [affineV,directionShift,show m q = 0 from hq]
    have hDH (i j : Axis) (k : Index) :
        d4 (fun q => affineH h m (s,q) i j) k p = d4 (fun q => h q i j) k p :=
      congrArg (fun D : ScalarModel.Four →L[ℝ] ℝ => D (unit4 k))
        (hH.fun_comp (fun a : Mat3 => a i j)).fderiv_eq
    have hDV (i : Axis) (k : Index) :
        d4 (fun q => affineV h V m i (s,q)) k p = d4 (V i) k p :=
      congrArg (fun D : ScalarModel.Four →L[ℝ] ℝ => D (unit4 k)) (hV i).fderiv_eq
    have hK : (Matrix.of fun i j => secondForm (fun q => affineH h m (s,q))
        (fun q => affineN N V m (s,q)) (fun k q => affineV h V m k (s,q)) p i j) = K := by
      ext i j
      simp only [K,Matrix.of_apply,secondForm,lapseCurvature,normalD,shiftLower]
      rw [show affineH h m (s,p) = h p from hH.self_of_nhds,
        show affineN N V m (s,p) = N p from hN.self_of_nhds]
      simp only [hDH,hDV,fun k => show affineV h V m k (s,p) = V k p from (hV k).self_of_nhds]
    unfold affineGaugeMomentumTrace
    dsimp only
    rw [hK, show affineH h m (s,p) = h p from hH.self_of_nhds]
  unfold gaugeLegendreTraceRate
  rw [funext hTrace, deriv_const]

private theorem directionShift_add (h : ScalarModel.Four → Mat3) (V : Axis → Function4)
    (m l : Metric4) (i : Axis) (p : ScalarModel.Four) :
    directionShift h V (m + l) i p = directionShift h V m i p + directionShift h V l i p := by
  simp only [directionShift, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem directionLapse_add (N : Function4) (V : Axis → Function4)
    (m l : Metric4) (p : ScalarModel.Four) :
    directionLapse N V (m + l) p = directionLapse N V m p + directionLapse N V l p := by
  simp only [directionLapse, Pi.add_apply, Matrix.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib, div_eq_mul_inv]
  ring

/-- On an open region where the lapse and spatial determinant are positive,
adding two smooth spacetime metric perturbations adds their first Legendre traces. -/
theorem gaugeLegendreTraceRate_add {S : Set ScalarModel.Four} (hS : IsOpen S)
    (c : Constants) {h : ScalarModel.Four → Mat3} {N : Function4} {V : Axis → Function4}
    {m l : Metric4} (hh : ∀ i j, ContDiffOn ℝ ∞ (fun p => h p i j) S)
    (hN : ContDiffOn ℝ ∞ N S) (hV : ∀ k, ContDiffOn ℝ ∞ (V k) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun p => m p i j) S)
    (hl : ∀ i j, ContDiffOn ℝ ∞ (fun p => l p i j) S)
    (hp : ∀ p ∈ S, 0 < (h p).det ∧ 0 < N p) {p : ScalarModel.Four} (hp₀ : p ∈ S) :
    gaugeLegendreTraceRate c h N V (m + l) p =
      gaugeLegendreTraceRate c h N V m p + gaugeLegendreTraceRate c h N V l p := by
  let O : Set ((ℝ × ℝ) × ScalarModel.Four) := Prod.snd ⁻¹' S
  have hO : IsOpen O := hS.preimage continuous_snd
  have hMaps : MapsTo Prod.snd O S := fun _ hz => hz
  let H (z : (ℝ × ℝ) × ScalarModel.Four) : Mat3 := Matrix.of fun i j =>
    h z.2 i j + z.1.1 * m z.2 i.succ j.succ + z.1.2 * l z.2 i.succ j.succ
  let A (z : (ℝ × ℝ) × ScalarModel.Four) : ℝ :=
    N z.2 + z.1.1 * directionLapse N V m z.2 + z.1.2 * directionLapse N V l z.2
  let U (i : Axis) (z : (ℝ × ℝ) × ScalarModel.Four) : ℝ :=
    V i z.2 + z.1.1 * directionShift h V m i z.2 + z.1.2 * directionShift h V l i z.2
  have hShift {w : Metric4} (hw : ∀ i j, ContDiffOn ℝ ∞ (fun p => w p i j) S)
      (i : Axis) : ContDiffOn ℝ ∞ (directionShift h V w i) S := by
    unfold directionShift
    exact ContDiffOn.sum fun j _ => (inv_contDiffOn_entries hh (fun p h => (hp p h).1.ne') i j).mul
      ((hw 0 j.succ).sub (ContDiffOn.sum fun k _ => (hw j.succ k.succ).mul (hV k)))
  have hLapse {w : Metric4} (hw : ∀ i j, ContDiffOn ℝ ∞ (fun p => w p i j) S) :
      ContDiffOn ℝ ∞ (directionLapse N V w) S := by
    unfold directionLapse
    exact ((((hw 0 0).neg.add (contDiffOn_const.mul (ContDiffOn.sum fun j _ => (hV j).mul (hw 0 j.succ)))).sub
      (ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => ((hV j).mul (hw j.succ k.succ)).mul (hV k))).div
      (contDiffOn_const.mul hN) (fun p hz => mul_ne_zero (by norm_num) (hp p hz).2.ne'))
  have hExpand {f g k : ScalarModel.Four → ℝ} (hf : ContDiffOn ℝ ∞ f S)
      (hg : ContDiffOn ℝ ∞ g S) (hk : ContDiffOn ℝ ∞ k S) :
      ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ScalarModel.Four => f z.2 + z.1.1 * g z.2 + z.1.2 * k z.2) O :=
    (((hf.comp contDiff_snd.contDiffOn hMaps).add
      ((contDiff_fst.comp contDiff_fst).contDiffOn.mul (hg.comp contDiff_snd.contDiffOn hMaps))).add
      ((contDiff_snd.comp contDiff_fst).contDiffOn.mul (hk.comp contDiff_snd.contDiffOn hMaps)))
  have hH' (i j : Axis) : ContDiffOn ℝ ∞ (fun z => H z i j) O :=
    hExpand (hh i j) (hm i.succ j.succ) (hl i.succ j.succ)
  have hA' : ContDiffOn ℝ ∞ A O := hExpand hN (hLapse hm) (hLapse hl)
  have hU' (i : Axis) : ContDiffOn ℝ ∞ (U i) O := hExpand (hV i) (hShift hm i) (hShift hl i)
  let T (z : (ℝ × ℝ) × ScalarModel.Four) := (legendreMomentum c.gamma (H z)
    (Matrix.of fun i j => secondForm (fun q => H (z.1,q)) (fun q => A (z.1,q))
      (fun k q => U k (z.1,q)) z.2 i j)).trace
  have h₀ : ((0,0),p) ∈ O := hp₀
  have hdet : 0 < (H ((0,0),p)).det := by
    have he : H ((0,0),p) = h p := by ext i j; simp [H]
    rw [he]
    exact (hp p hp₀).1
  have hAz : A ((0,0),p) ≠ 0 := by simpa [A] using (hp p hp₀).2.ne'
  have hT : ContDiffAt ℝ ∞ T ((0,0),p) := traceSmoothAt hO hH' hA' hU' c h₀ hdet hAz
  let D : (ℝ × ℝ) →L[ℝ] ℝ := (fderiv ℝ T ((0,0),p)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ScalarModel.Four)
  have hPair : HasFDerivAt (fun s : ℝ × ℝ => (s,p))
      (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ScalarModel.Four) 0 :=
    (hasFDerivAt_id (0 : ℝ × ℝ)).prodMk (hasFDerivAt_const p (0 : ℝ × ℝ))
  have hT' : HasFDerivAt T (fderiv ℝ T ((0,0),p)) ((0,0),p) :=
    (hT.differentiableAt (by simp)).hasFDerivAt
  have hLine := HasFDerivAt.comp (f := fun s : ℝ × ℝ => (s,p)) (g := T)
    (0 : ℝ × ℝ) hT' hPair
  change HasFDerivAt (fun s : ℝ × ℝ => T (s,p)) D 0 at hLine
  have hm' : (fun s : ℝ => T ((s,0),p)) = fun s => affineGaugeMomentumTrace c h N V m (s,p) := by
    funext s
    have hH : (fun q => H ((s,0),q)) = fun q => affineH h m (s,q) := by
      funext q; ext i j; simp [H,affineH]
    have hA : (fun q => A ((s,0),q)) = fun q => affineN N V m (s,q) := by
      funext q; simp [A,affineN]
    have hU : (fun k q => U k ((s,0),q)) = fun k q => affineV h V m k (s,q) := by
      funext k q; simp [U,affineV]
    simp only [T,affineGaugeMomentumTrace,hH,hA,hU,congrFun hH p]
  have hl' : (fun s : ℝ => T ((0,s),p)) = fun s => affineGaugeMomentumTrace c h N V l (s,p) := by
    funext s
    have hH : (fun q => H ((0,s),q)) = fun q => affineH h l (s,q) := by
      funext q; ext i j; simp [H,affineH]
    have hA : (fun q => A ((0,s),q)) = fun q => affineN N V l (s,q) := by
      funext q; simp [A,affineN]
    have hU : (fun k q => U k ((0,s),q)) = fun k q => affineV h V l k (s,q) := by
      funext k q; simp [U,affineV]
    simp only [T,affineGaugeMomentumTrace,hH,hA,hU,congrFun hH p]
  have hadd' : (fun s : ℝ => T ((s,s),p)) = fun s => affineGaugeMomentumTrace c h N V (m+l) (s,p) := by
    funext s
    have hH : (fun q => H ((s,s),q)) = fun q => affineH h (m+l) (s,q) := by
      funext q; ext i j; simp only [H,affineH,Matrix.of_apply,Pi.add_apply,Matrix.add_apply]; ring
    have hA : (fun q => A ((s,s),q)) = fun q => affineN N V (m+l) (s,q) := by
      funext q; simp only [A,affineN,directionLapse_add]; ring
    have hU : (fun k q => U k ((s,s),q)) = fun k q => affineV h V (m+l) k (s,q) := by
      funext k q; simp only [U,affineV,directionShift_add]; ring
    simp only [T,affineGaugeMomentumTrace,hH,hA,hU,congrFun hH p]
  have h₁ : HasDerivAt (fun s : ℝ => (s,0)) ((1,0) : ℝ × ℝ) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 0)
  have h₂ : HasDerivAt (fun s : ℝ => (0,s)) ((0,1) : ℝ × ℝ) 0 :=
    (hasDerivAt_const 0 0).prodMk (hasDerivAt_id' 0)
  have h₃ : HasDerivAt (fun s : ℝ => (s,s)) ((1,1) : ℝ × ℝ) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_id' 0)
  have hDm := (hLine.comp_hasDerivAt_of_eq 0 h₁ rfl).deriv
  have hDl := (hLine.comp_hasDerivAt_of_eq 0 h₂ rfl).deriv
  have hDa := (hLine.comp_hasDerivAt_of_eq 0 h₃ rfl).deriv
  change deriv (fun s : ℝ => T ((s,0),p)) 0 = _ at hDm
  change deriv (fun s : ℝ => T ((0,s),p)) 0 = _ at hDl
  change deriv (fun s : ℝ => T ((s,s),p)) 0 = _ at hDa
  rw [hm'] at hDm
  rw [hl'] at hDl
  rw [hadd'] at hDa
  unfold gaugeLegendreTraceRate
  rw [hDa,hDm,hDl,show ((1,1) : ℝ × ℝ) = (1,0) + (0,1) by norm_num, map_add]

end QG.Scalar.Fields
