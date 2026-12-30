import QG.Scalar.Measurements.Area.LowBlock.Response

/-! The marked kernel has exponentially small Hilbert–Schmidt norm on
the orthogonal complement of the Cartesian tests in either free slot. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock
open ScalarModel Boson Boson.Removal Synthesis QG.Scalar.Binding.ReceiptWickExteriorSlice
open private mixedNormalization from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

variable {c : Constants} {L R t : ℝ} {d D : ℕ}

private theorem placement_integral (cut : ShearCut) (hL : 0 < L)
    (r u v : realFrameSpace) :
    (∫ p, placement c cut L (frameRep r) (frameRep u) (frameRep v) p).re =
      ∑ i, ∑ j, (planeValue (markedEntry c cut L (frameRep r) i j) (tt i j) sc u v).re := by
  have h := fun i j => planeTerm_integrable (markedEntry_mem c cut hL (frameRep_real r).1 i j)
    (tt i j) sc u v
  simp only [placement]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j)),Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h i j), Complex.re_sum]
  rfl

private theorem planeValue_swap {F : MomentumPair → ℂ} (hF : MemLp F 2 volume)
    (i j : Component) (u v : realFrameSpace) :
    planeValue (F ∘ Prod.swap) j i u v = planeValue F i j v u := by
  unfold planeValue
  rw [← plane_integral_comp Measure.measurePreserving_swap
    (planeTerm_integrable hF i j v u).aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun p => mul_right_comm _ _ _

private theorem plane_swap_sq {F : MomentumPair → ℂ} (hF : MemLp F 2 volume) :
    (∫ p, ‖(F ∘ Prod.swap) p‖^2) = ∫ p, ‖F p‖^2 :=
  plane_integral_comp Measure.measurePreserving_swap
    (hF.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)).aestronglyMeasurable

private theorem square_of_mixed (b : WhiteBasis) (A : WhiteBilinear) {δ : ℝ} (hδ : 0 ≤ δ)
    (F : Axis → Axis → MomentumPair → ℂ)
    (hF : ∀ i j, MemLp (F i j) 2 volume ∧ (∫ p, ‖F i j p‖^2) ≤ δ^2)
    (hA : ∀ u v, A u v =
      (∑ i, ∑ j, (planeValue (F i j) (tt i j) sc u v).re) +
      (∑ i, ∑ j, (planeValue (F i j) (tt i j) sc v u).re)) :
    SquareBound b A (18*δ) := by
  let ι := (Axis × Axis) ⊕ (Axis × Axis)
  let G : ι → MomentumPair → ℂ :=
    Sum.elim (fun a => F a.1 a.2) (fun a => F a.1 a.2 ∘ Prod.swap)
  let a : ι → Component := Sum.elim (fun v => tt v.1 v.2) (fun _ => sc)
  let d : ι → Component := Sum.elim (fun _ => sc) (fun v => tt v.1 v.2)
  have hcard : (Fintype.card ι : ℝ) = 18 := by norm_num [ι,Axis]
  rw [← hcard]
  refine square_of_planes b hδ G a d ?_ ?_
  · rintro (⟨i,j⟩|⟨i,j⟩)
    · exact hF i j
    · exact ⟨(hF i j).1.comp_measurePreserving Measure.measurePreserving_swap,
        (plane_swap_sq (hF i j).1).trans_le (hF i j).2⟩
  · intro u v
    change A u v = ∑ i, (planeValue (G i) (a i) (d i) u v).re
    rw [hA,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact congrArg Complex.re (planeValue_swap (hF i j).1 (tt i j) sc u v).symm

private theorem residual_form {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : E →L[ℝ] E →L[ℝ] ℝ) (B : Axis → Axis → E →L[ℝ] E →L[ℝ] ℝ) :
    ∃ A : E →L[ℝ] E →L[ℝ] ℝ, ∀ u v,
      A u v = K u v - (∑ i, ∑ j, B i j u v) - (∑ i, ∑ j, B i j v u) := by
  refine ⟨K - (∑ i, ∑ j, B i j) - (∑ i, ∑ j, (B i j).flip),?_⟩
  intro u v
  simp only [sub_apply,_root_.sum_apply,ContinuousLinearMap.flip_apply]

def planePrice : ℝ := Real.sqrt (volume.real (Metric.closedBall (0 : MomentumPair) 1))

private theorem residual_cost {F : MomentumPair → ℂ} (hF : MemLp F 2 volume)
    (hh : ∀ᵐ p ∂volume, ‖F p‖ ≤ (Metric.closedBall (0 : MomentumPair) 1).indicator
      (fun _ => Real.exp (-R^2)) p) :
    (∫ p, ‖F p‖^2) ≤ (planePrice * Real.exp (-R^2))^2 := by
  let K := Metric.closedBall (0 : MomentumPair) 1
  have hc : IsCompact K := isCompact_closedBall _ _
  have he : Integrable (K.indicator (fun _ => Real.exp (-R^2)^2)) :=
    (integrable_indicator_iff hc.measurableSet).2 (integrableOn_const hc.measure_lt_top.ne)
  refine le_trans (integral_mono_ae (hF.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)) he ?_) ?_
  · filter_upwards [hh] with p hp
    have h := pow_le_pow_left₀ (norm_nonneg _) hp 2
    by_cases hx : p ∈ K
    · rw [indicator_of_mem hx] at h ⊢
      exact h
    · rw [indicator_of_notMem hx] at h ⊢
      simpa using h
  · rw [integral_indicator hc.measurableSet, setIntegral_const,smul_eq_mul,
      planePrice,mul_pow,Real.sq_sqrt measureReal_nonneg]

theorem packet_cross (b : WhiteBasis) :
    ∃ C K : ℕ, ∀ N ≥ K, ∀ {L R t : ℝ} {n d : ℕ} (a : Shear c),
      a.cut = dyadicCut n → ∀ h : BandScale a.cut L R t, R^3 ≤ (N:ℝ) → (d:ℝ) ≤ R →
      |2*mixedNormalization c| ≤ Real.exp R →
      ∀ (m : CartIndex d) (r : realFrameSpace), ScalarOnly (frameRep r) →
      (∀ᵐ k ∂volume, frameRep r k sc = scalarPacket t m k) →
      ∀ P Q : realFrameSpace →L[ℝ] realFrameSpace, ‖P‖ ≤ 1 → ‖Q‖ ≤ 2 →
      (∀ u a, ⟪probeLabel R t (probeDegree d N C) a, Q u⟫_ℝ = 0) →
      SquareBound b ((scaledKernel a h.Lpos r).bilinearComp P Q)
        (36 * planePrice * Real.exp (-R^2)) := by
  obtain ⟨C,K,h⟩ := exists_separated_entry
  refine ⟨C,K,?_⟩
  intro N hK L R t n d a hc hscale hN hd hprice m r hr hrep P Q hP hQ horth
  have hscale' : BandScale (dyadicCut n) L R t := hc ▸ hscale
  choose q hq using h N hK c hscale' hN hd hprice m
  let H := scaledKernel a hscale.Lpos r
  let G := markedEntry c a.cut L (frameRep r)
  let F (i j : Axis) := G i j - separatedKernel R t (q i j)
  have hG (i j : Axis) : MemLp (G i j) 2 volume :=
    markedEntry_mem c a.cut hscale.Lpos (frameRep_real r).1 i j
  have hF (i j : Axis) : MemLp (F i j) 2 volume ∧
      (∫ p, ‖F i j p‖^2) ≤ (planePrice * Real.exp (-R^2))^2 := by
    have hf : MemLp (F i j) 2 volume := (hG i j).sub (separatedKernel_mem _ _ _)
    refine ⟨hf,residual_cost hf ?_⟩
    filter_upwards [(plane_leg_quasiMeasurePreserving 2).ae hrep] with p hp
    unfold F G
    rw [hc]
    exact hq i j p (frameRep r) hp
  choose B hB hv using fun i j => separatedKernel_form R t (q i j) (tt i j) sc
  obtain ⟨T,hT⟩ := residual_form H B
  have hS : SquareBound b T (18*(planePrice * Real.exp (-R^2))) := by
    refine square_of_mixed b T (by unfold planePrice; positivity) F hF ?_
    intro u v
    rw [hT,show H u v = scaledShear a hscale.Lpos r u v from rfl,
      scaledShear_scalar a hscale.Lpos hr,placement_integral _ hscale.Lpos,
      placement_integral _ hscale.Lpos]
    simp only [F,hB,planeValue_sub (hG _ _) (separatedKernel_mem _ _ _),
      Complex.sub_re, Finset.sum_sub_distrib]
    unfold G
    ring
  have hs := hS.comp hP hQ
  rw [show 1 * (2 * (18 * (planePrice * Real.exp (-R^2)))) =
      36 * planePrice * Real.exp (-R^2) by ring] at hs
  apply hs.congr
  intro u v
  change T (P u) (Q v) = H (P u) (Q v)
  rw [hT]
  simp only [fun i j => (hv i j (P u) (Q v) (horth v)).1,
    fun i j => (hv i j (P u) (Q v) (horth v)).2,Finset.sum_const_zero,sub_zero]

end QG.Scalar.Measurements.Area.LowBlock
