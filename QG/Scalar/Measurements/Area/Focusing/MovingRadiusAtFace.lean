import QG.Scalar.Measurements.Area.Focusing.MovingRadiusFlow
import QG.Scalar.Measurements.Area.Focusing.MovingRadiusMetric

/-! The moving-radius clause at every date in a compact part of the actual marked slab. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Canonical.RegularSlices QG.Scalar.Geometry.Dirichlet QG.Canonical.BH.RegularFlow
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label}

private theorem diamond_regular_compact_wait (D : Diamond e b z) {K : Set ℝ}
    (hK : IsCompact K) (hKD : K ⊆ D.slab) :
    ∃ T > (0 : ℝ), K ⊆ Ioo (-T) T ∧
      let f := QG.Canonical.segment e [(z,0)] 0
      (∀ s ∈ Icc (-T) T, inBall e.radius (f s) ∧ SmoothEnergy (f s)) ∧
      ContinuousOn (fun s => coordinates 2 (f s)) (Icc (-T) T) ∧
      SmoothFields e.lift f (Icc (-T) T) := by
  obtain ⟨hopen,hwindow,hpast,hfuture,_,_,_,hregular⟩ := D.regular
  have hz : (0 : ℝ) ∈ D.slab := hwindow ⟨hpast.le,hfuture.le⟩
  obtain ⟨s,hs,hsmax⟩ := (hK.insert 0).exists_isMaxOn (insert_nonempty _ _)
    continuous_abs.continuousOn
  have hsD : s ∈ D.slab := by
    rcases mem_insert_iff.mp hs with h | h
    · simpa only [h] using hz
    · exact hKD h
  obtain ⟨ε,hε,hεD⟩ := Metric.isOpen_iff.mp hopen s hsD
  let t := if 0 ≤ s then s + ε/2 else s - ε/2
  have htD : t ∈ D.slab := by
    apply hεD
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp only [t]
    split_ifs <;> (rw [abs_lt]; constructor <;> linarith)
  have hst : |s| < |t| := by
    dsimp only [t]
    split_ifs with h
    · rw [abs_of_nonneg h, abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_neg (lt_of_not_ge h), abs_of_neg (by linarith [lt_of_not_ge h])]
      linarith
  have hrestart (v : ℝ) : QG.Canonical.restart e [(z,v)] 0 = energyData c z := by
    simp [QG.Canonical.restart, QG.Canonical.follow]
  obtain ⟨hy,δ,hδ,hsize,hsmall,hwait⟩ := hregular t htD ⟨0,by simp⟩
  have hy' : SmoothEnergy (energyData c z) := by simpa only [hrestart] using hy
  have hs' : xNorm 6 (energyData c z) ≤ δ := by simpa only [hrestart] using hsize
  have hδ' : δ ∈ Ioc 0 e.small := ⟨hδ, by simpa using hsmall⟩
  let T := e.time/δ
  have hT : 0 < T := div_pos e.positive.2.2.1 hδ
  have hle : |t| ≤ T := (le_div_iff₀ hδ).mpr (by simpa using hwait)
  have hsub : K ⊆ Ioo (-T) T := fun u hu => abs_lt.mp
    ((hsmax (mem_insert_of_mem 0 hu)).trans_lt (hst.trans_le hle))
  let f := QG.Canonical.segment e [(z,0)] 0
  have hf : f = e.flow (energyData c z) := congrArg e.flow (hrestart 0)
  have hsol : solves e.radius e.grad (energyData c z) f T :=
    hf.symm ▸ (e.evolution _ δ hy' hs' hδ').1
  have hrec : Reconstructs c e.lift f T := hf.symm ▸ e.regularSlices _ δ hy' hs' hδ'
  obtain ⟨U,_,hU,hfields⟩ := hrec.smooth
  have hmon : SmoothFields e.lift f (Icc (-T) T) :=
    ⟨fun i => (hfields.position i).mono (prod_mono_left hU),
      fun i => (hfields.velocity i).mono (prod_mono_left hU),
      hfields.conformal.mono (prod_mono_left hU),
      fun i => (hfields.longitudinal i).mono (prod_mono_left hU),
      hfields.lapse.mono (prod_mono_left hU),
      fun i => (hfields.shift i).mono (prod_mono_left hU)⟩
  exact ⟨T,hT,hsub,fun s hs => ⟨(hsol.2 s hs).1,(hsol.2 s hs).2.1⟩,
    fun s hs => (solves_coordinates_hasDerivAt hsol 2 s hs).continuousAt.continuousWithinAt,
    hmon⟩

/-- The canonical moving-radius witness for either time orientation on
each compact subset of the actual marked slab. -/
theorem diamond_movingRadius (D : Diamond e b z) {K : Set ℝ}
    (hK : IsCompact K) (hKD : K ⊆ D.slab) :
    ∀ t ∈ K, ∃ (R p : ℝ → ℝ → ℝ),
      ∀ r ∈ Icc (b/7) (b/6), p 0 r = 1 ∧ movingRadius D.g R p t r := by
  obtain ⟨T,hT,hKT,hf,hY,hfields⟩ := diamond_regular_compact_wait D hK hKD
  let f := QG.Canonical.segment e [(z,0)] 0
  let J := Ioo (-T) T
  let h (p : Four) := spatialMetric c (f p.1) (e.lift (f p.1)) p.2
  let N (p : Four) := 1 + (e.lift (f p.1)).2.1 p.2
  let V (p : Four) (i : Axis) := (e.lift (f p.1)).2.2 i p.2
  obtain ⟨κ,hκ,C,hC,hbound⟩ := compactWait_radial_ADM_bounds e isCompact_Icc hY hf hfields
  have hmetric (p : Four) : D.g p = assemble (h p) (N p) (V p) := rfl
  have hrec (p : Four) (hp : p.1 ∈ Icc (-T) T) :
      (h p).PosDef ∧ 0 < N p :=
    ⟨((e.constrained _ (hf p.1 hp).1 (hf p.1 hp).2).1.margins p.2).1,
      ((e.constrained _ (hf p.1 hp).1 (hf p.1 hp).2).1.margins p.2).2.1⟩
  intro t ht
  have htJ : uIcc 0 t ⊆ J := ordConnected_Ioo.uIcc_subset ⟨neg_lt_zero.mpr hT,hT⟩ (hKT ht)
  let rad (q : ℝ × ℝ) : Four := (q.1,q.2 • axis 2)
  have hrad : ContDiff ℝ ∞ rad := contDiff_fst.prodMk (contDiff_snd.smul contDiff_const)
  let speed (q : ℝ × ℝ) := N (rad q) / Real.sqrt (h (rad q) 2 2)
  have he (q : ℝ × ℝ) (hq : q.1 ∈ J) :
      movingRadiusSpeed D.g t q = (if t < 0 then -speed q else speed q) - V (rad q) 2 := by
    have hp := hrec (rad q) (Ioo_subset_Icc_self hq)
    change ((if t < 0 then -(lapseOf (D.g (rad q)) / Real.sqrt (spatialBlock (D.g (rad q)) 2 2))
      else lapseOf (D.g (rad q)) / Real.sqrt (spatialBlock (D.g (rad q)) 2 2)) -
        shiftOf (D.g (rad q)) 2) = _
    rw [hmetric (rad q), QG.Canonical.Energy.lapseOf_assemble _ _ _ hp.1 hp.2,
      QG.Canonical.Energy.spatialBlock_assemble,
      QG.Canonical.Energy.shiftOf_assemble _ _ _ hp.1]
  have hm : MapsTo rad (J ×ˢ (univ : Set ℝ)) (Icc (-T) T ×ˢ (univ : Set Space3)) :=
    fun q hq => ⟨Ioo_subset_Icc_self hq.1,mem_univ _⟩
  have hN : ContDiffOn ℝ ∞ (fun p : Four => N p) (Icc (-T) T ×ˢ univ) :=
    contDiffOn_const.add hfields.lapse
  have hh : ContDiffOn ℝ ∞ (fun p : Four => h p 2 2) (Icc (-T) T ×ˢ univ) := by
    change ContDiffOn ℝ ∞ (fun p : Four => (1+(e.lift (f p.1)).1.1 p.2) * kr 2 2 +
      c.kappa * position (f p.1) (tt 2 2) p.2) _
    exact (((contDiffOn_const.add hfields.conformal).mul contDiffOn_const).add
      (contDiffOn_const.mul (hfields.position (tt 2 2))))
  have hroot : ContDiffOn ℝ ∞ (fun q => Real.sqrt (h (rad q) 2 2)) (J ×ˢ (univ : Set ℝ)) :=
    (hh.comp hrad.contDiffOn hm).sqrt (fun q hq => (hrec _ (hm hq).1).1.diag_pos.ne')
  have hsmooth : ContDiffOn ℝ ∞ speed (J ×ˢ (univ : Set ℝ)) :=
    (hN.comp hrad.contDiffOn hm).div hroot
      (fun q hq => Real.sqrt_ne_zero'.mpr (hrec _ (hm hq).1).1.diag_pos)
  have hv : ContDiffOn ℝ ∞ (fun q => V (rad q) 2) (J ×ˢ (univ : Set ℝ)) :=
    (hfields.shift 2).comp hrad.contDiffOn hm
  have hsm : ContDiffOn ℝ ∞ (movingRadiusSpeed D.g t) (J ×ˢ (univ : Set ℝ)) := by
    by_cases ht0 : t < 0
    · exact (hsmooth.neg.sub hv).congr (fun q hq => by simpa only [ite_eq_left ht0] using he q hq.1)
    · exact (hsmooth.sub hv).congr (fun q hq => by simpa only [ite_eq_right ht0] using he q hq.1)
  let B := C / Real.sqrt κ + C
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hspeed (s : ℝ) (hs : s ∈ J) (r : ℝ) : |movingRadiusSpeed D.g t (s,r)| ≤ B := by
    obtain ⟨hk,hn,hv⟩ := hbound s (Ioo_subset_Icc_self hs) (r • axis 2)
    have hspeed' : |speed (s,r)| ≤ C / Real.sqrt κ := by
      rw [show speed (s,r) = N (s,r • axis 2) / Real.sqrt (h (s,r • axis 2) 2 2) from rfl,
        abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_div₀ hC hn (Real.sqrt_pos.2 hκ) (Real.sqrt_le_sqrt hk)
    rw [he _ hs]
    by_cases ht0 : t < 0
    · rw [ite_eq_left ht0]
      exact (abs_sub _ _).trans (by rw [abs_neg]; exact add_le_add hspeed' hv)
    · rw [ite_eq_right ht0]
      exact (abs_sub _ _).trans (add_le_add hspeed' hv)
  obtain ⟨R,p,_,_,_,hmove,_⟩ :=
    movingRadius_of_smooth_speed_bound D.g t (b/7) (b/6) isOpen_Ioo htJ hsm B hB hspeed
  exact ⟨R,p,hmove⟩

end QG.Scalar.Laboratory
