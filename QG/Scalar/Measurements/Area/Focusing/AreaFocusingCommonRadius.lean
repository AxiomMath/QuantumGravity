import QG.ScalarModel.Observables
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingRadiusInverse
import Mathlib.Topology.MetricSpace.Thickening

/-! A common signed inverse chart for the physical area radius. -/

noncomputable section

open Metric Set QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 650000 in
/-- A vacuum-normalized smooth radius admits one joint inverse chart for all
signed amplitudes and angles close to the original compact slab. -/
theorem vacuumRadius_common_inverse
    {R : ((ℝ × Space3) × ℝ) → ℝ} {O : Set ((ℝ × Space3) × ℝ)} (hO : IsOpen O)
    (hR : ContDiffOn ℝ 3 R O) {B d : ℝ} (hB : 0 < B) (hd : 0 < d)
    (hCore : (({0} : Set ℝ) ×ˢ sphere (0 : Space3) 1) ×ˢ Icc (-d) (B+d) ⊆ O)
    (hVac : ∀ n ∈ sphere (0 : Space3) 1, ∀ t ∈ Icc (-d) (B+d),
      R ((0,n),t) = t ∧ HasDerivAt (fun s => R ((0,n),s)) 1 t) :
    ∃ a₀ > (0 : ℝ), ∃ N : Set Space3, IsOpen N ∧
      sphere (0 : Space3) 1 ⊆ N ∧ N ⊆ {n | 0 < ‖n‖} ∧
      ∃ τ : ((ℝ × Space3) × ℝ) → ℝ,
        let P := Ioo (-a₀) a₀ ×ˢ N
        let I := Ioo (-d) (B+d)
        let J := Ioo (-(d/2)) (B+d/2)
        P ×ˢ Icc (-d) (B+d) ⊆ O ∧
        ContDiffOn ℝ 3 τ (P ×ˢ J) ∧
        (∀ p ∈ P ×ˢ J, τ p ∈ I ∧ R (p.1,τ p) = p.2 ∧
          (∀ t ∈ I, R (p.1,t) = p.2 → τ p = t) ∧
          HasDerivAt (fun s => τ (p.1,s)) (deriv (fun s => R (p.1,s)) (τ p))⁻¹ p.2) ∧
        ∀ n ∈ sphere (0 : Space3) 1, ∀ r ∈ J, τ ((0,n),r) = r := by
  let K := ({0} : Set ℝ) ×ˢ sphere (0 : Space3) 1
  let S := Icc (-d) (B+d)
  let slope (p : (ℝ × Space3) × ℝ) := fderiv ℝ R p (0,1)
  have hK : IsCompact K := isCompact_singleton.prod (isCompact_sphere _ _)
  have hSlope : ContinuousOn slope O := by
    intro p hp
    exact (((hR.contDiffAt (hO.mem_nhds hp)).continuousAt_fderiv (by decide)).clm_apply
      continuousAt_const).continuousWithinAt
  have hDerv (p : (ℝ × Space3) × ℝ) (hp : p ∈ O) :
      HasDerivAt (fun s => R (p.1,s)) (slope p) p.2 := by
    have h := (hR.contDiffAt (hO.mem_nhds hp)).differentiableAt (by decide)
    exact h.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  let V := O ∩ slope ⁻¹' Ioi (0 : ℝ)
  have hV : IsOpen V := hSlope.isOpen_inter_preimage hO isOpen_Ioi
  have hKS : K ×ˢ S ⊆ V := by
    rintro ⟨⟨a,n⟩,t⟩ ⟨⟨ha,hn⟩,ht⟩
    change a = 0 at ha
    subst a
    have hp : ((0,n),t) ∈ O := hCore ⟨⟨rfl,hn⟩,ht⟩
    refine ⟨hp,?_⟩
    change 0 < slope ((0,n),t)
    rw [(hDerv ((0,n),t) hp).unique (hVac n hn t ht).2]
    exact zero_lt_one
  let low (x : ℝ × Space3) := (x,-d)
  let high (x : ℝ × Space3) := (x,B+d)
  let L := low ⁻¹' O ∩ (R ∘ low) ⁻¹' Iio (-(d/2))
  let H := high ⁻¹' O ∩ (R ∘ high) ⁻¹' Ioi (B+d/2)
  have hLow : Continuous low := continuous_id.prodMk continuous_const
  have hHigh : Continuous high := continuous_id.prodMk continuous_const
  have hLC : ContinuousOn (R ∘ low) (low ⁻¹' O) :=
    hR.continuousOn.comp hLow.continuousOn (fun _ hx => hx)
  have hHC : ContinuousOn (R ∘ high) (high ⁻¹' O) :=
    hR.continuousOn.comp hHigh.continuousOn (fun _ hx => hx)
  have hL : IsOpen L := hLC.isOpen_inter_preimage (hO.preimage hLow) isOpen_Iio
  have hH : IsOpen H := hHC.isOpen_inter_preimage (hO.preimage hHigh) isOpen_Ioi
  obtain ⟨P,T,hP,_,hKP,hST,hPT⟩ :=
    generalized_tube_lemma hK (isCompact_Icc : IsCompact S) hV hKS
  have hEnds : K ⊆ (P ∩ L) ∩ H := by
    rintro ⟨a,n⟩ ⟨ha,hn⟩
    change a = 0 at ha
    subst a
    have hT : -d < B+d := by linarith
    have hLoS : -d ∈ S := ⟨le_rfl,hT.le⟩
    have hHiS : B+d ∈ S := ⟨hT.le,le_rfl⟩
    have hx : ((0,n) : ℝ × Space3) ∈ K := ⟨rfl,hn⟩
    have hLo : ((0,n),-d) ∈ O := hCore ⟨hx,hLoS⟩
    have hHi : ((0,n),B+d) ∈ O := hCore ⟨hx,hHiS⟩
    refine ⟨⟨hKP hx,hLo,?_⟩,hHi,?_⟩
    · change R ((0,n),-d) < -(d/2)
      rw [(hVac n hn _ hLoS).1]
      linarith
    · change B+d/2 < R ((0,n),B+d)
      rw [(hVac n hn _ hHiS).1]
      linarith
  obtain ⟨A,N,hA,hN,hA₀,hN₀,hAN⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0 : Space3) 1) ((hP.inter hL).inter hH) hEnds
  obtain ⟨a₀,ha₀,hBall⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds (hA₀ rfl))
  let N' := N ∩ {n : Space3 | 0 < ‖n‖}
  have hN' : IsOpen N' := hN.inter (isOpen_lt continuous_const continuous_norm)
  have hNIn : sphere (0 : Space3) 1 ⊆ N' := by
    intro n hn
    refine ⟨hN₀ hn,?_⟩
    change 0 < ‖n‖
    rw [mem_sphere_zero_iff_norm.mp hn]
    exact zero_lt_one
  let P' := Ioo (-a₀) a₀ ×ˢ N'
  have hBox : P' ⊆ (P ∩ L) ∩ H := by
    intro x hx
    apply hAN
    refine ⟨hBall ?_,hx.2.1⟩
    simpa only [Real.ball_eq_Ioo,zero_sub,zero_add] using hx.1
  have hIncl (p : (ℝ × Space3) × ℝ) (hp : p ∈ P' ×ˢ S) : p ∈ V :=
    hPT ⟨(hBox hp.1).1.1,hST hp.2⟩
  have hDer (x : ℝ × Space3) (hx : x ∈ P') (t : ℝ) (ht : t ∈ Ioo (-d) (B+d)) :
      0 < deriv (fun s => R (x,s)) t := by
    have hp := hIncl (x,t) ⟨hx,Ioo_subset_Icc_self ht⟩
    rw [(hDerv (x,t) hp.1).deriv]
    exact hp.2
  have hBr (x : ℝ × Space3) (hx : x ∈ P') : R (x,-d) ≤ -(d/2) ∧ B+d/2 ≤ R (x,B+d) :=
    ⟨(show R (x,-d) < -(d/2) from (hBox hx).1.2.2).le,
      (show B+d/2 < R (x,B+d) from (hBox hx).2.2).le⟩
  obtain ⟨τ,hτ,hτAt⟩ := affineRadius_inverse_of_bracket (m := 3) (by decide)
    hO hR (isOpen_Ioo.prod hN') (show -d < B+d by linarith) (fun p hp => (hIncl p hp).1) hDer hBr
  refine ⟨a₀,ha₀,N',hN',hNIn,inter_subset_right,τ,fun p hp => (hIncl p hp).1,hτ,?_,?_⟩
  · intro p hp
    exact hτAt p.1 hp.1 p.2 hp.2
  · intro n hn r hr
    have hn' := hNIn hn
    have h0 : (0 : ℝ) ∈ Ioo (-a₀) a₀ := ⟨neg_lt_zero.mpr ha₀,ha₀⟩
    have hr' : r ∈ Ioo (-d) (B+d) := ⟨by linarith [hr.1],by linarith [hr.2]⟩
    exact (hτAt (0,n) ⟨h0,hn'⟩ r hr).2.2.1 r hr' (hVac n hn r (Ioo_subset_Icc_self hr')).1

end QG.Scalar.Laboratory
