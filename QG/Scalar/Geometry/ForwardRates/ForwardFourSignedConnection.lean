import QG.Scalar.Geometry.ForwardRates.ForwardFourAcceptance
import QG.Scalar.Geometry.ForwardRates.ForwardThreeSecant

/-! The remaining row supplier for the signed forward derivative. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow

private abbrev SpatialL2 := Lp ℝ 2 (volume : Measure Space3)

set_option maxHeartbeats 1700000

/-- Both row equations need only be supplied on signed subslabs where
the actual ADM rows agree with the twice differentiable order-four map.
The first-exit estimate closes those subslabs up to the prescribed
endpoint in either time direction. -/
theorem radial_forward_order_three_energies_of_accepted_rows
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (a d : ℝ) {b : Amp}
    (hb : SmoothEnergy (toEnergy units b)) {w : ℝ → Amp}
    (hSmooth : ∀ s ∈ Icc (-|d-a|) |d-a|, SmoothEnergy (w s))
    (hRows : let T := |d-a|
      let K := Icc (a-(T+1)) (a+(T+1))
      ∀ R > (0 : ℝ), ∀ C ≥ (0 : ℝ), ∀ F : K → Phase → RadialEnergySlot 3 → SpatialL2,
        UniformFrechetBounds 2 (ball 0 R) F →
        (∃ η > (0 : ℝ), ∀ (t : K) (Y : Amp), SmoothEnergy Y → xNorm 6 (Y - A.y t) < η →
          let p := coordinates 4 (Y - A.y t)
          p ∈ ball (0 : Phase) R ∧ PhaseFourNativeADMRows (F t p) Y (A.solve t Y) ∧
          PhaseFourNativeTensorBound C Y (A.solve t Y)) →
        ∃ L ≥ (0 : ℝ), ∀ᶠ z in 𝓝[≠] (0 : ℝ),
          let Y (s : ℝ) := A.flow a (a+s) (ray (A.y a) b z)
          let u := radialForwardDifference A a b z
          ∀ t ∈ Icc 0 T,
            (∀ s ∈ Icc (-t) t, ∀ᶠ v in 𝓝 s, ∃ h : a+v ∈ K,
              let p := coordinates 4 (u v)
              p ∈ ball (0 : Phase) R ∧
              PhaseFourNativeADMRows (F ⟨a+v,h⟩ p) (Y v) (A.solve (a+v) (Y v)) ∧
              PhaseFourNativeTensorBound C (Y v) (A.solve (a+v) (Y v))) →
            Nonempty (RadialForwardRowsOn A a t L (by decide : 3 ≤ 6) u
              (fun s => xNorm 4 (u s) ^ 4)) ∧
            Nonempty (RadialForwardRowsOn A a t L (by decide : 3 ≤ 6) (fun s => u s - z • w s)
              (fun s => xNorm 4 (u s) ^ 4))) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ z in 𝓝[≠] (0 : ℝ), ∃ E Eerr,
      let T := |d-a|
      let u := radialForwardDifference A a b z
      RadialForwardEnergyOn 3 T C u E (fun s => xNorm 4 (u s)^4) ∧
      RadialForwardEnergyOn 3 T C (fun s => u s - z • w s) Eerr (fun s => xNorm 4 (u s)^4) := by
  let T := |d-a|
  have hT : 0 ≤ T := abs_nonneg _
  have hTbig : 0 ≤ T+1 := by positivity
  obtain ⟨R,hR,r,hr,D,hD,Craw,hCraw,F,hF,hGerm,hTest⟩ := radial_forward_orderFour_acceptance A a hTbig hb
  obtain ⟨L,hL,hSupply⟩ := hRows R hR Craw hCraw F hF hGerm
  obtain ⟨C,hC,hEnergy⟩ := radial_forward_energy_on_actual_background A a T (by decide : 3 ≤ 6) hL
  obtain ⟨_,_,_,_,_,_,_,hBuffered⟩ := radial_forward_buffered_difference A a T hT hb
  refine ⟨C,hC,?_⟩
  apply radial_forward_accepted_order_three_energies A a d hb hC hD (half_pos hr)
    (radialForwardOrderFourTest A a b) (w := w)
  filter_upwards [nhdsWithin_le_nhds hTest,hSupply,nhdsWithin_le_nhds hBuffered] with z hTz hRz hBz
  obtain ⟨hCont,hStart,hRead⟩ := hTz
  let Jbig := Icc (-(T+1)) (T+1)
  have hBig : Icc (-T) T ⊆ Jbig := Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨hCont.mono hBig,hStart,fun t ht hAccepted => ?_⟩
  let u := radialForwardDifference A a b z
  let source (s : ℝ) := xNorm 4 (u s) ^ 4
  have hSub : Icc (-t) t ⊆ Icc (-T) T := Icc_subset_Icc (neg_le_neg ht.2) ht.2
  have hIn (s : ℝ) (hs : s ∈ Jbig) : a+s ∈ Icc (a-(T+1)) (a+(T+1)) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨⟨Full⟩,⟨Error⟩⟩ := hRz t ht (fun s hs => by
    have hInner : Jbig ∈ 𝓝 s := Icc_mem_nhds (by linarith [(hSub hs).1]) (by linarith [(hSub hs).2])
    have hAt := (hCont s (hBig (hSub hs))).continuousAt hInner
    have hSmall := hAt.eventually_lt continuousAt_const ((hAccepted s hs).trans_lt (half_lt_self hr))
    filter_upwards [hInner,hSmall] with v hv hv'
    obtain ⟨hp,hADM,hRaw,_,_⟩ := hRead v (hIn v hv) hv'.le
    exact ⟨hIn v hv,hp,hADM,hRaw⟩)
  have hU (s : ℝ) (hs : s ∈ Icc (-t) t) : SmoothEnergy (u s) := (hBz.2.2 s (hSub hs)).1
  have hDiff (s : ℝ) (hs : s ∈ Icc (-t) t) : SmoothEnergy (u s - z • w s) :=
    fun m => x_sub (hU s hs m) (x_smul z (hSmooth s (hSub hs) m))
  have hSource (s : ℝ) (_hs : s ∈ Icc (-t) t) : 0 ≤ source s := by
    dsimp only [source]
    positivity
  exact ⟨_,_,hEnergy t ht.2 u source hU hSource Full,
    hEnergy t ht.2 (fun s => u s - z • w s) source hDiff hSource Error,
    fun s hs => (hRead s (hIn s (hBig (hSub hs))) ((hAccepted s hs).trans (half_le_self hr.le))).2.2.2.1⟩

/-- Both row equations need only be supplied on signed subslabs where
the actual ADM rows agree with the twice differentiable order-four map.
The first-exit estimate closes those subslabs up to the prescribed
endpoint in either time direction. -/
theorem radial_forward_phase_derivative_of_accepted_order_three_rows
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (a d : ℝ) {b : Amp}
    (hb : SmoothEnergy (toEnergy units b)) {w : ℝ → Amp}
    (hInitial : w 0 =ᵐ[volume] toEnergy units b)
    (hSmooth : ∀ s ∈ Icc (-|d-a|) |d-a|, SmoothEnergy (w s))
    (hRows : let T := |d-a|
      let K := Icc (a-(T+1)) (a+(T+1))
      ∀ R > (0 : ℝ), ∀ C ≥ (0 : ℝ), ∀ F : K → Phase → RadialEnergySlot 3 → SpatialL2,
        UniformFrechetBounds 2 (ball 0 R) F →
        (∃ η > (0 : ℝ), ∀ (t : K) (Y : Amp), SmoothEnergy Y → xNorm 6 (Y - A.y t) < η →
          let p := coordinates 4 (Y - A.y t)
          p ∈ ball (0 : Phase) R ∧ PhaseFourNativeADMRows (F t p) Y (A.solve t Y) ∧
          PhaseFourNativeTensorBound C Y (A.solve t Y)) →
        ∃ L ≥ (0 : ℝ), ∀ᶠ z in 𝓝[≠] (0 : ℝ),
          let Y (s : ℝ) := A.flow a (a+s) (ray (A.y a) b z)
          let u := radialForwardDifference A a b z
          ∀ t ∈ Icc 0 T,
            (∀ s ∈ Icc (-t) t, ∀ᶠ v in 𝓝 s, ∃ h : a+v ∈ K,
              let p := coordinates 4 (u v)
              p ∈ ball (0 : Phase) R ∧
              PhaseFourNativeADMRows (F ⟨a+v,h⟩ p) (Y v) (A.solve (a+v) (Y v)) ∧
              PhaseFourNativeTensorBound C (Y v) (A.solve (a+v) (Y v))) →
            Nonempty (RadialForwardRowsOn A a t L (by decide : 3 ≤ 6) u
              (fun s => xNorm 4 (u s) ^ 4)) ∧
            Nonempty (RadialForwardRowsOn A a t L (by decide : 3 ≤ 6) (fun s => u s - z • w s)
              (fun s => xNorm 4 (u s) ^ 4))) :
    HasDerivAt (fun z => coordinates 3 (A.flow a d (ray (A.y a) b z)))
      (coordinates 3 (w (d-a))) 0 := by
  obtain ⟨C,hC,hEnergy⟩ := radial_forward_order_three_energies_of_accepted_rows A a d hb hSmooth hRows
  exact radial_forward_phase_derivative_of_order_three_energies A a d hb hInitial
    (hSmooth (d-a) (abs_le.mp le_rfl)) hC hEnergy

end QG.Scalar.Geometry.Dirichlet
