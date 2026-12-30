import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierMassGradientHigh
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanUniformForcing
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField

/-! The high input for the actual mass-gradient estimate is the compatible
reached spatial rate and the omitted portion of the original entrance. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_add_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTimeBlock
open private carrierRescaledNorm_order_mono_density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanUniformForcing
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

/-- Compatibility at every Fourier cutoff identifies the original
entrance rate as the full derivative, using the same entrance witness. -/
theorem phaseModeDerivative_entrance_ae_of_cutoff_compatible
    (s : ℕ) (Q : ℝ) (a : HarmonicLp 1) (i : Axis) (z g : CylinderL2)
    (hz : ⇑z =ᵐ[phaseFrequencyMeasure] fun p => sourceDensity s a p.1 p.2)
    (hComp : ∀ n : ℕ, cylinderCut n g = cylinderCutDerivative Q n i (cylinderCut n z)) :
    ∀ l, (fun k => g (l,k)) =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s a) l := by
  have he (n : ℕ) : ∀ᵐ p ∂phaseFrequencyMeasure, p ∈ cylinderCutSet n →
      g p = auxModeMultiplier Q i p.1 p.2 * z p := by
    filter_upwards [cylinderCut_ae n g, cylinderCut_ae n z,
      cylinderCutDerivative_ae Q n i (cylinderCut n z)] with p hg hp hD hm
    rw [Set.indicator_of_mem hm] at hg hp hD
    rw [← hg, hComp n, hD, hp]
  have hfull : ⇑g =ᵐ[phaseFrequencyMeasure]
      fun p => phaseModeDerivative Q i (sourceDensity s a) p.1 p.2 := by
    filter_upwards [ae_all_iff.mpr he, hz] with p hp hzp
    obtain ⟨n,hn⟩ := exists_nat_ge (max |(p.1 : ℝ)| ‖p.2‖)
    have hmem : p ∈ cylinderCutSet n :=
      ⟨(le_max_left _ _).trans hn, by
        simpa only [mem_closedBall, dist_zero_right] using (le_max_right _ _).trans hn⟩
    exact (hp n hmem).trans (congrArg (auxModeMultiplier Q i p.1 p.2 * ·) hzp)
  exact cylinder_ae_section hfull

/-- The carrier derivative of the full reached configuration retains
the original entrance gradient outside the Fourier projection. -/
theorem phaseModeDerivative_reachedConfiguration_ae (s n : ℕ) (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (i : Axis) (j : ReducedComponent) (g : CylinderL2)
    (hg : ∀ l, (fun k => g (l,k)) =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (a j)) l)
    (hcompat : u (.inr (i.succ,j)) = cylinderCut n g + cylinderCutDerivative Q n i (u (.inl j))) :
    (fun p : PhaseFrequency => phaseModeDerivative Q i
      (sourceDensity s (configurationSources s n a u j)) p.1 p.2) =ᵐ[phaseFrequencyMeasure]
        ⇑(u (.inr (i.succ,j)) + (g - cylinderCut n g)) := by
  let z := u (.inl j)
  let D := cylinderCutDerivative Q n i z
  let v := u (.inr (i.succ,j))
  let G := cylinderCut n g
  let A := configurationSources s n a u j
  have hz (l : ℤ) : sourceDensity s A l =ᵐ[volume]
      fun k => sourceDensity s (a j) l k + cylinderCut n z (l,k) :=
    (sourceDensity_add s (a j) (cylinderCutToSource s n (Or.inl rfl) z) l).trans
      (EventuallyEq.rfl.add (cylinderCutToSource_density s n (Or.inl rfl) z l))
  have hza := cylinder_ae_of_mode (sourceDensity_measurable s A)
    (fun l => (sourceDensity_measurable s (a j) l).add
      ((Lp.stronglyMeasurable (cylinderCut n z)).measurable.comp
        (measurable_const.prodMk measurable_id))) hz
  have hga := cylinder_ae_of_mode
    (fun _ => (Lp.stronglyMeasurable g).measurable.comp (measurable_const.prodMk measurable_id))
    (phaseModeDerivative_measurable Q i (sourceDensity_measurable s (a j))) hg
  have hva : ⇑v =ᵐ[phaseFrequencyMeasure] fun p => G p + D p := by
    change v = G + D at hcompat
    rw [hcompat]
    exact Lp.coeFn_add G D
  filter_upwards [hza,hga,hva,cylinderCut_ae n z,cylinderCutDerivative_ae Q n i z,
    Lp.coeFn_sub g G,Lp.coeFn_add v (g-G)] with p hp hgp hvp hc hpD hsub hadd
  change sourceDensity s A p.1 p.2 = sourceDensity s (a j) p.1 p.2 + cylinderCut n z p at hp
  change auxModeMultiplier Q i p.1 p.2 * sourceDensity s A p.1 p.2 = (v + (g-G)) p
  rw [hp, mul_add, ← show g p = auxModeMultiplier Q i p.1 p.2 * sourceDensity s (a j) p.1 p.2 from hgp,
    hadd, Pi.add_apply, hsub, Pi.sub_apply, hvp]
  have hD : D p = auxModeMultiplier Q i p.1 p.2 * cylinderCut n z p := by
    by_cases hm : p ∈ cylinderCutSet n <;> simp [D, hpD, hc, hm]
  rw [hD]
  ring

/-- The compatible high configuration gradient uses only the high
reached rate and the original entrance at the same rescaled order. -/
theorem carrierRescaledNorm_reachedConfiguration_liftedGradient_le
    (ε : ℝ) (m s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (i : Axis) (j : ReducedComponent) (g : CylinderL2)
    (hg : ∀ l, (fun k => g (l,k)) =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (a j)) l)
    (hcompat : u (.inr (i.succ,j)) = cylinderCut n g + cylinderCutDerivative Q n i (u (.inl j))) :
    let N (v : CylinderL2) := carrierRescaledNorm ε m (fun l k => v (l,k))
    carrierRescaledNorm ε m (phaseModeDerivative Q i (sourceDensity s (configurationSources s n a u j))) ≤
      N (u (.inr (i.succ,j))) + N g := by
  intro N
  let v := u (.inr (i.succ,j))
  have he := phaseModeDerivative_reachedConfiguration_ae s n Q a u i j g hg hcompat
  calc
    _ = N (v + (g-cylinderCut n g)) :=
      eLpNorm_congr_ae (he.mono fun p hp => by
        simp only [cylinderRescaledMode, hp, v])
    _ ≤ N v + N (g-cylinderCut n g) := carrierRescaledNorm_add_le ε m _ _
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply eLpNorm_mono_ae
        (cylinderRescaledMode_measurable ε m
          (fun l => (Lp.stronglyMeasurable (g - cylinderCut n g)).measurable.comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      filter_upwards [Lp.coeFn_sub g (cylinderCut n g), cylinderCut_ae n g] with p hp hc
      change (g - cylinderCut n g) p = _ at hp
      rw [Pi.sub_apply, hc] at hp
      let w : ℂ := ((1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2)^m : ℝ)
      change ‖w * (g - cylinderCut n g) p‖ ≤ ‖w * g p‖
      by_cases hmem : p ∈ cylinderCutSet n
      · rw [hp, Set.indicator_of_mem hmem, sub_self, mul_zero, norm_zero]
        exact norm_nonneg _
      · rw [hp, Set.indicator_of_notMem hmem, sub_zero]

set_option maxHeartbeats 1500000 in
/-- Uniform high mass-gradient supply on the actual reached orbit. Its
unweighted Fourier radius follows from the rescaled Sobolev embedding.
The cutoff has no cost in the high-order input. -/
theorem exists_reached_massSource_liftedGradient_high {s m : ℕ} (hs : 1 ≤ s) (hm : 2 ≤ m)
    (M : ReducedMassTaylor) :
    ∃ δ J K : ℝ≥0∞, 0 < δ ∧ J < ∞ ∧ K < ∞ ∧
    ∀ {ε : ℝ}, 0 < ε → ∀ (n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
      (u : CylinderReducedState) (i : Axis) (g : ReducedComponent → CylinderL2)
      {H E G : ℝ≥0∞},
      let A := configurationSources s n a u
      let N (v : CylinderL2) := carrierRescaledNorm ε m (fun l k => v (l,k))
      let U := H + (E + G)
      M.Fits s A →
      U < ∞ → J * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * U ≤ δ →
      (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) → u.FourierReal →
      (∀ t x, (fun j => (evalMode Q (sourceDensity s (A j)) t x).re) ∈
        eball (0 : ReducedComponent → ℝ) M.radius) →
      (∀ j l, (fun k => g j (l,k)) =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (a j)) l) →
      (∀ j, u (.inr (i.succ,j)) = cylinderCut n (g j) + cylinderCutDerivative Q n i (u (.inl j))) →
      (∀ j, carrierRescaledNorm ε m (sourceDensity s (A j)) ≤ H) →
      (∀ j, N (u (.inr (i.succ,j))) ≤ E) →
      (∀ j, N (g j) ≤ G) →
      ∃ d : CylinderL1, ⇑d =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i
          (cylinderMassSource M s A) ∧
        ModeConjugateSymmetric (fun l k => d (l,k)) ∧
        carrierRescaledNorm ε m (fun l k => d (l,k)) ≤ K * U := by
  obtain ⟨δ,K,hδ,hK,hMass⟩ := exists_carrierMassSource_liftedGradient_high hs M m
  obtain ⟨J,hJ,hL⟩ := exists_cylinderRescaledL1_bound
  refine ⟨δ,J,K,hδ,hJ,hK,?_⟩
  intro ε hε n Q a u i g H E G A N U hFit hU hSmall ha hu hBall hg hCompat hH hE hG
  let h := J * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * U
  let f (j : ReducedComponent) := sourceDensity s (A j)
  let D (j : ReducedComponent) := phaseModeDerivative Q i (f j)
  have hf (j : ReducedComponent) := sourceDensity_measurable s (A j)
  have hHigh (j : ReducedComponent) :
      carrierRescaledNorm ε m (f j) ≤ U ∧ carrierRescaledNorm ε m (D j) ≤ U := by
    refine ⟨(hH j).trans le_self_add,?_⟩
    exact (carrierRescaledNorm_reachedConfiguration_liftedGradient_le ε m s n Q a u i j (g j)
      (hg j) (hCompat j)).trans ((add_le_add (hE j) (hG j)).trans le_add_self)
  have hLow {b : ModeDensity} (hB : ∀ l, Measurable (b l))
      (hBH : carrierRescaledNorm ε m b ≤ U) : modeSourceNorm 0 1 b ≤ h :=
    (hL hε hB).trans (mul_le_mul' le_rfl
      ((carrierRescaledNorm_order_mono_density ε hm hB).trans hBH))
  exact hMass ε Q i A hFit hSmall hU
    (fun t x => ⟨_, hBall t x, fun j => evalMode_eq_ofReal_re
      (modeConjugateSymmetric_configurationSources s n a ha u hu j) t x⟩)
    (fun j => ⟨hLow (hf j) (hHigh j).1,
      hLow (phaseModeDerivative_measurable Q i (hf j)) (hHigh j).2⟩)
    hHigh


/-- A single high budget supplies every lifted mass derivative on the
cutoff flow. The entrance retains its full Fourier density. No
smallness, radius or high norm here changes with the cutoff. -/
theorem exists_reached_massSource_all_liftedGradients_high
    {s m r : ℕ} (hs : 1 ≤ s) (hm : 2 ≤ m) (hmr : 2*m ≤ r)
    (M : ReducedMassTaylor) :
    ∃ δ J K : ℝ≥0∞, 0 < δ ∧ J < ∞ ∧ K < ∞ ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ (n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
        (u : CylinderReducedState) (g : Axis → ReducedComponent → CylinderL2)
        (V : Axis → ReducedComponent → ModeDensity) {H₀ H₁ E G : ℝ≥0∞},
      let A := configurationSources s n a u
      let N (v : CylinderL2) := carrierRescaledNorm ε m (fun l k => v (l,k))
      let U := (H₀ + H₁) + (E + G)
      M.Fits s A →
      U < ∞ → J * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * U ≤ δ →
      (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) → u.FourierReal →
      (∀ t x, (fun j => (evalMode Q (sourceDensity s (A j)) t x).re) ∈
        eball (0 : ReducedComponent → ℝ) M.radius) →
      (∀ i j l, (fun k => g i j (l,k)) =ᵐ[volume]
        phaseModeDerivative Q i (sourceDensity s (a j)) l) →
      (∀ i j, u (.inr (i.succ,j)) =
        cylinderCut n (g i j) + cylinderCutDerivative Q n i (u (.inl j))) →
      (∀ j, carrierRescaledNorm ε m (sourceDensity s (a j)) ≤ H₀) →
      (∀ j, N (u (.inl j)) ≤ H₁) →
      (∀ i : Axis, ∀ j, N (u (.inr (i.succ,j))) ≤ E) →
      (∀ i j l, Measurable (V i j l)) →
      (∀ i j, ⇑(g i j) =ᵐ[phaseFrequencyMeasure] fun p => V i j p.1 p.2) →
      (∀ i j, modeSourceNorm r 2 (V i j) ≤ G) →
      ∃ d : Axis → CylinderL1,
        (∀ i, ⇑(d i) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i
          (cylinderMassSource M s A)) ∧
        (∀ i, ModeConjugateSymmetric (fun l k => d i (l,k))) ∧
        (∀ i, carrierRescaledNorm ε m (fun l k => d i (l,k)) ≤ K * U) := by
  obtain ⟨δ,J,K,hδ,hJ,hK,hMass⟩ := exists_reached_massSource_liftedGradient_high hs hm M
  refine ⟨δ,J,K,hδ,hJ,hK,?_⟩
  intro ε hε hε₁ n Q a u g V H₀ H₁ E G A N U hFit hU hSmall ha hu hBall hg hComp
    hH₀ hH₁ hE hV hgV hG
  have hSource (j : ReducedComponent) :
      carrierRescaledNorm ε m (sourceDensity s (A j)) ≤ H₀ + H₁ :=
    (carrierRescaledNorm_configurationSources_le s n a u ε m j).trans
      (add_le_add (hH₀ j) (hH₁ j))
  have hEntry (i : Axis) (j : ReducedComponent) : N (g i j) ≤ G :=
    (carrierRescaledNorm_entranceMode_le hε hε₁ hmr (g i j) (hV i j) (hgV i j)).trans (hG i j)
  choose d hd hReality hHigh using fun i =>
    hMass hε n Q a u i (g i) hFit hU hSmall ha hu hBall (hg i) (hComp i)
      hSource (hE i) (hEntry i)
  exact ⟨d, hd, hReality, hHigh⟩

end QG.Scalar.Geometry.AuxiliaryPrice
