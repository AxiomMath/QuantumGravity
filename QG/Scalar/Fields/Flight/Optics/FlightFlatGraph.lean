import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCompletion

/-! Completion of the flat synthesis in the ordinary and energy amplitude norms. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Laboratory QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_flat_graph (c : Constants) (I : Band) {B : ℝ} (hb : 0 < B)
    {F : Profile} (hF : energyDomain false B F) :
    ∃ f : Amp, Amplitude f ∧ Amplitude (toEnergy c f) ∧ normAmp f = halfNorm F ∧
      normAmp (toEnergy c f)^2 = c.hbar/2 * (energyForm false B F).toReal ∧
      ∀ (G : ℕ → Profile) (s : ℕ → Finset ModeIndex) (hG : ∀ n, smoothList (G n) (Ioo 0 B)),
        (∀ n, Function.support (G n) ⊆ ↑(s n)) →
        Tendsto (fun n => faceEnergy (faceEnergyDomain_smooth (positive := false) hb (hG n)))
          atTop (𝓝 (faceEnergy hF)) →
        Tendsto (fun n => ampLp (stationFlatSum c I (s n) (G n))) atTop (𝓝 (ampLp f)) ∧
        Tendsto (fun n => ampLp (toEnergy c (stationFlatSum c I (s n) (G n))))
          atTop (𝓝 (ampLp (toEnergy c f))) := by
  let domain {A : Profile} (hA : smoothList A (Ioo 0 B)) :=
    faceEnergyDomain_smooth (positive := false) hb hA
  let y (A : Profile) (s : Finset ModeIndex) := stationFlatSum c I s A
  have hq : 0 < c.hbar / 2 := half_pos c.quantum
  have hDist {A D : Profile} {s t : Finset ModeIndex}
      (hA : smoothList A (Ioo 0 B)) (hs : Function.support A ⊆ ↑s)
      (hD : smoothList D (Ioo 0 B)) (ht : Function.support D ⊆ ↑t) :
      dist (ampLp (y A s)) (ampLp (y D t)) =
          dist (faceHalf (domain hA).1) (faceHalf (domain hD).1) ∧
        dist (ampLp (toEnergy c (y A s))) (ampLp (toEnergy c (y D t))) =
          Real.sqrt (c.hbar / 2) * dist (faceEnergy (domain hA)) (faceEnergy (domain hD)) := by
    have h := stationFlat_core_dist c I hb hA hs hD ht
    refine ⟨h.1.trans (faceHalf_dist (domain hA).1 (domain hD).1).symm, ?_⟩
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp
    rw [mul_pow, Real.sq_sqrt hq.le, faceEnergy_dist_sq hb]
    exact h.2
  obtain ⟨G, s, hG, hs, hE⟩ := stationFlat_core_approx hb hF
  have hH := faceHalf_of_energy_tendsto hb hF (fun n => domain (hG n)) hE
  have hCore (n : ℕ) := stationFlat_core c I hb (hG n) (hs n)
  have hy (n : ℕ) : Amplitude (y (G n) (s n)) := (hCore n).1
  have hw (n : ℕ) : Amplitude (toEnergy c (y (G n) (s n))) := (hCore n).2.1
  obtain ⟨a, ha⟩ := faceLimit_of_dist (Y := fun n => ampLp (y (G n) (s n))) hH one_pos
    (fun m n => by rw [one_mul, (hDist (hG m) (hs m) (hG n) (hs n)).1])
  obtain ⟨v, hv⟩ := faceLimit_of_dist (Y := fun n => ampLp (toEnergy c (y (G n) (s n))))
    hE (Real.sqrt_pos.mpr hq) (fun m n => (hDist (hG m) (hs m) (hG n) (hs n)).2.le)
  have hScreen : a ∈ screenSpace :=
    screen_closed.mem_of_tendsto ha (Eventually.of_forall fun n => ampLp_mem_screenSpace (hy n))
  let f := frameRep a
  have hf : Amplitude f := screen_valid ⟨a, hScreen⟩
  have haRep : ampLp f = a := screen_rep ⟨a, hScreen⟩
  have hUnweighted : Tendsto (fun n => ampLp (y (G n) (s n))) atTop (𝓝 (ampLp f)) := by
    rw [haRep]
    exact ha
  obtain ⟨hfE, hvRep⟩ := faceWeight_closed (fun k => Real.sqrt (c.hbar * ‖k‖)) hy hf hw hUnweighted hv
  change Amplitude (toEnergy c f) at hfE
  change ampLp (toEnergy c f) = v at hvRep
  refine ⟨f, hf, hfE, ?_, ?_, ?_⟩
  · rw [← ampLp_norm hf, ← faceHalf_norm hF.1]
    exact tendsto_nhds_unique_of_eventuallyEq hUnweighted.norm hH.norm
      (Eventually.of_forall fun n => by
        change ‖ampLp (y (G n) (s n))‖ = ‖faceHalf (domain (hG n)).1‖
        rw [ampLp_norm (hy n), faceHalf_norm]
        exact (hCore n).2.2.1)
  · rw [← ampLp_norm hfE, hvRep, ← faceEnergy_norm_sq hF]
    refine tendsto_nhds_unique_of_eventuallyEq (hv.norm.pow 2)
      ((hE.norm.pow 2).const_mul (c.hbar / 2)) (Eventually.of_forall fun n => ?_)
    change ‖ampLp (toEnergy c (y (G n) (s n)))‖ ^ 2 =
      c.hbar / 2 * ‖faceEnergy (domain (hG n))‖ ^ 2
    rw [ampLp_norm (hw n), faceEnergy_norm_sq]
    exact (hCore n).2.2.2
  · intro D t hD ht hDE
    have hDH := faceHalf_of_energy_tendsto hb hF (fun n => domain (hD n)) hDE
    have hTransfer {u w : ℕ → RealFrameAmbient} {z : RealFrameAmbient}
        (hwz : Tendsto w atTop (𝓝 z))
        (hNear : Tendsto (fun n => dist (u n) (w n)) atTop (𝓝 0)) :
        Tendsto u atTop (𝓝 z) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      have hBound := hNear.add (tendsto_iff_dist_tendsto_zero.mp hwz)
      rw [add_zero] at hBound
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle (u n) (w n) z) hBound
    constructor
    · apply hTransfer hUnweighted
      have hNear := hDH.dist hH
      rw [dist_self] at hNear
      exact hNear.congr (fun n => (hDist (hD n) (ht n) (hG n) (hs n)).1.symm)
    · rw [hvRep]
      apply hTransfer hv
      have hNear := (hDE.dist hE).const_mul (Real.sqrt (c.hbar / 2))
      rw [dist_self, mul_zero] at hNear
      exact hNear.congr (fun n => (hDist (hD n) (ht n) (hG n) (hs n)).2.symm)

end QG.Scalar.Fields
