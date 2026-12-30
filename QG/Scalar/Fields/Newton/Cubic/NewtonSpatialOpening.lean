import QG.Scalar.Fields.Newton.Cubic.NewtonCenterMomentum
import QG.Scalar.Fields.Newton.Profiles.NewtonCoordinateGraph
import QG.Scalar.Fields.Newton.Cubic.NewtonSpatialNorm
import QG.Scalar.Fields.Newton.Cubic.NewtonSpatialTransport
import QG.Scalar.Fields.Newton.Cubic.NewtonTrialOpening

/-! Spatial moments on the regular opening and its actual cancelling pulse. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical QG.Spectral
open private newtonOpening_compact_center from QG.Scalar.Fields.Newton.Cubic.NewtonOpeningPower

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x}

set_option maxHeartbeats 1400000 in
/-- Every centred spatial moment has a scale-independent price on the
undisplaced energy graph. The centring is the original chart momentum. -/
theorem newton_spatial_opening (R : RadialProduct.Data pack collision F)
    (A : Shear c) (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    (D : Set Label) (hD : IsCompact D) (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ (hL : 0 < L) z, z ∈ D →
      ∀ v y, Graph ((S.fock c.hbar).energy.power n) v y →
        let U := newtonRegularFrame F A S hL (amplitude c.hbar z)
        ∃ k, Graph (x.F.charge.mult fun p => (‖p.2 - L • momentum3 z‖ : ℂ)^n)
          (R.pulse.apply (U v)) k ∧ ‖k‖ ≤ K * ‖y‖ := by
  obtain ⟨C,hC,hCoord⟩ := newton_coordinate_graph (c := c) S n
  obtain ⟨M,hM,hCtr⟩ := newtonOpening_compact_center A D hD (n+1)
  let K := (1 + C * M)^n
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨3^n * (3*K), by positivity, ?_⟩
  intro L hLarge hL z hz v y hy U
  let f := responseLargeKickCenterLabel A hL (amplitude c.hbar z)
  let u := S.displacement (L • f) v
  let P := L • momentum3 z
  obtain ⟨hf,_,hfw,_⟩ := newtonFittedCenter_amplitudes A hL (amplitude_valid c.quantum z)
    (fun m => weighted_amplitude_valid m c.quantum z)
  have hc (j : Fin 3) : ∃ b,
      Graph ((S.fock c.hbar).charge.mult fun p => ((p.2 j - P j : ℝ) : ℂ)^n)
        (S.scaling L u) b ∧ ‖b‖ ≤ K * ‖y‖ := by
    let g (t : ℝ) := ((t - P j : ℝ) : ℂ)^n
    obtain ⟨a,ha,haN⟩ := hCoord j hLarge hf hfw hy
    have hGraph := newton_spatial_scaling c S j hL (g := g) (by unfold g; fun_prop) u a
    refine ⟨S.scaling L a, hGraph ?_, ?_⟩
    · have hp : P j = L * momentum3 z j := rfl
      dsimp only [g]
      rw [hp, ← newton_center_momentum A z hL j]
      exact ha
    · rw [LinearIsometryEquiv.norm_map]
      exact haN.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hC (Real.sqrt_nonneg _)))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hCtr hL z hz).2 hC)) n) (norm_nonneg _))
  choose b hb hbN using hc
  obtain ⟨k,hk,hkN⟩ := newton_spatial_norm (S.fock c.hbar).charge P n (S.scaling L u) b hb
  rw [← hFree] at hk
  let g (p : Space3) := (‖p - P‖ : ℂ)^n
  have hg : Measurable g := by unfold g; fun_prop
  have hR := (newton_spatial_transport R hg _ _ hk).2
  have hP := (newton_spatial_transport R hg _ _ hR).1
  refine ⟨_, hP, ?_⟩
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, mul_assoc]
  refine hkN.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ ∑ _ : Fin 3, K * ‖y‖ := Finset.sum_le_sum fun j _ => hbN j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

/-- Only the first centred trial energy remains at entry. Enlarge the
fixed input order to include the spatial column on the same compact set. -/
theorem newton_trial_opening_of_energy (R : RadialProduct.Data pack collision F)
    (e : Canonical.Background x) (A : Shear c) (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    (hEnergy : ∀ (z a : Label) (K : Set ℝ), IsCompact K →
      (∀ u ∈ K, smallData x.Q.cutoff.chart.radius (z + u • a) ∧
        xNorm 6 (energyData c (z + u • a)) < e.small) →
      ∀ b > (0 : ℝ), (∀ u ∈ K, x.Q.cutoff.chart.energy (z + u • a) ∈ Icc b (e.bound * e.small)) →
      ∃ m : ℕ, ∀ η > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ u ∈ K,
        let Z := z + u • a
        let U := newtonRegularFrame F A S hL (amplitude c.hbar Z)
        ∃ d : ℝ, |d - x.Q.cutoff.chart.energy Z| ≤ η ∧
          ∀ v y, Graph ((S.jointEnergy c.hbar 1).power m) v y →
            ∃ g, Graph (R.upper.fit.flat.mult fun p => ((p.1 - L*d : ℝ) : ℂ))
              (R.pulse.apply (U v)) g ∧ ‖g‖ ≤ L^(1/64 : ℝ) * ‖y‖) :
    NewtonTrialOpening R e A S := by
  intro z a K hK hChart b hb hE
  let D := (fun u : ℝ => z + u • a) '' K
  have hD : IsCompact D := hK.image (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨C,hC,hP⟩ := newton_spatial_opening R A S hFree D hD 1
  obtain ⟨m,hApply⟩ := hEnergy z a K hK hChart b hb hE
  let n := max m 1
  have hTop := tendsto_rpow_atTop (show 0 < (1/64:ℝ) by norm_num)
  have hJ := S.joint_nonnegative c.quantum zero_le_one
  refine ⟨n, fun η hη => ?_⟩
  filter_upwards [hApply η hη, eventually_ge_atTop (1:ℝ), hTop.eventually_ge_atTop C,
    hTop.eventually_ge_atTop 2] with L hTest hLarge hCL hTwo hL u hu
  intro Z U
  obtain ⟨d,hd,hGraph⟩ := hTest hL u hu
  refine ⟨d, momentum3 Z, hd, by simpa using hη.le, ?_⟩
  intro v y hy V
  obtain ⟨w,hw,hwN⟩ := powerMono hJ (Nat.cast_le.mpr (le_max_left m 1)) hy
  obtain ⟨g,hg,hgN⟩ := hGraph v w hw
  obtain ⟨w',hw',hwN'⟩ := powerMono hJ (Nat.cast_le.mpr (le_max_right m 1)) hy
  obtain ⟨s,hs,hsN⟩ := (QG.Scalar.Integration.JointOrders.marginals c.quantum (Nat.cast_nonneg 1) hw').2
  obtain ⟨k,hk,hkN⟩ := hP hLarge hL Z (mem_image_of_mem _ hu) v s hs
  refine ⟨g,k,hg,by simpa only [pow_one] using hk, ?_⟩
  calc
    _ ≤ L^(1/64:ℝ) * ‖y‖ + L^(1/64:ℝ) * ‖y‖ :=
      add_le_add (hgN.trans (mul_le_mul_of_nonneg_left hwN (by positivity)))
        (hkN.trans (mul_le_mul hCL (hsN.trans hwN') (norm_nonneg _) (by positivity)))
    _ = 2 * L^(1/64:ℝ) * ‖y‖ := by ring
    _ ≤ L^(1/64:ℝ) * L^(1/64:ℝ) * ‖y‖ := by gcongr
    _ = _ := by rw [← Real.rpow_add hL]; norm_num

end QG.Scalar.Fields
