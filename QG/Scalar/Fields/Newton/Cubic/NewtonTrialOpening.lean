import QG.Scalar.Fields.Newton.Cubic.NewtonEntry
import QG.Scalar.Fields.Newton.Cubic.NewtonParticleEntry
import QG.Scalar.Fields.Newton.Cubic.NewtonRadialTrial

/-! The first trial moments imply both physical opening estimates. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical QG.Spectral

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x}

/-- The ordinary displaced coordinates just before the radial pulse,
including the regular identification of the actual field. -/
def newtonRegularFrame (F : Factors x) (A : Shear c) (S : Sectors x.H)
    {L : ℝ} (hL : 0 < L) (u : Amp) : Unitary x.H x.H :=
  (S.displacement (L • responseLargeKickCenterLabel A hL u)).trans
    ((S.scaling L).trans F.regular)

/-- The first centred trial and momentum columns in Volume II, Physical spectral
replacement. Only these two applied norms enter the Newton opening. The two finite-scale
centres precede the incident vectors. -/
def NewtonTrialOpening (R : RadialProduct.Data pack collision F)
    (e : Canonical.Background x) (A : Shear c) (S : Sectors x.H) : Prop :=
  ∀ (z a : Label) (K : Set ℝ), IsCompact K →
    (∀ u ∈ K, smallData x.Q.cutoff.chart.radius (z + u • a) ∧
      xNorm 6 (energyData c (z + u • a)) < e.small) →
    ∀ b > (0 : ℝ), (∀ u ∈ K, x.Q.cutoff.chart.energy (z + u • a) ∈ Icc b (e.bound * e.small)) →
    ∃ m : ℕ, ∀ η > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ u ∈ K,
      let Z := z + u • a
      let U := newtonRegularFrame F A S hL (amplitude c.hbar Z)
      ∃ (d : ℝ) (P : Space3), |d - x.Q.cutoff.chart.energy Z| ≤ η ∧
        ‖P - momentum3 Z‖ ≤ η ∧
        ∀ v y, Graph ((S.jointEnergy c.hbar 1).power m) v y →
          let V := R.pulse.apply (U v)
          ∃ g k, Graph (R.upper.fit.flat.mult fun p => ((p.1 - L*d : ℝ) : ℂ)) V g ∧
            Graph (x.F.charge.mult fun p => ((‖p.2 - L • P‖ : ℝ) : ℂ)) V k ∧
            ‖g‖ + ‖k‖ ≤ L^(1/32 : ℝ) * ‖y‖

private theorem newton_entry_price {C L N M : ℝ} (hL : 0 < L) (hC : C ≤ L^(1/16:ℝ))
    (hLarge : 2 ≤ L^(1/16:ℝ)) (hN : 0 ≤ N) (hM : 0 ≤ M) (hNM : N ≤ M)
    {r : ℝ} (hr : r ≤ L^(1/32:ℝ) * M) :
    C * N + L^(1/32:ℝ) * r ≤ L^(1/8:ℝ) * M := by
  have h₁ : L^(1/32:ℝ) * L^(1/32:ℝ) = L^(1/16:ℝ) := by
    rw [← Real.rpow_add hL]
    norm_num
  have h₂ : L^(1/16:ℝ) * L^(1/16:ℝ) = L^(1/8:ℝ) := by
    rw [← Real.rpow_add hL]
    norm_num
  calc
    _ ≤ L^(1/16:ℝ) * M + L^(1/32:ℝ) * (L^(1/32:ℝ) * M) := by
      exact add_le_add (mul_le_mul hC hNM hN (by positivity))
        (mul_le_mul_of_nonneg_left hr (by positivity))
    _ = 2 * L^(1/16:ℝ) * M := by rw [← mul_assoc _ _ M, h₁, two_mul, add_mul]
    _ ≤ L^(1/16:ℝ) * L^(1/16:ℝ) * M := by gcongr
    _ = _ := by rw [h₂]

set_option maxHeartbeats 900000 in
/-- No angular gap is needed for the opening. Lipschitz continuity of
the maximum suffices, including at the edge of the cone. -/
theorem NewtonTrialOpening.prepared {R : RadialProduct.Data pack collision F}
    {e : Canonical.Background x} {A : Shear c} {S : Sectors x.H}
    (h : NewtonTrialOpening R e A S) (hF : Assigned x F)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) :
    NewtonPreparedEntry F e A S B := by
  intro z a K hK hChart b hb hE
  let D := (fun u : ℝ => z + u • a) '' K
  have hD : IsCompact D := hK.image (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨m,hm⟩ := h z a K hK hChart b hb hE
  obtain ⟨C,_,hRadial⟩ := newton_radial_entry R
  have hTop := tendsto_rpow_atTop (by norm_num : 0 < (1/16:ℝ))
  refine ⟨m, fun η hη => ?_⟩
  filter_upwards [hm η hη, eventually_gt_atTop (0:ℝ), hTop.eventually_ge_atTop C,
    hTop.eventually_ge_atTop 2, newton_initial_residual_graph A S B D hD m (1/32) (by norm_num)]
    with L hApplied hL hC hLarge hQ u hu
  let Z := z + u • a
  let U := newtonRegularFrame F A S hL (amplitude c.hbar Z)
  let Q := (responseLargeKickQuadratic A hL (amplitude c.hbar Z)).action S B (-1/c.hbar)
  obtain ⟨d,P,hd,hP,hGraphs⟩ := hApplied hL u hu
  have hCone : ‖momentum3 Z‖ ≤ x.Q.cutoff.chart.energy Z :=
    (x.Q.cutoff.chart.positive Z (hChart u hu).1).1
  have hScalar := (abs_max_sub_max_le_max d ‖P‖ (x.Q.cutoff.chart.energy Z)
    ‖momentum3 Z‖).trans (max_le hd ((abs_norm_sub_norm_le _ _).trans hP))
  rw [max_eq_left hCone] at hScalar
  refine ⟨max d ‖P‖, hScalar, fun v y hy => ?_⟩
  obtain ⟨ζ,hζ,hFrame⟩ := newton_particle_entry_frame F A S B Z hL
  obtain ⟨w,hw,hwN⟩ := hQ hL Z (mem_image_of_mem _ hu) v y hy
  obtain ⟨g,k,hg,hk,hgk⟩ := hGraphs (Q v) w hw
  obtain ⟨j,hj,hjN⟩ := hRadial (L*d) (L • P) (U (Q v)) g k hg hk
  have hScale : max (L*d) ‖L • P‖ = L * max d ‖P‖ := by
    rw [norm_smul, Real.norm_of_nonneg hL.le, mul_max_of_nonneg _ _ hL.le]
  rw [hScale, U.norm_map, Q.norm_map] at hjN
  have hf : F.radial (newtonParticleEntry F A S B L Z v) = ζ • F.radial (U (Q v)) := by
    rw [hFrame, map_smul]
    rfl
  have hj' : Graph x.F.energy.operator (F.radial (newtonParticleEntry F A S B L Z v)) (ζ • j) := by
    rw [hf]
    exact graphMem.mpr (x.F.energy.operator.graph.smul_mem ζ (graphMem.mp hj))
  obtain ⟨r,hr,hrN⟩ := newton_prepared_of_radial hF A S B hx hL Z v _ (max d ‖P‖) hj'
  refine ⟨r, hr, ?_⟩
  rw [hrN, hf, smul_comm _ ζ, ← smul_sub, norm_smul, hζ, one_mul]
  have hv := powerExpansive (S.joint_nonnegative c.quantum zero_le_one) (Nat.cast_nonneg m) hy
  exact hjN.trans ((add_le_add le_rfl hgk).trans
    (newton_entry_price hL hC hLarge (norm_nonneg _) (norm_nonneg _) hv hwN))

end QG.Scalar.Fields
