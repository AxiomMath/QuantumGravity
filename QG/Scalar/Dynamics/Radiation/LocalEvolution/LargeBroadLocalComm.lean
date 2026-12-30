import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyColour
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutFloors

/-! The relative form estimate for the local Stone generator. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting
open Canonical.RadialDelay (Windows)
open private splitting_stagePrice_bound from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private theorem broad_local_cut_scale (c : Constants) {l q d : ℝ}
    (hl : 0 < l) (hq : 0 ≤ q) (hd : 0 < d) (v : completedHilbert.E) :
    (completedSectors.fock (l*c.hbar)).energy.bounded (wickVertexDyadic_homogeneousCut q d) v =
      ((l^q : ℝ) : ℂ) • (completedSectors.fock c.hbar).energy.bounded
        (wickVertexDyadic_homogeneousCut q (d/l^q)) v := by
  have ha : 0 < l^q := Real.rpow_pos_of_pos hl _
  have hf : IsBoundedBorel (wickVertexDyadic_homogeneousCut q (d/l^q)) := by
    simpa only [max_eq_right (div_nonneg hd.le ha.le)] using
      wickVertexDyadic_homogeneousCut_borel hq (d/l^q)
  have hg : IsBoundedBorel (wickVertexDyadic_homogeneousCut q d) := by
    simpa only [max_eq_right hd.le] using wickVertexDyadic_homogeneousCut_borel hq d
  have hScale (e : ℝ) : wickVertexDyadic_homogeneousCut q d (l*e) =
      ((l^q : ℝ) : ℂ) • wickVertexDyadic_homogeneousCut q (d/l^q) e := by
    have hCancel : l^q * (d/l^q) = d := by field_simp
    simp only [wickVertexDyadic_homogeneousCut, abs_mul, abs_of_pos hl,
      Real.mul_rpow hl.le (abs_nonneg e), smul_eq_mul, ← Complex.ofReal_mul,
      mul_min_of_nonneg _ _ ha.le, hCancel]
  apply graphUnique (graphBounded _ hg v)
  apply (completedSectors.energy_graph hg.1 _ _).mpr
  intro n
  have hGraph := graphSmul hf.1 (graphBounded (completedSectors.fock c.hbar).energy hf v)
    ((l^q : ℝ) : ℂ)
  filter_upwards [(completedSectors.energy_graph (hf.1.const_smul _) _ _).mp hGraph n] with k hk
  have hFreq : (freeTotal (l*c.hbar) k).1 = l * (freeTotal c.hbar k).1 := by
    simp only [freeTotal_time, Finset.mul_sum, mul_assoc]
  rw [hk, hFreq, hScale, Pi.smul_apply]

/-- A single relative imaginary form bound controls each clipped
homogeneous energy weight through order `p`, uniformly in its positive dilation and cap. -/
theorem broad_local_comm {c : Constants} {N j₀ : ℕ} {η : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (b : Bool) (p : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {l : ℝ}, 0 < l → ∀ {v z : completedHilbert.E} {n : ℕ},
      finiteCount (base c) n v → Graph (F b).generator.operator v z →
      ∀ q : ℝ, 0 ≤ q → q ≤ (p : ℝ) → ∀ d : ℝ, 0 < d →
      let E := (completedSectors.fock (l*c.hbar)).energy
      let G := E.bounded (wickVertexDyadic_homogeneousCut q d)
      |(⟪G v, G z⟫_ℂ).im| ≤ K * ‖G v‖^2 := by
  obtain ⟨_, _, U, hU, hRow⟩ := hF
  obtain ⟨_, _, hPrefix⟩ := QG.Scalar.Laboratory.newton_local_prefix Z U hU
  let i : Fin 2 := if b then 1 else 0
  let w := Z.window
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le w.square
  obtain ⟨J, hJ, hComm⟩ := wickVertexDyadic_energyRelative_prefix cube c (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 hC₁ hC₂ p
  obtain ⟨B, hB, hPrice⟩ := splitting_stagePrice_bound (123+p)
  let r (n : ℕ) := (2 : ℝ)^(w.d+n)
  let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
  have hℓ (n : ℕ) : 1 ≤ ℓ n := (idealColourCut_stage w n).1
  have hStage (n : ℕ) : ℓ n^(123+p) * Real.sqrt ((w.cap n : ℝ)+1) / r n ≤ B := by
    have hr : 2 ≤ r n := by
      have hStart : 25 ≤ w.d := Z.start
      simpa only [r, pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by omega : 1 ≤ w.d+n)
    have hc := Nat.cast_le (α := ℝ).mpr (Z.scheduled.cap_bound n)
    push_cast at hc
    have hcap : (w.cap n : ℝ) ≤ 2*r n^2*(w.J n)^(-1/8 : ℝ) := by
      refine hc.trans ?_
      have hArg : 0 ≤ ((2 : ℝ)^(w.d+n))^2 * (w.J n)^(-1/8 : ℝ) :=
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [(w.stage n).1]) _)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le hArg) (by norm_num)
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left
      (wickVertexDyadic_capStageBound hr (w.stage n).1 (w.stage n).2 hcap)
      (pow_nonneg (zero_le_one.trans (hℓ n)) _)).trans (hPrice _ (w.stage n).1)
  refine ⟨J*B, mul_nonneg hJ hB.le, ?_⟩
  intro l hl v z n hv hz q hq hp d hd E G
  let A (k : ℕ) := QG.Scalar.Laboratory.newtonLocalPrefix w U i k (k+1)
  let R := (completedSectors.fock c.hbar).energy.bounded
    (wickVertexDyadic_homogeneousCut q (d/l^q))
  have hScale (u : completedHilbert.E) : G u = ((l^q : ℝ) : ℂ) • R u :=
    broad_local_cut_scale c hl hq hd u
  have hLim : Tendsto (fun k => A k v) atTop (𝓝 z) := by
    rw [← graphUnique ((F b).step n v hv).1 hz]
    exact hRow b n v hv
  have hFormLim : Tendsto (fun k => |(⟪G v, G (A k v)⟫_ℂ).im|)
      atTop (𝓝 |(⟪G v, G z⟫_ℂ).im|) :=
    (continuous_abs.tendsto _).comp ((Complex.continuous_im.tendsto _).comp
      (tendsto_const_nhds.inner ((G.continuous.tendsto z).comp hLim)))
  apply le_of_tendsto' hFormLim
  intro k
  have hReal : (⟪G v, A k (G v)⟫_ℂ).im = 0 :=
    (hPrefix i k (k+1)).1.isSymmetric.im_inner_self_apply (G v)
  have hCut : ‖R (A k v) - A k (R v)‖ ≤ (J*B) * ‖R v‖ :=
    hComm completedSectors w.d ℓ (wickVertexDyadic_colourBlockPrefix w.d i k)
      w.I w.cap w.F (D := (2*w.C₁+1)*(((k+1 : ℕ) : ℝ)+1)) (by positivity [hC₁]) hB.le
      (fun n _ => hℓ n) (fun n _ => w.meets n) w.bounded (fun n _ => hStage n)
      (U i (k+1)) (hU i (k+1)) hq hp (div_pos hd (Real.rpow_pos_of_pos hl _)) v
  have hCutScaled : ‖G (A k v) - A k (G v)‖ ≤ (J*B) * ‖G v‖ := by
    rw [hScale (A k v), hScale v, map_smul, ← smul_sub, norm_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_left hCut (norm_nonneg _)).trans_eq (by ring)
  calc
    _ = |(⟪G v, G (A k v) - A k (G v)⟫_ℂ).im| := by
      rw [inner_sub_right, Complex.sub_im, hReal, sub_zero]
    _ ≤ ‖⟪G v, G (A k v) - A k (G v)⟫_ℂ‖ := Complex.abs_im_le_norm _
    _ ≤ ‖G v‖ * ‖G (A k v) - A k (G v)‖ := norm_inner_le_norm _ _
    _ ≤ ‖G v‖ * ((J*B) * ‖G v‖) := mul_le_mul_of_nonneg_left hCutScaled (norm_nonneg _)
    _ = (J*B) * ‖G v‖^2 := by ring

end QG.Scalar.Dynamics.Radiation
