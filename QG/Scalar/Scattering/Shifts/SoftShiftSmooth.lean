import QG.Scalar.Scattering.Shifts.SoftShiftBound
import QG.Scalar.Scattering.SoftLimits.Packets.SoftAlignment
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandData
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandNorm

/-! The divided marked shift in the Cartesian norm on the observation band. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {U V A : Set (Shell 2)} {F : Set (Sector 2)} {B D r R : ℝ}

/-- Uniform in the entire signed time axis. Only the two hard legs of the
observation need lie in the specified hard band. The incident support is free. -/
theorem hardShift_soft_smooth (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hD : 0 < D)
    (hUV : Hard U V) (hr : 0 < r) (hF : SmoothPackets c F A) {ε : ℝ} (hε : 0 < ε) :
    let P := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ t : ℝ, ∀ u ∈ F,
      normSector (cartesian c (P.indicator
        (softShiftImage c B D a t u - softShiftProfile c a t u))) < ε := by
  intro P
  obtain ⟨hP,⟨δ,hδ,hleg⟩,hcone,⟨C,hC,henergy⟩⟩ := softBand_data (R := R) hUV hr
  by_contra hbad
  obtain ⟨a,ha,hw⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  push Not at hw
  choose t u hu hlarge using hw
  let w (n : ℕ) := softShiftImage c B D (a n) (t n) (u n) -
    softShiftProfile c (a n) (t n) (u n)
  have hU := Eventually.of_forall (f := atTop) hu
  obtain ⟨M,hM,hbound⟩ := hardShift_soft_bound hB hsmall hD ha hF hU t hP hδ hC
    (fun k hk => hleg k hk 2) (fun k hk => (hcone k hk).1) henergy
  have hmeas (n : ℕ) (j : Spins 3) : Measurable (fun k => w n k j) := by
    have hm := softShift_measurable c B D (a n) (t n) (u := u n)
      (fun i => ((hF.1 _ (hu n)).2.2 i 0).continuous.measurable) j
    exact hm.1.sub hm.2
  have hdom : ∀ᶠ n in atTop, ∀ k ∈ P, ∀ i, ‖w n k i‖ ≤ M + M := by
    filter_upwards [hbound] with n hn k hk i
    exact (norm_sub_le _ _).trans (add_le_add (hn k hk i).1 (hn k hk i).2)
  have hz := (softBand_norm c hP hδ hleg (Eventually.of_forall hmeas)
    (add_nonneg hM hM) hdom).2
  have hlim : ∀ᵐ k ∂(volume.restrict P), ∀ i, Tendsto (fun n => w n k i) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem hP.measurableSet,ae_restrict_of_ae softShift_ae_alignment]
      with k hk hgap i
    exact hardShift_soft_pointwise hB hsmall hD ha hF hU t k
      (hcone k hk).1 (hcone k hk).2 hgap i
  obtain ⟨n,hn⟩ := ((hz hlim).eventually_lt_const hε).exists
  exact (hlarge n).not_gt hn

end QG.Scalar.Scattering
