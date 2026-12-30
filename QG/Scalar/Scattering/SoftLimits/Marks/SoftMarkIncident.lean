import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkImage
import QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport
import QG.Scalar.Scattering.SoftLimits.Packets.SoftContraction

/-! Support, boundedness, and continuity of the Cartesian incident amplitudes. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

open private fastFive_mem_of_smooth_ne_zero from QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport
open private jac_floor from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkImage
open private softPacket_value_close from QG.Scalar.Scattering.SoftLimits.Packets.SoftContraction

variable {c : Constants} {P Q : Set (Shell 2)} {F : Set (Sector 2)}

theorem softMark_incident_mem (hP : IsCompact P) (hF : SmoothPackets c F P) {u : Sector 2}
    (hu : u ∈ F) {q : Shell 2} {σ : Equiv.Perm (Fin 2)} {i : Spins 2}
    (hn : cartesian c u (q ∘ σ) i ≠ 0) : q ∈ softMarkPairCut c P := by
  change c.hbar • q ∈ permutedShellSet P
  refine ⟨σ, ?_⟩
  change c.hbar • (q ∘ σ) ∈ P
  apply fastFive_mem_of_smooth_ne_zero hP.isClosed hF hu (i := i)
  intro hz
  exact hn (by rw [cartesian, hz, zero_div])

theorem softMark_incident_bound (hard : Hard P Q) (hF : SmoothPackets c F P) :
    ∃ C ≥ (0:ℝ), ∀ u ∈ F, ∀ q i, ‖cartesian c u q i‖ ≤ C := by
  obtain ⟨δ, hδ, hleg, _, _⟩ := hard.2.2
  obtain ⟨M, hM⟩ := hF.2 0
  let L := Real.sqrt ((2 * Real.pi)^3 * 2 * δ / c.hbar^3)^2
  have hL : 0 < L := by unfold L; positivity [Real.pi_pos, c.quantum]
  let C := max 0 M / L
  have hC : 0 ≤ C := div_nonneg (le_max_left _ _) hL.le
  refine ⟨C, hC, fun u hu q i => ?_⟩
  by_cases hq : c.hbar • q ∈ P
  · have hj : L ≤ jac c (c.hbar • q) := jac_floor c (hleg _ hq).1
    have hU : ‖u (c.hbar • q) i‖ ≤ M := by
      simpa only [norm_iteratedFDeriv_zero] using hM u hu i (c.hbar • q)
    rw [cartesian, norm_div, Complex.norm_real, Real.norm_of_nonneg (hL.le.trans hj)]
    exact div_le_div₀ (le_max_left _ _) (hU.trans (le_max_right _ _)) hL hj
  · have hz : u (c.hbar • q) i = 0 := by
      by_contra hn
      exact hq (fastFive_mem_of_smooth_ne_zero hard.1.isClosed hF hu hn)
    simpa only [cartesian, hz, zero_div, norm_zero] using hC

theorem softMark_incident_measurable (hF : SmoothPackets c F P) {u : Sector 2}
    (hu : u ∈ F) (i : Spins 2) : Measurable (fun q => cartesian c u q i) := by
  have hS : Continuous (fun q : Shell 2 => c.hbar • q) := continuous_const_smul _
  have hU : Continuous (fun q => u q i) := ((hF.1 u hu).2.2 i 0).continuous
  have hj : Continuous (fun q : Shell 2 => (jac c q : ℂ)) := by unfold jac; fun_prop
  exact (hU.comp hS).measurable.div (hj.comp hS).measurable

theorem softMark_incident_close {ι : Type*} {d : Filter ι} {u : ι → Sector 2}
    {p q : ι → Shell 2} {v : Shell 2} (hF : SmoothPackets c F P) (hu : ∀ᶠ n in d, u n ∈ F)
    (hp : Tendsto p d (𝓝 v)) (hq : Tendsto q d (𝓝 v)) (hv : ∀ i, v i ≠ 0) (i : Spins 2) :
    Tendsto (fun n => cartesian c (u n) (q n) i - cartesian c (u n) (p n) i)
      d (𝓝 0) := by
  let S (x : Shell 2) := c.hbar • x
  let J (x : Shell 2) : ℂ := (jac c (S x) : ℂ)⁻¹
  have hS : Continuous S := continuous_const_smul _
  have hj : Continuous (fun x : Shell 2 => (jac c (S x) : ℂ)) := by
    unfold jac S
    fun_prop
  have hjv : 0 < jac c (S v) := by
    unfold jac
    refine Finset.prod_pos fun j _ => Real.sqrt_pos.2 ?_
    have hleg : 0 < ‖S v j‖ := norm_pos_iff.mpr (smul_ne_zero c.quantum.ne' (hv j))
    positivity [Real.pi_pos, c.quantum]
  have hJ : ContinuousAt J v := hj.continuousAt.inv₀ (Complex.ofReal_ne_zero.mpr hjv.ne')
  have hpJ := hJ.tendsto.comp hp
  have hqJ := hJ.tendsto.comp hq
  have hU := softPacket_value_close hF hu (hS.continuousAt.tendsto.comp hp)
    (hS.continuousAt.tendsto.comp hq) i
  have hFirst : Tendsto (fun n => (u n (S (q n)) i - u n (S (p n)) i) * J (q n)) d (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using hU.mul hqJ
  have hDiff : Tendsto (fun n => J (q n) - J (p n)) d (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using hqJ.sub hpJ
  have hSecond : Tendsto (fun n => (J (q n) - J (p n)) * u n (S (p n)) i) d (𝓝 0) :=
    hDiff.zero_mul_isBoundedUnder_le (softPacket_value_bounded hF hu (fun n => S (p n)) i)
  have hsum := hFirst.add hSecond
  rw [zero_add] at hsum
  refine hsum.congr fun n => ?_
  simp only [cartesian, J, S, div_eq_mul_inv]
  ring

end QG.Scalar.Scattering
