import QG.Scalar.Fields.Occupation.TripleSymmetry
import QG.Scalar.Scattering.SoftLimits.Packets.CollisionReachability
import QG.Scalar.Scattering.PhaseSpace.Invariance
import QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
import QG.Scalar.Scattering.Collision.Occupation.Relabel
import QG.Scalar.Scattering.Trees.Vertices.SoftTreeMeasurement
import QG.Scalar.Scattering.Collision.Angular.SubleadingExitKernel

/-! The cut outgoing hard tree section is an ordered physical packet. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel

open private screen_finsetSum from QG.Scalar.Fields.Occupation.TripleSymmetry
open private permutedShellSet_perm_mem from QG.Scalar.Scattering.SoftLimits.Packets.CollisionReachability
open private spinScreened_integral from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
open private treeEntry_out_screen from QG.Scalar.Scattering.Collision.Angular.SubleadingExitKernel

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem softTreeKernel_screen (c : Constants) (u : Sector 2) (q : Shell 2)
    (hq : ∀ l, q l ≠ 0) (n : Angle) :
    SpinScreened q (fun j => softTreeKernel c u q j n) := by
  intro l j
  let p := boostedRestPair (total q) n
  let f (i : Spins 2) (z : Component) :=
    treeEntry c p q i (Function.update j l z) / 2 * symmetrize u p i
  have hSum : Screen (q l) (∑ i : Spins 2, f i) := by
    refine screen_finsetSum _ _ fun i _ => ?_
    have hScreen := Boson.screen_smul (symmetrize u p i / 2)
      (treeEntry_out_screen c p q i j l (hq l))
    convert hScreen using 1
    funext z
    simp only [f, Pi.smul_apply, smul_eq_mul]
    ring
  change Screen (q l) (fun z => ∑ i : Spins 2, f i z)
  have hEval : (∑ i : Spins 2, f i) = fun z => ∑ i : Spins 2, f i z :=
    funext fun z => Finset.sum_apply z _ _
  rw [← hEval]
  exact hSum

/-- The hard outgoing section cut to the compact target is screened and
square integrable for shell volume, with zero values outside the target. -/
theorem softHard_output_supported {c : Constants} {U V : Set (Shell 2)}
    {F : Set (Sector 2)} (hUV : Hard U V) (hF : SmoothPackets c F U)
    {u : Sector 2} (hu : u ∈ F) :
    supported V (V.indicator (softHardSection c u)) := by
  have hV : MeasurableSet V := hUV.2.1.measurableSet
  let : IsFiniteMeasure ((volume : Measure (Shell 2)).restrict V) :=
    isFiniteMeasure_restrict.mpr hUV.2.1.measure_lt_top.ne
  obtain ⟨C, _, hBound⟩ := softTreeKernel_bound hUV hF
  have huM (i : Spins 2) : Measurable (fun p : Shell 2 => u p i) :=
    ((hF.1 u hu).2.2 i 0).continuous.measurable
  have hKernel (j : Spins 2) :
      Measurable (fun z : Shell 2 × Angle => softTreeKernel c u z.1 j z.2) :=
    softTreeKernel_measurable c huM j
  have hSection (j : Spins 2) : Measurable (fun q : Shell 2 => softHardSection c u q j) :=
    (hKernel j).stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨⟨?_, ?_⟩, ae_of_all _ fun q hq => indicator_of_notMem hq _⟩
  · intro j
    have hIndicator :
        (fun q => (V.indicator (softHardSection c u) q) j) =
          V.indicator (fun q => softHardSection c u q j) := by
      funext q
      by_cases hq : q ∈ V <;> simp [hq]
    rw [hIndicator, memLp_indicator_iff_restrict hV.nullMeasurableSet]
    refine MemLp.of_bound (hSection j).aestronglyMeasurable (C * phaseTwo.real univ) ?_
    filter_upwards [ae_restrict_mem hV] with q hq
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun n => hBound u hu q hq j n)
  · refine ae_of_all _ fun q => ?_
    by_cases hq : q ∈ V
    · rw [indicator_of_mem hq]
      intro i l
      obtain ⟨δ, hδ, _, hLegs, _⟩ := hUV.2.2
      have hNe (l : Fin 2) : q l ≠ 0 :=
        norm_pos_iff.mp (hδ.trans_le ((hLegs q hq).1 l))
      have hScreen : ∀ᵐ n ∂phaseTwo, SpinScreened q (fun j => softTreeKernel c u q j n) :=
        ae_of_all _ (softTreeKernel_screen c u q hNe)
      have hIntegrable (j : Spins 2) : Integrable (fun n => softTreeKernel c u q j n) phaseTwo := by
        have hPair : Measurable (fun n : Angle => (q, n)) := measurable_const.prodMk measurable_id
        have hMeas := (hKernel j).comp hPair
        exact (integrable_const C).mono' hMeas.aestronglyMeasurable
          (ae_of_all _ fun n => hBound u hu q hq j n)
      exact spinScreened_integral hScreen hIntegrable l i
    · rw [indicator_of_notMem hq]
      exact fun _ l => Boson.screen_zero (q l)

private theorem softHardSection_perm (c : Constants) (u : Sector 2)
    (q : Shell 2) (j : Spins 2) (σ : Equiv.Perm (Fin 2)) :
    softHardSection c u (q ∘ σ) (j ∘ σ) = softHardSection c u q j := by
  unfold softHardSection
  apply integral_congr_ae
  refine ae_of_all _ fun n => ?_
  unfold softTreeKernel
  rw [total_perm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := treeEntry_permutation c 2 2 (Equiv.refl _) σ
    (boostedRestPair (total q) n) q i j
  simp only [Equiv.coe_refl, Function.comp_id] at h
  rw [h]

/-- Cutting the hard outgoing section to the permutation-invariant
enclosure preserves its pointwise symmetry in momenta and spins. -/
theorem softHard_output_symmetrize (c : Constants) (V : Set (Shell 2)) (u : Sector 2) :
    symmetrize ((permutedShellSet V).indicator (softHardSection c u)) =
      (permutedShellSet V).indicator (softHardSection c u) := by
  let v := (permutedShellSet V).indicator (softHardSection c u)
  have hPerm (q : Shell 2) (j : Spins 2) (σ : Equiv.Perm (Fin 2)) :
      v (q ∘ σ) (j ∘ σ) = v q j := by
    have hMem := permutedShellSet_perm_mem V σ q
    by_cases hq : q ∈ permutedShellSet V
    · simp only [v, indicator_of_mem hq, indicator_of_mem (hMem.mpr hq)]
      exact softHardSection_perm c u q j σ
    · simp only [v, indicator_of_notMem hq, indicator_of_notMem (mt hMem.mp hq), Pi.zero_apply]
  change symmetrize v = v
  funext q j
  simp only [symmetrize, hPerm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero 2)

end QG.Scalar.Scattering
