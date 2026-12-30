import QG.Scalar.Integration.Splitting.RegisteredGroupColours
import QG.Scalar.Integration.Splitting.RegisteredGroupSingleton
import QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-! Free inputs above the count cutoff are synthesized from singleton packets. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)
open private orderedCount_wave from QG.Scalar.Scattering.Products.OrderedPower

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem groupInput_spin_reconstruct {c : Constants} {k : ℕ}
    (u : completedHilbert.E)
    (hu : ∀ m, m ≠ k → (base c).F.wave m u =ᵐ[volume] 0) :
    u = ∑ i, (spinCoord completedSectors k i).adjoint (spinCoord completedSectors k i u) := by
  apply ext_inner_left ℂ
  intro v
  rw [sector_only_pairing completedSectors hu v, sector_pairing]
  simp only [inner_sum, ContinuousLinearMap.adjoint_inner_right]

private theorem groupInput_singleton_blocks (k : ℕ) :
    ∃ π : SignedPhasePartition k, FieldBlocks k π := by
  classical
  let single : Fin k ↪ Finset (Fin k) × Bool :=
    ⟨fun i => ({i}, false), fun _ _ h => Finset.singleton_inj.mp (congrArg Prod.fst h)⟩
  let π := Finset.univ.map single
  refine ⟨π, ⟨?_, ?_, ?_⟩, ?_, by simp [π]⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    change ({i} : Finset (Fin k)).Nonempty
    simp
  · intro i
    refine ⟨single i, ⟨Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩, by change i ∈ ({i} : Finset (Fin k)); exact Finset.mem_singleton_self i⟩, ?_⟩
    rintro a ⟨ha, hi⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ha
    have hij : i = j := Finset.mem_singleton.mp hi
    rw [hij]
  · have he : (π.filter fun a => a.2) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun a ha => ?_
      obtain ⟨ha, hb⟩ := Finset.mem_filter.mp ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
      simp [single] at hb
    rw [he, Finset.card_empty]
    exact Nat.zero_le _
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    rfl

private theorem group_free_count_action (c : Constants) (out : Bool) (T : Op completedHilbert)
    (h : ∀ {k g : ℕ} {π : SignedPhasePartition k}, FieldBlocks g π → 2 ≤ g →
      ∀ (i : Spins k) (u : SpinWave k),
        (fun t => T ((spinCoord completedSectors k i).adjoint
          (fieldPacketPhase volume c measurable_id π t u))) ∈ fieldClose out (groupFamilies (base c)))
    (k : ℕ) (v : completedHilbert.E) :
    (fun t => (T * ColourSeries.groupInput c)
      ((base c).F.free t (orderedCount completedSectors k v))) ∈
      fieldClose out (groupFamilies (base c)) := by
  classical
  let w := orderedCount completedSectors k v
  let F : Fock completedHilbert c.hbar := (base c).F
  let U : ℝ → completedHilbert.E := fun t => F.free t w
  have hFree (m : ℕ) (t : ℝ) : ∀ᵐ q ∂volume, (base c).F.wave m (U t) q =
      forward c.hbar t (freeTotal c.hbar q).1 • (base c).F.wave m w q :=
    fock_energy_bounded_wave (base c).F (Recognition.forwardBB c.hbar t) m w
  have hOther (t : ℝ) (m : ℕ) (hm : m ≠ k) : (base c).F.wave m (U t) =ᵐ[volume] 0 := by
    filter_upwards [hFree m t, orderedCount_wave completedSectors k m v] with q hq hc
    have hw : (base c).F.wave m w q = 0 := hc.trans (ite_eq_right hm)
    rw [hq, hw, smul_zero]
    rfl
  let P : Op completedHilbert := F.number.P (Iic (4 : ℝ))
  have hCut (t : ℝ) : P (U t) = if k ≤ 4 then U t else 0 := by
    apply wave_extensionality (base c).F
    intro m
    have hP := (base c).F.count (Iic (4 : ℝ)) measurableSet_Iic m (U t)
    by_cases hm : m = k
    · subst m
      filter_upwards [hP, wave_zero completedSectors k] with q hp hz
      by_cases hk : k ≤ 4
      · rw [ite_eq_left hk]
        exact hp.trans (ite_eq_left (by change (k : ℝ) ≤ 4; exact_mod_cast hk))
      · rw [ite_eq_right hk]
        exact (hp.trans (ite_eq_right (by change ¬ (k : ℝ) ≤ 4; exact_mod_cast hk))).trans hz.symm
    · filter_upwards [hP, hOther t m hm, wave_zero completedSectors m] with q hp hu hz
      rw [hu] at hp
      have hp0 : (base c).F.wave m (P (U t)) q = 0 := hp.trans (ite_self _)
      by_cases hk : k ≤ 4
      · rw [ite_eq_left hk]
        exact hp0.trans hu.symm
      · rw [ite_eq_right hk]
        exact hp0.trans hz.symm
  change (fun t => (T * ColourSeries.groupInput c) (U t)) ∈ _
  by_cases hk : k ≤ 4
  · rw [show (fun t => (T * ColourSeries.groupInput c) (U t)) = 0 from funext fun t => by
      change T (U t - P (U t)) = 0
      rw [hCut, ite_eq_left hk, sub_self, map_zero]]
    exact (fieldClose out (groupFamilies (base c))).zero_mem
  obtain ⟨π, hπ⟩ := groupInput_singleton_blocks k
  have hSpin (t : ℝ) (i : Spins k) : spinCoord completedSectors k i (U t) =
      fieldPacketPhase volume c measurable_id π t (spinCoord completedSectors k i w) := by
    apply Lp.ext
    filter_upwards [spinCoord_ae completedSectors (U t) i, spinCoord_ae completedSectors w i,
      hFree k t, fieldPacketPhase_ae volume c measurable_id π t (spinCoord completedSectors k i w)]
      with q hout hin hq hpacket
    rw [hout, hpacket, hin]
    have hfactor : signedPhaseFactor c π t q = forward c.hbar t (freeTotal c.hbar q).1 := by
      rw [signedPhaseFactor, groupSingleton_energy c hπ, cis, forward,
        neg_mul, div_mul_eq_mul_div, Complex.ofReal_neg, mul_neg, neg_mul]
    simp only [id_eq, hfactor]
    exact congrFun hq i
  rw [show (fun t => (T * ColourSeries.groupInput c) (U t)) =
      ∑ i, fun t => T ((spinCoord completedSectors k i).adjoint
        (fieldPacketPhase volume c measurable_id π t (spinCoord completedSectors k i w))) from by
    funext t
    change T (U t - P (U t)) = _
    rw [hCut, ite_eq_right hk, sub_zero, Finset.sum_apply]
    conv_lhs => rw [groupInput_spin_reconstruct (U t) (hOther t), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hSpin t i]]
  exact (fieldClose out (groupFamilies (base c))).sum_mem fun i _ => h hπ (by omega) i _

/-- The count cutoff leaves only free orbits with singleton packets of at least five legs. -/
theorem group_free_input_action (c : Constants) (out : Bool) (T : Op completedHilbert)
    (h : ∀ {k g : ℕ} {π : SignedPhasePartition k}, FieldBlocks g π → 2 ≤ g →
      ∀ (i : Spins k) (u : SpinWave k),
        (fun t => T ((spinCoord completedSectors k i).adjoint
          (fieldPacketPhase volume c measurable_id π t u))) ∈ fieldClose out (groupFamilies (base c)))
    (v : completedHilbert.E) :
    (fun t => (T * ColourSeries.groupInput c) ((base c).F.free t v)) ∈
      fieldClose out (groupFamilies (base c)) := by
  let A := T * ColourSeries.groupInput c
  let F : Fock completedHilbert c.hbar := (base c).F
  have hs : HasSum (fun k => orderedCount completedSectors k v) v :=
    wickVertexDyadic_numberSector_sum completedSectors v
  apply fieldClose_approx
  intro ε hε
  have hpos : 0 < ‖A‖ + 1 := by positivity
  obtain ⟨N, hN⟩ := ((Metric.tendsto_nhds.mp hs.tendsto_sum_nat)
    (ε / (‖A‖ + 1)) (div_pos hε hpos)).exists
  refine ⟨∑ k ∈ Finset.range N, fun t => A (F.free t (orderedCount completedSectors k v)),
    (fieldClose out (groupFamilies (base c))).sum_mem fun k _ => group_free_count_action c out T h k v,
    Eventually.of_forall fun t => ?_⟩
  change ‖A (F.free t v) - (∑ k ∈ Finset.range N,
    fun t => A (F.free t (orderedCount completedSectors k v))) t‖ ≤ ε
  rw [Finset.sum_apply, ← map_sum, ← map_sum, ← map_sub, ← map_sub]
  refine (A.le_opNorm _).trans ?_
  have hNorm : ‖F.free t (v - ∑ k ∈ Finset.range N, orderedCount completedSectors k v)‖ =
      dist (∑ k ∈ Finset.range N, orderedCount completedSectors k v) v :=
    (free_norm (x := base c) t _).trans ((dist_eq_norm _ _).symm.trans (dist_comm _ _))
  rw [hNorm]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg).trans
    ((le_div_iff₀' hpos).mp hN.le)

end QG.Scalar.Integration.RegisteredSplitting
