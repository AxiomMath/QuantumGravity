import QG.Spectral.Powers
import Mathlib.Topology.Baire.CompleteMetrizable

/-! The two countable intersections in the necessity argument for scalar returns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Recognition QG.Spectral

variable {H K : Hilbert}

/-- Bounded spectral cuts detect membership in the exact weighted graph and
retain the same bound. -/
theorem spectralCutBound_iff (B : Spectrum K) (q : ℝ) (v : K.E) (C : ℝ) :
    B.graphBound q v C ↔ ∀ n, ‖B.bounded (cut (powerSymbol q) n) v‖ ≤ C := by
  let f := powerSymbol q
  have hf : Measurable f := powerMeas q
  constructor
  · rintro ⟨w, hw, hC⟩ n
    have hP := boundedNorm B (indBB (bandMeas hf n)) zero_le_one fun x => by
      by_cases hx : x ∈ band f n <;> simp [ind, hx]
    have hP' : ‖B.P (band f n)‖ ≤ 1 := by
      rwa [← boundedInd B (bandMeas hf n)]
    rw [(graphBandIff B hf).mp hw n]
    exact ((B.P (band f n)).le_opNorm w).trans
      ((mul_le_of_le_one_left (norm_nonneg w) hP').trans hC)
  · intro h
    let := B.finite v
    have hm : MemLp f 2 (B.law v) := by
      apply sqFatou (l := atTop) (u := cut f) (fun n => bbLp _ (cutBB hf n)) hf _
        (C := C ^ 2)
      · apply Eventually.frequently
        apply Eventually.of_forall
        intro n
        have hn := pow_le_pow_left₀ (norm_nonneg _) (h n) 2
        change ‖B.bounded (cut f n) v‖ ^ 2 ≤ C ^ 2 at hn
        rw [boundedEval B (cutBB hf n), PVM.eval, Represents.vec,
          LinearIsometry.norm_map] at hn
        exact hn
      · exact sqTendstoOfEq (ae_of_all _ fun x => (bandMem f x).mono fun _ hx =>
          (indicator_of_mem hx f).symm)
    obtain ⟨w, hw⟩ := graphExists.mp ((multMem B hf v).mpr hm)
    exact ⟨w, hw, le_of_tendsto ((graphCuts B hf v w).mp hw).norm
      (Eventually.of_forall h)⟩

/-- Finite weighted output has closed sublevels in the physical Hilbert norm. -/
theorem isClosed_spectralGraphBound (B : Spectrum K) (q C : ℝ) :
    IsClosed {v : K.E | B.graphBound q v C} := by
  simp_rw [spectralCutBound_iff]
  rw [show {v : K.E | ∀ n, ‖B.bounded (cut (powerSymbol q) n) v‖ ≤ C} =
    ⋂ n, {v : K.E | ‖B.bounded (cut (powerSymbol q) n) v‖ ≤ C} by
      ext v
      simp]
  exact isClosed_iInter fun n => isClosed_le
    (B.bounded (cut (powerSymbol q) n)).continuous.norm continuous_const

private theorem dense_cutNorm_gt (T : ℕ → Between H K)
    (hT : ∀ N : ℕ, ∃ w n, (N : ℝ) * ‖w‖ < ‖T n w‖) (C : ℕ) :
    Dense {v : H.E | ∃ n, (C : ℝ) < ‖T n v‖} := by
  rw [dense_iff_inter_open]
  intro U hU hUn
  obtain ⟨x, hx⟩ := hUn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * (C : ℝ)) / (r / 2))
  obtain ⟨w, n, hw⟩ := hT N
  have hwn : w ≠ 0 := by
    intro h
    simp [h] at hw
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr hwn
  let c := (r / 2) / ‖w‖
  have hc : 0 < c := div_pos (half_pos hr) hp
  have hcw : c * ‖w‖ = r / 2 := div_mul_cancel₀ _ hp.ne'
  let y : H.E := (c : ℂ) • w
  have hnorm : ‖y‖ = r / 2 := by
    rw [show y = (c : ℂ) • w by rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hc.le, hcw]
  have hxy : x + y ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm]
    exact half_lt_self hr
  have hlarge : 2 * (C : ℝ) < ‖T n y‖ := by
    rw [show y = (c : ℂ) • w by rfl, map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hc.le]
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left hw hc)
    rw [← mul_assoc c, mul_comm c (N : ℝ), mul_assoc, hcw]
    exact (div_le_iff₀ (half_pos hr)).mp hN
  by_cases hsmall : ‖T n x‖ ≤ (C : ℝ)
  · refine ⟨x + y, hxy, ?_⟩
    refine ⟨n, lt_of_not_ge fun h => ?_⟩
    have hp := norm_sub_le (T n (x + y)) (T n x)
    rw [← map_sub, add_sub_cancel_left] at hp
    linarith
  · exact ⟨x, hx, ⟨n, lt_of_not_ge hsmall⟩⟩

/-- At one duration, unbounded weighted ratios for each return give a dense
set of common incident vectors whose outputs fail all the required graphs.
Here the incident coordinate has the exact norm of the incoming power. -/
theorem dense_returnGraphFailure {ι : Type*} [Countable ι]
    (A : Spectrum H) (hA : A.nonnegative) {p : ℝ} (hp : 0 ≤ p)
    (B : ι → Spectrum K) (q : ι → ℝ) (U : ι → Between H K)
    (hlarge : ∀ i (N : ℕ), ∃ v w, Graph (A.power p) v w ∧
      ¬ (B i).graphBound (q i) (U i v) ((N : ℝ) * ‖w‖)) :
    Dense {w : H.E | ∀ i, U i (inversePower A p w) ∉ ((B i).power (q i)).domain} := by
  let T (i : ι) (n : ℕ) : Between H K :=
    ((B i).bounded (cut (powerSymbol (q i)) n)).comp ((U i).comp (inversePower A p))
  have hInv := (inversePowerAt hA hp).1
  have step (i : ι) (N : ℕ) : ∃ w n, (N : ℝ) * ‖w‖ < ‖T i n w‖ := by
    obtain ⟨v, w, hw, h⟩ := hlarge i N
    have hv : inversePower A p w = v := by
      simpa only [InverseAt, zero_smul, sub_zero] using (hInv v w).mp hw
    simp only [spectralCutBound_iff, not_forall, not_le] at h
    obtain ⟨n, h⟩ := h
    exact ⟨w, n, by simpa only [T, ContinuousLinearMap.comp_apply, hv] using h⟩
  let V (j : ι × ℕ) : Set H.E := {w | ∃ n, (j.2 : ℝ) < ‖T j.1 n w‖}
  have hOpen (j : ι × ℕ) : IsOpen (V j) := by
    have he : V j = ⋃ n, {w : H.E | (j.2 : ℝ) < ‖T j.1 n w‖} := by
      ext w
      simp [V]
    rw [he]
    exact isOpen_iUnion fun n => isOpen_lt continuous_const (T j.1 n).continuous.norm
  refine (dense_iInter_of_isOpen hOpen (fun j => dense_cutNorm_gt (T j.1) (step j.1) j.2)).mono ?_
  intro w hw i h
  obtain ⟨out, hout⟩ := graphExists.mp h
  obtain ⟨N, hN⟩ := exists_nat_ge ‖out‖
  obtain ⟨n, hcut⟩ := mem_iInter.mp hw (i, N)
  have hW := (spectralCutBound_iff (B i) (q i) _ ‖out‖).mp ⟨out, hout, le_rfl⟩ n
  exact (not_lt_of_ge (hW.trans hN)) hcut

/-- In any stipulated open interval of positive durations admitting the row
estimates, the same duration and the same physical incident vector work for
every index. The index can include every positive integer L and both
strength choices. -/
theorem returnSharp_fixedDuration {ι : Type*} [Countable ι]
    (A : Spectrum H) (hA : A.nonnegative) {p : ℝ} (hp : 0 ≤ p)
    (B : ι → Spectrum K) (q : ι → ℝ)
    {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty) (hpos : s ⊆ Ioi 0)
    (U : ι → s → Between H K)
    (hcont : ∀ i (v : H.E), Continuous fun t => U i t v)
    (hlarge : ∀ i (N : ℕ), Dense {t : s | ∃ v w, Graph (A.power p) v w ∧
      ¬ (B i).graphBound (q i) (U i t v) ((N : ℝ) * ‖w‖)}) :
    ∃ (t : s) (v : H.E), (0 : ℝ) < t ∧ v ∈ (A.power p).domain ∧
      ∀ i, U i t v ∉ ((B i).power (q i)).domain := by
  let : BaireSpace s := hs.baireSpace
  let : Nonempty s := hne.to_subtype
  let D (j : ι × ℕ) : Set s := {t | ∃ v w, Graph (A.power p) v w ∧
      ¬ (B j.1).graphBound (q j.1) (U j.1 t v) ((j.2 : ℝ) * ‖w‖)}
  have hOpen (j : ι × ℕ) : IsOpen (D j) := by
    have hEq : D j = ⋃ vw : {vw : H.E × H.E // Graph (A.power p) vw.1 vw.2},
        (fun t => U j.1 t vw.1.1) ⁻¹'
          {v : K.E | (B j.1).graphBound (q j.1) v ((j.2 : ℝ) * ‖vw.1.2‖)}ᶜ := by
      ext t
      simp only [D, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_compl_iff, Subtype.exists,
        Prod.exists]
      tauto
    rw [hEq]
    exact isOpen_iUnion fun vw => (isClosed_spectralGraphBound _ _ _).isOpen_compl.preimage
      (hcont _ vw.1.1)
  obtain ⟨t, ht⟩ := (dense_iInter_of_isOpen hOpen (fun j => hlarge j.1 j.2)).nonempty
  have hw := dense_returnGraphFailure A hA hp B q (fun i => U i t)
    (fun i N => mem_iInter.mp ht (i, N))
  obtain ⟨w, hw⟩ := hw.nonempty
  refine ⟨t, inversePower A p w, hpos t.property, ?_, hw⟩
  apply graphExists.mpr
  refine ⟨w, ((inversePowerAt hA hp).1 _ _).mpr ?_⟩
  simp

end QG.Scalar.Fields
