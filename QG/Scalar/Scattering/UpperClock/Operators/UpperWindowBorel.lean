import QG.Scalar.Scattering.UpperClock.Operators.UpperActiveCarrier
import QG.Scalar.Scattering.Delay.DelayBump
import Mathlib.Topology.Maps.Proper.Basic

/-! Borel measurability of the exact upper tests before a delay design is
chosen. The two centre witnesses reduce to compact boxes. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical Topology

namespace QG.Canonical.RadialDelay
open ScalarModel

private theorem windowEnergy_continuous (c : Constants) (n : ℕ) :
    Continuous (energy c : Shell n → ℝ) := by
  unfold energy
  have h : (fun k : Shell n => (freeTotal c.hbar k).1) =
      fun k => ∑ i, c.hbar * ‖k i‖ := funext Boson.freeTotal_time
  exact ((by rw [h]; fun_prop : Continuous (fun k : Shell n => (freeTotal c.hbar k).1))).div_const _

private theorem windowLeg_continuous (c : Constants) {n : ℕ} (i : Fin n) :
    Continuous (fun k : Shell n => legEnergy c (k i)) := by
  unfold legEnergy
  fun_prop

private theorem windowLeg_le_energy (c : Constants) {n : ℕ} (k : Shell n) (i : Fin n) :
    legEnergy c (k i) ≤ energy c k := by
  have hc := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  simp only [legEnergy, energy, Boson.freeTotal_time]
  exact div_le_div_of_nonneg_right
    (Finset.single_le_sum (f := fun j => c.hbar * ‖k j‖) (fun j _ => mul_nonneg c.quantum.le (norm_nonneg (k j)))
      (Finset.mem_univ i)) hc.le

private theorem compactCentreProjection {α : Type*} [TopologicalSpace α]
    (R : ℝ) (P : α → ℝ → ℝ → Prop) (hP : IsClosed {z : α × ℝ × ℝ | P z.1 z.2.1 z.2.2}) :
    IsClosed {k | ∃ u ∈ Icc 0 R, ∃ v ∈ Icc 0 R, P k u v} := by
  let K := Icc (0 : ℝ) R
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : α × K × K → α × ℝ × ℝ := fun z => (z.1, z.2.1.val, z.2.2.val)
  have hf : Continuous f := by fun_prop
  have hp := isClosedMap_fst_of_compactSpace _ (hP.preimage hf)
  convert hp using 1
  ext k
  simp only [f, mem_ofPred_eq, mem_image, mem_preimage]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    exact ⟨(k, ⟨u, hu⟩, ⟨v, hv⟩), h, rfl⟩
  · rintro ⟨⟨k', u, v⟩, h, rfl⟩
    exact ⟨u, u.property, v, v.property, h⟩

private theorem clippedCentre_distance {u a R : ℝ} (h : u ≤ R) :
    |u - min a R| ≤ |u - a| := by
  rcases le_or_gt a R with ha | ha
  · rw [min_eq_left ha]
  · rw [min_eq_right ha.le, abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (h.trans ha.le))]
    linarith

private theorem clippedCentre_sq {u a R : ℝ} (h : u ≤ R) :
    (u - min a R)^2 ≤ (u - a)^2 := by
  rw [← sq_abs (u - min a R), ← sq_abs (u - a)]
  exact pow_le_pow_left₀ (abs_nonneg _) (clippedCentre_distance h) 2

private def regularWindowEnergy (c : Constants) (W : Windows) {n : ℕ} (k : Shell n) :=
  max (energy c k) W.high

private theorem regularWindowEnergy_continuous (c : Constants) (W : Windows) (n : ℕ) :
    Continuous (regularWindowEnergy c W : Shell n → ℝ) :=
  (windowEnergy_continuous c n).max continuous_const

private theorem regularWindowEnergy_pos (c : Constants) (W : Windows) {n : ℕ} (k : Shell n) :
    0 < regularWindowEnergy c W k := W.positive.trans_le (le_max_right _ _)

private def clusterCentreTest (c : Constants) (W : Windows) (n : ℕ)
    (S : Finset (Fin n)) (k : Shell n) (b₁ b₂ : ℝ) : Prop :=
  ∀ i ∈ S,
    let q := (n : ℝ) * legEnergy c (k i) / regularWindowEnergy c W k
    min |q - b₁| |q - b₂| ≤ regularWindowEnergy c W k ^ (-(1/2 : ℝ))

private theorem clusterCentreTest_closed (c : Constants) (W : Windows) (n : ℕ)
    (S : Finset (Fin n)) :
    IsClosed {z : Shell n × ℝ × ℝ | clusterCentreTest c W n S z.1 z.2.1 z.2.2} := by
  unfold clusterCentreTest
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro _
  have hE := (regularWindowEnergy_continuous c W n).comp
    (continuous_fst : Continuous (Prod.fst : Shell n × ℝ × ℝ → Shell n))
  have hQ : Continuous (fun z : Shell n × ℝ × ℝ =>
      (n : ℝ) * legEnergy c (z.1 i) / regularWindowEnergy c W z.1) :=
    (continuous_const.mul ((windowLeg_continuous c i).comp continuous_fst)).div hE
    (fun _ => (regularWindowEnergy_pos c W _).ne')
  have hr : Continuous (fun z : Shell n × ℝ × ℝ => regularWindowEnergy c W z.1 ^ (-(1/2 : ℝ))) := by
    simp_rw [Real.rpow_def_of_pos (regularWindowEnergy_pos c W _)]
    exact Real.continuous_exp.comp ((Real.continuousOn_log.comp_continuous hE (fun _ =>
      (regularWindowEnergy_pos c W _).ne')).mul_const _)
  exact isClosed_le (((hQ.sub (continuous_fst.comp continuous_snd)).abs).min
    ((hQ.sub (continuous_snd.comp continuous_snd)).abs)) hr

private theorem clusterCentreTest_cut (c : Constants) (W : Windows) (n : ℕ)
    (S : Finset (Fin n)) (k : Shell n) :
    (∃ b₁ ≥ (0 : ℝ), ∃ b₂ ≥ (0 : ℝ), clusterCentreTest c W n S k b₁ b₂) ↔
    ∃ b₁ ∈ Icc 0 (n : ℝ), ∃ b₂ ∈ Icc 0 (n : ℝ), clusterCentreTest c W n S k b₁ b₂ := by
  refine ⟨?_, fun ⟨b₁,h₁,b₂,h₂,h⟩ => ⟨b₁,h₁.1,b₂,h₂.1,h⟩⟩
  rintro ⟨b₁, hb₁, b₂, hb₂, h⟩
  refine ⟨min b₁ n, ⟨le_min hb₁ (by positivity), min_le_right _ _⟩,
    min b₂ n, ⟨le_min hb₂ (by positivity), min_le_right _ _⟩, fun i hi => ?_⟩
  have hq : (n : ℝ) * legEnergy c (k i) / regularWindowEnergy c W k ≤ n := by
    apply (div_le_iff₀ (regularWindowEnergy_pos c W k)).mpr
    exact mul_le_mul_of_nonneg_left ((windowLeg_le_energy c k i).trans (le_max_left _ _)) (by positivity)
  exact (min_le_min (clippedCentre_distance hq) (clippedCentre_distance hq)).trans (h i hi)

private def physicalCentreTest (c : Constants) (n : ℕ) (S U V : Finset (Fin n))
    (k : Shell n) (a₁ a₂ : ℝ) : Prop :=
  let ℓ := Real.log (Real.exp 1 + n)
  let u := fun i => legEnergy c (k i)
  (∑ i ∈ S, min ((u i - a₁)^2) ((u i - a₂)^2)) ≤ n * (spacing n)^4 * ℓ ∧
    (∀ i ∈ U, |u i - a₁| ≤ (spacing n)^2 * ℓ) ∧
    (∀ i ∈ V, |u i - a₂| ≤ (spacing n)^2 * ℓ)

private theorem physicalCentreTest_closed (c : Constants) (n : ℕ) (S U V : Finset (Fin n)) :
    IsClosed {z : Shell n × ℝ × ℝ | physicalCentreTest c n S U V z.1 z.2.1 z.2.2} := by
  have hU : IsClosed {z : Shell n × ℝ × ℝ | ∀ i ∈ U,
      |legEnergy c (z.1 i) - z.2.1| ≤ (spacing n)^2 * Real.log (Real.exp 1 + n)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le (((windowLeg_continuous c i).comp continuous_fst).sub
        (continuous_fst.comp continuous_snd)).abs continuous_const
  have hV : IsClosed {z : Shell n × ℝ × ℝ | ∀ i ∈ V,
      |legEnergy c (z.1 i) - z.2.2| ≤ (spacing n)^2 * Real.log (Real.exp 1 + n)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le (((windowLeg_continuous c i).comp continuous_fst).sub
        (continuous_snd.comp continuous_snd)).abs continuous_const
  exact (isClosed_le (continuous_finsetSum S fun i _ =>
    ((((windowLeg_continuous c i).comp continuous_fst).sub
      (continuous_fst.comp continuous_snd)).pow 2).min
      ((((windowLeg_continuous c i).comp continuous_fst).sub
      (continuous_snd.comp continuous_snd)).pow 2)) continuous_const).inter (hU.inter hV)

private theorem physicalCentreTest_cut (c : Constants) (n : ℕ) (S U V : Finset (Fin n))
    (k : Shell n) {R : ℝ} (hR : energy c k ≤ R) :
    (∃ a₁ ≥ (0 : ℝ), ∃ a₂ ≥ (0 : ℝ), physicalCentreTest c n S U V k a₁ a₂) ↔
    ∃ a₁ ∈ Icc 0 R, ∃ a₂ ∈ Icc 0 R, physicalCentreTest c n S U V k a₁ a₂ := by
  refine ⟨?_, fun ⟨a₁,h₁,a₂,h₂,h⟩ => ⟨a₁,h₁.1,a₂,h₂.1,h⟩⟩
  rintro ⟨a₁, ha₁, a₂, ha₂, h⟩
  have hh (i : Fin n) := (windowLeg_le_energy c k i).trans hR
  have hR₀ := (CellRegion.energy_nonneg c k).trans hR
  refine ⟨min a₁ R, ⟨le_min ha₁ hR₀, min_le_right _ _⟩,
    min a₂ R, ⟨le_min ha₂ hR₀, min_le_right _ _⟩, ?_,
    fun i hi => (clippedCentre_distance (hh i)).trans (h.2.1 i hi),
    fun i hi => (clippedCentre_distance (hh i)).trans (h.2.2 i hi)⟩
  exact (Finset.sum_le_sum fun i _ => min_le_min (clippedCentre_sq (hh i))
    (clippedCentre_sq (hh i))).trans h.1

private def physicalCentres (c : Constants) (n : ℕ) (S : Finset (Fin n)) (k : Shell n) : Prop :=
  let ℓ := Real.log (Real.exp 1 + n)
  let u := fun i => legEnergy c (k i)
  ∃ a₁ a₂ : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧
    (∑ i ∈ S, min ((u i - a₁)^2) ((u i - a₂)^2)) ≤ n * (spacing n)^4 * ℓ ∧
    (n : ℝ) / ℓ ≤ ((S.filter fun i => |u i - a₁| ≤ (spacing n)^2*ℓ).card : ℝ) ∧
    (n : ℝ) / ℓ ≤ ((S.filter fun i => |u i - a₂| ≤ (spacing n)^2*ℓ).card : ℝ)

private theorem physicalCentres_subsets (c : Constants) (n : ℕ) (S : Finset (Fin n))
    (k : Shell n) :
    physicalCentres c n S k ↔ ∃ U V : Finset (Fin n), U ⊆ S ∧ V ⊆ S ∧
      (n : ℝ) / Real.log (Real.exp 1 + n) ≤ U.card ∧
      (n : ℝ) / Real.log (Real.exp 1 + n) ≤ V.card ∧
      ∃ a₁ ≥ (0 : ℝ), ∃ a₂ ≥ (0 : ℝ), physicalCentreTest c n S U V k a₁ a₂ := by
  constructor
  · rintro ⟨a₁,a₂,h₁,h₂,hs,hU,hV⟩
    exact ⟨_, _, Finset.filter_subset _ _, Finset.filter_subset _ _, hU, hV, a₁, h₁, a₂, h₂,
      hs, fun i hi => (Finset.mem_filter.mp hi).2, fun i hi => (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨U,V,hU,hV,hUc,hVc,a₁,h₁,a₂,h₂,h⟩
    refine ⟨a₁,a₂,h₁,h₂,h.1,hUc.trans (Nat.cast_le.mpr (Finset.card_le_card ?_)),
      hVc.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
    · exact fun i hi => Finset.mem_filter.mpr ⟨hU hi,h.2.1 i hi⟩
    · exact fun i hi => Finset.mem_filter.mpr ⟨hV hi,h.2.2 i hi⟩

private theorem physicalCentres_measurable (c : Constants) (n : ℕ) (S : Finset (Fin n)) :
    MeasurableSet {k | physicalCentres c n S k} := by
  let P (U V : Finset (Fin n)) (m : ℕ) := {k : Shell n |
    U ⊆ S ∧ V ⊆ S ∧ (n : ℝ) / Real.log (Real.exp 1 + n) ≤ U.card ∧
      (n : ℝ) / Real.log (Real.exp 1 + n) ≤ V.card ∧ energy c k ≤ m ∧
      ∃ a₁ ∈ Icc 0 (m : ℝ), ∃ a₂ ∈ Icc 0 (m : ℝ), physicalCentreTest c n S U V k a₁ a₂}
  rw [show {k | physicalCentres c n S k} = ⋃ U, ⋃ V, ⋃ m, P U V m by
    ext k
    simp only [mem_iUnion, mem_ofPred_eq, physicalCentres_subsets, P]
    constructor
    · rintro ⟨U,V,hU,hV,hUc,hVc,h⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (energy c k)
      exact ⟨U,V,m,hU,hV,hUc,hVc,hm.le,(physicalCentreTest_cut c n S U V k hm.le).mp h⟩
    · rintro ⟨U,V,m,hU,hV,hUc,hVc,hm,h⟩
      exact ⟨U,V,hU,hV,hUc,hVc,(physicalCentreTest_cut c n S U V k hm).mpr h⟩]
  refine MeasurableSet.iUnion fun U => MeasurableSet.iUnion fun V => MeasurableSet.iUnion fun m => ?_
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((measurableSet_le (CellRegion.energy_measurable c n) measurable_const).inter
        (compactCentreProjection m (physicalCentreTest c n S U V)
          (physicalCentreTest_closed c n S U V)).measurableSet))))

private theorem fastLegs_event_measurable (c : Constants) (W : Windows) (n : ℕ)
    (S : Finset (Fin n)) : MeasurableSet {k | fastLegs c W k = S} := by
  have h (i : Fin n) : MeasurableSet {k : Shell n | i ∈ fastLegs c W k} := by
    convert measurableSet_le (f := fun _ : Shell n =>
      if n < W.fastStart then spacing n ^ (3 / 2 : ℝ)
      else spacing n * Real.exp (-√(Real.log n))) measurable_const
      (windowLeg_continuous c i).measurable using 1
    ext k
    change i ∈ Finset.univ.filter (fun j => fast W n (legEnergy c (k j))) ↔ _
    rw [Finset.mem_filter]
    simp [fast]
  rw [show {k | fastLegs c W k = S} = ⋂ i : Fin n, {k | i ∈ fastLegs c W k ↔ i ∈ S} by
    ext k
    simp only [mem_iInter, mem_ofPred_eq, Finset.ext_iff]]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ S
  · simpa only [hi, iff_true] using h i
  · have hm := (h i).compl
    change MeasurableSet {k : Shell n | ¬ i ∈ fastLegs c W k} at hm
    simpa only [hi, iff_false] using hm

/-- The actual closed-inequality window set is Borel, including both
unquantized centre witnesses and the fast-leg density tests. -/
theorem windowSet_borel (c : Constants) (W : Windows) (n : ℕ) :
    MeasurableSet (windowSet c W n) := by
  let E : Shell n → ℝ := energy c
  let E' : Shell n → ℝ := regularWindowEnergy c W
  let ℓ (k : Shell n) := Real.log (Real.exp 1 + E k)
  let B (S : Finset (Fin n)) := {k : Shell n | fastLegs c W k = S ∧
    (∃ b₁ ∈ Icc 0 (n : ℝ), ∃ b₂ ∈ Icc 0 (n : ℝ), clusterCentreTest c W n S k b₁ b₂) ∧
    physicalCentres c n S k}
  let A := {k : Shell n | 5 ≤ n ∧ W.high ≤ E k ∧
    E k ^ 2 / n ∈ Icc (1/(1 + (W.stage ((n : ℝ) ^ (1/4 : ℝ)) : ℝ))) (ℓ k) ∧
    ∀ i, n * legEnergy c (k i) / E' k ≤ ℓ k}
  have heq : windowSet c W n = A ∩ ⋃ S, B S := by
    ext k
    have hre (h : W.high ≤ E k) : E' k = E k := max_eq_left h
    simp only [windowSet, A, B, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨hn, hE, hq, hmax, ⟨b₁,b₂,h₁,h₂,hb⟩, hphys⟩
      refine ⟨⟨hn,hE,hq,by simpa only [hre hE] using hmax⟩, fastLegs c W k, rfl, ?_, hphys⟩
      exact (clusterCentreTest_cut c W n _ k).mp ⟨b₁,h₁,b₂,h₂,by
        simpa only [clusterCentreTest, show regularWindowEnergy c W k = E k from hre hE] using hb⟩
    · rintro ⟨⟨hn,hE,hq,hmax⟩,S,hS,hc,hp⟩
      subst S
      obtain ⟨b₁,h₁,b₂,h₂,hb⟩ := (clusterCentreTest_cut c W n _ k).mpr hc
      exact ⟨hn,hE,hq,by simpa only [hre hE] using hmax, ⟨b₁,b₂,h₁,h₂,by
        simpa only [clusterCentreTest, show regularWindowEnergy c W k = E k from hre hE] using hb⟩, hp⟩
  rw [heq]
  apply MeasurableSet.inter
  · have hE := CellRegion.energy_measurable c n
    have hl := Real.measurable_log.comp (hE.const_add (Real.exp 1))
    have hq := (hE.pow_const 2).div_const (n : ℝ)
    have hmax : MeasurableSet {k : Shell n | ∀ i, n * legEnergy c (k i) / E' k ≤ ℓ k} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le
        (((windowLeg_continuous c i).measurable.const_mul (n : ℝ)).div
          (regularWindowEnergy_continuous c W n).measurable) hl
    exact (MeasurableSet.const _).inter ((measurableSet_le measurable_const hE).inter
      (((measurableSet_le measurable_const hq).inter (measurableSet_le hq hl)).inter hmax))
  · refine MeasurableSet.iUnion fun S => (fastLegs_event_measurable c W n S).inter ?_
    exact (compactCentreProjection n (clusterCentreTest c W n S)
      (clusterCentreTest_closed c W n S)).measurableSet.inter (physicalCentres_measurable c n S)

theorem pieceSet_borel (c : Constants) (W : Windows) (n : ℕ) (a : ℤ) :
    MeasurableSet (pieceSet c W n a) := by
  have hE := CellRegion.energy_measurable c n
  exact (windowSet_borel c W n).inter (measurableSet_Ico.preimage
    (((Real.measurable_log.comp ((hE.pow_const 2).div_const (n : ℝ))).div_const
      (2 * Real.log (1 + W.δ))).sub_const _))

/-- Install the canonical physical position bump and the two prescribed
occupation width bounds on any chosen upper mesh and stage schedule. -/
def physicalDelayDesign (c : Constants) (M : UpperMesh) (W : Windows) : Design c M where
  windows := W
  pieceBorel := pieceSet_borel c W
  g := QG.Scalar.Scattering.compactFourierBump
  d n := (2 : ℝ)^(-(n : ℝ))
  D n := (2 : ℝ)^(4*n)
  d_bounds n := ⟨Real.rpow_pos_of_pos (by norm_num) _, le_rfl⟩
  D_bounds _ := le_rfl

end QG.Canonical.RadialDelay
