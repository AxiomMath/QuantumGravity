import QG.Scalar.Fields.Occupation.OccupiedPhysicalInputs
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap
import QG.Scalar.Fields.Transfers.MovingHardSpectatorFockBlock

/-! The occupied three-creation row on Cartesian labelled sectors. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson Removal TensorTests
open private tensorMap tensorClass tensorClass_ae from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap

theorem cubicScreenCoordinate_norm_le (a b : Component) (k : Space3) :
    ‖screenCoordinate a k b‖ ≤ 1 := by
  by_cases hk : k = 0
  · subst k
    rcases a with ⟨_, _⟩ | _ <;> rcases b with ⟨_, _⟩ | _ <;> simp [screenCoordinate]
  have h := screenCoordinate_pair hk (screenCoordinate_screen a k) a
  have he (j : Component) : conj (screenCoordinate a k j) * screenCoordinate a k j =
      (‖screenCoordinate a k j‖ ^ 2 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  simp_rw [he, ← Complex.ofReal_sum] at h
  have hn := congrArg norm h
  rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hn
  have hle (j : Component) : ‖screenCoordinate a k j‖ ^ 2 ≤ ‖screenCoordinate a k a‖ := by
    rw [← hn]
    exact Finset.single_le_sum (fun l _ => sq_nonneg ‖screenCoordinate a k l‖) (Finset.mem_univ j)
  have ha : ‖screenCoordinate a k a‖ ≤ 1 := by
    by_contra! h
    exact (not_lt_of_ge (hle a))
      (by simpa [pow_two] using mul_lt_mul_of_pos_left h (zero_lt_one.trans h))
  exact le_of_sq_le_sq ((hle b).trans (by simpa using ha)) zero_le_one

abbrev CubicProduct (n : ℕ) := Modes 3 × Modes n
abbrev cubicProductMeasure (n : ℕ) : Measure (CubicProduct n) := (dm 3).prod (dm n)

def cubicDefect (a : Modes 3) : Space3 := ∑ l, a.1 l

/-- The retained input momenta at a fixed labelled output. -/
def cubicIncomingMomentum {n : ℕ} (j : Fin n) (p : CubicProduct n) : Shell n :=
  p.2.1 + fun l => if l = j then cubicDefect p.1 else 0

private theorem cubicIncomingMomentum_measurable {n : ℕ} (j : Fin n) :
    Measurable (cubicIncomingMomentum j) := by
  unfold cubicIncomingMomentum cubicDefect
  apply measurable_fst.comp measurable_snd |>.add
  apply Measurable.of_eval
  intro l
  split
  · exact Finset.univ.measurable_sum fun m _ =>
      (measurable_pi_apply m).comp (measurable_fst.comp measurable_fst)
  · exact measurable_const

/-- The spin change is made by a permutation for each specified input and
output spin. A multiplier below selects the indicated output spin. -/
def cubicSpinSwap {n : ℕ} (j : Fin n) (a b : Component) : Equiv.Perm (Spins n) :=
  Equiv.piCongrRight fun l => if l = j then Equiv.swap a b else Equiv.refl Component

private theorem cubicSpinSwap_preserving {n : ℕ} (j : Fin n) (a b : Component) :
    MeasurePreserving (cubicSpinSwap j a b) (Measure.count : Measure (Spins n)) Measure.count := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun t => ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton t)]
  have h : (cubicSpinSwap j a b) ⁻¹' {t} = {(cubicSpinSwap j a b).symm t} := by
    ext s
    simp only [mem_preimage, mem_singleton_iff]
    exact (Equiv.eq_symm_apply _).symm
  rw [h]
  simp

def cubicIncoming {n : ℕ} (j : Fin n) (a b : Component) (p : CubicProduct n) : Modes n :=
  (cubicIncomingMomentum j p, cubicSpinSwap j a b p.2.2)

def cubicShear {n : ℕ} (j : Fin n) (a b : Component) (p : CubicProduct n) : CubicProduct n :=
  (p.1, cubicIncoming j a b p)

theorem cubicShear_preserving {n : ℕ} (j : Fin n) (a b : Component) :
    MeasurePreserving (cubicShear j a b) (cubicProductMeasure n) (cubicProductMeasure n) := by
  refine (MeasurePreserving.id (dm 3)).skew_product
    (g := fun q x => cubicIncoming j a b (q,x)) ?_ (Eventually.of_forall fun q => ?_)
  · exact (cubicIncomingMomentum_measurable j).prodMk
      ((cubicSpinSwap_preserving j a b).measurable.comp (measurable_snd.comp measurable_snd))
  · exact ((measurePreserving_add_right volume (fun l : Fin n =>
      if l = j then cubicDefect q else 0)).prod (cubicSpinSwap_preserving j a b)).map_eq

def cubicWeight {n : ℕ} (Λ η : ℝ) (ξ : Fin 3) (j : Fin n)
    (a b : Component) (p : CubicProduct n) : ℂ :=
  let k := cubicIncomingMomentum j p
  let inBall (l : Fin n) := dist (k l) (p.1.1 ξ) < η
  if p.2.2 j = b ∧ inBall j then
    screenCoordinate a (p.2.1 j) b / ((Λ + ∑ l, if inBall l then (1 : ℝ) else 0 : ℝ) : ℂ)
  else 0

private theorem cubicWeight_measurable {n : ℕ} (Λ η : ℝ) (ξ : Fin 3) (j : Fin n)
    (a b : Component) : Measurable (cubicWeight Λ η ξ j a b) := by
  have hk (l : Fin n) := (measurable_pi_apply l).comp (cubicIncomingMomentum_measurable j)
  have hξ := (measurable_pi_apply ξ).comp
    (measurable_fst.comp (measurable_fst : Measurable (Prod.fst : CubicProduct n → Modes 3)))
  have hh (l : Fin n) := measurableSet_lt ((hk l).dist hξ) (measurable_const (a := η))
  have hs := (measurable_pi_apply j).comp
    (measurable_snd.comp (measurable_snd : Measurable (Prod.snd : CubicProduct n → Modes n)))
  have hden : Measurable (fun p : CubicProduct n =>
      Λ + ∑ l : Fin n, if dist (cubicIncomingMomentum j p l) (p.1.1 ξ) < η then (1 : ℝ) else 0) :=
    measurable_const.add (Finset.univ.measurable_sum fun l _ =>
      Measurable.ite (hh l) measurable_const measurable_const)
  refine Measurable.ite ((hs (measurableSet_singleton b)).inter (hh j)) ?_ measurable_const
  exact ((measurable_screenCoordinate a b).comp ((measurable_pi_apply j).comp
    (measurable_fst.comp measurable_snd))).div (Complex.continuous_ofReal.measurable.comp hden)

private theorem cubicWeight_bound {n : ℕ} {Λ : ℝ} (hΛ : 0 < Λ) (η : ℝ)
    (ξ : Fin 3) (j : Fin n) (a b : Component) (p : CubicProduct n) :
    ‖cubicWeight Λ η ξ j a b p‖ ≤ Λ⁻¹ := by
  dsimp only [cubicWeight]
  split
  · have hsum : 0 ≤ ∑ l : Fin n, if
        dist (cubicIncomingMomentum j p l) (p.1.1 ξ) < η then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun l _ => by split <;> norm_num
    have hle := le_add_of_nonneg_right hsum (a := Λ)
    have hpos := hΛ.trans_le hle
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, ← one_div]
    exact (div_le_div_of_nonneg_right (cubicScreenCoordinate_norm_le a b (p.2.1 j))
      hpos.le).trans (one_div_le_one_div_of_le hΛ hle)
  · rw [norm_zero]
    positivity

private def cubicMultiplier {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℂ} {C : ℝ} (hw : Measurable w) (hC : ∀ p, ‖w p‖ ≤ C) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  let h : MemLp w ∞ μ := memLp_top_of_bound hw.aestronglyMeasurable C (Eventually.of_forall hC)
  ((ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2) (h.toLp w)

private theorem cubicMultiplier_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℂ} {C : ℝ} (hw : Measurable w) (hC : ∀ p, ‖w p‖ ≤ C) (v : Lp ℂ 2 μ) :
    ⇑(cubicMultiplier hw hC v) =ᵐ[μ] fun p => w p * v p := by
  let h : MemLp w ∞ μ := memLp_top_of_bound hw.aestronglyMeasurable C (Eventually.of_forall hC)
  exact ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (h.toLp w) v).trans
    (h.coeFn_toLp.mono fun p hp => by change h.toLp w p * v p = _; rw [hp])

private theorem cubicJoin_preserving (n : ℕ) :
    MeasurePreserving (joinEquiv 3 n) (cubicProductMeasure n) (dm (3+n)) := by
  convert join_preserving 3 n using 1
  funext p
  exact joinEquiv_apply p

private def cubicProductTerm {n : ℕ} {K : Modes 3 → ℂ} (hK : MemLp K 2 (dm 3))
    {Λ : ℝ} (hΛ : 0 < Λ) (η : ℝ) (ξ : Fin 3) (j : Fin n) (a b : Component) :
    Lp ℂ 2 (dm n) →L[ℂ] Lp ℂ 2 (cubicProductMeasure n) :=
  (cubicMultiplier (cubicWeight_measurable Λ η ξ j a b) (cubicWeight_bound hΛ η ξ j a b)).comp
    ((Lp.compMeasurePreservingₗᵢ ℂ (cubicShear j a b) (cubicShear_preserving j a b)).toContinuousLinearMap.comp
      ((Lp.compMeasurePreservingₗᵢ ℂ Prod.swap (Measure.measurePreserving_swap
        (μ := dm 3) (ν := dm n))).toContinuousLinearMap.comp (tensorMap hK)))

private theorem cubicProductTerm_ae {n : ℕ} {K : Modes 3 → ℂ} (hK : MemLp K 2 (dm 3))
    {Λ : ℝ} (hΛ : 0 < Λ) (η : ℝ) (ξ : Fin 3) (j : Fin n) (a b : Component) (u : Lp ℂ 2 (dm n)) :
    ⇑(cubicProductTerm hK hΛ η ξ j a b u) =ᵐ[cubicProductMeasure n]
      fun p => cubicWeight Λ η ξ j a b p * (K p.1 * u (cubicIncoming j a b p)) := by
  let U := tensorMap hK u
  let V := Lp.compMeasurePreserving Prod.swap (Measure.measurePreserving_swap (μ := dm 3) (ν := dm n)) U
  let A := cubicShear_preserving j a b
  let W := Lp.compMeasurePreserving (cubicShear j a b) A V
  have hU : ⇑U =ᵐ[(dm n).prod (dm 3)] fun p => K p.2 * u p.1 :=
    tensorClass_ae hK u
  have hV : ⇑V =ᵐ[cubicProductMeasure n] fun p => K p.1 * u p.2 :=
    (Lp.coeFn_compMeasurePreserving U _).trans
      ((Measure.measurePreserving_swap (μ := dm 3) (ν := dm n)).quasiMeasurePreserving.ae_eq_comp hU)
  have hW : ⇑W =ᵐ[cubicProductMeasure n] fun p => K p.1 * u (cubicIncoming j a b p) :=
    (Lp.coeFn_compMeasurePreserving V A).trans (A.quasiMeasurePreserving.ae_eq_comp hV)
  change ⇑(cubicMultiplier (cubicWeight_measurable Λ η ξ j a b)
    (cubicWeight_bound hΛ η ξ j a b) W) =ᵐ[_] _
  exact (cubicMultiplier_ae _ _ W).trans (hW.mono fun p hp =>
    congrArg (fun z => cubicWeight Λ η ξ j a b p * z) hp)


private abbrev CubicTermIndex (n : ℕ) := Fin 3 × Fin n × Component × Component

/-- The labelled product transfer adds each of the three centres once. -/
def anchoredCubicLabelled {n : ℕ} {K : Modes 3 → ℂ} (hK : MemLp K 2 (dm 3))
    {Λ : ℝ} (hΛ : 0 < Λ) (η : ℝ) : Lp ℂ 2 (dm n) →L[ℂ] Lp ℂ 2 (dm (3+n)) :=
  let e := joinEquiv 3 n
  let T := Lp.compMeasurePreservingₗᵢ ℂ e.symm ((cubicJoin_preserving n).symm e)
  T.toContinuousLinearMap.comp
    (∑ t : CubicTermIndex n, cubicProductTerm hK hΛ η t.1 t.2.1 t.2.2.1 t.2.2.2)

theorem anchoredCubicLabelled_read {n : ℕ} {K : Modes 3 → ℂ} (hK : MemLp K 2 (dm 3))
    {Λ : ℝ} (hΛ : 0 < Λ) (η : ℝ) (u : Lp ℂ 2 (dm n)) :
    ∀ᵐ p ∂cubicProductMeasure n, anchoredCubicLabelled hK hΛ η u (join p.1 p.2) =
      ∑ t : CubicTermIndex n, cubicWeight Λ η t.1 t.2.1 t.2.2.1 t.2.2.2 p *
        (K p.1 * u (cubicIncoming t.2.1 t.2.2.1 t.2.2.2 p)) := by
  let e := joinEquiv 3 n
  let he := cubicJoin_preserving n
  let V : CubicTermIndex n → Lp ℂ 2 (cubicProductMeasure n) :=
    fun t => cubicProductTerm hK hΛ η t.1 t.2.1 t.2.2.1 t.2.2.2 u
  let v := (∑ t, V t)
  have hS : ((∑ t : CubicTermIndex n, cubicProductTerm hK hΛ η
      t.1 t.2.1 t.2.2.1 t.2.2.2) u) = v := by simp [v, V]
  have hA : anchoredCubicLabelled hK hΛ η u =
      Lp.compMeasurePreserving e.symm (he.symm e) v := by
    unfold anchoredCubicLabelled
    rw [ContinuousLinearMap.comp_apply, hS]
    rfl
  have hPull := he.quasiMeasurePreserving.ae
    (Lp.coeFn_compMeasurePreserving v (he.symm e))
  have hV : ∀ᵐ p ∂cubicProductMeasure n, ∀ t : CubicTermIndex n,
      V t p = cubicWeight Λ η t.1 t.2.1 t.2.2.1 t.2.2.2 p *
        (K p.1 * u (cubicIncoming t.2.1 t.2.2.1 t.2.2.2 p)) :=
    ae_all_iff.mpr fun t => cubicProductTerm_ae hK hΛ η t.1 t.2.1 t.2.2.1 t.2.2.2 u
  filter_upwards [hPull, Lp.coeFn_fun_finsetSum Finset.univ V, hV] with p hp hsum hterm
  rw [hA, ← joinEquiv_apply p]
  change Lp.compMeasurePreserving e.symm (he.symm e) v (e p) = _
  change Lp.compMeasurePreserving e.symm (he.symm e) v (e p) = v (e.symm (e p)) at hp
  rw [hp, e.symm_apply_apply]
  exact hsum.trans (Finset.sum_congr rfl fun t _ => hterm t)

theorem cubicIncomingMomentum_sum {n : ℕ} (j : Fin n) (p : CubicProduct n) :
    (∑ l, cubicIncomingMomentum j p l) = (∑ l, (join p.1 p.2).1 l) := by
  change (∑ l : Fin n, (p.2.1 l + if l = j then cubicDefect p.1 else 0)) =
    (∑ l, Fin.append p.1.1 p.2.1 l)
  rw [Fin.sum_univ_add, Finset.sum_add_distrib]
  simp [cubicDefect, add_comm]

theorem cubicIncoming_spin {n : ℕ} (j : Fin n) (a b : Component) (p : CubicProduct n)
    (hb : p.2.2 j = b) : (cubicIncoming j a b p).2 = Function.update p.2.2 j a := by
  funext l
  by_cases hl : l = j
  · subst l
    simp [cubicIncoming, cubicSpinSwap, hb]
  · simp [cubicIncoming, cubicSpinSwap, hl]

open private hardMomentumEvent hardMomentumEvent_measurable
  from QG.Scalar.Fields.Transfers.MovingHardSpectatorConservation

theorem anchoredCubicLabelled_momentum {n : ℕ} {K : Modes 3 → ℂ} (hK : MemLp K 2 (dm 3))
    {Λ : ℝ} (hΛ : 0 < Λ) (η h : ℝ) {B : Set Space3} (hB : MeasurableSet B)
    (u : Lp ℂ 2 (dm n)) :
    anchoredCubicLabelled hK hΛ η (hardMomentumCut hB h n u) =
      hardMomentumCut hB h (3+n) (anchoredCubicLabelled hK hΛ η u) := by
  apply Lp.ext
  let e := joinEquiv 3 n
  let ei := (cubicJoin_preserving n).symm e
  let M := hardMomentumCut hB h n
  let A := anchoredCubicLabelled (n := n) hK hΛ η
  have hRead (v : Lp ℂ 2 (dm n)) :
      ∀ᵐ p ∂cubicProductMeasure n, A v (e p) =
        ∑ t : CubicTermIndex n, cubicWeight Λ η t.1 t.2.1 t.2.2.1 t.2.2.2 p *
          (K p.1 * v (cubicIncoming t.2.1 t.2.2.1 t.2.2.2 p)) := by
    simpa only [A, e, joinEquiv_apply] using anchoredCubicLabelled_read hK hΛ η v
  have hIn : ∀ᵐ p ∂cubicProductMeasure n, ∀ t : CubicTermIndex n,
      M u (cubicIncoming t.2.1 t.2.2.1 t.2.2.2 p) =
        (hardMomentumEvent h n B).indicator u (cubicIncoming t.2.1 t.2.2.1 t.2.2.2 p) := by
    refine ae_all_iff.mpr fun t => ?_
    exact ((Measure.quasiMeasurePreserving_snd (μ := dm 3)).comp
      (cubicShear_preserving t.2.1 t.2.2.1 t.2.2.2).quasiMeasurePreserving).ae
      (hardModeCut_ae (hardMomentumEvent_measurable hB h n) u)
  suffices hh : ∀ᵐ p ∂cubicProductMeasure n, A (M u) (e p) =
      hardMomentumCut hB h (3+n) (A u) (e p) by
    change ∀ᵐ p ∂dm (3+n), A (M u) p = hardMomentumCut hB h (3+n) (A u) p
    exact (ei.quasiMeasurePreserving.ae hh).mono fun p hp => by
      simpa only [e.apply_symm_apply] using hp
  have hOut := (cubicJoin_preserving n).quasiMeasurePreserving.ae
    (hardModeCut_ae (hardMomentumEvent_measurable hB h (3+n)) (A u))
  filter_upwards [hRead (M u), hRead u, hIn, hOut] with p hL hR hI hO
  change A (M u) (e p) =
    hardModeCut (hardMomentumEvent_measurable hB h (3+n)) (A u) (e p)
  change hardModeCut (hardMomentumEvent_measurable hB h (3+n)) (A u) (e p) =
    (hardMomentumEvent h (3+n) B).indicator (A u) (e p) at hO
  rw [hL, hO]
  have he (t : CubicTermIndex n) :
      cubicIncoming t.2.1 t.2.2.1 t.2.2.2 p ∈ hardMomentumEvent h n B ↔
        e p ∈ hardMomentumEvent h (3+n) B := by
    simp only [hardMomentumEvent, mem_ofPred_eq, freeTotal_space, ← Finset.smul_sum,
      cubicIncoming, e, joinEquiv_apply, cubicIncomingMomentum_sum]
  by_cases hp : e p ∈ hardMomentumEvent h (3+n) B
  · rw [indicator_of_mem hp, hR]
    exact Finset.sum_congr rfl fun t _ => by rw [hI t, indicator_of_mem ((he t).mpr hp)]
  · rw [indicator_of_notMem hp]
    apply Finset.sum_eq_zero
    intro t _
    rw [hI t, indicator_of_notMem (mt (he t).mp hp), mul_zero, mul_zero]

/-- The standard normalized symmetric Fock three-creation coefficient. -/
def cubicBoseCoefficient (n : ℕ) : ℝ :=
  Real.sqrt (((3+n).factorial : ℝ) / n.factorial)

def anchoredCubicFockRow {H : Hilbert} {h : ℝ} (F : Fock H h)
    {n : ℕ} {K : Modes 3 → ℂ} (hK : MemLp K 2 (dm 3))
    {Λ : ℝ} (hΛ : 0 < Λ) (η : ℝ) : Op H :=
  (cubicBoseCoefficient n : ℂ) • hardFockCollision F (anchoredCubicLabelled (n := n) hK hΛ η)

theorem anchoredCubicFockRow_count {H : Hilbert} {h : ℝ} (F : Fock H h)
    {n : ℕ} {K : Modes 3 → ℂ} (hK : MemLp K 2 (dm 3))
    {Λ : ℝ} (hΛ : 0 < Λ) (η : ℝ) :
    let A := anchoredCubicFockRow F (n := n) hK hΛ η
    (F.number.P {((3+n : ℕ) : ℝ)}).comp A = A ∧
      A.comp (F.number.P {(n : ℝ)}) = A := by
  obtain ⟨ho, hi⟩ := hardFockCollision_count F (anchoredCubicLabelled (n := n) hK hΛ η)
  simp only [anchoredCubicFockRow, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp, ho, hi, and_self]

theorem anchoredCubicFockRow_adjoint {H : Hilbert} {h : ℝ} (F : Fock H h)
    {n : ℕ} {K : Modes 3 → ℂ} (hK : MemLp K 2 (dm 3))
    {Λ : ℝ} (hΛ : 0 < Λ) (η : ℝ) :
    (anchoredCubicFockRow F (n := n) hK hΛ η).adjoint =
      (cubicBoseCoefficient n : ℂ) • hardFockCollision F (anchoredCubicLabelled (n := n) hK hΛ η).adjoint := by
  rw [anchoredCubicFockRow, map_smulₛₗ, Complex.conj_ofReal, hardFockCollision_adjoint]

/-- Only raising rows with both incoming and outgoing occupation in the count window. -/
def anchoredCubicRaising {H : Hilbert} {h : ℝ} (F : Fock H h) (N : ℕ)
    {K : Modes 3 → ℂ} (hK : MemLp K 2 (dm 3)) {Λ : ℝ} (hΛ : 0 < Λ) (η : ℝ) : Op H :=
  ∑ n ∈ Finset.range (N+1-3), anchoredCubicFockRow F (n := n) hK hΛ η

theorem mem_anchoredCubic_counts (N n : ℕ) : n ∈ Finset.range (N+1-3) ↔ 3+n ≤ N := by
  rw [Finset.mem_range]
  omega

/-- Take the whole Hilbert-space adjoint after the occupation, shift and
Fock compression. The supplied mixed plane action is self-adjoint. -/
def anchoredCubicShell {H : Hilbert} {h : ℝ} (F : Fock H h) (N : ℕ)
    {K : Modes 3 → ℂ} (hK : MemLp K 2 (dm 3)) {Λ : ℝ} (hΛ : 0 < Λ) (η : ℝ)
    (mixed : Op H) : Op H :=
  let A := anchoredCubicRaising F N hK hΛ η
  mixed + A + A.adjoint

theorem anchoredCubicShell_selfAdjoint {H : Hilbert} {h : ℝ} (F : Fock H h) (N : ℕ)
    {K : Modes 3 → ℂ} (hK : MemLp K 2 (dm 3)) {Λ : ℝ} (hΛ : 0 < Λ) (η : ℝ)
    {mixed : Op H} (hmixed : IsSelfAdjoint mixed) :
    IsSelfAdjoint (anchoredCubicShell F N hK hΛ η mixed) := by
  change star (mixed + anchoredCubicRaising F N hK hΛ η +
    star (anchoredCubicRaising F N hK hΛ η)) = _
  rw [star_add, star_add, hmixed.star_eq, star_star]
  unfold anchoredCubicShell
  change mixed + star (anchoredCubicRaising F N hK hΛ η) + _ =
    mixed + _ + star (anchoredCubicRaising F N hK hΛ η)
  abel

end QG.Scalar.Fields.OccupiedSandwich
