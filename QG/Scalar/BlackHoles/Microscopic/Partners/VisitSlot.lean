import QG.Scalar.BlackHoles.Microscopic.Partners.VisitContact
import QG.Boson.Actions
import QG.Boson.AmpSpace
import QG.Recognition.Total
import QG.Boson.Ordinary
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Coherent occupation coordinates for the slot-zero physical waves. -/

noncomputable section

open MeasureTheory Filter
open scoped Classical InnerProductSpace ENNReal ComplexConjugate Topology

namespace QG.Scalar.Microscopic

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Boson QG.Recognition

private def occupationCoefficient (z : ℂ) (n : ℕ) : ℂ :=
  z ^ n / (Real.sqrt n.factorial : ℂ)

private theorem occupationCoefficient_mul (z w : ℂ) (n : ℕ) :
    conj (occupationCoefficient z n) * occupationCoefficient w n =
      (conj z * w) ^ n / (n.factorial : ℂ) := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hden : (Real.sqrt n.factorial : ℂ) ^ 2 = (n.factorial : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hf.le, Complex.ofReal_natCast]
  simp only [occupationCoefficient, map_div₀, map_pow, Complex.conj_ofReal, div_mul_div_comm,
    ← mul_pow, ← pow_two, hden]

private theorem occupationCoefficient_hasSum (z w : ℂ) :
    HasSum (fun n => conj (occupationCoefficient z n) * occupationCoefficient w n)
      (Complex.exp (conj z * w)) := by
  simp_rw [occupationCoefficient_mul, Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp (conj z * w)

private theorem normSummable_product {α β : Type} {f : α → ℂ} {g : β → ℂ}
    (hf : Summable fun a => ‖f a‖) (hg : Summable fun b => ‖g b‖) :
    Summable fun p : α × β => ‖f p.1 * g p.2‖ := by
  simpa only [norm_mul] using hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

private theorem occupationCoefficient_normSummable (z w : ℂ) :
    Summable fun n => ‖conj (occupationCoefficient z n) * occupationCoefficient w n‖ := by
  simpa only [occupationCoefficient_mul, norm_div, norm_pow, Complex.norm_natCast] using
    (NormedSpace.expSeries_div_hasSum_exp ‖conj z * w‖).summable

private theorem finiteOccupation_hasSum_fin {n : ℕ} (z w : Fin n → ℂ) :
    HasSum (fun a : Fin n → ℕ => ∏ i, conj (occupationCoefficient (z i) (a i)) *
      occupationCoefficient (w i) (a i)) (Complex.exp (∑ i, conj (z i) * w i)) ∧
    Summable (fun a : Fin n → ℕ => ‖∏ i, conj (occupationCoefficient (z i) (a i)) *
      occupationCoefficient (w i) (a i)‖) := by
  induction n with
  | zero =>
      constructor
      · simp
      · exact (hasSum_fintype _).summable
  | succ n ih =>
      have h0 := occupationCoefficient_hasSum (z 0) (w 0)
      have ht := ih (fun i => z i.succ) (fun i => w i.succ)
      have hn := normSummable_product (occupationCoefficient_normSummable (z 0) (w 0)) ht.2
      have hs := h0.mul ht.1 hn.of_norm
      let e := Fin.consEquiv fun _ : Fin (n + 1) => ℕ
      refine ⟨e.hasSum_iff.mp ?_, e.summable_iff.mp ?_⟩
      · simpa only [e, Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, Complex.exp_add] using hs
      · simpa only [e, Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ] using hn

private theorem finiteOccupation_hasSum {ι : Type} [Fintype ι] (z w : ι → ℂ) :
    HasSum (fun a : ι → ℕ => ∏ i, conj (occupationCoefficient (z i) (a i)) *
      occupationCoefficient (w i) (a i)) (Complex.exp (∑ i, conj (z i) * w i)) := by
  let e := Fintype.equivFin ι
  let E := Equiv.arrowCongr e.symm (Equiv.refl ℕ)
  apply E.hasSum_iff.mp
  convert (finiteOccupation_hasSum_fin (fun i => z (e.symm i)) (fun i => w (e.symm i))).1 using 1
  · funext a
    simp only [Function.comp_apply, E, Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.symm_symm]
    exact Fintype.prod_equiv e _ _ (fun i => by rw [e.symm_apply_apply])
  · congr 1
    exact Fintype.sum_equiv e _ _ (fun i => by rw [e.symm_apply_apply])

private def occupationProduct {ι : Type} (z : ι → ℂ) (a : ι →₀ ℕ) : ℂ :=
  a.prod fun i n => occupationCoefficient (z i) n

private theorem occupationProduct_eq_zero {ι : Type} {z : ι → ℂ} {a : ι →₀ ℕ}
    {i : ι} (hi : i ∈ a.support) (hz : z i = 0) : occupationProduct z a = 0 := by
  refine Finset.prod_eq_zero hi ?_
  simp [occupationCoefficient, hz, Finsupp.mem_support_iff.mp hi]

private def finiteOccupation {ι M : Type} [Zero M] (s : Finset ι) (a : s → M) : ι →₀ M :=
  (Finsupp.equivFunOnFinite.symm a).embDomain (Function.Embedding.subtype (· ∈ s))

private theorem finiteOccupation_injective {ι M : Type} [Zero M] (s : Finset ι) :
    Function.Injective (finiteOccupation (M := M) s) :=
  (Finsupp.embDomain_injective _).comp Finsupp.equivFunOnFinite.symm.injective

private theorem finiteOccupation_range {ι : Type} {s : Finset ι} {a : ι →₀ ℕ} :
    a ∈ Set.range (finiteOccupation s) ↔ a.support ⊆ s := by
  constructor
  · rintro ⟨a, rfl⟩ i hi
    rw [finiteOccupation, Finsupp.support_embDomain] at hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  · intro ha
    refine ⟨fun i : s => a i, Finsupp.ext fun i => ?_⟩
    by_cases hi : i ∈ s
    · simpa [finiteOccupation, Finsupp.equivFunOnFinite] using
        Finsupp.embDomain_apply_self (Function.Embedding.subtype (· ∈ s))
          (Finsupp.equivFunOnFinite.symm (fun j : s => a j)) ⟨i, hi⟩
    · have hz : a i = 0 := Finsupp.notMem_support_iff.mp (fun h => hi (ha h))
      rw [hz]
      exact Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨j, rfl⟩; exact hi j.property)

private theorem occupationProduct_finiteOccupation {ι : Type} (s : Finset ι) (z : ι → ℂ)
    (a : s → ℕ) :
    occupationProduct z (finiteOccupation s a) = ∏ i : s, occupationCoefficient (z i) (a i) := by
  rw [occupationProduct, finiteOccupation, Finsupp.prod_embDomain, Finsupp.prod_fintype]
  all_goals simp [Finsupp.equivFunOnFinite, occupationCoefficient]

private theorem occupationProduct_hasSum {ι : Type} (s : Finset ι) (z w : ι → ℂ)
    (hz : ∀ i ∉ s, z i = 0) :
    HasSum (fun a : ι →₀ ℕ => conj (occupationProduct z a) * occupationProduct w a)
      (Complex.exp (∑ i : s, conj (z i) * w i)) := by
  refine ((finiteOccupation_injective s).hasSum_iff ?_).mp ?_
  · intro a ha
    have hs : ¬(a.support ⊆ s) := fun h => ha (finiteOccupation_range.mpr h)
    obtain ⟨i, hi, hsi⟩ := Finset.not_subset.mp hs
    rw [occupationProduct_eq_zero hi (hz i hsi), map_zero, zero_mul]
  · change HasSum (fun a : s → ℕ =>
      conj (occupationProduct z (finiteOccupation s a)) * occupationProduct w (finiteOccupation s a)) _
    simp only [occupationProduct_finiteOccupation, map_prod, ← Finset.prod_mul_distrib]
    exact finiteOccupation_hasSum _ _

private theorem occupationCoefficient_separating (q : ℕ → ℂ)
    (hq : ∀ z, HasSum (fun n => q n * occupationCoefficient z n) 0) : q = 0 := by
  have h (z : ℂ) : HasSum (fun n => (q n / (Real.sqrt n.factorial : ℂ)) * z ^ n) 0 := by
    simpa only [occupationCoefficient, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hq z
  funext n
  have hden : (Real.sqrt n.factorial : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact (div_eq_zero_iff.mp (power_coeff_zero h n)).resolve_right hden

private theorem finiteOccupation_separating_fin {n : ℕ} (q : (Fin n → ℕ) → ℂ)
    (hq : ∀ z : Fin n → ℂ, HasSum
      (fun a => q a * ∏ i, occupationCoefficient (z i) (a i)) 0) : q = 0 := by
  induction n with
  | zero =>
      funext a
      have hh := ((hq 0).unique (hasSum_unique _)).symm
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hh
      exact (congrArg q (Subsingleton.elim a _)).trans hh
  | succ n ih =>
      let e := Fin.consEquiv fun _ : Fin (n + 1) => ℕ
      have hprod (z : ℂ) (w : Fin n → ℂ) : HasSum
          (fun p : ℕ × (Fin n → ℕ) => (q (e p) * ∏ i, occupationCoefficient (w i) (p.2 i)) *
            occupationCoefficient z p.1) 0 := by
        refine (e.hasSum_iff.mpr (hq (Fin.cons z w))).congr_fun ?_
        rintro ⟨k, a⟩
        simp only [Function.comp_apply, e, Fin.consEquiv_apply, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ, mul_assoc, mul_comm]
      have hsep (w : Fin n → ℂ) (k : ℕ) :
          HasSum (fun a => q (e (k, a)) * ∏ i, occupationCoefficient (w i) (a i)) 0 := by
        let f (k : ℕ) (a : Fin n → ℕ) := q (e (k, a)) * ∏ i, occupationCoefficient (w i) (a i)
        have hf (l : ℕ) : Summable (f l) := by
          have hne : occupationCoefficient 1 l ≠ 0 := by
            exact div_ne_zero (by simp)
              (Complex.ofReal_ne_zero.mpr (by positivity))
          exact (summable_mul_right_iff hne).mp
            ((hprod 1 w).summable.comp_injective (Prod.mk_right_injective l))
        let b (l : ℕ) := ∑' a, f l a
        have hb (z : ℂ) : HasSum (fun l => b l * occupationCoefficient z l) 0 :=
          (hprod z w).prod_fiberwise (fun l => (hf l).hasSum.mul_right (occupationCoefficient z l))
        have hzero : b k = 0 := congrFun (occupationCoefficient_separating b hb) k
        have hs : HasSum (f k) (b k) := (hf k).hasSum
        rwa [hzero] at hs
      funext a
      let p := e.symm a
      have h := congrFun (ih (fun u => q (e (p.1, u))) (fun w => hsep w p.1)) p.2
      simpa [p] using h

private theorem finiteOccupation_separating {ι : Type} [Fintype ι] (q : (ι → ℕ) → ℂ)
    (hq : ∀ z : ι → ℂ, HasSum
      (fun a => q a * ∏ i, occupationCoefficient (z i) (a i)) 0) : q = 0 := by
  let e := Fintype.equivFin ι
  let E := Equiv.arrowCongr e (Equiv.refl ℕ)
  have he (z : Fin (Fintype.card ι) → ℂ) :
      HasSum (fun a => q (E.symm a) * ∏ i, occupationCoefficient (z i) (a i)) 0 := by
    apply E.hasSum_iff.mp
    refine (hq (fun i => z (e i))).congr_fun ?_
    intro a
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    congr 1
    exact (Fintype.prod_equiv e
      (fun i : ι => occupationCoefficient (z (e i)) (a i))
      (fun j : Fin (Fintype.card ι) => occupationCoefficient (z j) (E a j))
      (fun i => by simp [E, Equiv.arrowCongr_apply])).symm
  have h := finiteOccupation_separating_fin (fun a => q (E.symm a)) he
  funext a
  simpa using congrFun h (E a)

section OccupationModel

variable {ι : Type} {H : Hilbert}

private abbrev OccupationSpace (ι : Type) (H : Hilbert) := lp (fun _ : ι →₀ ℕ => H.E) 2

private def occupationVector (z : ι →₀ ℂ) (v : H.E) : OccupationSpace ι H :=
  ⟨fun a => occupationProduct z a • v, memℓp_gen (by
    have h := Complex.reCLM.hasSum
      (occupationProduct_hasSum z.support z z (fun i hi => Finsupp.notMem_support_iff.mp hi))
    simp only [Complex.reCLM_apply, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re] at h
    simpa only [norm_smul, mul_pow, ENNReal.toReal_ofNat, Real.rpow_two] using
      (h.mul_right (‖v‖ ^ 2)).summable)⟩

private theorem occupationVector_inner (z w : ι →₀ ℂ) (v u : H.E) :
    ⟪occupationVector z v, occupationVector w u⟫_ℂ =
      Complex.exp (∑ i : z.support, conj (z i) * w i) * ⟪v, u⟫_ℂ := by
  apply (lp.hasSum_inner (𝕜 := ℂ) _ _).unique
  apply ((occupationProduct_hasSum z.support z w
    (fun i hi => Finsupp.notMem_support_iff.mp hi)).mul_right ⟪v, u⟫_ℂ).congr_fun
  intro a
  change ⟪occupationProduct z a • v, occupationProduct w a • u⟫_ℂ = _
  simp only [inner_smul_left, inner_smul_right, mul_assoc, mul_left_comm]

private theorem occupationVector_separating (x : OccupationSpace ι H)
    (hx : ∀ (z : ι →₀ ℂ) (v : H.E), ⟪x, occupationVector z v⟫_ℂ = 0) :
    x = 0 := by
  apply lp.ext
  funext a
  change x a = 0
  let s := a.support
  have h (v : H.E) :
      ∀ z : s → ℂ, HasSum (fun n =>
        ⟪x (finiteOccupation s n), v⟫_ℂ * ∏ i, occupationCoefficient (z i) (n i)) 0 := by
    intro z
    let w := finiteOccupation s z
    have hs := lp.hasSum_inner (𝕜 := ℂ) x (occupationVector w v)
    rw [hx] at hs
    have hzero (b : ι →₀ ℕ) (hb : b ∉ Set.range (finiteOccupation s)) :
        ⟪x b, occupationVector w v b⟫_ℂ = 0 := by
      have hsub : ¬(b.support ⊆ s) := fun hsub => hb (finiteOccupation_range.mpr hsub)
      obtain ⟨i, hi, hsi⟩ := Finset.not_subset.mp hsub
      have hwi : w i = 0 :=
        Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨j, rfl⟩; exact hsi j.property)
      change ⟪x b, occupationProduct w b • v⟫_ℂ = 0
      rw [occupationProduct_eq_zero hi hwi, zero_smul, inner_zero_right]
    refine ((finiteOccupation_injective s).hasSum_iff hzero).mpr hs |>.congr_fun ?_
    intro n
    change _ = ⟪x (finiteOccupation s n), occupationProduct w (finiteOccupation s n) • v⟫_ℂ
    rw [inner_smul_right, occupationProduct_finiteOccupation, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    exact (Finsupp.embDomain_apply_self (Function.Embedding.subtype (· ∈ s))
      (Finsupp.equivFunOnFinite.symm z) i).symm
  have ha : a ∈ Set.range (finiteOccupation s) := finiteOccupation_range.mpr (fun _ h => h)
  obtain ⟨n, hn⟩ := ha
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have hz := congrFun (finiteOccupation_separating
    (fun n => ⟪x (finiteOccupation s n), x a⟫_ℂ) (h (x a))) n
  simpa only [hn, Pi.zero_apply] using hz

private theorem occupationVector_total {X : Type} (v : X → H.E) (hv : Total v) :
    Total (fun p : (ι →₀ ℂ) × X => occupationVector p.1 (v p.2)) := by
  rw [totalSpan, Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  apply occupationVector_separating
  intro z u
  let T : H.E →L[ℂ] OccupationSpace ι H := LinearMap.mkContinuous
    { toFun := occupationVector z
      map_add' u v := by
        apply lp.ext
        funext a
        exact smul_add _ _ _
      map_smul' a v := by
        apply lp.ext
        funext b
        exact smul_comm _ _ _ } (Real.sqrt
          ((Complex.exp (∑ i : z.support, conj (z i) * z i)).re)) (by
      intro v
      have hvv := occupationVector_inner z z v v
      have hn : ‖occupationVector z v‖ =
          Real.sqrt (Complex.exp (∑ i : z.support, conj (z i) * z i)).re * ‖v‖ := by
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hvv, inner_self_eq_norm_sq_to_K]
        simp only [RCLike.re_eq_complex_re, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      exact hn.le)
  have hu : ((innerSL ℂ x).comp T) u = 0 := by
    have ht := onTotal hv (T := (innerSL ℂ x).comp T) (U := 0) (by
      intro y
      simp only [zero_apply, ContinuousLinearMap.comp_apply]
      change ⟪x, occupationVector z (v y)⟫_ℂ = 0
      rw [← inner_conj_symm]
      have he : ⟪occupationVector z (v y), x⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hx _
          (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self (z, y))))
      rw [he, map_zero])
    exact DFunLike.congr_fun ht u
  exact hu

end OccupationModel

section Physical
variable {ι : Type} {K : Hilbert}

private theorem frameRep_amplitude {u : RealFrameAmbient}
    (hu : ∀ᵐ k ∂volume, Screen k (frameRep u k)) : Amplitude (frameRep u) :=
  ⟨fun i => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i).comp_memLp u, hu⟩

private theorem frameRep_screened_closed :
    IsClosed {u : RealFrameAmbient | Amplitude (frameRep u)} := by
  apply IsSeqClosed.isClosed
  intro u v hu hv
  obtain ⟨idx, -, hconv⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hscreen : ∀ᵐ k ∂volume, ∀ n, Screen k (frameRep (u (idx n)) k) :=
    ae_all_iff.mpr fun n => (hu (idx n)).2
  apply frameRep_amplitude
  filter_upwards [hconv, hscreen] with k hk hsk
  change frameRep v k ∈ {z : Fibre | Screen k z}
  refine (frame_screen_closed k).mem_of_tendsto
    (b := atTop) (f := fun n => frameRep (u (idx n)) k) ?_ (Eventually.of_forall hsk)
  exact tendsto_pi_nhds.mpr fun i =>
    (PiLp.continuous_apply 2 (fun _ : Component => ℂ) i).continuousAt.tendsto.comp hk

private theorem amplitude_ae {u v : Amp} (hu : Amplitude u) (h : u =ᵐ[volume] v) :
    Amplitude v := by
  refine ⟨fun i => (hu.1 i).ae_eq (h.fun_comp fun z => z i), ?_⟩
  filter_upwards [hu.2, h] with k hk he using he ▸ hk

private theorem ampLp_frameRep {u : RealFrameAmbient} (hu : Amplitude (frameRep u)) :
    ampLp (frameRep u) = u := frameRep_ext (frameRep_ampLp hu)

variable (e : ι → Amp) (he : ∀ i, Amplitude (e i))

abbrev portSum := Finsupp.linearCombination ℂ e

include he in
theorem portSum_valid (z : ι →₀ ℂ) : Amplitude (portSum e z) := by
  induction z using Finsupp.induction_linear with
  | zero =>
      rw [map_zero]
      exact zero_amplitude
  | add z w hz hw =>
      rw [map_add]
      exact amplitude_add hz hw
  | single i c =>
      rw [Finsupp.linearCombination_single]
      exact amplitude_smul c (he i)

include he in
private theorem ampLp_portSum (z : ι →₀ ℂ) :
    ampLp (portSum e z) = Finsupp.linearCombination ℂ (fun i => ampLp (e i)) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw =>
      rw [map_add, map_add, ampLp_add (portSum_valid e he z) (portSum_valid e he w), hz, hw]
  | single i c =>
      simp only [Finsupp.linearCombination_single, ampLp_smul c (he i)]

include he in
theorem pairAmp_portSum_right [DecidableEq ι]
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (i : ι) (z : ι →₀ ℂ) :
    pairAmp (e i) (portSum e z) = z i := by
  induction z using Finsupp.induction_linear with
  | zero => simp [pairAmp]
  | add z w hz hw =>
      rw [map_add, pair_add_right (portSum_valid e he z) (portSum_valid e he w) (he i), hz, hw]
      rfl
  | single j a =>
      rw [Finsupp.linearCombination_single, pair_smul_right, ho]
      by_cases h : i = j
      · subst j
        simp
      · simp [h]

include he in
private theorem pairAmp_portSum_left (z : ι →₀ ℂ) {f : Amp} (hf : Amplitude f) :
    pairAmp (portSum e z) f = ∑ i ∈ z.support, conj (z i) * pairAmp (e i) f := by
  rw [← ampLp_inner (portSum_valid e he z) hf, ampLp_portSum e he,
    Finsupp.linearCombination_apply, Finsupp.sum, sum_inner]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_left, ampLp_inner (he i) hf]

abbrev RemainderAmplitude := {f : ValidAmp // ∀ i, pairAmp (e i) f.val = 0}

private def visitRemainderSubmodule (S : Sectors K) : Submodule ℂ K.E :=
  (Submodule.span ℂ (Set.range (fun f : RemainderAmplitude e => S.expVec f.val.val))).topologicalClosure

private abbrev visitRemainder (S : Sectors K) : Hilbert where
  E := visitRemainderSubmodule e S
  complete := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private def remainderCoherent (S : Sectors K) (r : RemainderAmplitude e) :
    (visitRemainder e S).E :=
  ⟨S.expVec r.val.val, Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_range_self r))⟩

private theorem remainderCoherent_total (S : Sectors K) :
    Total (remainderCoherent e S) := by
  rw [totalSpan]
  apply dense_iff_closure_eq.mpr
  apply Set.eq_univ_of_forall
  intro v
  have h := v.property
  change v.val ∈ closure (Submodule.span ℂ
    (Set.range (fun f : RemainderAmplitude e => S.expVec f.val.val)) : Set K.E) at h
  have hemb : Topology.IsEmbedding (Subtype.val : (visitRemainder e S).E → K.E) :=
    Topology.IsEmbedding.subtypeVal
  let A : Set (visitRemainder e S).E := Submodule.span ℂ (Set.range (remainderCoherent e S))
  have heq := hemb.closure_eq_preimage_closure_image A
  change v ∈ closure A
  apply (congrArg (fun S => v ∈ S) heq).mpr
  apply closure_mono _ h
  change _ ⊆ (↑((Submodule.span ℂ (Set.range (remainderCoherent e S))).map
    (visitRemainderSubmodule e S).subtype) : Set K.E)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨remainderCoherent e S f, Submodule.subset_span (Set.mem_range_self f), rfl⟩

include he in
private theorem physicalApprox (f : Amp) (hf : Amplitude f) :
    ∃ (r : RemainderAmplitude e) (z : ℕ → (ι →₀ ℂ)),
      Tendsto (fun n => ampLp (portSum e (z n) + r.val.val)) atTop (𝓝 (ampLp f)) := by
  let W := Submodule.span ℂ (Set.range fun i => ampLp (e i))
  let P := W.topologicalClosure
  let p := P.starProjection (ampLp f)
  let u := ampLp f - p
  have hp : p ∈ P := P.starProjection_apply_mem _
  have hu : u ∈ Pᗮ := P.sub_starProjection_mem_orthogonal _
  have hW : (W : Set RealFrameAmbient) ⊆ {u | Amplitude (frameRep u)} := by
    change (↑(Submodule.span ℂ (Set.range fun i => ampLp (e i))) : Set RealFrameAmbient) ⊆ _
    rw [← Finsupp.range_linearCombination, LinearMap.coe_range]
    rintro _ ⟨z, rfl⟩
    rw [← ampLp_portSum e he]
    exact amplitude_ae (portSum_valid e he z) (frameRep_ampLp (portSum_valid e he z)).symm
  have hp_valid : Amplitude (frameRep p) := closure_minimal hW frameRep_screened_closed hp
  have hu_valid : Amplitude (frameRep u) :=
    amplitude_ae (amplitude_sub (amplitude_ae hf (frameRep_ampLp hf).symm) hp_valid)
      (by
        filter_upwards [Lp.coeFn_sub (ampLp f) p] with k hk
        exact (congrArg WithLp.ofLp hk).symm)
  let r : RemainderAmplitude e := ⟨⟨frameRep u, hu_valid⟩, fun i => by
    rw [← ampLp_inner (he i) hu_valid, ampLp_frameRep hu_valid]
    exact (Submodule.mem_orthogonal _ _).mp hu _
      (W.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self i)))⟩
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  have hy' (n : ℕ) : y n ∈ LinearMap.range (Finsupp.linearCombination ℂ (fun i => ampLp (e i))) := by
    rw [Finsupp.range_linearCombination]
    exact hy n
  choose z hz using hy'
  refine ⟨r, z, ?_⟩
  have htarget : p + u = ampLp f := by dsimp [u]; abel
  simpa only [ampLp_add (portSum_valid e he _) hu_valid, ampLp_portSum e he, hz,
    r, ampLp_frameRep hu_valid, htarget] using hlim.add_const u

def physicalCoherent (S : Sectors K) (p : (ι →₀ ℂ) × RemainderAmplitude e) : K.E :=
  S.expVec (portSum e p.1 + p.2.val.val)

include he in
theorem physicalCoherent_total (S : Sectors K) : Total (physicalCoherent e S) := by
  rw [totalSpan]
  apply Dense.of_closure
  apply S.expVec_total.mono
  change Submodule.span ℂ (S.expVec '' {f | Amplitude f}) ≤
    (Submodule.span ℂ (Set.range (physicalCoherent e S))).topologicalClosure
  apply Submodule.span_le.mpr
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨r, z, hz⟩ := physicalApprox e he f hf
  exact mem_closure_of_tendsto
    (S.expVec_tendsto (fun n => amplitude_add (portSum_valid e he (z n)) r.val.property) hf hz)
    (Eventually.of_forall fun n => Submodule.subset_span (Set.mem_range_self (z n, r)))

variable [DecidableEq ι] (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

include he ho in
private theorem visitCoordinates_exists (S : Sectors K) :
    ∃ T : K.E ≃ₗᵢ[ℂ] OccupationSpace ι (visitRemainder e S),
      ∀ p : (ι →₀ ℂ) × RemainderAmplitude e,
        T (physicalCoherent e S p) = occupationVector p.1 (remainderCoherent e S p.2) := by
  let : CompleteSpace (visitRemainder e S).E := (visitRemainder e S).complete
  apply totalEquiv (physicalCoherent_total e he S)
    (occupationVector_total (remainderCoherent e S) (remainderCoherent_total e S))
  ext ⟨z, r⟩ ⟨w, t⟩
  rw [Matrix.gram_apply, Matrix.gram_apply]
  change ⟪S.expVec (portSum e z + r.val.val), S.expVec (portSum e w + t.val.val)⟫_ℂ = _
  rw [occupationVector_inner]
  have hrw : pairAmp r.val.val (portSum e w) = 0 := by
    rw [← pair_conj, pairAmp_portSum_left e he w r.val.property]
    simp [r.property]
  have hzt : pairAmp (portSum e z) t.val.val = 0 := by
    rw [pairAmp_portSum_left e he z t.val.property]
    simp [t.property]
  have hz := portSum_valid e he z
  have hw := portSum_valid e he w
  rw [S.coherent_pair (amplitude_add hz r.val.property) (amplitude_add hw t.val.property),
    pair_add_left hz r.val.property (amplitude_add hw t.val.property),
    pair_add_right hw t.val.property hz, pair_add_right hw t.val.property r.val.property,
    hzt, hrw, add_zero, zero_add, Complex.exp_add, pairAmp_portSum_left e he z hw]
  simp_rw [pairAmp_portSum_right e he ho]
  rw [← Finset.sum_coe_sort z.support]
  congr 1
  exact (S.coherent_pair r.val.property t.val.property).symm

private def visitCoordinates (S : Sectors K) :
    K.E ≃ₗᵢ[ℂ] OccupationSpace ι (visitRemainder e S) :=
  (visitCoordinates_exists e he ho S).choose

private theorem visitCoordinates_coherent (S : Sectors K) (p : (ι →₀ ℂ) × RemainderAmplitude e) :
    visitCoordinates e he ho S (physicalCoherent e S p) =
      occupationVector p.1 (remainderCoherent e S p.2) :=
  (visitCoordinates_exists e he ho S).choose_spec p

include he ho in
private def modeInclusion (S : Sectors K) (a : ι →₀ ℕ) : Iso (visitRemainder e S) K :=
  let A : (visitRemainder e S).E →ₗᵢ[ℂ] OccupationSpace ι (visitRemainder e S) :=
    { toLinearMap := lp.lsingle (E := fun _ : ι →₀ ℕ => (visitRemainder e S).E) 2 a
      norm_map' := lp.norm_single (E := fun _ : ι →₀ ℕ => (visitRemainder e S).E)
        (by norm_num : 0 < (2 : ENNReal)) a }
  (visitCoordinates e he ho S).symm.toLinearIsometry.comp A

@[simp] private theorem modeInclusion_apply (S : Sectors K) (a : ι →₀ ℕ)
    (v : (visitRemainder e S).E) :
    modeInclusion e he ho S a v = (visitCoordinates e he ho S).symm (lp.single 2 a v) := rfl

private theorem modeInclusion_separate (S : Sectors K)
    (a b : ι →₀ ℕ) (h : a ≠ b) (v u : (visitRemainder e S).E) :
    ⟪modeInclusion e he ho S a v, modeInclusion e he ho S b u⟫_ℂ = 0 := by
  let T := visitCoordinates e he ho S
  change ⟪T.symm (lp.single 2 a v), T.symm (lp.single 2 b u)⟫_ℂ = 0
  rw [T.symm.inner_map_map, lp.inner_single_left, lp.single_apply_ne _ _ _ h, inner_zero_right]

private theorem modeInclusion_total (S : Sectors K) :
    Dense (Submodule.span ℂ (⋃ a, Set.range (modeInclusion e he ho S a)) : Set K.E) := by
  intro v
  let T := visitCoordinates e he ho S
  have hs := T.symm.toLinearIsometry.toContinuousLinearMap.hasSum
    (lp.hasSum_single ENNReal.ofNat_ne_top (T v))
  have hs' : HasSum (fun a => modeInclusion e he ho S a (T v a)) v := by
    change HasSum (fun a => T.symm (lp.single 2 a (T v a))) (T.symm (T v)) at hs
    rwa [T.symm_apply_apply] at hs
  refine mem_closure_of_tendsto hs' (Eventually.of_forall fun s =>
    Submodule.sum_mem _ fun a _ => Submodule.subset_span ?_)
  exact Set.mem_iUnion.mpr ⟨a, T v a, rfl⟩

private theorem modeInclusion_coherent_finite (S : Sectors K) (z : ι →₀ ℂ)
    (r : RemainderAmplitude e) (a : ι →₀ ℕ) (v : (visitRemainder e S).E) :
    ⟪modeInclusion e he ho S a v, physicalCoherent e S (z, r)⟫_ℂ =
      occupationProduct z a * ⟪v, remainderCoherent e S r⟫_ℂ := by
  let T := visitCoordinates e he ho S
  rw [← T.inner_map_map, modeInclusion_apply, T.apply_symm_apply, visitCoordinates_coherent,
    lp.inner_single_left]
  exact inner_smul_right _ _ _

private theorem modeInclusion_coherent (S : Sectors K) (f : Amp) (hf : Amplitude f)
    (a : ι →₀ ℕ) (v : (visitRemainder e S).E) :
    ⟪modeInclusion e he ho S a v, S.expVec f⟫_ℂ =
      occupationProduct (fun i => pairAmp (e i) f) a *
        ⟪modeInclusion e he ho S 0 v, S.expVec f⟫_ℂ := by
  obtain ⟨r, z, hz⟩ := physicalApprox e he f hf
  let y (n : ℕ) := portSum e (z n) + r.val.val
  have hy (n : ℕ) : Amplitude (y n) := amplitude_add (portSum_valid e he (z n)) r.val.property
  have hlim := S.expVec_tendsto hy hf hz
  have hcoef (i : ι) : Tendsto (fun n => z n i) atTop (𝓝 (pairAmp (e i) f)) := by
    have h := pair_tendsto (fun _ : ℕ => he i) hy (he i) hf tendsto_const_nhds hz
    simpa only [y, pair_add_right (portSum_valid e he _) r.val.property (he i),
      pairAmp_portSum_right e he ho, r.property, add_zero] using h
  have hprod : Tendsto (fun n => occupationProduct (z n) a) atTop
      (𝓝 (occupationProduct (fun i => pairAmp (e i) f) a)) := by
    exact tendsto_finsetProd _ fun i _ =>
      (((hcoef i).pow (a i)).div_const (Real.sqrt (a i).factorial : ℂ))
  have hfinite (n : ℕ) :
      ⟪modeInclusion e he ho S a v, S.expVec (y n)⟫_ℂ =
        occupationProduct (z n) a * ⟪modeInclusion e he ho S 0 v, S.expVec (y n)⟫_ℂ := by
    change ⟪_, physicalCoherent e S (z n, r)⟫_ℂ =
      _ * ⟪_, physicalCoherent e S (z n, r)⟫_ℂ
    rw [modeInclusion_coherent_finite, modeInclusion_coherent_finite]
    simp [occupationProduct]
  apply tendsto_nhds_unique
    ((tendsto_const_nhds (x := modeInclusion e he ho S a v)).inner (𝕜 := ℂ) hlim)
  simpa only [hfinite] using hprod.mul
    ((tendsto_const_nhds (x := modeInclusion e he ho S 0 v)).inner (𝕜 := ℂ) hlim)

end Physical

/-- A slot bin at positive frequency index. -/
abbrev VisitPositiveBin := {i : Bin // 0 < i.2}

private def positiveBinEmbedding : VisitPositiveBin ↪ Bin := Function.Embedding.subtype (fun i : Bin => 0 < i.2)

private def slotOccupation : VisitSlotWord ≃ (VisitPositiveBin →₀ ℕ) where
  toFun a := a.val.comapDomain positiveBinEmbedding positiveBinEmbedding.injective.injOn
  invFun n := ⟨n.embDomain positiveBinEmbedding, by
    intro i hi
    rw [Finsupp.support_embDomain] at hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact j.property⟩
  left_inv a := Subtype.ext
    (Finsupp.embDomain_comapDomain (fun i hi => ⟨⟨i, a.property i hi⟩, rfl⟩))
  right_inv n := Finsupp.comapDomain_embDomain _ n

/-- Express a positive-bin word in the unrestricted occupation coordinates. -/
abbrev visitPositiveOccupation := slotOccupation

private theorem slotOccupation_zero :
    slotOccupation ⟨0, by simp⟩ = 0 := by
  apply Finsupp.ext
  intro i
  exact (Finsupp.comapDomain_apply positiveBinEmbedding (0 : IdleLaw.Word) _ i)

private theorem slotOccupation_prod (a : VisitSlotWord) (z : Bin → ℂ) :
    occupationProduct (fun i : VisitPositiveBin => z i.val) (slotOccupation a) =
      a.val.prod (fun i n => occupationCoefficient (z i) n) := by
  have h := congrArg Subtype.val (slotOccupation.left_inv a)
  change Finsupp.embDomain positiveBinEmbedding (slotOccupation a) = a.val at h
  rw [← h, Finsupp.prod_embDomain]
  rfl

theorem visitPositiveOccupation_prod (a : VisitSlotWord) (z : Bin → ℂ) :
    (visitPositiveOccupation a).prod (fun i n => z i.val ^ n / (Real.sqrt n.factorial : ℂ)) =
      a.val.prod (fun i n => z i ^ n / (Real.sqrt n.factorial : ℂ)) :=
  slotOccupation_prod a z

variable {s : IdleLaw.Setting} {c : Constants} (x : Realized c) (H : Harmonics) (d : Mesh s)

private abbrev slotWave (i : VisitPositiveBin) : Amp := IdleLaw.wave c H d i.val 0

def visitSectors : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

theorem visitSectors_expVec (f : Amp) (hf : Amplitude f) :
    (visitSectors x).expVec f = x.F.expVec f := by
  apply (visitSectors x).ext
  intro n
  exact ((visitSectors x).exponential hf n).trans (x.F.exponential f hf n).symm

variable (hvalid : ∀ i : VisitPositiveBin, Amplitude (IdleLaw.wave c H d i.val 0))
  (horthogonal : ∀ i j : VisitPositiveBin,
    pairAmp (IdleLaw.wave c H d i.val 0) (IdleLaw.wave c H d j.val 0) =
      if i = j then 1 else 0)

/-- Complete occupation columns on the physical Fock space for a supplied
orthonormal family of the positive-frequency slot-zero waves. -/
def visitSlot : QG.ScalarModel.Columns x.H VisitSlotWord where
  rem := visitRemainder (slotWave H d) (visitSectors x)
  V a := modeInclusion (slotWave H d) hvalid horthogonal (visitSectors x) (slotOccupation a)
  orthogonal a b h v u := modeInclusion_separate (slotWave H d) hvalid horthogonal _ _ _
    (fun eq => h (slotOccupation.injective eq)) v u
  total := by
    have ht := modeInclusion_total (slotWave H d) hvalid horthogonal (visitSectors x)
    apply ht.mono
    apply Submodule.span_mono
    intro v hv
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hv
    exact Set.mem_iUnion.mpr ⟨slotOccupation.symm a, by simpa using ha⟩

/-- The coherent coefficients of the physical slot columns give the exact
allocation in `Walk`, including the common zero-word remainder. -/
theorem visitSlot_allocation (ν : VisitSlotWord) (f : Amp) (hf : Amplitude f)
    (v : (visitSlot x H d hvalid horthogonal).rem.E) :
    ⟪(visitSlot x H d hvalid horthogonal).V ν v, x.F.expVec f⟫_ℂ =
      insertions c H d f ν.val *
        ⟪(visitSlot x H d hvalid horthogonal).V ⟨0, by simp⟩ v, x.F.expVec f⟫_ℂ := by
  rw [← visitSectors_expVec x f hf]
  change ⟪modeInclusion (slotWave H d) hvalid horthogonal (visitSectors x) (slotOccupation ν) v,
    (visitSectors x).expVec f⟫_ℂ = insertions c H d f ν.val *
      ⟪modeInclusion (slotWave H d) hvalid horthogonal (visitSectors x) (slotOccupation ⟨0, _⟩) v,
        (visitSectors x).expVec f⟫_ℂ
  rw [slotOccupation_zero]
  calc
    _ = occupationProduct (fun i => pairAmp (slotWave H d i) f) (slotOccupation ν) *
        ⟪modeInclusion (slotWave H d) hvalid horthogonal (visitSectors x) 0 v,
          (visitSectors x).expVec f⟫_ℂ :=
      modeInclusion_coherent (slotWave H d) hvalid horthogonal (visitSectors x) f hf (slotOccupation ν) v
    _ = _ := congrArg (fun z => z * _) (slotOccupation_prod ν
      (fun i => pairAmp (IdleLaw.wave c H d i 0) f))


section OccupationCoordinates

variable {ι : Type} {K : Hilbert} [DecidableEq ι] (S : Sectors K) (e : ι → Amp)
  (he : ∀ i, Amplitude (e i)) (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

/-- Physical occupation columns for the prescribed orthonormal list.
The remainder is the Fock factor orthogonal to the entire list. -/
def visitOccupationColumns : Columns K (ι →₀ ℕ) where
  rem := visitRemainder e S
  V := modeInclusion e he ho S
  orthogonal := modeInclusion_separate e he ho S
  total := modeInclusion_total e he ho S

/-- The coherent coefficient of a prescribed occupation word. -/
def visitOccupationCoefficient (z : ι → ℂ) (a : ι →₀ ℕ) : ℂ :=
  occupationProduct z a

/-- On coherent tests each occupied mode contributes its literal monomial. -/
theorem visitOccupation_allocation (f : Amp) (hf : Amplitude f) (a : ι →₀ ℕ)
    (v : (visitOccupationColumns S e he ho).rem.E) :
    ⟪(visitOccupationColumns S e he ho).V a v, S.expVec f⟫_ℂ =
      visitOccupationCoefficient (fun i => pairAmp (e i) f) a *
        ⟪(visitOccupationColumns S e he ho).V 0 v, S.expVec f⟫_ℂ :=
  modeInclusion_coherent e he ho S f hf a v

private def occupationVacuum : (visitOccupationColumns S e he ho).rem.E :=
  remainderCoherent e S ⟨⟨0, zero_amplitude⟩, fun i => by simp [pairAmp]⟩

/-- A pure occupation with an empty spectator, in the original Fock space. -/
def visitOccupationVector (a : ι →₀ ℕ) : K.E :=
  (visitOccupationColumns S e he ho).V a (occupationVacuum S e he ho)

theorem visitOccupationVector_zero :
    visitOccupationVector S e he ho 0 = S.expVec 0 := by
  let r : RemainderAmplitude e := ⟨⟨0, zero_amplitude⟩, fun i => by simp [pairAmp]⟩
  have hr : physicalCoherent e S (0, r) = S.expVec 0 := by
    simp [physicalCoherent, r, portSum]
  have hc := visitCoordinates_coherent e he ho S (0, r)
  rw [hr] at hc
  have hz : occupationVector 0 (remainderCoherent e S r) =
      lp.single (E := fun _ : ι →₀ ℕ => (visitRemainder e S).E) 2 0 (remainderCoherent e S r) := by
    ext a
    by_cases ha : a = 0
    · subst a
      simp [occupationVector, occupationProduct]
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ha
      have hz' : occupationProduct (0 : ι → ℂ) a = 0 :=
        occupationProduct_eq_zero hi (by simp)
      simp [occupationVector, hz', ha]
  change modeInclusion e he ho S 0 (remainderCoherent e S r) = _
  rw [modeInclusion_apply, ← hz, ← hc, LinearIsometryEquiv.symm_apply_apply]

theorem visitOccupationVector_inner (a b : ι →₀ ℕ) :
    ⟪visitOccupationVector S e he ho a, visitOccupationVector S e he ho b⟫_ℂ =
      if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b
    have hc : ⟪occupationVacuum S e he ho, occupationVacuum S e he ho⟫_ℂ = 1 := by
      change ⟪S.expVec 0, S.expVec 0⟫_ℂ = 1
      rw [S.coherent_pair zero_amplitude zero_amplitude]
      simp [pairAmp]
    rw [visitOccupationVector, (visitOccupationColumns S e he ho).V a |>.inner_map_map, hc, ite_eq_left rfl]
  · rw [ite_eq_right h]
    exact (visitOccupationColumns S e he ho).orthogonal a b h _ _

theorem visitOccupationVector_coherent (f : Amp) (hf : Amplitude f) (a : ι →₀ ℕ) :
    ⟪S.expVec f, visitOccupationVector S e he ho a⟫_ℂ =
      conj (visitOccupationCoefficient (fun i => pairAmp (e i) f) a) := by
  have h := visitOccupation_allocation S e he ho f hf a (occupationVacuum S e he ho)
  change ⟪visitOccupationVector S e he ho a, S.expVec f⟫_ℂ = _ *
    ⟪visitOccupationVector S e he ho 0, S.expVec f⟫_ℂ at h
  have hz : ⟪S.expVec (0 : Amp), S.expVec f⟫_ℂ = 1 := by
    rw [S.coherent_pair zero_amplitude hf]
    simp [pairAmp]
  rw [visitOccupationVector_zero, hz, mul_one] at h
  rw [← inner_conj_symm, h]

/-- The Fock span of modes selected from the list, with the entire
orthogonal complement retained. -/
def visitCoherentSubspace (p : ι → Prop) : Submodule ℂ K.E :=
  (Submodule.span ℂ {v | ∃ f, Amplitude f ∧
    (∀ i, ¬p i → pairAmp (e i) f = 0) ∧ v = S.expVec f}).topologicalClosure

/-- The same span in occupation coordinates. -/
def visitOccupationSubspace (p : ι → Prop) : Submodule ℂ K.E :=
  (Submodule.span ℂ {v | ∃ a : ι →₀ ℕ, (∀ i ∈ a.support, p i) ∧
    v ∈ Set.range ((visitOccupationColumns S e he ho).V a)}).topologicalClosure

private theorem coordinate_column_inner (a : ι →₀ ℕ) (v : K.E) (w : (visitRemainder e S).E) :
    ⟪modeInclusion e he ho S a w, v⟫_ℂ =
      ⟪w, visitCoordinates e he ho S v a⟫_ℂ := by
  let T := visitCoordinates e he ho S
  rw [← T.inner_map_map, modeInclusion_apply, T.apply_symm_apply, lp.inner_single_left]

private theorem coordinate_allowed_mem (p : ι → Prop) (v : K.E)
    (hz : ∀ a : ι →₀ ℕ, ¬(∀ i ∈ a.support, p i) → visitCoordinates e he ho S v a = 0) :
    v ∈ visitOccupationSubspace S e he ho p := by
  let T := visitCoordinates e he ho S
  have hs := T.symm.toLinearIsometry.toContinuousLinearMap.hasSum
    (lp.hasSum_single ENNReal.ofNat_ne_top (T v))
  have heq : HasSum (fun a => modeInclusion e he ho S a (T v a)) v := by
    change HasSum (fun a => T.symm (lp.single 2 a (T v a))) (T.symm (T v)) at hs
    rwa [T.symm_apply_apply] at hs
  apply mem_closure_of_tendsto heq
  apply Eventually.of_forall
  intro A
  apply Submodule.sum_mem
  intro a _
  by_cases h : ∀ i ∈ a.support, p i
  · exact Submodule.subset_span ⟨a, h, _, rfl⟩
  · have hh : T v a = 0 := hz a h
    rw [hh, map_zero]
    exact Submodule.zero_mem _

private theorem orthogonal_closedSpan {A : Set K.E} {v : K.E}
    (h : ∀ a ∈ A, ⟪a,v⟫_ℂ = 0) :
    v ∈ (Submodule.span ℂ A).topologicalClosureᗮ := by
  rw [Submodule.mem_orthogonal]
  intro a ha
  have hsub : Submodule.span ℂ A ≤ (innerSL ℂ v).ker := by
    apply Submodule.span_le.mpr
    intro b hb
    change ⟪v,b⟫_ℂ = 0
    rw [← inner_conj_symm, h b hb, map_zero]
  have hb := closure_minimal hsub (ContinuousLinearMap.isClosed_ker (innerSL ℂ v)) ha
  change ⟪v,a⟫_ℂ = 0 at hb
  rw [← inner_conj_symm, hb, map_zero]

private theorem visitCoherentSubspace_le (p : ι → Prop) :
    visitCoherentSubspace S e p ≤ visitOccupationSubspace S e he ho p := by
  apply closure_minimal _ (Submodule.isClosed_topologicalClosure _)
  apply Submodule.span_le.mpr
  rintro _ ⟨f, hf, hcut, rfl⟩
  apply coordinate_allowed_mem
  intro a ha
  push Not at ha
  obtain ⟨i, hi, hpi⟩ := ha
  have hz := occupationProduct_eq_zero (z := fun i => pairAmp (e i) f) hi (hcut i hpi)
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← coordinate_column_inner, modeInclusion_coherent e he ho S f hf a, hz, zero_mul]

include he ho in
private theorem visitCoherent_filter_mem (p : ι → Prop) (z : ι →₀ ℂ) (r : RemainderAmplitude e) :
    physicalCoherent e S (z.filter p, r) ∈ visitCoherentSubspace S e p := by
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨portSum e (z.filter p) + r.val.val, amplitude_add (portSum_valid e he _) r.val.property, ?_, rfl⟩)
  intro i hi
  rw [pair_add_right (portSum_valid e he _) r.val.property (he i),
    pairAmp_portSum_right e he ho, r.property, add_zero]
  exact Finsupp.filter_apply_neg _ _ hi

private theorem visitCoherent_filter_sub_orthogonal (p : ι → Prop)
    (z : ι →₀ ℂ) (r : RemainderAmplitude e) :
    physicalCoherent e S (z, r) - physicalCoherent e S (z.filter p, r) ∈
      (visitOccupationSubspace S e he ho p)ᗮ := by
  apply orthogonal_closedSpan
  rintro _ ⟨a, ha, v, rfl⟩
  change (visitRemainder e S).E at v
  change ⟪modeInclusion e he ho S a v, _⟫_ℂ = 0
  rw [inner_sub_right, modeInclusion_coherent_finite, modeInclusion_coherent_finite, sub_eq_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  change occupationCoefficient (z i) (a i) = occupationCoefficient ((z.filter p) i) (a i)
  rw [Finsupp.filter_apply_pos _ _ (ha i hi)]

/-- Vacuum on an arbitrary subset of the list is equivalent to having
no occupation in those modes. This equivalence keeps the same complement. -/
theorem visitOccupationSubspace_eq (p : ι → Prop) :
    visitOccupationSubspace S e he ho p = visitCoherentSubspace S e p := by
  let Z := visitOccupationSubspace S e he ho p
  let Y := visitCoherentSubspace S e p
  have hZ : IsClosed (Z : Set K.E) := Submodule.isClosed_topologicalClosure _
  have hY : IsClosed (Y : Set K.E) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace Z := hZ.completeSpace_coe
  have hYZ : Y ≤ Z := visitCoherentSubspace_le S e he ho p
  apply le_antisymm _ hYZ
  intro v hv
  have hpre : IsClosed ((Y.comap Z.starProjection.toLinearMap : Submodule ℂ K.E) : Set K.E) :=
    hY.preimage Z.starProjection.continuous
  have hle : Submodule.span ℂ (Set.range (physicalCoherent e S)) ≤
      Y.comap Z.starProjection.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨z, r⟩, rfl⟩
    change Z.starProjection (physicalCoherent e S (z, r)) ∈ Y
    have hm := visitCoherent_filter_mem S e he ho p z r
    rw [Submodule.eq_starProjection_of_mem_orthogonal (hYZ hm)
      (visitCoherent_filter_sub_orthogonal S e he ho p z r)]
    exact hm
  have hd := (totalSpan _).mp (physicalCoherent_total e he S)
  have hv' := closure_minimal hle hpre (hd v)
  change Z.starProjection v ∈ Y at hv'
  rwa [Submodule.starProjection_eq_self_iff.mpr hv] at hv'

private instance (p : ι → Prop) : CompleteSpace (visitCoherentSubspace S e p) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Orthogonal projection onto the closed coherent span of the allowed modes
and the full complementary one-particle space. -/
def visitCoherentProjection (p : ι → Prop) : K.E →L[ℂ] K.E :=
  (visitCoherentSubspace S e p).starProjection

include he ho in
theorem visitCoherentProjection_filter (p : ι → Prop) (z : ι →₀ ℂ) (r : RemainderAmplitude e) :
    visitCoherentProjection S e p (physicalCoherent e S (z, r)) =
      physicalCoherent e S (z.filter p, r) := by
  unfold visitCoherentProjection
  apply Submodule.eq_starProjection_of_mem_orthogonal (visitCoherent_filter_mem S e he ho p z r)
  rw [← visitOccupationSubspace_eq S e he ho p]
  exact visitCoherent_filter_sub_orthogonal S e he ho p z r

omit [DecidableEq ι] in
theorem visitCoherentProjection_inner (p : ι → Prop) (v w : K.E) :
    ⟪visitCoherentProjection S e p v, w⟫_ℂ = ⟪v, visitCoherentProjection S e p w⟫_ℂ := by
  unfold visitCoherentProjection
  exact Submodule.inner_starProjection_left_eq_right _ _ _

omit [DecidableEq ι] in
theorem visitCoherentProjection_eq_self (p : ι → Prop) (v : K.E) :
    visitCoherentProjection S e p v = v ↔ v ∈ visitCoherentSubspace S e p := by
  unfold visitCoherentProjection
  exact Submodule.starProjection_eq_self_iff

include he ho in
theorem visitCoherentProjection_commute (p q : ι → Prop) :
    (visitCoherentProjection S e p).comp (visitCoherentProjection S e q) =
      (visitCoherentProjection S e q).comp (visitCoherentProjection S e p) := by
  apply onTotal (physicalCoherent_total e he S)
  rintro ⟨z, r⟩
  simp only [ContinuousLinearMap.comp_apply, visitCoherentProjection_filter S e he ho]
  apply congrArg (fun w => physicalCoherent e S (w, r))
  ext i
  by_cases hp : p i <;> by_cases hq : q i <;> simp [hp, hq]

end OccupationCoordinates

/-- The zero column for the canonical contact slot consists of the
closed coherent span with vacuum in all slot-zero modes. -/
theorem visitSlot_zero_range {s : IdleLaw.Setting} {c : Constants} (x : Realized c)
    (H : Harmonics) (d : Mesh s)
    (hvalid : ∀ i : VisitPositiveBin, Amplitude (IdleLaw.wave c H d i.val 0))
    (horthogonal : ∀ i j : VisitPositiveBin,
      pairAmp (IdleLaw.wave c H d i.val 0) (IdleLaw.wave c H d j.val 0) =
        if i = j then 1 else 0) :
    Set.range ((visitSlot x H d hvalid horthogonal).V ⟨0, by simp⟩) =
      (Submodule.span ℂ {v | ∃ f, Amplitude f ∧
        (∀ i : VisitPositiveBin, pairAmp (IdleLaw.wave c H d i.val 0) f = 0) ∧
        v = x.F.expVec f}).topologicalClosure := by
  let S := visitSectors x
  let e := slotWave (c := c) H d
  let V := (visitOccupationColumns S e hvalid horthogonal).V 0
  have hclosed : IsClosed (Set.range V) :=
    V.isometry.antilipschitzWith.isClosed_range V.isometry.uniformContinuous
  have he : visitOccupationSubspace S e hvalid horthogonal (fun _ => False) = (LinearMap.range V.toLinearMap).topologicalClosure := by
    unfold visitOccupationSubspace
    congr 1
    rw [← Submodule.span_eq (LinearMap.range V.toLinearMap)]
    congr 1
    ext v
    constructor
    · rintro ⟨a, ha, w, rfl⟩
      have hz : a = 0 := Finsupp.support_eq_empty.mp (Finset.eq_empty_iff_forall_notMem.mpr ha)
      subst a
      exact ⟨w, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨0, by simp, w, rfl⟩
  have hh := visitOccupationSubspace_eq S e hvalid horthogonal (fun _ => False)
  rw [he, hclosed.submodule_topologicalClosure_eq] at hh
  have hs : (Submodule.span ℂ {v | ∃ f, Amplitude f ∧
      (∀ i : VisitPositiveBin, pairAmp (IdleLaw.wave c H d i.val 0) f = 0) ∧
      v = x.F.expVec f}).topologicalClosure = visitCoherentSubspace S e (fun _ => False) := by
    unfold visitCoherentSubspace
    congr 2
    ext v
    simp only [Set.mem_ofPred_eq, not_false_eq_true, forall_const]
    exact exists_congr fun f => and_congr_right fun hf =>
      and_congr_right fun _ => by rw [visitSectors_expVec x f hf]
  rw [hs, ← hh]
  change Set.range (modeInclusion e hvalid horthogonal S (slotOccupation ⟨0, _⟩)) = Set.range V
  rw [slotOccupation_zero]
  rfl

end QG.Scalar.Microscopic
