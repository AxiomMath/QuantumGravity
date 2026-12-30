import QG.Scalar.Measurements.Area.LowBlock.Shell
import QG.Scalar.Measurements.Area.LowBlock.Substitute
import QG.Scalar.Measurements.Area.LowBlock.CartesianExpansion
import QG.Scalar.Measurements.Area.LowBlock.Support

/-! Product probes for the scaled Cartesian symbol. They use the same
shell list as the physical marked entry. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Measurements.Area.LowBlock
open ScalarModel Boson Boson.Removal QG.Scalar.Binding.ReceiptWickExteriorSlice
open scoped Classical

open private mixedNormalization screenedRatio_smul from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice

set_option maxHeartbeats 1200000

variable {L R t : ℝ} {d : ℕ}

def scalarPacket (t : ℝ) (m : CartIndex d) (k : Space3) : ℂ :=
  (((t * Real.sqrt t)⁻¹ * firstWindow (t⁻¹ • k) : ℝ) : ℂ) * fourierMonomial m (t⁻¹ • k)

def packetPhase (m : CartIndex d) : ℂ :=
  if Even (∑ i, (m i : ℕ)) then 1 else Complex.I

theorem packetPhase_norm (m : CartIndex d) : ‖packetPhase m‖ = 1 := by
  unfold packetPhase
  split <;> simp

def boxProbe (R t : ℝ) (m : CartIndex d) (k : Space3) : ℂ :=
  if bandBox R t k then (cartMonomial m (t⁻¹ • k) : ℂ) else 0

theorem bandBox_measurable (R t : ℝ) : MeasurableSet {k | bandBox R t k} :=
  (measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)

theorem bandBox_compact (R t : ℝ) : IsCompact {k | bandBox R t k} := by
  refine (isCompact_closedBall (0 : Space3) (R*t)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) ?_
  intro k hk
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hk.2

theorem boxProbe_mem (R t : ℝ) (m : CartIndex d) : MemLp (boxProbe R t m) 2 volume := by
  let f (k : Space3) : ℂ := (cartMonomial m (t⁻¹ • k) : ℂ)
  have hf : Continuous f :=
    Complex.continuous_ofReal.comp ((cartMonomial_continuous m).comp
      (show Continuous (fun k : Space3 => t⁻¹ • k) by fun_prop))
  change MemLp ({k | bandBox R t k}.indicator f) 2 volume
  rw [memLp_indicator_iff_restrict (bandBox_measurable R t).nullMeasurableSet]
  have hK := bandBox_compact R t
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  let : IsFiniteMeasure (volume.restrict {k | bandBox R t k}) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  apply MemLp.of_bound hf.measurable.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (bandBox_measurable R t)] with k hk using hC k hk

def separatedKernel (R t : ℝ) {D : ℕ} (q : CartIndex D → CartIndex D → ℂ)
    (p : MomentumPair) : ℂ :=
  ∑ a, ∑ b, q a b * boxProbe R t a p.1 * boxProbe R t b p.2

private theorem separated_eval (R t : ℝ) {D : ℕ} {P : PairPolynomial}
    (hP : P.totalDegree ≤ D) (z : ℂ) :
    ∃ q : CartIndex D → CartIndex D → ℂ, ∀ p : MomentumPair,
      separatedKernel R t q p = if bandBox R t p.1 ∧ bandBox R t p.2 then
        z * (MvPolynomial.eval (pairPoint (t⁻¹ • p.1) (t⁻¹ • p.2)) P : ℂ) else 0 := by
  obtain ⟨c,hc⟩ := exists_cartesian_expansion hP
  refine ⟨fun a b => z * (c a b : ℂ), fun p => ?_⟩
  by_cases h₁ : bandBox R t p.1
  · by_cases h₂ : bandBox R t p.2
    · simp only [separatedKernel,boxProbe,h₁,h₂,and_self,ite_true,pairPoint,← hc,
        Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,mul_assoc]
    · simp [separatedKernel,boxProbe,h₂]
  · simp [separatedKernel,boxProbe,h₁]

def entryFactor (c : Constants) (t : ℝ) (m : CartIndex d) : ℂ :=
  ((-2*mixedNormalization c / t^2 : ℝ) : ℂ) * packetPhase m

theorem markedEntry_scaled (c : Constants) (cut : ShearCut) (L : ℝ) (ht : 0 < t)
    (m : CartIndex d) {f : Amp} (i j : Axis) (x y : Space3)
    (h : f (-(t • x) - t • y) sc = scalarPacket t m (-(t • x)-t • y)) :
    markedEntry c cut L f i j (t • x,t • y) = entryFactor c t m *
      (((-x-y) i * (-x-y) j * cartMonomial m (-x-y) * radialKernel cut L t x y : ℝ) : ℂ) := by
  have he : -(t • x)-t • y = t • (-x-y) := by rw [smul_sub,smul_neg]
  have hd : -(-x-y)-y = x := by abel
  rw [he] at h
  simp only [markedEntry,h,scalarPacket,he,inv_smul_smul₀ ht.ne',screenedRatio_smul ht]
  have hd₁ : (Real.sqrt t)⁻¹ * (t * Real.sqrt t)⁻¹ = (t^2)⁻¹ := by
    rw [← mul_inv, mul_left_comm, ← pow_two,Real.sq_sqrt ht.le,pow_two]
  rw [screenedRatio,hd,show ‖-x-y‖*‖y‖*‖x‖ = ‖x‖*‖y‖*‖-x-y‖ by ring,
    show ‖-x-y‖+‖y‖+‖x‖ = ‖x‖+‖y‖+‖-x-y‖ by ring]
  unfold radialKernel entryFactor
  rw [show fourierMonomial m (-x-y) = packetPhase m * (cartMonomial m (-x-y) : ℂ) from rfl]
  simp only [div_eq_mul_inv,← hd₁]
  push_cast
  ring

theorem box_relative (ht : 0 < t) (v : Space3) :
    bandBox R t v ↔ relativeBox R (t⁻¹ • v) := by
  rw [← bandBox_iff ht,smul_inv_smul₀ ht.ne']

private theorem exact_placement_box {cut : ShearCut} (b : BandScale cut L R t)
    (p : MomentumPair) (hw : labWeight cut L p ≠ 0)
    (m : CartIndex d) (hm : scalarPacket t m (-p.1-p.2) ≠ 0) :
    bandBox R t p.1 ∧ bandBox R t p.2 := by
  have hx : firstWindow (t⁻¹ • (-p.1-p.2)) ≠ 0 := by
    intro h; exact hm (by simp [scalarPacket,h])
  have h := bandCore_smul b.pos (x := t⁻¹ • (-p.1-p.2))
    (by constructor <;> linarith [firstWindow_ring hx])
  rw [smul_inv_smul₀ b.pos.ne'] at h
  exact b.placement_box p hw h

private theorem entryFactor_le (c : Constants) {cut : ShearCut} (b : BandScale cut L R t)
    (hc : |2*mixedNormalization c| ≤ Real.exp R) (m : CartIndex d) :
    ‖entryFactor c t m‖ ≤ Real.exp (5*R) := by
  rw [entryFactor,norm_mul,packetPhase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_div,neg_mul,abs_neg,abs_of_nonneg (sq_nonneg t)]
  refine (div_le_div_of_nonneg_right hc (sq_nonneg _)).trans ?_
  rw [div_le_iff₀ (pow_pos b.pos 2), ← Real.exp_log b.pos, ← Real.exp_nat_mul, ← Real.exp_add,
    Real.exp_le_exp]
  push_cast
  nlinarith only [Real.sq_sqrt b.Rpos.le,b.lo,sq_nonneg (Real.sqrt R-1),b.large]

private theorem numerator_le (hR : 100000 ≤ R) (hd : (d:ℝ) ≤ R)
    (i j : Axis) (m : CartIndex d) {v : Space3} (hv : ‖v‖ ≤ 2*R) :
    |v i * v j * cartMonomial m v| ≤ Real.exp (10*R^2) := by
  have hr : 0 < R := by linarith
  have he : 2*R ≤ Real.exp (2*R) := by linarith [Real.add_one_le_exp (2*R)]
  have hc (i : Axis) : |v i| ≤ Real.exp (2*R) := (PiLp.norm_apply_le v i).trans (hv.trans he)
  have hm : |cartMonomial m v| ≤ Real.exp (6*R^2) := by
    rw [cartMonomial,Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun i _ => show |v i ^ (m i : ℕ)| ≤ Real.exp (2*R^2) from ?_)).trans_eq ?_
    · rw [abs_pow]
      refine (pow_le_pow_left₀ (abs_nonneg _) (hc i) _).trans ?_
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      have hm : ((m i : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ (m i).isLt
      nlinarith only [mul_le_mul_of_nonneg_right (hm.trans hd) hr.le]
    · rw [Finset.prod_const,← Real.exp_nat_mul]
      norm_num [Axis]
      ring_nf
  rw [abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul (hc i) (hc j) (abs_nonneg _) (by positivity))
    hm (abs_nonneg _) (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  nlinarith

private theorem combined_price {N : ℕ} (hR : 100000 ≤ R) (hN : R^3 ≤ (N:ℝ)) :
    Real.exp (5*R) * (Real.exp (10*R^2) * (9*R * Real.exp (-(N:ℝ)))) ≤ Real.exp (-R^2) := by
  have he : 9*R ≤ Real.exp (9*R) := by linarith [Real.add_one_le_exp (9*R)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)) (Real.exp_nonneg _))
    (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right hR (sq_nonneg R),hN,hR,sq_nonneg (R-1)]

/-- The degree of both one-leg tests needed for a single physical
marked packet. A single choice works for every band and scalar monomial. -/
def probeDegree (d N C : ℕ) := 2+3*d+N^C*2

theorem exists_separated_entry :
    ∃ C K : ℕ, ∀ N ≥ K, ∀ {L R t : ℝ} {n d : ℕ} (c : Constants),
      BandScale (dyadicCut n) L R t → R^3 ≤ (N:ℝ) → (d:ℝ) ≤ R →
      |2*mixedNormalization c| ≤ Real.exp R →
      ∀ (m : CartIndex d) (i j : Axis),
        ∃ q : CartIndex (probeDegree d N C) → CartIndex (probeDegree d N C) → ℂ,
        ∀ (p : MomentumPair) (f : Amp), f (-p.1-p.2) sc = scalarPacket t m (-p.1-p.2) →
          ‖markedEntry c (dyadicCut n) L f i j p - separatedKernel R t q p‖ ≤
            (Metric.closedBall (0 : MomentumPair) 1).indicator (fun _ => Real.exp (-R^2)) p := by
  obtain ⟨C,K,h⟩ := exists_radialKernelPolynomial
  refine ⟨C,K,?_⟩
  intro N hK L R t n d c b hN hd hc m i j
  have hN' : 4*R^2 ≤ (N:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right b.large (sq_nonneg R),hN,sq_nonneg R]
  obtain ⟨P,hP,hApprox⟩ := h N hK b hN'
  have he : (cartesianSymbol m i j P).totalDegree ≤ probeDegree d N C :=
    (cartesianSymbol_degree m i j P).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right 2 hP) _)
  obtain ⟨q,hq⟩ := separated_eval R t he (entryFactor c t m)
  refine ⟨q,?_⟩
  intro p f hf
  rw [hq]
  by_cases hp : bandBox R t p.1 ∧ bandBox R t p.2
  · have hlow : lowRadius R ≤ 1 := Real.exp_le_one_iff.mpr (by
      nlinarith only [Real.sq_sqrt b.Rpos.le,sq_nonneg (Real.sqrt R-2),b.large])
    have hball : p ∈ Metric.closedBall (0 : MomentumPair) 1 := by
      rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
      exact max_le (hp.1.2.trans (b.outer.trans hlow)) (hp.2.2.trans (b.outer.trans hlow))
    rw [ite_eq_left hp, indicator_of_mem hball]
    let x : Space3 := t⁻¹ • p.1
    let y : Space3 := t⁻¹ • p.2
    have hx : relativeBox R x := (box_relative b.pos _).mp hp.1
    have hy : relativeBox R y := (box_relative b.pos _).mp hp.2
    have hu : ‖-x-y‖ ≤ 2*R := by
      have hxy := norm_sub_le (-x) y
      rw [norm_neg] at hxy
      linarith [hx.2,hy.2]
    have he' : markedEntry c (dyadicCut n) L f i j p = entryFactor c t m *
        (((-x-y) i * (-x-y) j * cartMonomial m (-x-y) *
          radialKernel (dyadicCut n) L t x y : ℝ) : ℂ) := by
      have ht₁ : t • x = p.1 := smul_inv_smul₀ b.pos.ne' _
      have ht₂ : t • y = p.2 := smul_inv_smul₀ b.pos.ne' _
      have hv := markedEntry_scaled c (dyadicCut n) L b.pos m (f := f) i j x y (by
        rw [ht₁,ht₂]; exact hf)
      rw [ht₁,ht₂] at hv
      exact hv
    rw [he', eval_cartesianSymbol, ← mul_sub, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real,Real.norm_eq_abs,← mul_sub,abs_mul,abs_sub_comm (radialKernel _ _ _ _ _)]
    refine le_trans ?_ (combined_price b.large hN)
    exact mul_le_mul (entryFactor_le c b hc m) (mul_le_mul
      (numerator_le b.large hd i j m hu) (hApprox x y hx hy) (abs_nonneg _) (Real.exp_nonneg _))
      (by positivity) (Real.exp_nonneg _)
  · have hz : markedEntry c (dyadicCut n) L f i j p = 0 := by
      by_cases hw : labWeight (dyadicCut n) L p = 0
      · simp [markedEntry,hw]
      have hv : scalarPacket t m (-p.1-p.2) = 0 := by
        by_contra hm
        exact hp (exact_placement_box b p hw m hm)
      rw [markedEntry,hf,hv,mul_zero]
    rw [hz,ite_eq_right hp,sub_zero,norm_zero]
    exact indicator_nonneg (fun _ _ => Real.exp_nonneg _) _

end QG.Scalar.Measurements.Area.LowBlock
