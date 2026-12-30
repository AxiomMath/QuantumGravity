import QG.Scalar.Fields.Peierls.WaitGaugePotentialDerivative
import QG.Scalar.Fields.Peierls.WaitGaugePointwise
import QG.Scalar.Geometry.Spacetime.ADMScalarCurrent

/-! Cancel the metric divergence and momentum trace of the restored
canonical direction from the solved gauge tests on the same slice. -/

noncomputable section

open Filter Matrix MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

set_option maxHeartbeats 950000

open ScalarModel Canonical QG.Geometry QG.Geometry.Hamiltonian
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

open private partialD_add_at from QG.Scalar.Integration.Charts.GaugeMomentumGenerator
open private compact_longitudinal_ibp from QG.Scalar.Geometry.Dirichlet.StationaryGauge
open private gauge_continuous_slots from QG.Scalar.Fields.Peierls.WaitGaugeMixed
open private compactComponent_smooth from QG.Scalar.Fields.Peierls.WaitAuxiliaryPotentialFirstVariation

private theorem ellipticAux_potential_lift (a : TestAux) (ha : a.2 = 0) :
    ∃ b : TestAux, b.2 = 0 ∧ ellipticAux b = a := by
  obtain ⟨b,hb⟩ := ellipticAux_surjective a
  refine ⟨(b.1,0),rfl,Prod.ext ?_ ?_⟩
  · have H := congrArg Prod.fst hb
    exact H
  · rw [ha]
    apply Prod.ext
    · simp [ellipticAux,ellipticTest]
    · funext j
      simp [ellipticAux,ellipticTest]

private theorem oneSlot_defect_pair {f : AuxiliarySlot → Function3}
    (i : Option Axis) {q : Test} :
    let v : TestAux := ((if i = none then q else 0,fun j => if i = some j then q else 0),0)
    (∑ k : AuxiliarySlot, ∫ x, f k x * testSlot k v x) = ∫ x, f (false,i) x * q x := by
  classical
  intro v
  have hSlot (k : AuxiliarySlot) : testSlot k v = if k = (false,i) then q else 0 := by
    rcases k with ⟨(_ | _), (_ | j)⟩
    all_goals simp [testSlot,v,eq_comm]
  simp_rw [hSlot]
  rw [Finset.sum_eq_single (false,i)]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    simp only [ite_eq_right hj,_root_.zero_apply,mul_zero,integral_zero]
  · simp

/-- A compact potential test extracts the pointwise gauge defects of the
corrected canonical momentum and metric on the actual spatial slice.
The raw trace is computed before adding the restoring generator. -/
theorem flatGauge_cancel_of_potential_derivative {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (hr : Energy.RegularPoint c y a)
    (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f)
    {n : Function3} {Y : Vector3}
    (hn : ∀ k : ℕ, ContDiff ℝ k n) (hY : ∀ i (k : ℕ), ContDiff ℝ k (Y i))
    (hFinite : ∀ᶠ s : ℝ in 𝓝 0, Energy.RegularPoint c y (a + s • multiplierVariation n Y) ∧
      Energy.finite c y 0 (a + s • multiplierVariation n Y))
    {m : ScalarModel.Four → Mat3} {trP : Function4} {t : ℝ}
    (hm : ∀ k l x, ContDiffAt ℝ 1 (fun p => m p k l) (t,x))
    (hTrace : Continuous (fun x => trP (t,x)))
    (hCorrMetric : let X := generator c (Energy.data y) (Energy.potentials a) n Y
      MatSmooth 1 (fun x => (X x).metric) ∧ ∀ x, (X x).metric.IsSymm)
    (hTests : ∀ b : TestAux, b.2 = 0 →
      HasDerivAt (fun s : ℝ => weakVariation c y (a + s • multiplierVariation n Y)
        (testAux (ellipticAux b)))
        (∑ k : AuxiliarySlot, ∫ x, flatGaugeDefectCoefficient m trP k (t,x) *
          testSlot k (ellipticAux b) x) 0) :
    let X := generator c (Energy.data y) (Energy.potentials a) n Y
    (∀ x, trP (t,x) + (X x).momentum.trace = 0) ∧
    ∀ i x, (∑ j, partialD (fun r => traceFree (m (t,r) + (X r).metric) i j) j x) = 0 := by
  let X := generator c (Energy.data y) (Energy.potentials a) n Y
  let B : Metric3 := fun x => (X x).metric
  let D (r : Space3) := m (t,r)
  have hD₁ (i j : Axis) : ContDiff ℝ 1 (fun r => D r i j) :=
    contDiff_iff_contDiffAt.mpr fun r => (hm i j r).comp r (contDiffAt_const.prodMk contDiffAt_id)
  have hTF {A : Metric3} (hA : MatSmooth 1 A) (i j : Axis) :
      ContDiff ℝ 1 (fun r => traceFree (A r) i j) :=
    (hA i j).sub ((contDiff_const.mul (ContDiff.sum fun k _ => hA k k)).div_const 3)
  have hTraceCorr : Continuous (fun x => (X x).momentum.trace) := by
    have H : RegularState c (Energy.data y) (Energy.potentials a) :=
      ⟨regularMetric_of_posDef hr.metric hr.positive, hr.symmetric, hr.momentum,
        Energy.position_smooth hy sc, Energy.velocity_smooth hy sc⟩
    have hP := (gauge_continuous_slots H (compactComponent_smooth (c := c) hy ha 3).1
      (hn 2) (fun i => hY i 1)).2.1
    exact continuous_finsetSum _ fun j _ => hP j j
  have hOneSlot (i : Option Axis) (q : Function3) (hq : ContDiff ℝ ∞ q) (hK : HasCompactSupport q) :
      let v : Potentials := ⟨if i = none then q else 0,fun j => if i = some j then q else 0⟩
      (∫ x, dot3 (B x) (longitudinalAt v.Y x) - v.u x * (X x).momentum.trace) =
        ∫ x, flatGaugeDefectCoefficient m trP (false,i) (t,x) * q x := by
    classical
    intro v
    let s := hK.toSchwartzMap hq
    have hs : (s : Function3) = q := rfl
    let test : TestAux := ((if i = none then s else 0,fun j => if i = some j then s else 0),0)
    obtain ⟨b,hb,hb'⟩ := ellipticAux_potential_lift test rfl
    have hv : CompactPotential v := by
      refine ⟨?_,fun j => ?_⟩
      · by_cases hi : i = none
        · simpa [v,hi] using And.intro hK (contDiff_infty.mp hq)
        · simpa [v,hi] using CompactPotential.zero.1
      · by_cases hi : i = some j
        · simpa [v,hi] using And.intro hK (contDiff_infty.mp hq)
        · simpa [v,hi] using CompactPotential.zero.2 j
    have hE : testAux test = potentialVariation v := by
      apply Prod.ext
      · apply Prod.ext
        · by_cases hi : i = none <;> simp [test,testAux,v,potentialVariation,hi,hs]
        · funext j r
          by_cases hi : i = some j <;> simp [test,testAux,v,potentialVariation,hi,hs]
      · rfl
    have hL := hTests b hb
    rw [hb',hE,oneSlot_defect_pair (f := fun k x => flatGaugeDefectCoefficient m trP k (t,x)) i] at hL
    have hG := hasDerivAt_weakVariation_potential_mul hy hr ha hn hY hFinite hv
    simpa only [potential_pairing_value,B,X,hs] using hG.unique hL
  constructor
  · intro x
    have hzero : (fun r => trP (t,r) + (X r).momentum.trace) = 0 := by
      apply zero_of_compact_pairings (hTrace.add hTraceCorr)
      intro q hq hK
      have h := hOneSlot none q hq hK
      change (∫ r, dot3 (B r) (longitudinalAt (0 : Vector3) r) - q r * (X r).momentum.trace) =
        ∫ r, trP (t,r) * q r at h
      simp only [longitudinal_zero,show ∀ M : Mat3, dot3 M 0 = 0 from fun M => by simp [dot3],
        zero_sub,integral_neg,mul_comm (q _)] at h
      change (∫ r, q r * (trP (t,r) + (X r).momentum.trace)) = 0
      have hw : (fun r => q r * (trP (t,r) + (X r).momentum.trace)) =
          (fun r => trP (t,r) * q r) + (fun r => (X r).momentum.trace * q r) := by
        funext r
        change _ = trP (t,r) * q r + (X r).momentum.trace * q r
        ring
      have hA : Integrable (fun r => trP (t,r) * q r) :=
        (hTrace.mul hq.continuous).integrable_of_hasCompactSupport hK.mul_left
      have hB : Integrable (fun r => (X r).momentum.trace * q r) :=
        (hTraceCorr.mul hq.continuous).integrable_of_hasCompactSupport hK.mul_left
      rw [hw]
      change (∫ r, trP (t,r) * q r + (X r).momentum.trace * q r) = 0
      rw [integral_add hA hB]
      linarith
    exact congrFun hzero x
  · intro i x
    let Ddiv (A : Metric3) (r : Space3) := ∑ j, partialD (fun w => traceFree (A w) i j) j r
    have hdc {A : Metric3} (hA : MatSmooth 1 A) : Continuous (Ddiv A) :=
      continuous_finsetSum _ fun j _ => partialD_continuous (hTF hA i j) j
    have hdd (r : Space3) : flatGaugeDefectCoefficient m trP (false,some i) (t,r) =
        2 * Ddiv D r := by
      change 2 * (∑ j, d4 (fun q => traceFree (m q) i j) j.succ (t,r)) = 2 * Ddiv D r
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact ADM.d4_space ((hm i j r).sub ((contDiffAt_const.mul
        (ContDiffAt.sum fun k _ => hm k k r)).div_const 3) |>.differentiableAt_one) j
    have hzero : (fun r => Ddiv D r + Ddiv B r) = 0 := by
      apply zero_of_compact_pairings ((hdc hD₁).add (hdc hCorrMetric.1))
      intro q hq hK
      let V : Vector3 := fun j => if i = j then q else 0
      have hK' (j : Axis) : HasCompactSupport (V j) := by
        by_cases hj : i = j <;> simp [V,hj,hK,HasCompactSupport.zero]
      have hC' (j : Axis) : ContDiff ℝ 1 (V j) := by
        by_cases hj : i = j
        · simpa only [V,ite_eq_left hj] using hq.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
        · rw [show V j = (0 : Function3) from ite_eq_right hj]
          exact contDiff_const
      have h := hOneSlot (some i) q hq hK
      have hVS (j : Axis) : (if some i = some j then q else 0) = V j := by simp [V]
      simp only [reduceCtorEq, ite_false, Pi.zero_apply, zero_mul, sub_zero, hVS, hdd] at h
      have hi := compact_longitudinal_ibp hCorrMetric.1 hCorrMetric.2 hC' hK'
      rw [hi] at h
      have hOne (r : Space3) : (∑ k, V k r * ∑ j, partialD (fun w => traceFree (B w) k j) j r) =
          Ddiv B r * q r := by
        simp only [V,ite_apply,ite_mul,Pi.zero_apply,zero_mul]
        rw [Finset.sum_eq_single i]
        · simp [Ddiv,mul_comm]
        · intro k _ hk
          simp [Ne.symm hk]
        · simp
      change (-2 * ∫ r, (∑ k, V k r * ∑ j, partialD (fun w => traceFree (B w) k j) j r)) =
        ∫ r, 2 * Ddiv D r * q r at h
      simp_rw [hOne, mul_assoc, integral_const_mul] at h
      change (∫ r, q r * (Ddiv D r + Ddiv B r)) = 0
      have hw : (fun r => q r * (Ddiv D r + Ddiv B r)) =
          (fun r => Ddiv D r * q r) + (fun r => Ddiv B r * q r) := by
        funext r
        change _ = Ddiv D r * q r + Ddiv B r * q r
        ring
      have hDInt : Integrable (fun r => Ddiv D r * q r) :=
        ((hdc hD₁).mul hq.continuous).integrable_of_hasCompactSupport hK.mul_left
      have hBInt : Integrable (fun r => Ddiv B r * q r) :=
        ((hdc hCorrMetric.1).mul hq.continuous).integrable_of_hasCompactSupport hK.mul_left
      rw [hw]
      change (∫ r, Ddiv D r * q r + Ddiv B r * q r) = 0
      rw [integral_add hDInt hBInt]
      linarith
    have hsum (j : Axis) : (fun r => traceFree (D r + B r) i j) =
        (fun r => traceFree (D r) i j) + (fun r => traceFree (B r) i j) := by
      funext r
      simp only [traceFree, Matrix.of_apply, Matrix.add_apply, Finset.sum_add_distrib, Pi.add_apply]
      ring
    change (∑ j, partialD (fun r => traceFree (D r + B r) i j) j x) = 0
    have hDer (j : Axis) : partialD (fun r => traceFree (D r + B r) i j) j x =
        partialD (fun r => traceFree (D r) i j) j x + partialD (fun r => traceFree (B r) i j) j x := by
      rw [hsum j]
      exact partialD_add_at ((hTF hD₁ i j).differentiable one_ne_zero x)
        ((hTF hCorrMetric.1 i j).differentiable one_ne_zero x) j
    calc
      _ = Ddiv D x + Ddiv B x := by simp only [hDer, Finset.sum_add_distrib, Ddiv]
      _ = 0 := congrFun hzero x

end QG.Scalar.Fields
