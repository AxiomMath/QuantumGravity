import QG.Scalar.Fields.Peierls.WaitAuxiliaryCanonicalPair
import QG.Scalar.Fields.Peierls.WaitGaugeMixed
import QG.Scalar.Integration.Charts.GaugeMomentumGenerator
import QG.Geometry.Hamiltonian.MultiplierLine

/-! Read the flat gauge equations from the variation of the potential tests
in a pure multiplier direction. -/

noncomputable section

open Filter Matrix MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

set_option maxHeartbeats 900000

open ScalarModel Canonical QG.Geometry QG.Geometry.Hamiltonian
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

open private partialD_add_at stress_add_at momentumLie_add_at from
  QG.Scalar.Integration.Charts.GaugeMomentumGenerator
open private stress_scale metricLie_scale momentumLie_scale from QG.Geometry.Hamiltonian.MultiplierLine
open private gauge_continuous_slots from QG.Scalar.Fields.Peierls.WaitGaugeMixed
open private compactComponent_smooth from QG.Scalar.Fields.Peierls.WaitAuxiliaryPotentialFirstVariation
open private potentialVariation_valid from QG.Scalar.Geometry.Dirichlet.CompactHamiltonian
open private offshellPotentialDirection from QG.Scalar.Fields.Peierls.WaitAuxiliaryCanonicalPair

private theorem potentialPair_linear_multipliers (c : Constants) (z : QG.Geometry.Fields)
    (p : Potentials) {N n : Function3} {V Y : Vector3}
    (hN : ContDiff ℝ 2 N) (hn : ContDiff ℝ 2 n)
    (hV : Current V) (hY : Current Y) (v : Potentials) (s : ℝ) (x : Space3) :
    let K : Direction := ⟨v.u x • (1 : Mat3), longitudinalAt v.Y x, 0, 0⟩
    pairing (generator c z p (N + s • n) (V + s • Y) x) K =
      pairing (generator c z p N V x) K + s * pairing (generator c z p n Y x) K := by
  intro K
  have hS := stress_add_at c z p (hN.contDiffAt (x := x)) ((hn.const_smul s).contDiffAt)
  have hS₁ := stress_add_at c z p (f := 1) (r := x)
    (contDiffAt_const) ((hn.const_smul s).contDiffAt)
  change Hamiltonian.stress c z p (N + s • n) x =
    Hamiltonian.stress c z p N x + Hamiltonian.stress c z p (s • n) x at hS
  change Hamiltonian.stress c z p (1 + s • n) x =
    Hamiltonian.stress c z p 1 x + Hamiltonian.stress c z p (s • n) x at hS₁
  rw [stress_scale] at hS₁
  have hScale := add_left_cancel hS₁
  rw [← hScale] at hS
  have hL := momentumLie_add_at (z.momentum c p)
    (fun i => (hV i).differentiable one_ne_zero x)
    (fun i => ((hY i).const_smul s).differentiable one_ne_zero x)
  change momentumLie (z.momentum c p) (V + s • Y) x =
    momentumLie (z.momentum c p) V x + momentumLie (z.momentum c p) (s • Y) x at hL
  have hM : metricLie (z.metric c p) (V + s • Y) x =
      metricLie (z.metric c p) V x + s • metricLie (z.metric c p) Y x := by
    ext i j
    have hd (k l : Axis) : partialD ((V + s • Y) k) l x =
        partialD (V k) l x + s * partialD (Y k) l x := by
      change partialD (V k + s • Y k) l x = _
      have hs : DifferentiableAt ℝ (s • Y k) x :=
        ((hY k).differentiable one_ne_zero x).const_smul s
      rw [partialD_add_at ((hV k).differentiable one_ne_zero x) hs]
      change _ + partialD (fun r => s * Y k r) l x = _
      rw [partialD_scale]
    simp only [metricLie, lieMetric, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hd, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hP : (generator c z p (N + s • n) (V + s • Y) x).momentum =
      (generator c z p N V x).momentum + s • (generator c z p n Y x).momentum := by
    simp only [generator, hL, hS, momentumLie_scale, smul_sub]
    abel
  have hH : (generator c z p (N + s • n) (V + s • Y) x).metric =
      (generator c z p N V x).metric + s • (generator c z p n Y x).metric := by
    simp only [generator, hM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    module
  simp only [K, potential_pairing_value, hP, hH, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, dot3_add_left, dot3_scale]
  ring

private theorem integrable_potential_pair {c : Constants} {z : QG.Geometry.Fields}
    {p : Potentials} (H : RegularState c z p) (hh : MatSmooth 3 (z.metric c p))
    {n : Function3} {Y : Vector3} (hn : ContDiff ℝ 2 n) (hY : Current Y)
    {v : Potentials} (hv : CompactPotential v) :
    Integrable (fun x => pairing (generator c z p n Y x)
      ⟨v.u x • (1 : Mat3), longitudinalAt v.Y x, 0, 0⟩) := by
  obtain ⟨hm,hP,_,_⟩ := gauge_continuous_slots H hh hn hY
  simp only [potential_pairing_value]
  apply Integrable.sub
  · simp only [dot3]
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    have hD (k l : Axis) : HasCompactSupport (partialD (v.Y k) l) :=
      (hv.2 k).1.fderiv_apply ℝ (axis l)
    have hC (k l : Axis) : Continuous (partialD (v.Y k) l) :=
      partialD_continuous ((hv.2 k).2 1) l
    have hdivK : HasCompactSupport (divergence v.Y) := by
      rw [show divergence v.Y = ∑ k : Axis, partialD (v.Y k) k by
        funext x; simp [divergence, Finset.sum_apply]]
      exact Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add)
        HasCompactSupport.zero fun k _ => hD k k
    have hdivC : Continuous (divergence v.Y) := continuous_finsetSum _ fun k _ => hC k k
    have hL : HasCompactSupport (fun x => longitudinalAt v.Y x i j) :=
      ((hD j i).add (hD i j)).sub (hdivK.mul_left)
    have hL' : Continuous (fun x => longitudinalAt v.Y x i j) :=
      ((hC j i).add (hC i j)).sub (continuous_const.mul hdivC)
    exact ((hm i j).mul hL').integrable_of_hasCompactSupport hL.mul_left
  · have hTr : Continuous (fun x => (generator c z p n Y x).momentum.trace) :=
      continuous_finsetSum _ fun k _ => hP k k
    exact (((hv.1.2 0).continuous).mul hTr).integrable_of_hasCompactSupport hv.1.1.mul_right

/-- On a smooth canonical slice, the derivative of the weak potential test
along an affine multiplier line is the pairing with the generator of the
multiplier direction. The potential test has compact spatial support. -/
theorem hasDerivAt_weakVariation_potential_mul {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (hr : Energy.RegularPoint c y a)
    (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f)
    {n : Function3} {Y : Vector3}
    (hn : ∀ k : ℕ, ContDiff ℝ k n) (hY : ∀ i (k : ℕ), ContDiff ℝ k (Y i))
    (hFinite : ∀ᶠ s : ℝ in 𝓝 0, Energy.RegularPoint c y (a + s • multiplierVariation n Y) ∧
      Energy.finite c y 0 (a + s • multiplierVariation n Y))
    {v : Potentials} (hv : CompactPotential v) :
    HasDerivAt (fun s : ℝ => weakVariation c y (a + s • multiplierVariation n Y) (potentialVariation v))
      (∫ x, pairing (generator c (Energy.data y) (Energy.potentials a) n Y x)
        ⟨v.u x • (1 : Mat3), longitudinalAt v.Y x, 0, 0⟩) 0 := by
  let z := Energy.data y
  let p := Energy.potentials a
  let N : Function3 := 1 + a.2.1
  let V := a.2.2
  let K (x : Space3) : Direction := ⟨v.u x • (1 : Mat3), longitudinalAt v.Y x, 0, 0⟩
  let f (x : Space3) := pairing (generator c z p N V x) (K x)
  let g (x : Space3) := pairing (generator c z p n Y x) (K x)
  have hN : ContDiff ℝ 2 N := contDiff_const.add (ha _ (auxiliarySlot_mem a (true,none)) 2)
  have hV : Current V := fun i => ha _ (auxiliarySlot_mem a (true,some i)) 1
  have H : RegularState c z p := ⟨regularMetric_of_posDef hr.metric hr.positive, hr.symmetric,
    hr.momentum, Energy.position_smooth hy sc, Energy.velocity_smooth hy sc⟩
  have hh := (compactComponent_smooth (c := c) hy ha 3).1
  have hfi : Integrable f := integrable_potential_pair H hh hN hV hv
  have hgi : Integrable g := integrable_potential_pair H hh (hn 2) (fun i => hY i 1) hv
  have hD : HasDerivAt (fun s : ℝ => (∫ x, f x) + s * ∫ x, g x) (∫ x, g x) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const (∫ x, g x)).const_add (∫ x, f x))
  apply hD.congr_of_eventuallyEq
  filter_upwards [hFinite] with s hs
  let A := a + s • multiplierVariation n Y
  have hp : Energy.potentials A = p := by simp [A, p, multiplierVariation, Energy.potentials]
  have hNs : (1 + A.2.1 : Function3) = N + s • n := by
    change 1 + (a.2.1 + s • n) = (1 + a.2.1) + s • n
    rw [add_assoc]
  have hVs : A.2.2 = V + s • Y := rfl
  have ha' : ∀ f ∈ auxFields A, ∀ k : ℕ, ContDiff ℝ k f := by
    intro f hf k
    obtain ⟨⟨b,i⟩,rfl⟩ := mem_auxFields_iff.mp hf
    cases b <;> cases i
    · simpa [A, multiplierVariation, auxiliarySlot] using ha _ (auxiliarySlot_mem a (false,none)) k
    · simpa [A, multiplierVariation, auxiliarySlot] using ha _ (auxiliarySlot_mem a (false,some _)) k
    · exact (ha _ (auxiliarySlot_mem a (true,none)) k).add ((hn k).const_smul s)
    · exact (ha _ (auxiliarySlot_mem a (true,some _)) k).add ((hY _ k).const_smul s)
  have hr' : Energy.RegularPoint c y A := hs.1
  have hW := zeroSource_action_hasDerivAt_weakVariation hr' hy ha' hs.2
    (potentialVariation_valid hv)
  have hC := compactPotential_firstVariation hy hr' ha' hs.2 hv
  dsimp only at hC
  simp_rw [offshellPotentialDirection hr' ha' hv] at hC
  have hPair := hW.unique hC
  change weakVariation c y A (potentialVariation v) = _
  rw [hPair, hp, hNs, hVs]
  change (∫ x, pairing (generator c z p (N + s • n) (V + s • Y) x) (K x)) = _
  have hPair' (x : Space3) : pairing (generator c z p (N + s • n) (V + s • Y) x) (K x) =
      f x + s * g x := potentialPair_linear_multipliers c z p hN (hn 2) hV (fun i => hY i 1) v s x
  simp_rw [hPair']
  rw [integral_add hfi (hgi.const_mul s), integral_const_mul]

end QG.Scalar.Fields
