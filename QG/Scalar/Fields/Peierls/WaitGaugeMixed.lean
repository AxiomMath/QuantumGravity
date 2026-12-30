import QG.Scalar.Fields.Peierls.PeierlsGaugeEnergy
import QG.Scalar.Geometry.Dirichlet.HamiltonianJet
import QG.Scalar.Geometry.Dirichlet.StrongSlot

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Geometry.SpatialSimilarity
open QG.Scalar.Geometry (sobolevCutoff)
open private smooth_det smooth_inverse from QG.Geometry.Hamiltonian.CurvatureBulk
open private ricci_smooth from QG.Scalar.Geometry.Dirichlet.HamiltonianJet
open private generator_pair_split from QG.Scalar.Geometry.Dirichlet.ConstraintTangency
open private zero_generator pairing_flip from QG.Scalar.Geometry.Dirichlet.MixedLocalization

set_option maxHeartbeats 1500000

private theorem gauge_continuous_slots {c : Constants} {z : QG.Geometry.Fields}
    {p : Potentials} (H : RegularState c z p)
    (hh : MatSmooth 3 (z.metric c p)) {m : Function3} {Y : Vector3}
    (hm : ContDiff ℝ 2 m) (hY : Current Y) :
    (∀ i j, Continuous (fun x => (generator c z p m Y x).metric i j)) ∧
    (∀ i j, Continuous (fun x => (generator c z p m Y x).momentum i j)) ∧
    Continuous (fun x => (generator c z p m Y x).phi) ∧
    Continuous (fun x => (generator c z p m Y x).pi) := by
  let h := z.metric c p
  let P := z.momentum c p
  have hdet (x : Space3) : 0 < (h x).det := H.metric.pos x
  have hVolume : Continuous (fun x => Real.sqrt (h x).det) := (smooth_det hh).continuous.sqrt
  have hVolume' (x : Space3) : Real.sqrt (h x).det ≠ 0 := (Real.sqrt_pos.mpr (hdet x)).ne'
  have hInv (i j : Axis) : Continuous (fun x => (h x)⁻¹ i j) :=
    (smooth_inverse hh hdet i j).continuous
  have hh₀ (i j : Axis) : Continuous (fun x => h x i j) := (hh i j).continuous
  have hP (i j : Axis) : Continuous (fun x => P x i j) := (H.momentum i j).continuous
  have hHd (k i j : Axis) : Continuous (entryD h k i j) := (partialD_smooth
    (m := 0) ((hh i j).of_le (by decide)) k).continuous
  have hPd (k i j : Axis) : Continuous (entryD P k i j) := (partialD_smooth (H.momentum i j) k).continuous
  have hY₀ (k : Axis) : Continuous (Y k) := (hY k).continuous
  have hYd (k i : Axis) : Continuous (partialD (Y k) i) := (partialD_smooth (hY k) i).continuous
  have hφd (k : Axis) : Continuous (partialD z.phi k) := (partialD_smooth H.scalar k).continuous
  have hπ : Continuous z.pi := H.pi.continuous
  have hm₀ : Continuous m := hm.continuous
  have hSpeed (i j : Axis) : Continuous (fun x => speed c.gamma (h x) (P x) i j) := by
    simp only [speed, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, smul_eq_mul, dot3]
    exact (continuous_const.div hVolume hVolume').mul
      ((continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun l _ =>
          (hh₀ i l).mul (hP l k)).mul (hh₀ k j)).sub
        (((continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
          (hh₀ k l).mul (hP k l)).div_const 2).mul (hh₀ i j)))
  have hGrad : Continuous (fun x => gradPair (h x)⁻¹ (fun k => partialD z.phi k x)) := by
    unfold gradPair
    exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
      ((hInv k l).mul (hφd k)).mul (hφd l)
  have hRaise {A : Metric3} (hA : ∀ i j, Continuous (fun x => A x i j)) (i j : Axis) :
      Continuous (fun x => raised (h x)⁻¹ (A x) i j) := by
    simp only [raised, Matrix.of_apply]
    exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
      ((hInv i k).mul (hInv j l)).mul (hA k l)
  have hDot {A B : Metric3} (hA : ∀ i j, Continuous (fun x => A x i j))
      (hB : ∀ i j, Continuous (fun x => B x i j)) :
      Continuous (fun x => dot3 (A x) (B x)) := by
    unfold dot3
    exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
      (hA k l).mul (hB k l)
  have hProd {A B : Metric3} (hA : ∀ i j, Continuous (fun x => A x i j))
      (hB : ∀ i j, Continuous (fun x => B x i j)) (i j : Axis) :
      Continuous (fun x => (A x * B x) i j) := by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ => (hA i k).mul (hB k j)
  have hPressure (i j : Axis) : Continuous (fun x =>
      pressure c.gamma (h x) (P x) (z.pi x) (fun k => partialD z.phi k x) i j) := by
    have hSq : Continuous (fun x => square (h x) (P x)) := by
      unfold square
      exact (hDot hP (hProd (hProd hh₀ hP) hh₀)).sub (((hDot hh₀ hP).pow 2).div_const 2)
    simp only [pressure, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((continuous_const.div hVolume hVolume').mul
      ((((hProd (hProd hP hh₀) hP i j).const_mul 2).sub ((hDot hh₀ hP).mul (hP i j))).sub
        ((hSq.div_const 2).mul (hInv i j)))).add
      (hVolume.mul ((((hGrad.sub ((hπ.div hVolume hVolume').pow 2)).div_const 4).mul (hInv i j)).sub
        ((hRaise (fun k l => show Continuous (fun x => partialD z.phi k x * partialD z.phi l x) from
          (hφd k).mul (hφd l)) i j).const_mul _)))
  have hχ (k i j : Axis) : Continuous (fun x => gamma3 h x k i j) :=
    (christ_smooth (hh.of_le (by decide)) hdet i k j).continuous
  have hHess (i j : Axis) : Continuous (fun x => CurvatureChange.hessian h m x i j) := by
    simp only [CurvatureChange.hessian, Matrix.of_apply, covHess]
    exact (partialD_smooth (partialD_smooth hm j) i).continuous.sub
      (continuous_finsetSum _ fun k _ =>
        (hχ k i j).mul (partialD_smooth (m := 0) (hm.of_le (by decide)) k).continuous)
  have hRic (i j : Axis) : Continuous (fun x => Matrix.of (ricci3 h x) i j) :=
    (ricci_smooth hh hdet i j).continuous
  have hScal : Continuous (scalar3 h) := hDot hInv hRic
  have hStress (i j : Axis) : Continuous (fun x => Hamiltonian.stress c z p m x i j) := by
    simp only [Hamiltonian.stress, CurvatureChange.load, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact ((hVolume.div_const c.gamma).mul
      ((hm₀.mul ((hRaise hRic i j).sub ((hScal.div_const 2).mul (hInv i j)))).add
        (((hDot hInv hHess).mul (hInv i j)).sub (hRaise hHess i j)))).add
        (hm₀.mul (hPressure i j))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [generator, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      metricLie, lieMetric, Matrix.of_apply]
    exact (hm₀.mul (hSpeed i j)).add (continuous_finsetSum _ fun k _ =>
      (((hY₀ k).mul (hHd k i j)).add ((hh₀ k j).mul (hYd k i))).add ((hh₀ i k).mul (hYd k j)))
  · intro i j
    simp only [generator, Matrix.sub_apply, momentumLie, Matrix.of_apply]
    exact (continuous_finsetSum _ fun k _ =>
      ((((hY₀ k).mul (hPd k i j)).add ((hYd k k).mul (hP i j))).sub
        ((hP k j).mul (hYd i k))).sub ((hP i k).mul (hYd j k))).sub (hStress i j)
  · exact (hm₀.mul (hπ.div hVolume hVolume')).add
      (continuous_finsetSum _ fun i _ => (hY₀ i).mul (hφd i))
  · change Continuous (divergence (scalarFlow h z m Y))
    exact continuous_finsetSum _ fun i _ =>
      (partialD_smooth (scalarFlow_smooth H hm hY i) i).continuous

private theorem integrable_compact_generator_pairing {c : Constants} {z : QG.Geometry.Fields}
    {p : Potentials} (H : RegularState c z p) (hh : MatSmooth 3 (z.metric c p))
    {m n : Function3} {Y X : Vector3}
    (hm : ContDiff ℝ 2 m) (hY : Current Y) (hn : ContDiff ℝ 2 n) (hX : Current X)
    (hmK : HasCompactSupport m) (hYK : ∀ i, HasCompactSupport (Y i)) :
    Integrable (fun x => pairing (generator c z p m Y x) (generator c z p n X x)) := by
  obtain ⟨hLm, hLP, hLφ, hLπ⟩ := gauge_continuous_slots H hh hm hY
  obtain ⟨hRm, hRP, hRφ, hRπ⟩ := gauge_continuous_slots H hh hn hX
  have hC : Continuous (fun x => pairing (generator c z p m Y x) (generator c z p n X x)) := by
    simp only [pairing, dot3]
    exact ((((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hLm i j).mul (hRP i j)).sub (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hLP i j).mul (hRm i j))).add (hLφ.mul hRπ)).sub (hLπ.mul hRφ))
  apply hC.integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (hmK.union (isCompact_iUnion hYK)) fun x hx => ?_
  have hm₀ := notMem_tsupport_iff_eventuallyEq.mp (fun hx' => hx (Or.inl hx'))
  have hY₀ (i : Axis) := notMem_tsupport_iff_eventuallyEq.mp
    (fun hx' => hx (Or.inr (mem_iUnion.mpr ⟨i,hx'⟩)))
  rw [generator_congr_germ (Y := (0 : Vector3)) hm₀ hY₀, zero_generator]
  simp [pairing, dot3]

/-- The full constrained bracket vanishes when one lapse and shift are
compact, even when the other smooth multipliers have noncompact support. -/
theorem fullCanonicalForm_compact_generator_pairing_zero
    {c : Constants} {z : QG.Geometry.Fields} {p : Potentials}
    (H : RegularState c z p) (he : z.AdmEquations c p)
    (hh : MatSmooth 3 (z.metric c p)) (hP : MatSmooth 2 (z.momentum c p))
    (hφ : ContDiff ℝ 3 z.phi)
    {m n : Function3} {Y X : Vector3}
    (hm : ContDiff ℝ 3 m) (hn : ContDiff ℝ 3 n)
    (hY : ∀ i, ContDiff ℝ 3 (Y i)) (hX : ∀ i, ContDiff ℝ 3 (X i))
    (hmK : HasCompactSupport m) (hYK : ∀ i, HasCompactSupport (Y i)) :
    Integrable (fun x => pairing (generator c z p m Y x) (generator c z p n X x)) ∧
    fullCanonicalForm (generator c z p m Y) (generator c z p n X) = 0 := by
  have hm₂ : ContDiff ℝ 2 m := hm.of_le (by decide)
  have hn₂ : ContDiff ℝ 2 n := hn.of_le (by decide)
  have hY₁ : Current Y := fun i => (hY i).of_le (by decide)
  have hX₁ : Current X := fun i => (hX i).of_le (by decide)
  have hN₀ : ContDiff ℝ 2 (0 : Function3) := contDiff_const
  have hY₀ : Current (0 : Vector3) := fun _ => contDiff_const
  have hK₀ : ∀ i, HasCompactSupport ((0 : Vector3) i) := fun _ => HasCompactSupport.zero
  have hL := integrable_compact_generator_pairing H hh hm₂ hY₀ hn₂ hY₀ hmK hK₀
  have hLS := integrable_compact_generator_pairing H hh hm₂ hY₀ hN₀ hX₁ hmK hK₀
  have hSL := integrable_compact_generator_pairing H hh hN₀ hY₁ hn₂ hY₀ HasCompactSupport.zero hYK
  have hS := integrable_compact_generator_pairing H hh hN₀ hY₁ hN₀ hX₁ HasCompactSupport.zero hYK
  refine ⟨integrable_compact_generator_pairing H hh hm₂ hY₁ hn₂ hX₁ hmK hYK, ?_⟩
  have hsplit (x : Space3) (A : Direction) :
      pairing (generator c z p m Y x) A =
        pairing (generator c z p m 0 x) A + pairing (generator c z p 0 Y x) A := by
    rw [pairing_flip _ A, generator_pair_split H hm₂ hY₁,
      pairing_flip A (generator c z p m 0 x), pairing_flip A (generator c z p 0 Y x)]
    ring
  simp only [fullCanonicalForm, hsplit, generator_pair_split H hn₂ hX₁]
  have hDouble := integral_add (hL.add hLS) (hSL.add hS)
  simp only [Pi.add_apply] at hDouble
  rw [hDouble, integral_add hL hLS, integral_add hSL hS,
    lapse_bracket_zero H he hm₂ hn₂ hmK, mixed_lapse_test_zero H he hh hP hφ hm hmK hX,
    mixed_shift_test_zero H he hh hP hφ hn hY hYK,
    shift_bracket_zero H he (fun i => (hY i).of_le (by decide))
      (fun i => (hX i).of_le (by decide)) hYK]
  simp

/-- Two constrained canonical gauge directions have zero mixed pairing
under the absolute slot norms and the critical differentiated-cutoff norms. -/
theorem fullCanonicalForm_generator_pairing_zero_of_cutoffCoefficients
    {c : Constants} {z : QG.Geometry.Fields} {p : Potentials}
    (H : RegularState c z p) (he : z.AdmEquations c p)
    (hh : MatSmooth 3 (z.metric c p)) (hP : MatSmooth 2 (z.momentum c p))
    (hφ : ContDiff ℝ 3 z.phi)
    {m n : Function3} {Y X : Vector3}
    (hm : ContDiff ℝ 3 m) (hn : ContDiff ℝ 3 n)
    (hY : ∀ i, ContDiff ℝ 3 (Y i)) (hX : ∀ i, ContDiff ℝ 3 (X i))
    (hL : CanonicalDirectionL2 (generator c z p m Y))
    (hR : CanonicalDirectionL2 (generator c z p n X))
    (hA : ∀ i, MemLp (gaugeCutoffFirstCoeff c z p m Y (generator c z p n X) i) (3/2) volume)
    (hB : ∀ i j, MemLp (gaugeCutoffSecondCoeff c z p m Y (generator c z p n X) i j) 3 volume) :
    fullCanonicalForm (generator c z p m Y) (generator c z p n X) = 0 := by
  refine fullCanonicalForm_gauge_of_cutoffCoefficients H (hm.of_le (by decide))
    (fun i => (hY i).of_le (by decide)) (integrable_canonical_pairing_of_l2 hL hR) ?_ hA hB
  intro k
  exact fullCanonicalForm_compact_generator_pairing_zero H he hh hP hφ
    ((sobolevCutoff k).contDiff.mul hm) hn (fun i => (sobolevCutoff k).contDiff.mul (hY i)) hX
    (sobolevCutoff k).hasCompactSupport.mul_right (fun _ => (sobolevCutoff k).hasCompactSupport.mul_right)

end QG.Scalar.Fields
