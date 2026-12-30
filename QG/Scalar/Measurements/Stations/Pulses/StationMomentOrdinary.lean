import QG.Scalar.Fields.Operators.Ladders
import QG.Scalar.Fields.Operators.OrdinaryGraphLinear
import QG.Scalar.Measurements.Stations.Pulses.StationMomentAxis

/-! Ordinary finite-chart fields in the normalization of the central quadratic. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.StationFlags QG.Scalar.Fields

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]

/-- Multiply the two physical axes by √2 before using the unscaled ladder.
The number columns and their full multiplicity are those of the ordinary Weyls. -/
theorem stationMomentOrdinary (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (w : Field x)
    (f : AxisIndex ι → Amp) (hf : Shift (fun i => f (i,false)) (fun i => f (i,true))) :
    ∃ T : Columns x.H (ι → ℕ), ∀ i s n (v : T.rem.E),
      Graph (w.freeΦ (Real.sqrt 2 • f (i,s))).operator (T.V n v)
        (stationMomentStep s (n i) true • T.V (changeNumber n i (n i+1)) v +
         stationMomentStep s (n i) false • T.V (changeNumber n i (n i-1)) v) := by
  obtain ⟨T,hT⟩ := ordinary_ladders a S b hx w hf
  refine ⟨T, fun i s n v => ?_⟩
  let r := Real.sqrt 2
  have hr : r ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hc : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have scale {g : Amp} (hg : Amplitude g) {y : x.H.E}
      (hy : Graph (w.freeΦ g).operator (T.V n v) y) :
      Graph (w.freeΦ (r • g)).operator (T.V n v) ((r:ℂ) • y) := by
    rw [Complex.coe_smul]
    exact ordinary_graph_real_smul S r (field_ordinary x a S b hx w hg)
      (field_ordinary x a S b hx w (amplitude_smul (r:ℂ) hg)) hy
  dsimp only [r] at hc
  cases s
  · have h := scale (hf.1 i).1 (hT i n v).1
    simp only [r,LinearIsometryEquiv.coe_refl,id_eq,← Complex.coe_smul,
      Complex.ofReal_inv,smul_smul,mul_inv_cancel₀ hc,one_smul] at h
    simpa only [stationMomentStep,Bool.false_eq_true,ite_false,ite_true,one_mul,
      Complex.coe_smul] using h
  · have h := scale (hf.1 i).2 (hT i n v).2
    have he : (r:ℂ) * (Complex.I / r) = Complex.I := by
      rw [mul_comm,div_mul_cancel₀ _ hc]
    dsimp only [r] at he
    simp only [r,LinearIsometryEquiv.coe_refl,id_eq,smul_smul,he,smul_sub] at h
    simpa only [stationMomentStep,Bool.false_eq_true,ite_false,ite_true,smul_smul,
      ← Complex.coe_smul,sub_eq_add_neg,
      neg_mul,neg_smul] using h

private theorem momentSumGraph (S : Sectors x.H) (hs : x.F.D = S.displacement)
    (w : Field x) {α : Type} (f : α → Amp) (hf : ∀ i, Amplitude (f i))
    (v : x.H.E) (z : α → x.H.E)
    (hz : ∀ i, Graph (w.freeΦ (f i)).operator v (z i)) (s : Finset α) :
    Amplitude (∑ i ∈ s, f i) ∧
    Graph (w.freeΦ (∑ i ∈ s, f i)).operator v (∑ i ∈ s, z i) := by
  have hW {g : Amp} (hg : Amplitude g) :
      Stone (w.freeΦ g) (fun t : ℝ => S.displacement (t • g)) := by
    rw [← hs]
    exact w.ordinary g hg
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    refine ⟨zero_amplitude, ((hW zero_amplitude).2 _ _).mp ?_⟩
    simpa only [smul_zero,S.displacement_zero] using (hasDerivAt_const (0:ℝ) v)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have h := amplitude_add (hf i) ih.1
    exact ⟨h,ordinary_graph_add S (hf i) ih.1 (hW (hf i)) (hW ih.1) (hW h) (hz i) ih.2⟩

/-- Evaluate a real combination on any common graph vector. Coordinates
refer to the unscaled ambient frame as in StationFlags.Central. -/
theorem stationMomentLabel_graph (S : Sectors x.H) (hs : x.F.D = S.displacement)
    (w : Field x) (f : AxisIndex ι → Amp) (hf : ∀ i, Amplitude (f i))
    (R : AxisIndex ι → Module.End ℂ x.H.E) (v : x.H.E)
    (hR : ∀ i, Graph (w.freeΦ (Real.sqrt 2 • f i)).operator v (R i v))
    (p : AxisIndex ι → ℝ) {g : Amp} (hg : Amplitude g)
    (he : g =ᵐ[volume] ∑ i, p i • f i) :
    Graph (w.freeΦ g).operator v
      (stationMomentAxis R ((Real.sqrt 2)⁻¹ • p) v) := by
  let r := Real.sqrt 2
  let d := r⁻¹ • p
  let z (i : AxisIndex ι) := d i • R i v
  have hW {u : Amp} (hu : Amplitude u) :
      Stone (w.freeΦ u) (fun t : ℝ => S.displacement (t • u)) := by
    rw [← hs]
    exact w.ordinary u hu
  have hv (i : AxisIndex ι) : Graph (w.freeΦ (p i • f i)).operator v (z i) := by
    have hr : r ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hd : d i • (r • f i) = p i • f i := by
      rw [smul_smul,show d i = r⁻¹ * p i from rfl,mul_right_comm,inv_mul_cancel₀ hr,one_mul]
    have h := amplitude_smul (r:ℂ) (hf i)
    have h' := ordinary_graph_real_smul S (d i) (hW h)
      (hW (amplitude_smul (d i:ℂ) h)) (hR i)
    rw [← hd]
    exact h'
  obtain ⟨hp,hp'⟩ := momentSumGraph S hs w _ (fun i => amplitude_smul (p i:ℂ) (hf i)) v z hv
    Finset.univ
  have hw (t : ℝ) : S.displacement (t • g) = S.displacement (t • ∑ i, p i • f i) := by
    apply S.displacement_congr (amplitude_smul (t:ℂ) hg) (amplitude_smul (t:ℂ) hp)
    filter_upwards [he] with k hk
    exact congrArg (fun u => t • u) hk
  have hz : stationMomentAxis R d v = ∑ i, z i := by
    simp only [stationMomentAxis,LinearMap.sum_apply,LinearMap.smul_apply,Complex.coe_smul,z]
  rw [hz]
  apply ((hW hg).2 _ _).mp
  simp_rw [hw]
  exact ((hW hp).2 _ _).mpr hp'

end QG.Scalar.Measurements.Stations
