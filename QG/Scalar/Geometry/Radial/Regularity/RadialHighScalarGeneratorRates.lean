import QG.Scalar.Geometry.Radial.Regularity.RadialHighScalarCoefficients
import QG.Scalar.Geometry.Radial.Evolution.RadialAffinePhaseRate

/-! The actual selected scalar momentum and configuration-gradient rates
have locally uniform Lebesgue jets at every fixed order. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet.HighScalar
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private gen_phi_gradient gen_pi_split from QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorRemainder
open private sliceProfile from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

/-- The scalar part of the physical Hamiltonian generator in free energy
coordinates. The four rows are momentum and the three gradients. -/
def scalarRow (q : Option Axis) (r : SelectedScalarDirection A K C) (s : ℝ) : Function3 :=
  match q with
  | none => fun x => (r.gen s x).pi
  | some k => partialD (fun x => (r.gen s x).phi) k

private theorem gen_scalar_config_ray (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 6 ≤ m) (k : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (scalarRow (some k)) := by
  have hN := weight_nonneg (A := A) (K := K) (C := C) m
  have hV := free_scalar_profile_ray (A := A) (C := C) hK m none [] (by simp)
  have hVD := free_scalar_profile_ray (A := A) (C := C) hK m none [k] (by simp)
  have hQ (i : Axis) := free_scalar_profile_ray (A := A) (C := C) hK m (some i) [] (by simp)
  have hQD (i : Axis) := free_scalar_profile_ray (A := A) (C := C) hK m (some i) [k] (by simp)
  have h₁ := (time_coeff_gradient_ray (A := A) hK hC hm k).mul hN hV
  have h₂ := (time_coeff_ray (A := A) hK hC hm).mul_rate hN hVD
  have h₃ (i : Axis) := (aux_gradient_ray (A := A) hK hC hm (true,some i) k).mul hN (hQ i)
  have h₄ (i : Axis) := (aux_value_ray (A := A) hK hC hm (true,some i)).mul_rate hN (hQD i)
  refine ((h₁.add h₂).add (RateRay.fun_sum Finset.univ (fun i _ => (h₃ i).add (h₄ i)))).eventuallyEq
    fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  exact (gen_phi_gradient r hs x k).symm

private theorem gen_scalar_momentum_ray (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 6 ≤ m) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (scalarRow none) := by
  have hN := weight_nonneg (A := A) (K := K) (C := C) m
  have hV := free_scalar_profile_ray (A := A) (C := C) hK m none [] (by simp)
  have hVD (i : Axis) := free_scalar_profile_ray (A := A) (C := C) hK m none [i] (by simp)
  have hQ (j : Axis) := free_scalar_profile_ray (A := A) (C := C) hK m (some j) [] (by simp)
  have hQD (i j : Axis) := free_scalar_profile_ray (A := A) (C := C) hK m (some j) [i] (by simp)
  have h₁ (i j : Axis) := (flux_coeff_gradient_ray (A := A) hK hC hm i i j).mul hN (hQ j)
  have h₂ (i j : Axis) := (flux_coeff_ray (A := A) hK hC hm i j).mul_rate hN (hQD i j)
  have h₃ (i : Axis) := (aux_gradient_ray (A := A) hK hC hm (true,some i) i).mul hN hV
  have h₄ (i : Axis) := (aux_value_ray (A := A) hK hC hm (true,some i)).mul_rate hN (hVD i)
  have h := RateRay.fun_sum Finset.univ (fun i _ =>
    ((RateRay.fun_sum Finset.univ (fun j _ => (h₁ i j).add (h₂ i j))).add (h₃ i)).add (h₄ i))
  refine h.eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  exact (gen_pi_split r hs x).symm

/-- Through any fixed order at least six, all four differentiated scalar
rows of the actual selected ADM generator are smooth and cost at most
one free energy order. A common bound holds on a compact set of dates
in physical spatial Lebesgue measure. -/
theorem selected_scalar_generator_jet_price (hK : IsCompact K) (hC : 0 ≤ C)
    (m : ℕ) (hm : 6 ≤ m) :
    ∃ B ≥ (0 : ℝ), ∃ d : Option Axis → SelectedScalarDirection A K C → Function3,
      ∀ q r, RateJets m (B * xNorm (m+1) r.w) (d q r) ∧
        ∀ x, HasDerivAt (fun s : ℝ => scalarRow q r s x) (d q r x) 0 := by
  have h (q : Option Axis) : RateRay m (weight m (A := A) (K := K) (C := C)) (scalarRow q) := by
    cases q with
    | none => exact gen_scalar_momentum_ray hK hC hm
    | some k => exact gen_scalar_config_ray hK hC hm k
  choose B hB d hd using h
  refine ⟨∑ q, B q, Finset.sum_nonneg (fun q _ => hB q), d, fun q r => ⟨?_, (hd q r).1⟩⟩
  apply (hd q r).2.2.2.mono
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun q _ => hB q) (Finset.mem_univ q))
    (weight_nonneg m r)

/-- A pointwise realization of a scalar generator row has the same
ordered spatial estimates as the selected derivative. -/
theorem selected_scalar_generator_jet_bound (hK : IsCompact K) (hC : 0 ≤ C)
    (m : ℕ) (hm : 6 ≤ m) :
    ∃ B ≥ (0 : ℝ), ∀ (q : Option Axis) (r : SelectedScalarDirection A K C) (f : Function3),
      (∀ x, HasDerivAt (fun s : ℝ => scalarRow q r s x) (f x) 0) →
      RateJets m (B * xNorm (m+1) r.w) f := by
  obtain ⟨B,hB,d,h⟩ := selected_scalar_generator_jet_price (A := A) hK hC m hm
  refine ⟨B,hB,fun q r f hf => ?_⟩
  have he : d q r = f := funext fun x => ((h q r).2 x).unique (hf x)
  rw [← he]
  exact (h q r).1

/-- Compact-date loss-one estimates on the scalar generators of the
literal affine phase equation, uniform over all smooth free directions. -/
theorem radial_affine_scalar_generator_jet_price (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (m : ℕ) (hm : 6 ≤ m) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w → ∀ q : Option Axis,
      ∃ f : Function3, RateJets m (B * xNorm (m+1) w) f ∧
        ∀ x, HasDerivAt (fun s : ℝ => radialAffineScalarRate A t w q s x) (f x) 0 := by
  obtain ⟨C,hC,hDirection⟩ := radial_selected_direction_on_compact A hK
  obtain ⟨B,hB,d,hd⟩ := selected_scalar_generator_jet_price (A := A) hK hC m hm
  refine ⟨B,hB,fun t ht w hw q => ?_⟩
  obtain ⟨r,hr,hw'⟩ := hDirection t ht w hw
  refine ⟨d q r, ?_, fun x => ?_⟩
  · simpa only [hw'] using (hd q r).1
  · rw [← hr, ← hw']
    cases q with
    | none => exact (hd none r).2 x
    | some k => exact (hd (some k) r).2 x

end QG.Scalar.Geometry.Dirichlet.HighScalar
