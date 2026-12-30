import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Measurements.NullFaces.Charts.FaceWardLiteralWave
import Mathlib.Topology.Baire.Lemmas

/-! Uniform boundedness for signed readings of the smooth energy directions. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Canonical.BH.RegularFlow Boson QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private wardEnergy_ray from QG.Scalar.Measurements.NullFaces.Charts.FaceWardLiteralWave

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

private def flightCoordinates (c : Constants) (w : Label) (n : ℕ) : Phase :=
  coordinates n (energyData c w)

/-- The product completion retains a *single* smooth energy at all
orders. The corresponding inverse half-energy amplitude can be singular. -/
private theorem energy_of_coordinate_closure {c : Constants} {x : ℕ → Phase}
    (hx : x ∈ closure (range (flightCoordinates c))) :
    ∃ v : Amp, SmoothEnergy v ∧ coordinates 2 v = x 2 := by
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp hx
  choose w hw using ha
  have h (m : ℕ) : Tendsto (fun n => coordinates m (energyData c (w n))) atTop (𝓝 (x m)) :=
    (tendsto_pi_nhds.mp ht m).congr fun n => congrFun (hw n).symm m
  let u (n : ℕ) (_ : Unit) := energyData c (w n)
  have hc (m : ℕ) : UniformCauchySeqOn (fun n t => coordinates m (u n t)) atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (h m).cauchySeq ε hε
    exact ⟨N,fun n hn k hk _ _ => hN n hn k hk⟩
  obtain ⟨v,hv,hLim⟩ := smooth_limit_of_coordinate_cauchy
    (u := u) (fun n _ _ => Canonical.CarrierLabels.smoothLabels c (w n)) hc
  exact ⟨v (),hv () (mem_univ _),tendsto_nhds_unique ((hLim 2).tendsto_at (mem_univ ())) (h 2)⟩

private theorem energy_open_ball {c : Constants} {U : Set (ℕ → Phase)}
    (hU : IsOpen U) {z : Label} (hz : flightCoordinates c z ∈ U) :
    ∃ j : ℕ, ∀ w : Label, xNorm j (energyData c w) < 1/((j:ℝ)+1) →
      flightCoordinates c (z+w) ∈ U := by
  by_contra! h
  choose w hSize hOut using h
  have hw (n : ℕ) := Canonical.CarrierLabels.smoothLabels c (w n)
  have hZero : Tendsto (fun n => flightCoordinates c (w n)) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro m
    change Tendsto (fun n => coordinates m (energyData c (w n))) atTop (𝓝 0)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      _ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (coordinates_norm_le_xNorm (hw n m)).trans
      ((lower_X hn (hw n n)).2.trans (hSize n).le)
  have hAdd : Tendsto (fun n => flightCoordinates c (z+w n)) atTop
      (𝓝 (flightCoordinates c z)) := by
    rw [← add_zero (flightCoordinates c z)]
    refine (hZero.const_add _).congr fun n => ?_
    funext m
    change coordinates m (energyData c z) + coordinates m (energyData c (w n)) =
      coordinates m (energyData c (z+w n))
    have he := wardEnergy_ray (c := c) z (w n) 1
    rw [one_smul,one_smul] at he
    rw [he,coordinates_add (Canonical.CarrierLabels.smoothLabels c z m) (hw n m)]
  obtain ⟨n,hn⟩ := (hAdd.eventually (hU.eventually_mem hz)).exists
  exact hOut n hn

private theorem energy_scale_bound {A D x y r : ℝ} (hx : 0 ≤ x)
    (hr : 0 < r) (h : ∀ t > (0:ℝ), t*x < r → t*|y| ≤ A*D) :
    |y| ≤ (A/r) * D * x := by
  have hε (ε : ℝ) (hε : 0 < ε) : |y| ≤ (A/r) * D * (x+ε) := by
    have hxε : 0 < x+ε := by positivity
    have ha : r/(x+ε) * x < r := by
      rw [div_mul_eq_mul_div,div_lt_iff₀ hxε]
      exact mul_lt_mul_of_pos_left (lt_add_of_pos_right x hε) hr
    have hb := h _ (div_pos hr hxε) ha
    rw [div_mul_eq_mul_div,div_le_iff₀ hxε] at hb
    calc
      |y| ≤ (A*D*(x+ε))/r := (le_div_iff₀ hr).mpr (by rwa [mul_comm |y|])
      _ = _ := by ring
  have hLim := ((tendsto_id (x := 𝓝[>] (0:ℝ))).mono_right nhdsWithin_le_nhds).const_add x
  simpa only [add_zero] using ge_of_tendsto (hLim.const_mul (A/r*D))
    (eventually_mem_nhdsWithin.mono hε)

/-- Every fixed compact source tests continuously in the second energy
coordinates. A pointwise estimate on all smooth directions then costs
a single finite order on labels, uniformly in the tested source. -/
theorem flight_energy_baire {ι : Type*} (c : Constants) (A : ι → Phase → ℝ)
    (D : ι → ℝ) (hD : ∀ i, 0 ≤ D i) (hc : ∀ i, Continuous (A i))
    (hLin : ∀ i z w (t : ℝ),
      A i (coordinates 2 (energyData c (z + t • w))) =
        A i (coordinates 2 (energyData c z)) + t * A i (coordinates 2 (energyData c w)))
    (hPoint : ∀ v : Amp, SmoothEnergy v → ∃ L ≥ (0:ℝ), ∀ i, |A i (coordinates 2 v)| ≤ L * D i) :
    ∃ j : ℕ, ∃ K ≥ (0:ℝ), ∀ i w,
      |A i (coordinates 2 (energyData c w))| ≤ K * D i * xNorm j (energyData c w) := by
  let S := closure (range (flightCoordinates c))
  let : Nonempty S := ⟨⟨flightCoordinates c 0,subset_closure (mem_range_self 0)⟩⟩
  let : CompleteSpace S := isClosed_closure.completeSpace_coe
  let E (n : ℕ) : Set S := ⋂ i, {u | |A i (u.val 2)| ≤ n * D i}
  have hClosed (n : ℕ) : IsClosed (E n) :=
    isClosed_iInter fun i => isClosed_le
      ((hc i).comp ((continuous_apply 2).comp continuous_subtype_val)).abs continuous_const
  have hCover : ⋃ n, E n = univ := by
    apply eq_univ_of_forall
    intro u
    obtain ⟨v,hv,he⟩ := energy_of_coordinate_closure u.property
    obtain ⟨L,_,hL⟩ := hPoint v hv
    obtain ⟨n,hn⟩ := exists_nat_ge L
    refine mem_iUnion.mpr ⟨n,mem_iInter.mpr fun i => ?_⟩
    change |A i (u.val 2)| ≤ (n:ℝ) * D i
    rw [← he]
    exact (hL i).trans (mul_le_mul_of_nonneg_right hn (hD i))
  obtain ⟨n,u,hu⟩ := nonempty_interior_of_iUnion_of_closed hClosed hCover
  obtain ⟨U,hU,hEq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := E n))
  obtain ⟨_,hz,z,rfl⟩ := mem_closure_iff.mp u.property U hU (by rwa [← hEq] at hu)
  have hBound (w : Label) (hw : flightCoordinates c w ∈ U) (i : ι) :
      |A i (coordinates 2 (energyData c w))| ≤ (n:ℝ) * D i := by
    let p : S := ⟨flightCoordinates c w,subset_closure (mem_range_self w)⟩
    have hp : p ∈ interior (E n) := by rw [← hEq]; exact hw
    exact mem_iInter.mp (interior_subset hp : p ∈ E n) i
  obtain ⟨j,hj⟩ := energy_open_ball hU hz
  have hr : 0 < 1/((j:ℝ)+1) := by positivity
  refine ⟨j,2*n / (1/((j:ℝ)+1)),by positivity,?_⟩
  intro i w
  refine energy_scale_bound (xNorm_nonneg _ _) hr ?_
  intro t ht hsize
  have hs : xNorm j (energyData c (t • w)) < 1/((j:ℝ)+1) := by
    rwa [energyData_smul,xNorm_smul t (Canonical.CarrierLabels.smoothLabels c w j),abs_of_pos ht]
  have h := (abs_sub _ _).trans (add_le_add (hBound _ (hj _ hs) i) (hBound z hz i))
  rw [hLin,add_sub_cancel_left,abs_mul,abs_of_pos ht,← two_mul,← mul_assoc] at h
  exact h

end QG.Scalar.Fields
