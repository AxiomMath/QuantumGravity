import QG.Geometry.Hamiltonian.SourceRecursion
import QG.Geometry.Hamiltonian.RayTruncation

/-! Finite lower-order input for the source recursion and extraction
of the mixed variations on every real test plane. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

variable {c : Constants} {s : ℕ}

def lowerRay (C : Chart c) (z : Label) (j : ℕ) (t : ℝ) : Potentials where
  u x := ∑ i ∈ Finset.range j, t ^ i * (rayPot C z i).u x
  Y k x := ∑ i ∈ Finset.range j, t ^ i * (rayPot C z i).Y k x

theorem RayRecursion.truncated {C : Chart c} {z : Label} {j : ℕ} {v : Sources s}
    (H : RayRecursion C z j v) (hs : 5 ≤ s) :
    IsSourceCoeff c z (lowerRay C z j) j v := by
  obtain ⟨A, h0, ha, _, he⟩ := analytic_potentials C (rayLabel z) s hs
  have hc : ∀ i, readPotential (banachCoeff i A) = rayPot C z i := read_coeff ha he
  have hl := H.lower (truncateRay j A) (truncateRay_analytic j A) (truncateRay_zero j h0)
    (fun i hi => by rw [truncateRay_coeff A hi, hc])
  have h : readPotential ∘ truncateRay j A = lowerRay C z j := by
    funext t
    apply congrArg₂ Potentials.mk
    · funext x
      let M : Unknown s →L[ℝ] ℝ := sobEval (s+2) 0 x ∘L ContinuousLinearMap.fst ℝ _ _
      change M (∑ i ∈ Finset.range j, t ^ i • banachCoeff i A) = _
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => congrArg (t ^ i * ·)
        (congrFun (congrArg Potentials.u (hc i)) x)
    · funext k x
      let M : Unknown s →L[ℝ] ℝ := sobEval (s+2) 0 x ∘L
        (ContinuousLinearMap.proj k ∘L ContinuousLinearMap.snd ℝ _ _)
      change M (∑ i ∈ Finset.range j, t ^ i • banachCoeff i A) = _
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => congrArg (t ^ i * ·)
        (congrFun (congrFun (congrArg Potentials.Y (hc i)) k) x)
  rwa [h] at hl

def scalarLayer (C : Chart c) (z : Label) (j : ℕ) : Function3 :=
  rayField j (fun t : ℝ => scalarSource c (t • z) (lowerRay C z j t))

def vectorLayer (C : Chart c) (z : Label) (j : ℕ) (k : Axis) : Function3 :=
  rayField j (fun t : ℝ => vectorSource c (t • z) (lowerRay C z j t) k)

/-- The scalar and vector right hand sides in this statement use
only the lower coefficients. The two inverse operators are bounded
on the completed weighted spaces. -/
theorem taylor_recursion (C : Chart c) (z : Label) (j : ℕ) (hs : 5 ≤ s) :
    ∃ v : Sources s, scalarLayer C z j = ⇑(sobValue s 2 v.1) ∧
      (∀ k, vectorLayer C z j k = ⇑(sobValue s 2 (v.2 k))) ∧
      readPotential (sourceInverse s v) = rayPot C z j ∧
      Integrable (scalarLayer C z j) ∧
      rayCoeff j (fun t : ℝ => C.energy (t • z)) = 2 / c.gamma * ∫ x, scalarLayer C z j x := by
  obtain ⟨v, h⟩ := source_recursion C z j hs
  have he := h.truncated hs
  have hf : scalarLayer C z j = ⇑(sobValue s 2 v.1) := funext fun x => (he (none, x)).symm
  exact ⟨v, hf, fun k => funext fun x => (he (some k, x)).symm,
    h.potential, hf.symm ▸ h.integrable, by rw [hf, h.energy]⟩

theorem coefficient_polarization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (ha : AnalyticAt ℝ f 0) (n : ℕ) (v : Fin n → E) :
    iteratedFDeriv ℝ n f 0 v =
      iteratedFDeriv ℝ n (fun y => rayCoeff n (fun t : ℝ => f (t • y))) 0 v := by
  obtain ⟨p, r, hp⟩ := ha
  have he : (fun y => rayCoeff n (fun t : ℝ => f (t • y))) = fun y => p n (fun _ => y) := by
    funext y
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [rayCoeff, iteratedDeriv_ray ⟨p, r, hp⟩, ← hp.factorial_smul, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hn]
  rw [he, hp.iteratedFDeriv_eq_sum_of_completeSpace, (p n).iteratedFDeriv_comp_diagonal]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem mixed_energy_recursion (C : Chart c) (L : E →ₗ[ℝ] Label) {j : ℕ} (v : Fin j → E) :
    iteratedFDeriv ℝ j (fun y => C.energy (L y)) 0 v =
      iteratedFDeriv ℝ j (fun y => 2 / c.gamma * ∫ x, scalarLayer C (L y) j x) 0 v := by
  rw [coefficient_polarization (plane_bounds C L).energy]
  have he (y : E) : rayCoeff j (fun t : ℝ => C.energy (L (t • y))) =
      2 / c.gamma * ∫ x, scalarLayer C (L y) j x := by
    simp only [map_smul]
    obtain ⟨_, _, _, _, _, h⟩ := taylor_recursion C (L y) j (le_refl 5)
    exact h
  rw [funext he]

theorem mixed_potential_coeffs (C : Chart c) (L : E →ₗ[ℝ] Label) {j : ℕ}
    (v : Fin j → E) (k : Axis) (x : Space3) :
    iteratedFDeriv ℝ j (fun y => (C.solve (L y)).u x) 0 v =
      iteratedFDeriv ℝ j (fun y => (rayPot C (L y) j).u x) 0 v ∧
    iteratedFDeriv ℝ j (fun y => (C.solve (L y)).Y k x) 0 v =
      iteratedFDeriv ℝ j (fun y => (rayPot C (L y) j).Y k x) 0 v := by
  have H := plane_bounds C L
  constructor
  · rw [coefficient_polarization ((H.u 0).bound.eval x)]
    simp only [map_smul, rayPot, rayField]
  · rw [coefficient_polarization ((H.Y 0 k).bound.eval x)]
    simp only [map_smul, rayPot, rayField]

end QG.Geometry
