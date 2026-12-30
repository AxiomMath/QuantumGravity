import QG.Geometry.Hamiltonian.TTProjection
import QG.Geometry.Hamiltonian.Vertices

/-! The force from pure scalar configuration data, as a spatial L² vector
and as a coefficient of the differentiated solved germ on a real plane. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Geometry
open ScalarModel

def gradientOuter (f g : Test) : TensorTest :=
  fun i j => multiplyTest (testD i f) (testD j g)

def scalarForce (c : Constants) (f : Test) : TensorL2 :=
  (c.kappa / 2) • spatialTT.starProjection (tensorL2 (gradientOuter f f))

theorem scalarForce_mem (c : Constants) (f : Test) : WeakTT (scalarForce c f) :=
  spatialTT.smul_mem _ (spatialTT.starProjection_apply_mem _)

theorem scalarForce_inner (c : Constants) (f : Test) (q : TT) :
    ⟪scalarForce c f, tensorL2 q.val⟫_ℝ =
      c.kappa / 2 * ∫ x, ∑ i, ∑ j, q.val i j x * partialD f i x * partialD f j x := by
  rw [scalarForce, real_inner_smul_left, (projectTT_iff.mp rfl).2 q,
    real_inner_comm, tensorL2_inner]
  simp only [gradientOuter, multiplyTest_apply, testD_apply, mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Minus the derivative in a tensor configuration direction u, at amplitude
t in a scalar configuration direction v. -/
def forceRay (F : E → ℝ) (u v : E) (t : ℝ) : ℝ := -fderiv ℝ F (t • v) u

theorem forceRay_deriv {F : E → ℝ} (hF : AnalyticAt ℝ F 0) (u v : E) (n : ℕ) :
    iteratedDeriv n (forceRay F u v) 0 =
      -iteratedFDeriv ℝ (n+1) F 0 (Fin.snoc (fun _ : Fin n => v) u) := by
  let A : (E →L[ℝ] ℝ) →L[ℝ] ℝ := -ContinuousLinearMap.apply ℝ ℝ u
  have ha : AnalyticAt ℝ (A ∘ fderiv ℝ F) 0 := (A.analyticAt _).comp hF.fderiv
  change iteratedDeriv n (fun t : ℝ => (A ∘ fderiv ℝ F) (t • v)) 0 = _
  rw [iteratedDeriv_ray ha, A.iteratedFDeriv_comp_left hF.fderiv.contDiffAt le_rfl,
    iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  rfl

private theorem forceRay_second {F : E → ℝ} (hF : AnalyticAt ℝ F 0) (u v : E) :
    iteratedDeriv 2 (forceRay F u v) 0 = -iteratedFDeriv ℝ 3 F 0 ![u, v, v] := by
  have perm : (![u, v, v] : Fin 3 → E) ∘ Equiv.swap 0 2 =
      Fin.snoc (fun _ : Fin 2 => v) u := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def, Fin.snoc]
  rw [forceRay_deriv hF, ← perm, hF.contDiffAt.iteratedFDeriv_comp_perm]

private theorem forceRay_first {F : E → ℝ} (hF : AnalyticAt ℝ F 0) (u v : E) :
    let r (x : E) := rayCoeff 2 (fun t : ℝ => F (t • x))
    iteratedDeriv 1 (forceRay F u v) 0 = r u + r v - r (u + v) := by
  let M := fderiv ℝ (fderiv ℝ F) 0
  have perm : (![u, v] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![v, u] := by
    funext i
    fin_cases i <;> simp
  have symm : M v u = M u v := by
    have h := hF.contDiffAt.iteratedFDeriv_comp_perm ![u, v] (Equiv.swap 0 1)
    rw [perm, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at h
    exact h
  have vec : Fin.snoc (fun _ : Fin 1 => v) u = ![v, u] := by
    funext i
    fin_cases i <;> simp [Fin.snoc]
  rw [forceRay_deriv hF, vec, iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
  simp only [rayCoeff, iteratedDeriv_ray hF, iteratedFDeriv_two_apply, map_add, _root_.add_apply]
  change -M v u = M u u / _ + M v v / _ - (M u u + M v u + (M u v + M v v)) / _
  rw [symm]
  norm_num
  ring

variable [FiniteDimensional ℝ E] {c : Constants} {d : ℕ}

private theorem free_split (q : TT) (f : Test) :
    freeEnergy ((q, 0), (0, 0)) + freeEnergy ((0, f), (0, 0)) =
      freeEnergy ((q, f), (0, 0)) := by
  unfold freeEnergy
  rw [← integral_add (freeDensity_integrable _) (freeDensity_integrable _)]
  congr 1
  funext x
  simp [freeDensity, tensorGradient, tensorSquare, gradientSquare, partialD_zero]
  ring

/-- This is the actual degree-two Taylor coefficient of the momentum
equation on every plane containing the test directions. -/
theorem scalar_force (C : Chart c) (b : Series) (hd : 4 ≤ d)
    (L : E →ₗ[ℝ] Label) (u v : E) (q : TT) (f : Test)
    (hu : L u = ((q, 0), (0, 0))) (hv : L v = ((0, f), (0, 0))) :
    Leading 2 (forceRay (fun y => b.germ C d (L y)) u v)
      ⟪scalarForce c f, tensorL2 q.val⟫_ℝ := by
  have H := plane_bounds C L
  have hF := H.restriction b d
  have diag (w : E) (n : ℕ) (hn : n < 3) :
      rayCoeff n (fun t : ℝ => b.germ C d (L (t • w))) = if n = 2 then freeEnergy (L w) else 0 := by
    rw [← energy_ray_coeff C (L w) hn, rayCoeff, iteratedDeriv_ray hF,
      H.protected_coeff b (by omega) (by omega), ← iteratedDeriv_ray H.energy]
    simp only [map_smul, rayCoeff]
  refine ⟨?_, ?_, ?_⟩
  · let A : (E →L[ℝ] ℝ) →L[ℝ] ℝ := -ContinuousLinearMap.apply ℝ ℝ u
    exact analytic_ray ((A.analyticAt _).comp hF.fderiv) v
  · intro k hk
    interval_cases k
    · have h := diag u 1 (by decide)
      rw [rayCoeff_one, ray_deriv hF] at h
      simp [forceRay, h]
    · rw [forceRay_first hF]
      simp only [diag _ 2 (by decide), ite_true, map_add, hu, hv, Prod.mk_add_mk, zero_add,
        add_zero, free_split, sub_self]
  · rw [forceRay_second hF, H.protected_coeff b (by decide) (by omega),
      (mixed_vertex C L u v v q f f hu hv hv).2, scalarForce_inner]
    norm_num
    ring

def forcePlane (q : TT) (f : Test) : ℝ × ℝ →ₗ[ℝ] Label where
  toFun y := ((y.1 • q, y.2 • f), (0, 0))
  map_add' _ _ := by simp [add_smul]
  map_smul' _ _ := by simp [mul_smul]

theorem scalar_force_iff (C : Chart c) (b : Series) (hd : 4 ≤ d)
    (f : Test) (w : TensorL2) :
    scalarForce c f = w ↔ WeakTT w ∧ ∀ q : TT,
      rayCoeff 2 (forceRay (fun y => b.germ C d (forcePlane q f y)) (1, 0) (0, 1)) =
        ⟪w, tensorL2 q.val⟫_ℝ := by
  have he (q : TT) := (scalar_force C b hd (forcePlane q f) (1, 0) (0, 1) q f
    (by simp [forcePlane]) (by simp [forcePlane])).at_degree
  have hfac : ((2 : ℕ).factorial : ℝ) ≠ 0 := by norm_num
  simp_rw [rayCoeff, he, mul_div_cancel_left₀ _ hfac]
  exact ⟨by rintro rfl; exact ⟨scalarForce_mem .., fun _ => rfl⟩,
    fun h => (scalarForce_mem ..).ext h.1 h.2⟩

end QG.Geometry
