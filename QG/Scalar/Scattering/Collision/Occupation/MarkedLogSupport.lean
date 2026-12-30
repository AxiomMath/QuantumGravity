import QG.Scalar.Scattering.Collision.Occupation.MarkedLogDerivative
import QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise

/-! The one-soft-pole estimate extends to the support of every radial derivative. -/

noncomputable section
open Filter Set
open scoped Topology ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private theorem markedRho_rest_dilate (p : RestShapes 0) (q : RestShapes 1)
    (a : Fin 3) {m : ℝ} (hm : 0 < m) :
    markedRho (m • p.val) (m • q.val) a = ‖q.val a‖ := by
  have hp : total (m • p.val) = (m, 0) := by
    rw [total_smul _ hm.le, restShapes_total]
    simp
  rw [markedRho, hp, invariantMass_rest m hm.le]
  simp only [Pi.smul_apply, minkowski, inner_zero_left, add_zero, nullVec, norm_smul,
    Real.norm_of_nonneg hm.le]
  field_simp

private theorem total_dilate_restShape (n : ℕ) (p : RestShapes n) {m : ℝ} (hm : 0 ≤ m) :
    total (m • p.val) = (m, 0) := by
  rw [total_smul _ hm, restShapes_total]
  simp

/-- A log-radial cutoff derivative is supported where the one-soft-pole
bound extends by passage to the closure of the original cutoff support.
The nonzero soft fraction and both soft-band inequalities are explicit. -/
theorem exists_marked_unitTree_bound_on_log_support (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, ∀ (A : CollisionData) (p : RestShapes 0) (q : RestShapes 1)
      (a : Fin 3) (i : Spins 2) (j : Spins 3) (m : ℝ), A.Rs ≤ 1/2 → 0 < m →
      (0 : ℝ) ∈ tsupport (fun h => markedRadialWindow A c p.val q.val a (m * Real.exp h)) →
        let z := c.vertex * m
        let ρ := ‖q.val a‖
        z^6 ≤ ρ ∧ ρ ≤ z^4 ∧
          ‖treeEntry c p.val q.val i j‖ ≤ C * (1 + Real.log (1/z))^b / ρ := by
  obtain ⟨C, hC, b, htree⟩ := exists_marked_rest_tree_bound c
  refine ⟨C, hC, b, ?_⟩
  intro A p q a i j m hA hm hs z ρ
  let r (h : ℝ) := m * Real.exp h
  let z' (h : ℝ) := c.vertex * r h
  let l (h : ℝ) := 1 + Real.log (1 / z' h)
  let w (h : ℝ) := markedRadialWindow A c p.val q.val a (r h)
  have hw : ∃ᶠ h in 𝓝 0, w h ≠ 0 := mem_closure_iff_frequently.mp hs
  have hr (h : ℝ) : 0 < r h := mul_pos hm (Real.exp_pos h)
  have hz₁ (h : ℝ) : 0 < z' h := mul_pos (vertex_pos c) (hr h)
  have hzC : Continuous z' := by unfold z' r; fun_prop
  have hz₀ : z' 0 = z := by simp [z', z, r]
  have hlo : Tendsto (fun h => z' h ^ 6) (𝓝 0) (𝓝 (z^6)) := by
    have h : Tendsto (fun h => z' h ^ 6) (𝓝 0) (𝓝 (z' 0 ^ 6)) :=
      (hzC.continuousAt (x := 0)).tendsto.pow 6
    rwa [hz₀] at h
  have hhi : Tendsto (fun h => z' h ^ 4) (𝓝 0) (𝓝 (z^4)) := by
    have h : Tendsto (fun h => z' h ^ 4) (𝓝 0) (𝓝 (z' 0 ^ 4)) :=
      (hzC.continuousAt (x := 0)).tendsto.pow 4
    rwa [hz₀] at h
  have hwin (h : ℝ) (hn : w h ≠ 0) :
      markedWindow A c (r h • p.val) (r h • q.val) a ≠ 0 := by
    rwa [markedWindow_rest_dilate A c p.val q.val a (restShapes_total p) (hr h)]
  have hcut (h : ℝ) (hn : w h ≠ 0) : z' h^6 < ρ ∧ ρ < z' h^4 := by
    have hp := total_dilate_restShape 0 p (hr h).le
    have hmass : invariantMass (total (r h • p.val)) = r h := by
      rw [hp, invariantMass_rest _ (hr h).le]
    have hc := markedWindow_cuts A c (r h • p.val) (r h • q.val) a
      (hmass.symm ▸ hr h) (hwin h hn)
    have hlow := hc.softLower
    have hhigh := hc.softUpper
    rw [markedZ, hmass, markedRho_rest_dilate p q a (hr h)] at hlow hhigh
    exact ⟨hlow, hhigh⟩
  refine ⟨le_of_tendsto_of_frequently hlo (hw.mono fun h hh => (hcut h hh).1.le),
    le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds hhi
      (hw.mono fun h hh => (hcut h hh).2.le), ?_⟩
  have hlC : ContinuousAt l 0 := (continuousAt_const (y := (1 : ℝ))).add
    ((continuousAt_const.div hzC.continuousAt (hz₁ 0).ne').log (div_ne_zero one_ne_zero (hz₁ 0).ne'))
  have hlim : Tendsto (fun h => C * l h^b / ρ) (𝓝 0) (𝓝 (C * (1 + Real.log (1/z))^b / ρ)) := by
    have he : l 0 = 1 + Real.log (1/z) := by rw [show l 0 = 1 + Real.log (1 / z' 0) from rfl, hz₀]
    have h : Tendsto (fun h => C * l h^b / ρ) (𝓝 0) (𝓝 (C * l 0^b / ρ)) :=
      ((continuousAt_const (y := C)).mul (hlC.pow b)).div_const ρ
    rwa [he] at h
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds hlim
  refine hw.mono fun h hh => ?_
  have hj := htree A (r h • p.val) (r h • q.val) a i j (r h) (hr h)
    (total_dilate_restShape 0 p (hr h).le) (total_dilate_restShape 1 q (hr h).le) hA (hwin h hh)
  rw [treeEntry_dilate c _ (hr h), norm_smul, Real.norm_of_nonneg (sq_nonneg _),
    markedRho_rest_dilate p q a (hr h)] at hj
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (hr h))
  calc
    _ ≤ _ := hj
    _ = _ := by unfold l z'; ring

/-- Outside the support of the cutoff the log-radial derivatives of every
product using that cutoff vanish. -/
theorem iteratedDeriv_mul_markedRadialWindow_eq_zero_off_support
    (A : CollisionData) (c : Constants) (p : Shell 2) (q : Shell 3) (a : Fin 3)
    (m : ℝ) (g : ℝ → ℝ) (k : ℕ)
    (h : (0 : ℝ) ∉ tsupport (fun h => markedRadialWindow A c p q a (m * Real.exp h))) :
    iteratedDeriv k (fun h => g h * markedRadialWindow A c p q a (m * Real.exp h)) 0 = 0 := by
  have he : (fun h => markedRadialWindow A c p q a (m * Real.exp h)) =ᶠ[𝓝 0] fun _ => 0 := by
    exact (notMem_tsupport_iff_eventuallyEq.mp h)
  have he' : (fun h => g h * markedRadialWindow A c p q a (m * Real.exp h)) =ᶠ[𝓝 0] fun _ => 0 :=
    he.mono fun h hh => by
      change markedRadialWindow A c p q a (m * Real.exp h) = 0 at hh
      change g h * markedRadialWindow A c p q a (m * Real.exp h) = 0
      rw [hh, mul_zero]
  rw [he'.iteratedDeriv_eq k, iteratedDeriv_const]
  simp

end QG.Scalar.Scattering
