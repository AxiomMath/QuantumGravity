import QG.Geometry.Hamiltonian.LocalBlock

/-! A compact real Schwartz counterpoint to the spherical cancellation.
Take two cosine packets with a common radial cutoff, directed along the
first and second coordinate axes. -/

noncomputable section
open Filter
open scoped Topology ContDiff
namespace QG.Geometry
open ScalarModel LocalBlock

private def incident (x : Space3) := Real.cos (x 0) + Real.cos (x 1)

private theorem incident_deriv (i : Axis) :
    partialD incident i = fun x => -Real.sin (x 0) * kr 0 i + -Real.sin (x 1) * kr 1 i := by
  have hc (j : Axis) : Differentiable ℝ (fun x : Space3 => Real.cos (x j)) :=
    Real.differentiable_cos.comp (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).differentiable
  funext x
  have h : partialD incident i x = partialD (fun y => Real.cos (y 0)) i x +
      partialD (fun y => Real.cos (y 1)) i x := by
    unfold incident partialD
    rw [fderiv_fun_add (hc 0 x) (hc 1 x)]
    rfl
  rw [h, along 0 i _ Real.differentiable_cos, along 1 i _ Real.differentiable_cos]
  simp only [Real.deriv_cos]

private theorem incident_read (f : Test) (h : ⇑f =ᶠ[𝓝 0] incident) :
    blockRead 2 (gradientOuter f f) 0 = -4 := by
  let S := gradientOuter f f
  have hd (i : Axis) : ⇑(testD i f) =ᶠ[𝓝 0] partialD incident i := spatial_congr_nhds h [i]
  have hd₀ : ⇑(testD 0 f) =ᶠ[𝓝 0] fun x => -Real.sin (x 0) := by
    simpa [incident_deriv, kr] using hd 0
  have hd₁ : ⇑(testD 1 f) =ᶠ[𝓝 0] fun x => -Real.sin (x 1) := by
    simpa [incident_deriv, kr] using hd 1
  have hd₂ : ⇑(testD 2 f) =ᶠ[𝓝 0] (0 : Function3) := by
    simpa [incident_deriv, kr] using! hd 2
  let u : ℝ → ℝ := fun t => Real.sin t * Real.sin t
  have hu : Differentiable ℝ u := Real.differentiable_sin.mul Real.differentiable_sin
  have h₀ : ⇑(S 0 0) =ᶠ[𝓝 0] fun x => u (x 0) := by
    filter_upwards [hd₀] with x hx
    simp [S, gradientOuter, multiplyTest_apply, hx, u]
  have h₁ : ⇑(S 1 1) =ᶠ[𝓝 0] fun x => u (x 1) := by
    filter_upwards [hd₁] with x hx
    simp [S, gradientOuter, multiplyTest_apply, hx, u]
  have h₀₁ : ⇑(S 0 1) =ᶠ[𝓝 0] fun x => Real.sin (x 0) * Real.sin (x 1) := by
    filter_upwards [hd₀, hd₁] with x hx hy
    simp [S, gradientOuter, multiplyTest_apply, hx, hy]
  have hsymm (i j : Axis) : S i j = S j i := by
    ext x
    simp only [S, gradientOuter, multiplyTest_apply, mul_comm]
  have h₂ (j : Axis) : ⇑(S 2 j) =ᶠ[𝓝 0] (0 : Function3) := by
    filter_upwards [hd₂] with x hx
    simp [S, gradientOuter, multiplyTest_apply, hx]
  have ho (i j : Axis) : ⇑(transverseTest i 2 (S i j)) =ᶠ[𝓝 0] (0 : Function3) := by
    have ha : partialD (fun x => Real.sin (x 0) * Real.sin (x 1)) 2 = 0 := by
      simp [separated _ _ Real.differentiable_sin Real.differentiable_sin, kr]
      rfl
    have hh (k : Axis) (hk : k ≠ 2) : partialD (fun x => u (x k)) 2 = 0 := by
      simp [along _ _ u hu, kr, hk]
      rfl
    fin_cases i <;> fin_cases j
    · exact off h₀ (by decide) (hh 0 (by decide))
    · exact off h₀₁ (by decide) ha
    · rw [hsymm]; exact LocalBlock.zero (h₂ _) _ _
    · rw [hsymm]; exact off h₀₁ (by decide) ha
    · exact off h₁ (by decide) (hh 1 (by decide))
    · rw [hsymm]; exact LocalBlock.zero (h₂ _) _ _
    all_goals exact LocalBlock.zero (h₂ _) _ _
  have ho' (i j : Axis) : transverseTest j 2 (transverseTest i 2 (S i j)) 0 = 0 :=
    (LocalBlock.zero (ho i j) _ _).eq_of_nhds
  have hc (i j : Axis) : transverseTest 2 2 (transverseTest i j (S i j)) 0 =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2 else 0 := by
    have he : transverseTest 1 0 (S 1 0) = transverseTest 0 1 (S 0 1) := by
      rw [hsymm 1 0]
      simp [transverseTest, kr, testD_comm (S 0 1) 1 0]
    fin_cases i <;> fin_cases j <;> norm_num
    · exact (LocalBlock.zero (single 0 u hu h₀) _ _).eq_of_nhds
    · exact last (mixed h₀₁)
    · exact (LocalBlock.zero (ho 0 2) _ _).eq_of_nhds
    · rw [he]; exact last (mixed h₀₁)
    · exact (LocalBlock.zero (single 1 u hu h₁) _ _).eq_of_nhds
    · exact (LocalBlock.zero (ho 1 2) _ _).eq_of_nhds
    all_goals exact (LocalBlock.zero (LocalBlock.zero (h₂ _) _ _) _ _).eq_of_nhds
  change blockRead 2 S 0 = _
  simp only [blockRead, sum_apply, _root_.sub_apply, _root_.add_apply, ho', hc]
  norm_num [Fin.sum_univ_three]

def axisPacket (χ : ContDiffBump (0 : Space3)) (i : Axis) : Test :=
  (HasCompactSupport.mul_left χ.hasCompactSupport).toSchwartzMap
    (((EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff.cos).mul χ.contDiff)

theorem axisPacket_apply (χ : ContDiffBump (0 : Space3)) (i : Axis) (x : Space3) :
    axisPacket χ i x = Real.cos (x i) * χ x := rfl

theorem two_axis_force (c : Constants) (χ : ContDiffBump (0 : Space3)) :
    scalarForce c (axisPacket χ 0 + axisPacket χ 1) ≠ 0 := by
  apply scalarForce_ne_of_block _ _ 2
  intro he
  have h : ⇑(axisPacket χ 0 + axisPacket χ 1) =ᶠ[𝓝 0] incident := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self χ.rIn_pos)] with x hx
    simp [incident, axisPacket_apply, show χ x = 1 from hx]
  have hh := incident_read _ h
  rw [he] at hh
  norm_num at hh

end QG.Geometry
