import QG.Scalar.Fields.SplitStress.LabSplitPair
import Mathlib.Topology.Instances.RealVectorSpace

/-! The physical split pair is real bilinear in its two profile labels. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition QG.Spectral Canonical.AppliedStress
open QG.Boson.Removal (graphInverse graphInverse_iff)
open private assigned_field_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnPhysicalDifference

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

/-- The physical graph values are real linear on a fixed first-power input. -/
private theorem profile_values_linear {c : Constants} {x : Realized c}
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (hScale : PowerScale S c.hbar x.F.energy)
    (u q : x.H.E)
    (hq : Graph (x.F.energy.power 1) u q)
    (A : Label → x.H.E) (hA : ∀ z, Graph (x.D.field z).operator (x.J u) (A z)) :
    ∃ L : Label →ₗ[ℝ] x.H.E, ∀ z, L z = A z := by
  obtain ⟨K, hKc, hK, hAdd⟩ := a.regularized b hScale
  let L : Label →+ x.H.E :=
    { toFun := fun z => x.J (K z q)
      map_zero' := by
        have hZero : K 0 = 0 := by
          have h := hAdd 0 0
          rw [zero_add] at h
          exact add_left_cancel (by simpa only [add_zero] using h.symm)
        rw [hZero, zero_apply, map_zero]
      map_add' := fun z w => by rw [hAdd, add_apply, map_add] }
  have hLc : Continuous L := x.J.continuous.comp (hKc.clm_apply continuous_const)
  refine ⟨(L.toRealLinearMap hLc).toLinearMap, fun z => ?_⟩
  change x.J (K z q) = A z
  apply graphUnique _ (hA z)
  apply (Fields.labSplitGraph_transport a S b hx z _ _).mp
  rw [(graphInverse_iff hScale.nonnegative 1 u q).mp (by simpa only [Nat.cast_one] using hq)]
  exact hK z q

/-- Bilinearity follows by testing the ordered product on the dense fifth
domain and using the real-linear physical values there and at the vacuum. -/
theorem profile_pair_linear {c : Constants} {x : Realized c} {f : Factors x}
    (hf : Assigned x f) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    (Y : fifth x → ℝ → Label → x.H.E) (V : Label → x.H.E)
    (T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E)
    (hY : ∀ v s z, Graph (x.D.field z).operator (Lab.offset x s v.val) (Y v s z))
    (hVac : ∀ z, Graph (x.D.field z).operator x.o (V z))
    (hPair : ∀ s z w (v u : fifth x), ⟪v.val, T s z w u⟫_ℂ = ⟪Y v s z, Y u s w⟫_ℂ)
    (hd : Dense (fifth x : Set x.H.E)) (s : ℝ) (v : fifth x) :
    ∃ B : Label →ₗ[ℝ] Label →ₗ[ℝ] x.H.E, ∀ z w, B z w = Fields.labSplitPair V T s z w v := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hScale : PowerScale S c.hbar x.F.energy := by
    rw [hF]
    exact S.energyScale c.quantum
  have hVacPower : Graph (x.F.energy.power 1) x.o x.o := by
    rw [show x.o = x.F.o from x.Q.vacuum]
    simpa only [zero_add] using (powerOne x.F.energy x.F.o 0).mpr (vacuum_energy x.F)
  obtain ⟨L, hL⟩ := profile_values_linear a S b hx hScale x.o x.o hVacPower V
    (fun z => by simpa only [assigned_field_vacuum hf] using hVac z)
  have hLinear (u : fifth x) : ∃ A : Label →ₗ[ℝ] x.H.E, ∀ z, A z = Y u s z := by
    have hDom : x.J.symm u.val ∈ (x.F.energy.power 5).domain := u.property.2
    have hFive : Graph (x.F.energy.power 5) (x.J.symm u.val) (x.F.energy.power 5 ⟨_, hDom⟩) :=
      ⟨hDom, rfl⟩
    obtain ⟨q, hq, _⟩ := powerMono hScale.nonnegative (by norm_num : (1 : ℝ) ≤ 5) hFive
    have hOffset : Graph (x.F.energy.power 1) (x.F.free s (x.J.symm u.val)) (x.F.free s q) :=
      boundedPreserves (powerMeas 1) (forwardBB c.hbar s) hq
    exact profile_values_linear a S b hx hScale _ _ hOffset (Y u s) (hY u s)
  choose A hA using hLinear
  let P (z w : Label) := Fields.labSplitPair V T s z w v
  have hInner (u : fifth x) (z w : Label) :
      ⟪u.val, P z w⟫_ℂ = (1/2 : ℝ) • (⟪A u z, A v w⟫_ℂ + ⟪A u w, A v z⟫_ℂ) -
        (⟪L z, L w⟫_ℂ).re • ⟪u.val, v.val⟫_ℂ := by
    simp only [P, Fields.labSplitPair, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Submodule.subtype_apply, inner_sub_right, inner_smul_right_eq_smul,
      inner_add_right, hPair, hA, hL]
  have hSymm (z w : Label) : P z w = P w z := by
    apply hd.denseRange_val.eq_of_inner_right ℂ
    intro u
    have hVacSymm : (⟪L z, L w⟫_ℂ).re = (⟪L w, L z⟫_ℂ).re := by
      rw [← inner_conj_symm (L z), Complex.conj_re]
    rw [hInner, hInner, hVacSymm, add_comm (⟪A u z, A v w⟫_ℂ)]
  have hAdd (z z' w : Label) : P (z + z') w = P z w + P z' w := by
    apply hd.denseRange_val.eq_of_inner_right ℂ
    intro u
    simp only [hInner, inner_add_right, inner_add_left, map_add, Complex.add_re,
      Complex.real_smul, Complex.ofReal_add]
    ring
  have hSmul (k : ℝ) (z w : Label) : P (k • z) w = k • P z w := by
    apply hd.denseRange_val.eq_of_inner_right ℂ
    intro u
    simp only [hInner, inner_smul_right_eq_smul, inner_smul_left_eq_smul, map_smul,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.ofReal_mul]
    ring
  let B (z : Label) : Label →ₗ[ℝ] x.H.E :=
    { toFun := P z
      map_add' := fun w w' => by rw [hSymm z, hAdd, hSymm w z, hSymm w' z]
      map_smul' := fun k w => by rw [hSymm z, hSmul, hSymm w z, RingHom.id_apply] }
  refine ⟨{ toFun := B
            map_add' := fun z z' => LinearMap.ext fun w => hAdd z z' w
            map_smul' := fun k z => LinearMap.ext fun w => hSmul k z w },
    fun _ _ => rfl⟩

end QG.Scalar.Measurements.Laboratory
