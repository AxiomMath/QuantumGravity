import QG.Construction.Regulation

/-! The real, unweighted L² scalar product on the two species. Schwartz
topologies on the lists are retained by mapping into a separate L² space. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Approximation
open ScalarModel

abbrev Component := Option (Axis × Axis)
abbrev RealL2 := ↥(Lp ℝ 2 (volume : Measure Space3))
abbrev SliceL2 := PiLp 2 (fun _ : Component => RealL2)

def component (i : Component) : Slice →L[ℝ] Test :=
  match i with
  | none => ContinuousLinearMap.snd ℝ TT Test
  | some (a, b) =>
    { toFun := fun v => v.1.val a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (continuous_apply b).comp ((continuous_apply a).comp
        (continuous_subtype_val.comp continuous_fst)) }

def inL2 : Slice →L[ℝ] SliceL2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Component => RealL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (SchwartzMap.toLpCLM ℝ ℝ 2 volume).comp (component i))

theorem inL2_apply (v : Slice) (i : Component) :
    inL2 v i = (component i v).toLp 2 volume := rfl

theorem toL2_injective : Function.Injective (fun f : Test => f.toLp 2 volume) := by
  intro f g h
  change f.toLp 2 volume = g.toLp 2 volume at h
  have hfg : (f : Space3 → ℝ) =ᵐ[volume] g :=
    (f.coeFn_toLp 2 volume).symm.trans (h.symm ▸ g.coeFn_toLp 2 volume)
  exact DFunLike.coe_injective ((f.continuous.ae_eq_iff_eq volume g.continuous).mp hfg)

theorem inL2_injective : Function.Injective inL2 := by
  intro u v h
  have he (i : Component) : component i u = component i v :=
    toL2_injective (congrArg (fun x : SliceL2 => x i) h)
  exact Prod.ext (Subtype.ext (funext fun i => funext fun j => he (some (i,j)))) (he none)

theorem inner_test (f g : Test) :
    ⟪f.toLp 2 volume, g.toLp 2 volume⟫_ℝ = ∫ x, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hx hy
  rw [hx, hy, Real.inner_apply]

theorem flat_eq_inner (u v : Slice) : flat u v = ⟪inL2 u, inL2 v⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp_rw [inL2_apply, inner_test]
  rw [← integral_finsetSum (f := fun i x => component i u x * component i v x)
    _ (fun i _ =>
    ((component i u).memLp 2 volume).integrable_mul ((component i v).memLp 2 volume))]
  simp only [Fintype.sum_option, Fintype.sum_prod_type]
  rfl

theorem continuous_flat : Continuous (fun p : Slice × Slice => flat p.1 p.2) := by
  simp_rw [flat_eq_inner]
  fun_prop

theorem flat_pos (u : Slice) (hu : u ≠ 0) : 0 < flat u u := by
  rw [flat_eq_inner, real_inner_self_eq_norm_sq]
  refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h => hu ?_)
  exact inL2_injective (h.trans (map_zero inL2).symm)

def tensorSlot : TT →ₗ[ℝ] Slice := LinearMap.inl ℝ TT Test

def scalarSlot : Test →ₗ[ℝ] Slice := LinearMap.inr ℝ TT Test

@[simp] theorem flat_cross (u : TT) (v : Test) :
    flat (tensorSlot u) (scalarSlot v) = 0 := by
  change flat (u, 0) (0, v) = 0
  simp [flat]

@[simp] theorem flat_cross' (u : Test) (v : TT) :
    flat (scalarSlot u) (tensorSlot v) = 0 := by
  rw [flat_eq_inner, real_inner_comm, ← flat_eq_inner, flat_cross]

end QG.Approximation
