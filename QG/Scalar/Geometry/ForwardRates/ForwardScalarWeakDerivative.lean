import QG.Scalar.Geometry.ForwardRates.ForwardWeakSpatialSlope
import QG.Scalar.Geometry.ForwardRates.ForwardSlabContinuity

/-! Tested time derivatives of the two native scalar rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow
open private scalarConfigurationRate from QG.Scalar.Geometry.ForwardRates.ForwardScalarTime
open private scalarMomentumRate from QG.Scalar.Geometry.ForwardRates.ForwardScalarMomentumTime
open private contDiffOn_timeDeriv_of_joint from QG.Scalar.Geometry.MassVariation.MassRayMixed

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private def scalarFreeRow (f : ℝ → Amp) (q : Option Axis) (s : ℝ) : Function3 :=
  match q with
  | none => velocity (f s) sc
  | some i => partialD (position (f s) sc) i

def forwardScalarNativeRate (f : ℝ → Amp) (solve : Solver) (q : Option Axis) (s : ℝ) : Function3 :=
  match q with
  | none => scalarMomentumRate f solve s
  | some i => partialD (scalarConfigurationRate f solve s) i

/-- The degree-zero Fourier profile slot for either native free momentum
or one spatial configuration derivative. -/
def forwardZeroSlot (c : Component) (q : Option Axis) : RadialEnergySlot 0 :=
  ((⟨0,Fin.elim0⟩,c),q)

theorem forward_zero_slot_cases (i : RadialEnergySlot 0) :
    i = forwardZeroSlot i.1.2 i.2 := by
  rcases i with ⟨⟨⟨n,l⟩,c⟩,q⟩
  have hn : n = 0 := Fin.ext (by omega)
  subst n
  have hl : l = Fin.elim0 := funext fun x => Fin.elim0 x
  subst l
  rfl

private theorem scalarFreeRow_joint {I : Set ℝ} (hI : IsOpen I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve) (q : Option Axis) :
    ContDiffOn ℝ 1 (fun p : ℝ × Space3 => scalarFreeRow f q p.1 p.2) (I ×ˢ univ) := by
  cases q with
  | none => simpa only [scalarFreeRow,Nat.cast_one] using ((hSlab.1 1).2.2 sc).2
  | some i =>
    have hPos : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1)
        (fun p : ℝ × Space3 => position (f p.1) sc p.2) (I ×ˢ univ) := by
      convert ((hSlab.1 2).2.2 sc).1 using 1; norm_num
    exact contDiffOn_partialD_of_joint hI hPos i

private theorem scalarFreeRow_deriv {I : Set ℝ} (hI : IsOpen I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    (q : Option Axis) (s : ℝ) (hs : s ∈ I) (x : Space3) :
    HasDerivAt (fun u => scalarFreeRow f q u x) (forwardScalarNativeRate f solve q s x) s := by
  cases q with
  | none => exact ((hSlab.2 s hs).2.2.2 x).1.2.2
  | some i =>
    have hPos : ContDiffOn ℝ 2 (fun p : ℝ × Space3 => position (f p.1) sc p.2)
        (I ×ˢ univ) := by simpa only [Nat.cast_ofNat] using ((hSlab.1 2).2.2 sc).1
    have he : (fun z => deriv (fun u => position (f u) sc z) s) =
        scalarConfigurationRate f solve s :=
      funext fun z => (radial_slab_free_metric_scalar_rates hI hSlab hs z).2.1.deriv
    simpa only [scalarFreeRow,forwardScalarNativeRate,he] using
      hasDerivAt_partialD_of_joint_contDiff hI hPos hs x i

/-- On the actual buffered slab every continuous linear scalar-row
test has the derivative of the corresponding physical ADM row. -/
theorem radial_forward_scalar_tested_deriv
    {I K : Set ℝ} (hI : IsOpen I) (hK : IsCompact K) (hc : Convex ℝ K) (hKI : K ⊆ I)
    {t : ℝ} (ht : K ∈ 𝓝 t) {y f : ℝ → Amp} {d C : ℝ} {solve : Solver}
    (hSlab : slab I y d f solve) (hRates : ForwardSlabRateBounds K f solve C)
    (q : Option Axis) :
    ∃ U : RadialLinearL2, (U : Function3) =ᵐ[volume] forwardScalarNativeRate f solve q t ∧
      ∀ W : RadialLinearL2 →L[ℝ] ℝ,
        HasDerivAt (fun s => W (radialRawProfileCLM (forwardZeroSlot sc q) (coordinates 0 (f s))))
          (W U) t := by
  let F := scalarFreeRow f q
  let D := forwardScalarNativeRate f solve q
  have hDer (s : ℝ) (hs : s ∈ I) (x : Space3) := scalarFreeRow_deriv hI hSlab q s hs x
  have hCont : ContinuousOn (fun p : ℝ × Space3 => D p.1 p.2) (K ×ˢ univ) := by
    have hF : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (fun p : ℝ × Space3 => F p.1 p.2)
        (I ×ˢ univ) := by simpa only [zero_add] using scalarFreeRow_joint hI hSlab q
    apply ((contDiffOn_timeDeriv_of_joint hI (n := 0) hF).continuousOn.mono
      (prod_mono hKI (subset_refl univ))).congr
    exact fun p hp => (hDer p.1 (hKI hp.1) p.2).deriv.symm
  have hRate (s : ℝ) (hs : s ∈ K) : MemLp (D s) 2 volume ∧ lpNorm (D s) 2 volume ≤ C := by
    cases q with
    | none => exact hRates.scalarMomentum s hs
    | some i => exact hRates.scalarGradient s hs i
  have htK := mem_of_mem_nhds ht
  let p (s : ℝ) := radialRawProfileCLM (forwardZeroSlot sc q) (coordinates 0 (f s))
  have hRow (s : ℝ) (hs : s ∈ K) : (p s : Function3) =ᵐ[volume] F s := by
    have h := radial_raw_profile_clm_ae ((hSlab.2 s (hKI hs)).1.1) (forwardZeroSlot sc q)
    cases q <;> simpa only [p,F,scalarFreeRow,forwardZeroSlot,rawRadialProfile,
      List.ofFn_zero,List.nil_append,spatialDerivative,List.foldr_cons,List.foldr_nil] using h
  have hSlope : ∀ᶠ s in 𝓝[≠] t, (slope p t s : Function3) =ᵐ[volume]
      fun x => slope (fun r => F r x) t s := by
    filter_upwards [nhdsWithin_le_nhds ht] with s hs
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul (s-t)⁻¹ (p s-p t),Lp.coeFn_sub (p s) (p t),
      hRow s hs,hRow t htK] with x hsm hsub hright hleft
    simpa only [Pi.smul_apply,Pi.sub_apply,hsub,hleft,hright,slope_def_module] using hsm
  refine ⟨(hRate t htK).1.toLp (D t),(hRate t htK).1.coeFn_toLp,fun W => ?_⟩
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (forward_l2_tested_time_slope hK hc ht (fun s hs => hDer s (hKI hs))
    hCont hRates.nonnegative hRate (slope p t) hSlope W).congr'
  exact .of_forall fun s => by simp only [p,slope_def_module,map_smul,map_sub]

end QG.Scalar.Geometry.Dirichlet
