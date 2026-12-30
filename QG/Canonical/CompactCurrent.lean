import QG.Canonical.CurrentForm

noncomputable section
open Filter QG.ScalarModel QG.Geometry
open scoped Topology

namespace QG.Canonical.Energy

private theorem variation_eventually_zero_near {v : Aux} (hv : variation v) :
    ∀ᶠ x in cocompact Space3, ∀ f ∈ auxFields v, f =ᶠ[𝓝 x] 0 := by
  apply (auxFields v).finite_toSet.eventually_all.mpr
  intro f hf
  have h : ∀ᶠ x in cocompact Space3, x ∉ tsupport f :=
    (hv f hf).1.compl_mem_cocompact
  exact h.mono fun _ hx => notMem_tsupport_iff_eventuallyEq.mp hx

private theorem partialD_eq_of_eventuallyEq {f g : Function3} {x : Space3}
    (h : f =ᶠ[𝓝 x] g) (i : Axis) : partialD f i x = partialD g i x := by
  unfold partialD
  rw [h.fderiv_eq (𝕜 := ℝ)]

/-- The boundary current changes only on a compact set under compactly
supported variations of the auxiliary fields. -/
theorem boundary_sub_hasCompactSupport
    {v w : Aux} (hv : variation v) (hw : variation w)
    (a : Aux) (c : Constants) (y : Amp) (t s : ℝ) (k : Axis) :
    HasCompactSupport ((boundary c y (a + t • v + s • w) - boundary c y a) k) := by
  let b : Aux := a + t • v + s • w
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact]
  change ∀ᶠ x in cocompact Space3, boundary c y b k x - boundary c y a k x = 0
  filter_upwards [variation_eventually_zero_near hv, variation_eventually_zero_near hw]
    with x hvx hwx
  have memY (d : Aux) (i : Axis) : d.1.2 i ∈ auxFields d := by
    simp only [auxFields, List.mem_append, List.mem_ofFn]
    exact Or.inl (Or.inr ⟨i, rfl⟩)
  have memV (d : Aux) (i : Axis) : d.2.2 i ∈ auxFields d := by
    simp only [auxFields, List.mem_append, List.mem_ofFn]
    exact Or.inr ⟨i, rfl⟩
  have hu : b.1.1 =ᶠ[𝓝 x] a.1.1 := by
    filter_upwards [hvx v.1.1 (by simp [auxFields]), hwx w.1.1 (by simp [auxFields])]
      with z hzv hzw
    simp [b, hzv, hzw]
  have hY (i : Axis) : b.1.2 i =ᶠ[𝓝 x] a.1.2 i := by
    filter_upwards [hvx (v.1.2 i) (memY v i), hwx (w.1.2 i) (memY w i)] with z hzv hzw
    simp [b, hzv, hzw]
  have hn : b.2.1 =ᶠ[𝓝 x] a.2.1 := by
    filter_upwards [hvx v.2.1 (by simp [auxFields]), hwx w.2.1 (by simp [auxFields])]
      with z hzv hzw
    simp [b, hzv, hzw]
  have hV (i : Axis) : b.2.2 i =ᶠ[𝓝 x] a.2.2 i := by
    filter_upwards [hvx (v.2.2 i) (memV v i), hwx (w.2.2 i) (memV w i)] with z hzv hzw
    simp [b, hzv, hzw]
  let metricA := (data y).metric c (potentials a)
  let metricB := (data y).metric c (potentials b)
  let momentumA := (data y).momentum c (potentials a)
  let momentumB := (data y).momentum c (potentials b)
  have hmetric : metricB =ᶠ[𝓝 x] metricA := by
    filter_upwards [hu] with z hz
    simp only [metricA, metricB, Fields.metric, potentials, hz]
  have hmetricD (i j l : Axis) :
      partialD (fun z => metricB z i j) l x = partialD (fun z => metricA z i j) l x :=
    partialD_eq_of_eventuallyEq (hmetric.mono fun _ hz => congrArg (fun m => m i j) hz) l
  have hmomentum : momentumB x = momentumA x := by
    have hYD (i j : Axis) : partialD (b.1.2 i) j x = partialD (a.1.2 i) j x :=
      partialD_eq_of_eventuallyEq (hY i) j
    simp only [momentumB, momentumA, Fields.momentum, potentials, hYD]
  have hgamma : gamma3 metricB x = gamma3 metricA x := by
    funext i j l
    simp only [gamma3, hmetric.eq_of_nhds, hmetricD]
  have hflux : flux metricB k x = flux metricA k x := by
    simp only [flux, densInv, hmetric.eq_of_nhds, hgamma]
  have hmomentumVector (i : Axis) :
      momentumVector metricB momentumB i k x = momentumVector metricA momentumA i k x := by
    simp only [momentumVector, hmetric.eq_of_nhds, hmomentum]
  dsimp only [metricA, metricB] at hflux
  dsimp only [metricA, metricB, momentumA, momentumB] at hmomentumVector
  simp only [boundary, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    hflux, partialD_eq_of_eventuallyEq hu k, hn.eq_of_nhds,
    fun i => (hV i).eq_of_nhds, hmomentumVector, sub_self]

end QG.Canonical.Energy
