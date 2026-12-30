import QG.Geometry.Hamiltonian.PotentialCoeff

/-! Both elliptic inverses and the ADM integral at every Taylor order.
The same sources result from *any* analytic replacement of the unknown
with the prescribed lower coefficients. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

variable {s : ℕ} {c : Constants}

def sourceRay (c : Constants) (z : Label) (p : ℝ → Potentials) (t : ℝ) : SourceIndex → ℝ :=
  sourcePair (scalarSource c (t • z) (p t)) (vectorSource c (t • z) (p t))

def IsSourceCoeff (c : Constants) (z : Label) (p : ℝ → Potentials) (j : ℕ) (v : Sources s) :=
  ∀ i, sourceEval s i v = rayCoeff j (fun t => sourceRay c z p t i)

def solvedRay (C : Chart c) (z : Label) (t : ℝ) := C.solve (t • z)

theorem scalar_ray_decay (C : Chart c) (z : Label) :
    Decay 14 (fun t : ℝ => scalarSource c (t • z) (C.solve (t • z))) := by
  apply ((Decay.zero 14).sub ((plane_bounds C (rayLabel z)).laplacian 0).bound).congr
  filter_upwards [smallData_plane (rayLabel z) C.radii.1] with t ht
  obtain ⟨hr, _, hc, _⟩ := C.branch (t • z) ht
  funext x
  rw [constrained_source hc (hr.1 2), Pi.zero_apply, Pi.zero_apply, zero_sub]
  rfl

theorem energy_source_coeff (C : Chart c) (z : Label) (j : ℕ) :
    let F := rayField j (fun t : ℝ => scalarSource c (t • z) (C.solve (t • z)))
    Integrable F ∧ rayCoeff j (fun t : ℝ => C.energy (t • z)) =
      2 / c.gamma * ∫ x, F x := by
  obtain ⟨hi, he⟩ := (scalar_ray_decay C z).ray_integral (by decide) j
  have h : (fun t : ℝ => C.energy (t • z)) =ᶠ[𝓝 0]
      fun t : ℝ => 2 / c.gamma * ∫ x, scalarSource c (t • z) (C.solve (t • z)) x := by
    filter_upwards [smallData_plane (rayLabel z) C.radii.1] with t ht
    obtain ⟨hr, _, hc, _⟩ := C.branch (t • z) ht
    exact adm_source hc (hr.1 2)
  exact ⟨hi, (rayCoeff_congr j h).trans ((rayCoeff_scale _ _ _).trans
    (congrArg (2 / c.gamma * ·) he))⟩

private theorem pack_ray (c : Constants) (s : ℕ) :
    ∃ R : Coupled s → Sources s, AnalyticAt ℝ R 0 ∧
      HasFDerivAt R (0 : Coupled s →L[ℝ] Sources s) 0 ∧
      ∀ᶠ y in 𝓝 0, ∀ i, sourceEval s i (R y) =
        sourcePair ((readData y.1).scalarSource c (readPotential y.2))
          ((readData y.1).vectorSource c (readPotential y.2)) i := by
  obtain ⟨R, _, ha, he, hd⟩ := pack_sources ((ambient_bounds s).scalar_source c)
    ((ambient_bounds s).vector_source c)
  exact ⟨R, ha, hd rfl, he⟩

structure RayRecursion (C : Chart c) (z : Label) (j : ℕ) (v : Sources s) : Prop where
  actual : IsSourceCoeff c z (solvedRay C z) j v
  lower (A : ℝ → Unknown s) (ha : AnalyticAt ℝ A 0) (hz : A 0 = 0)
    (he : ∀ i < j, readPotential (banachCoeff i A) = rayPot C z i) :
      IsSourceCoeff c z (readPotential ∘ A) j v
  potential : readPotential (sourceInverse s v) = rayPot C z j
  integrable : Integrable (sobValue s 2 v.1)
  energy : rayCoeff j (fun t : ℝ => C.energy (t • z)) =
    2 / c.gamma * ∫ x, sobValue s 2 v.1 x

set_option maxHeartbeats 600000 in
theorem source_recursion (C : Chart c) (z : Label) (j : ℕ) (hs : 5 ≤ s) :
    ∃ v : Sources s, RayRecursion C z j v := by
  obtain ⟨R, ha, hd, he⟩ := pack_ray c s
  let B := includeLabel s ∘L (rayLabel z).toContinuousLinearMap
  obtain ⟨A, hA0, hA, _, hAeq⟩ := analytic_potentials C (rayLabel z) s hs
  have hB := B.analyticAt 0
  let u : ℝ → Coupled s := fun t => (B t, A t)
  have hu : AnalyticAt ℝ u 0 := hB.prod hA
  have hu0 : u 0 = 0 := Prod.ext (map_zero B) hA0
  have ht := hu.continuousAt.tendsto
  rw [hu0] at ht
  have ha' := ha.comp_of_eq hu hu0
  let v := banachCoeff j (R ∘ u)
  have hval (t : ℝ) : readData (B t) = fields (t • z) := readData_include s _
  have hev : ∀ᶠ t in 𝓝 0, ∀ i, sourceEval s i (R (u t)) =
      sourceRay c z (solvedRay C z) t i := by
    filter_upwards [ht.eventually he, hAeq] with t h h'
    simp only [u, hval, h'] at h
    exact h
  have hv : IsSourceCoeff c z (solvedRay C z) j v :=
    fun i => eval_banachCoeff (sourceEval s i) ha' j (hev.mono fun _ h => h i)
  have huA : ∀ i, readPotential (banachCoeff i A) = rayPot C z i :=
    read_coeff hA hAeq
  have hi : sourceInverse s ∘ R ∘ u =ᶠ[𝓝 0] A := by
    filter_upwards [ht.eventually he, hAeq, smallData_plane (rayLabel z) C.radii.1] with t h h' ht'
    obtain ⟨hr, _, hc, _⟩ := C.branch (t • z) ht'
    obtain ⟨hs', hv'⟩ := source_pair_eq.mp h
    apply (inverse_equations hs' hv').mpr
    simp only [u, hval, h', rayLabel_apply]
    exact ⟨constrained_source hc (hr.1 2), constrained_vector hc (fun i => hr.2.1 i 2)⟩
  have hpot : readPotential (sourceInverse s v) = rayPot C z j := by
    rw [← huA]
    unfold v
    rw [map_banachCoeff _ ha']
    unfold banachCoeff
    rw [hi.iteratedDeriv_eq]
  have hsource : ⇑(sobValue s 2 v.1) =
      rayField j (fun t : ℝ => scalarSource c (t • z) (C.solve (t • z))) :=
    funext fun x => hv (none, x)
  obtain ⟨hi', he'⟩ := energy_source_coeff C z j
  refine ⟨v, hv, ?_, hpot, by rwa [hsource], by rwa [hsource]⟩
  intro D hD hD0 heD i
  let w : ℝ → Coupled s := fun t => (B t, D t)
  have hw : AnalyticAt ℝ w 0 := hB.prod hD
  have hw0 : w 0 = 0 := Prod.ext (map_zero B) hD0
  have hw' := hw.continuousAt.tendsto
  rw [hw0] at hw'
  have hc : iteratedDeriv j (R ∘ u) 0 = iteratedDeriv j (R ∘ w) 0 :=
    iteratedDeriv_comp_lower ha hd hu hw hu0 hw0
      (coupled_lower hB hA hD fun k hk => (huA k).trans (heD k hk).symm)
  have heq : v = banachCoeff j (R ∘ w) := by unfold v banachCoeff; rw [hc]
  rw [heq]
  apply eval_banachCoeff (sourceEval s i) (ha.comp_of_eq hw hw0) j
  filter_upwards [hw'.eventually he] with t h
  simp only [w, hval] at h
  exact h i

theorem poisson_coeffs (C : Chart c) (z : Label) (j : ℕ) :
    (∀ x, -grad2 (rayPot C z j).u x =
      rayCoeff j (fun t : ℝ => scalarSource c (t • z) (C.solve (t • z)) x)) ∧
    ∀ i x, vectorLap (rayPot C z j).Y i x =
      rayCoeff j (fun t : ℝ => vectorSource c (t • z) (C.solve (t • z)) i x) := by
  obtain ⟨v, hv⟩ := source_recursion C z j (le_refl 5)
  rw [← hv.potential]
  constructor
  · intro x
    change -grad2 (sobValue 7 0 (-lapInv 6 v.1)) x = _
    rw [← sobValue_lap, map_neg, sobLap_lapInv, map_neg,
      BoundedContinuousFunction.neg_apply, neg_neg]
    exact hv.actual (none, x)
  · intro i x
    change vectorLap (fun k => ⇑(sobValue 7 0 (vectorInv 6 v.2 k))) i x = _
    rw [← sobValue_vectorLap, sobVectorLap_vectorInv]
    exact hv.actual (some i, x)

end QG.Geometry
