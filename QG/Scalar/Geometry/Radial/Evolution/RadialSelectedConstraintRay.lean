import QG.Scalar.Geometry.Radial.Evolution.RadialStationaryFirstVariation
import QG.Scalar.Geometry.Dirichlet.StationaryGauge

/-! Pointwise equations and auxiliary jet derivatives on the selected stationary ray. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

private theorem dirichletValue_smooth (s : ℕ) (u : ScalarCompletion (s+2)) :
    ContDiff ℝ s (⇑(dirichletValue s u)) := by
  have h := dirichletValue_contDiffOn_time_space s (I := univ) isOpen_univ
    (s := s) le_rfl (f := fun _ => u) contDiffOn_const
  rw [univ_prod_univ, contDiffOn_univ] at h
  exact h.comp (contDiff_const.prodMk contDiff_id :
    ContDiff ℝ s (fun x : Space3 => ((0 : ℝ), x)))

private theorem exists_radialJetReadout (l : List Axis) :
    ∀ s, l.length ≤ s → ∃ D : ScalarCompletion (s+2) →L[ℝ] BoundedField,
      ∀ u, ⇑(D u) = spatialDerivative (dirichletValue s u) l := by
  induction l using List.reverseRecOn with
  | nil => exact fun s _ => ⟨dirichletValue s, fun _ => rfl⟩
  | append_singleton l i ih =>
    intro s hs
    cases s with
    | zero => simp at hs
    | succ s =>
      have ht : l.length ≤ s := by simpa using hs
      obtain ⟨D,hD⟩ := ih s ht
      refine ⟨D ∘L dirichletDeriv (s+2) i, fun u => ?_⟩
      rw [ContinuousLinearMap.comp_apply, hD, ← dirichletValue_partialD]
      simp only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]

private theorem spatialDerivative_add_of_order (l : List Axis) {f g : Function3}
    (hf : ContDiff ℝ l.length f) (hg : ContDiff ℝ l.length g) :
    spatialDerivative (f+g) l = spatialDerivative f l + spatialDerivative g l := by
  induction l using List.reverseRecOn generalizing f g with
  | nil => rfl
  | append_singleton l i ih =>
    have hf' : ContDiff ℝ (l.length + 1 : ℕ) f := by simpa using hf
    have hg' : ContDiff ℝ (l.length + 1 : ℕ) g := by simpa using hg
    have h : partialD (f+g) i = partialD f i + partialD g i := by
      funext x
      simp only [partialD, fderiv_add (hf'.differentiable (by simp) x)
        (hg'.differentiable (by simp) x), add_apply, Pi.add_apply]
    simp only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rw [h]
    exact ih (partialD_smooth hf' i) (partialD_smooth hg' i)

/-- Each of the eight physical auxiliary slots on an actual selected ray
has the spatially differentiated stationary graph derivative through order four. -/
theorem radial_selected_auxiliary_jet_derivative {y w : Amp} {a : Aux} {solve : Amp → Aux}
    {Z : ℝ → StrongAux} {v : StrongAux}
    (hZ : HasDerivAt Z v 0)
    (ha : ∀ q : AuxiliarySlot, ContDiff ℝ 4 (auxiliarySlot a q))
    (he : ∀ᶠ s : ℝ in 𝓝 0,
      phaseSixAuxiliary a (s • coordinates 6 w, Z s) = solve (y+s • w))
    (q : AuxiliarySlot) (l : List Axis) (hl : l.length ≤ 4) (x : Space3) :
    HasDerivAt (fun s : ℝ => spatialDerivative (auxiliarySlot (solve (y+s • w)) q) l x)
      (spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement v) q) l x) 0 := by
  obtain ⟨D, hD⟩ := exists_radialJetReadout l 4 hl
  let L : StrongAux →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x ∘L
    D ∘L (ContinuousLinearMap.proj q : StrongAux →L[ℝ] ScalarCompletion 6)
  have h := (L.hasFDerivAt.comp_hasDerivAt 0 hZ).const_add
    (spatialDerivative (auxiliarySlot a q) l x)
  change HasDerivAt (fun s => spatialDerivative (auxiliarySlot a q) l x + D (Z s q) x)
    (D (v q) x) 0 at h
  simp_rw [hD, ← nativeAuxiliaryIncrement_slot] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [he] with s hs
  rw [← hs, phaseSixAuxiliary_slot, spatialDerivative_add_of_order l
    ((ha q).of_le (by exact_mod_cast hl)) (by
      rw [nativeAuxiliaryIncrement_slot]
      exact (dirichletValue_smooth 4 (Z s q)).of_le (by exact_mod_cast hl)), Pi.add_apply]

/-- Along every selected smooth free ray, the actual ADM equations and
flat momentum trace hold pointwise near the centre. The completed first
jet has a common compact-date bound on all eight Dirichlet slots. -/
theorem continuation_selected_constraint_ray
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∃ V : StrongAux, ‖V‖ ≤ C * xNorm 6 w ∧
        (∀ q : AuxiliarySlot, ∀ l : List Axis, l.length ≤ 4 → ∀ x : Space3,
          HasDerivAt (fun s : ℝ =>
            spatialDerivative (auxiliarySlot (A.solve t (A.y t+s • w)) q) l x)
            (spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement V) q) l x) 0) ∧
        ∀ᶠ s : ℝ in 𝓝 0,
          let y := A.y t + s • w
          let a := A.solve t y
          (Energy.data y).AdmEquations units (Energy.potentials a) ∧
          ∀ x, (Hamiltonian.generator units (Energy.data y) (Energy.potentials a)
            (1+a.2.1) a.2.2 x).momentum.trace = 0 := by
  obtain ⟨_, _, B, hB, C, hC, hGraph⟩ := continuation_selected_stationary_first_variation A hK
  obtain ⟨I, _, _, hKI, _, _, _, d, hd, _, _, _, ⟨S, hS⟩, _⟩ := A.moves K hK
  refine ⟨C * B, mul_nonneg hC hB, fun t ht w hw => ?_⟩
  obtain ⟨_, Z, T, L, _, _, _, _, _, _, hR⟩ := hGraph ⟨t,ht⟩
  obtain ⟨he, hZ, hv, _⟩ := hR w hw
  let v := -(T.symm (L (coordinates 6 w)))
  have hsmooth : ∀ s : ℝ, SmoothEnergy (A.y t+s • w) :=
    fun s m => x_add ((A.lift t).2.1 m) (x_smul s (hw m))
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, xNorm 6 (A.y t+s • w-A.y t) < d := by
    have hc : Continuous (fun s : ℝ => |s| * xNorm 6 w) :=
      continuous_abs.mul continuous_const
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const (by simpa using hd)]
      with s hs
    rwa [add_comm (A.y t), add_sub_cancel_right, xNorm_smul s (hw 6)]
  refine ⟨v, by simpa only [v,norm_neg] using hv, ?_, ?_⟩
  · intro q l hl x
    exact radial_selected_auxiliary_jet_derivative hZ
      (fun r => ((A.lift t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem _ r)).1 4) he q l hl x
  · filter_upwards [hsmall] with s hs
    have hstat := ((hS t (hKI ht)).2 _ (hsmooth s) hs).1
    refine ⟨stationary_adm_equations (hsmooth s) hstat, fun x => ?_⟩
    rw [Hamiltonian.momentum_trace]
    exact congrFun (stationary_preserves_gauge (hsmooth s) hstat) (none,x)

end QG.Scalar.Geometry.Dirichlet
