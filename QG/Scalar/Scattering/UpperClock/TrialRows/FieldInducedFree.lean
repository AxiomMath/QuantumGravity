import QG.Scalar.Scattering.LowerClock.FieldFamilyCut
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhaseCompletion
import QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseShellTrial
import QG.Scalar.Scattering.Radial.RadialTranslateComposition
import QG.Spectral.Atoms

/-! The phase Hilbert inherits the absence of free-energy eigenvectors at the trial cuts. -/

noncomputable section
open Filter Set MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

open private fieldEnergy_family_norm_le from QG.Scalar.Scattering.LowerClock.FieldFamilyCut
open private times_neBot from QG.Scalar.Scattering.Radial.RadialTranslateComposition
open private coarseFreeResolution coarseFreeResolution_operator coarseFreeResolution_point
  coarseFreeEnergy_selfAdjoint trialEnergyClamp trialEnergyClamp_bounded
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

variable {c : Constants} {x : Realized c} {G : Hilbert} {out : Bool}
set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem fieldFamily_energyBounded (x : Realized c) {k : ℕ} (e : FieldEnergy c k)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) (v : x.H.E) (t : ℝ) :
    x.F.energy.bounded f (e.family x v t) = e.family x (x.F.energy.bounded f v) t := by
  apply wave_extensionality x.F
  intro n
  let T := x.F.energy.bounded f
  by_cases hn : n = k
  · subst n
    filter_upwards [fock_energy_bounded_wave x.F hf k (e.family x v t),
      (fieldSectorPhase_wave x e.measurable e.symm t v).1,
      (fieldSectorPhase_wave x e.measurable e.symm t (T v)).1,
      fock_energy_bounded_wave x.F hf k v] with q hL hv hR hV
    change x.F.wave k (e.family x v t) q = _ at hv
    change x.F.wave k (e.family x (T v) t) q = _ at hR
    rw [hL, hR, hv, hV, smul_smul, smul_smul, mul_comm (f (freeTotal c.hbar q).1)]
  · filter_upwards [fock_energy_bounded_wave x.F hf n (e.family x v t),
      e.other x v t hn, e.other x (T v) t hn] with q hL hv hR
    change x.F.wave n (e.family x (x.F.energy.bounded f v) t) q = (0 : Spins n → ℂ) at hR
    simp only [hL, hR, hv, Pi.zero_apply, smul_zero]

private def inducedFieldGenerator (x : Realized c) {k : ℕ} (e : FieldEnergy c k) :
    x.H.E →ₗ[ℂ] fieldFamilies x :=
  (LinearMap.pi fun t => (fieldSectorPhase x e.measurable t).toLinearMap).codRestrict _ (e.mem x)

private def inducedFieldColumn (D : fieldFamilies x →ₗ[ℂ] G.E)
    (J : PhaseRealization (times out) G x.H)
    (hj : ∀ u : fieldFamilies x, Tendsto (fun t => ‖J.family t (D u) - u.val t‖) (times out) (𝓝 0))
    {k : ℕ} (e : FieldEnergy c k) : x.H.E →L[ℂ] G.E := by
  let _ := times_neBot out
  refine (D.comp (inducedFieldGenerator x e)).mkContinuous 1 fun v => ?_
  let u := inducedFieldGenerator x e v
  have hlim := (J.norm_tendsto (D u)).sub (hj u)
  rw [sub_zero] at hlim
  rw [one_mul]
  apply le_of_tendsto hlim
  filter_upwards with t
  have ht := norm_sub_norm_le (J.family t (D u)) (u.val t)
  have hu : ‖u.val t‖ ≤ ‖v‖ := fieldEnergy_family_norm_le x e v t
  linarith

private theorem inducedFieldColumn_intertwines (D : fieldFamilies x →ₗ[ℂ] G.E)
    (J : PhaseRealization (times out) G x.H)
    (hj : ∀ u : fieldFamilies x, Tendsto (fun t => ‖J.family t (D u) - u.val t‖) (times out) (𝓝 0))
    {E : Op x.H} {A : Op G} (hA : J.Intertwines J E A)
    {k : ℕ} (e : FieldEnergy c k)
    (hE : ∀ v t, E (e.family x v t) = e.family x (E v) t) :
    (inducedFieldColumn D J hj e).comp E = A.comp (inducedFieldColumn D J hj e) := by
  let _ := times_neBot out
  ext v : 1
  let u := inducedFieldGenerator x e v
  let w := inducedFieldGenerator x e (E v)
  have h₁ := tendsto_zero_iff_norm_tendsto_zero.mpr (hj w)
  have h₂ := (E.continuous.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mpr (hj u))
  have h₃ := tendsto_zero_iff_norm_tendsto_zero.mpr (hA (D u))
  rw [map_zero] at h₂
  have h := (h₁.sub h₂).add h₃
  rw [sub_zero, add_zero] at h
  have hh : Tendsto (fun t => J.family t (D w - A (D u))) (times out) (𝓝 0) := by
    refine h.congr fun t => ?_
    simp only [Function.comp_apply, map_sub]
    change (J.family t (D w) - e.family x (E v) t) -
      (E (J.family t (D u)) - E (e.family x v t)) +
      (E (J.family t (D u)) - J.family t (A (D u))) = _
    rw [hE]
    abel
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique (J.norm_tendsto _)
    (tendsto_zero_iff_norm_tendsto_zero.mp hh)))

private theorem inducedFree_noEigen (D : fieldFamilies x →ₗ[ℂ] G.E) (hd : DenseRange D)
    (J : PhaseRealization (times out) G x.H)
    (hj : ∀ u : fieldFamilies x, Tendsto (fun t => ‖J.family t (D u) - u.val t‖) (times out) (𝓝 0))
    {E : Op x.H} (hE : IsSelfAdjoint E) {A : Op G} (ha : IsSelfAdjoint A) (hA : J.Intertwines J E A)
    (hc : ∀ (k : ℕ) (e : FieldEnergy c k) v t, E (e.family x v t) = e.family x (E v) t)
    {b : ℝ} (hfree : ∀ v, E v = (b : ℂ) • v → v = 0) :
    ∀ v, A v = (b : ℂ) • v → v = 0 := by
  intro v hv
  have hGen (k : ℕ) (e : FieldEnergy c k) (w : x.H.E) :
      ⟪v, D (inducedFieldGenerator x e w)⟫_ℂ = 0 := by
    let C := inducedFieldColumn D J hj e
    have hi : C.comp E = A.comp C := inducedFieldColumn_intertwines D J hj hA e (hc k e)
    have hi' := congrArg ContinuousLinearMap.adjoint hi
    rw [adjoint_comp, adjoint_comp, hE.adjoint_eq, ha.adjoint_eq] at hi'
    have he : E (C.adjoint v) = C.adjoint (A v) := DFunLike.congr_fun hi' v
    rw [hv, map_smul] at he
    have hz := hfree (C.adjoint v) he
    change ⟪v, C w⟫_ℂ = 0
    rw [← C.adjoint_inner_left, hz, inner_zero_left]
  have hDense : ∀ u : fieldFamilies x, ⟪v, D u⟫_ℂ = 0 := by
    rintro ⟨u, hu⟩
    unfold fieldFamilies at hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨k, e, w, rfl⟩ := hu
      exact hGen k e w
    | zero =>
      change ⟪v, D 0⟫_ℂ = 0
      rw [map_zero, inner_zero_right]
    | add u w hu hw ih₁ ih₂ =>
      change ⟪v, D (⟨u, hu⟩ + ⟨w, hw⟩)⟫_ℂ = 0
      rw [map_add, inner_add_right, ih₁, ih₂, add_zero]
    | smul a u hu ih =>
      change ⟪v, D (a • ⟨u, hu⟩)⟫_ℂ = 0
      rw [map_smul, inner_smul_right, ih, mul_zero]
  have hAll : (fun w : G.E => ⟪v, w⟫_ℂ) = fun _ => 0 := by
    apply Continuous.ext_on hd (innerSL ℂ v).continuous continuous_const
    rintro _ ⟨u, rfl⟩
    exact hDense u
  exact inner_self_eq_zero.mp (congrFun hAll v)

private theorem inducedFree_cut_commutes (x : Realized c) {d : ℝ} (hd : 0 < d) :
    Commute (coarseFreeEnergy x d) (x.F.energy.P (Iio (2*d))) := by
  let E := x.F.energy
  let hf := trialEnergyClamp_bounded hd
  let hP := indBB (X := ℝ) (measurableSet_Iio (a := 2*d))
  rw [coarseFreeEnergy, ← boundedInd _ measurableSet_Iio]
  show E.bounded _ * E.bounded _ = E.bounded _ * E.bounded _
  ext v : 1
  simp only [mul_apply_eq_comp]
  rw [boundedMul E hf hP, boundedMul E hP hf, mul_comm]

private theorem inducedFree_cut_noEigen (x : Realized c) {d : ℝ} (hd : 0 < d) {b : ℝ} (hb : 0 < b)
    (v : x.H.E) (hv : (coarseFreeEnergy x d * x.F.energy.P (Iio (2*d))) v = (b : ℂ) • v) :
    v = 0 := by
  let E := coarseFreeEnergy x d
  let P := x.F.energy.P (Iio (2*d))
  let Q := x.F.energy.P (Iic (32*d))
  have hPP : P * P = P := by
    dsimp only [P]
    rw [← x.F.energy.inter _ _ measurableSet_Iio measurableSet_Iio, inter_self]
  have hPE : P * (E * P) = E * P := by
    rw [← mul_assoc, ← (inducedFree_cut_commutes x hd).eq, mul_assoc, hPP]
  have hPv : P v = v := by
    have h := DFunLike.congr_fun hPE v
    change P ((E * P) v) = (E * P) v at h
    rw [hv, map_smul] at h
    exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hb.ne') h
  have hQP : Q * P = P := by
    dsimp only [Q, P]
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iio,
      inter_eq_right.mpr (show Iio (2*d) ⊆ Iic (32*d) from fun a ha =>
        (show a < 2*d from ha).le.trans (by linarith))]
  have hQv : Q v = v := by
    have h := DFunLike.congr_fun hQP v
    change Q (P v) = P v at h
    simpa only [hPv] using h
  have he : E v = (b : ℂ) • v := by
    change E (P v) = _ at hv
    rwa [hPv] at hv
  have hGraph := coarseFreeEnergy_graph x hd v
  change Graph x.F.energy.operator (Q v) (E (Q v)) at hGraph
  rw [hQv, he] at hGraph
  have hp := (eigenProjection x.F.energy b v).mp hGraph
  rw [freeEnergy_positive_point_projection c x hb, zero_apply] at hp
  exact hp.symm

/-- The induced clamped free energy has no eigenvector at its positive coarse boundary. -/
theorem fieldInducedFree_noEigen (x : Realized c) (out : Bool) (G : Hilbert)
    (D : fieldFamilies x →ₗ[ℂ] G.E) (hd : DenseRange D) (J : PhaseRealization (times out) G x.H)
    (hj : ∀ u : fieldFamilies x, Tendsto (fun t => ‖J.family t (D u) - u.val t‖) (times out) (𝓝 0))
    {d : ℝ} (hd₀ : 0 < d) (A : Op G) (ha : IsSelfAdjoint A)
    (hA : J.Intertwines J (coarseFreeEnergy x d) A) : ∀ v, A v = (d : ℂ) • v → v = 0 := by
  apply inducedFree_noEigen D hd J hj (coarseFreeEnergy_selfAdjoint x hd₀) ha hA
  · intro k e v t
    exact fieldFamily_energyBounded x e (trialEnergyClamp_bounded hd₀) v t
  · intro v hv
    let S := coarseFreeResolution x d
    have he : Graph S.operator v (d • v) := by
      rw [coarseFreeResolution_operator x hd₀, everywhereGraph]
      exact hv
    exact ((eigenProjection S d v).mp he).symm.trans
      ((lawZero S (measurableSet_singleton d) v).mp (coarseFreeResolution_point x hd₀ v))

/-- The induced free energy restricted below twice the coarse boundary
has no eigenvector at any positive energy. -/
theorem fieldInducedFreeCut_noEigen (x : Realized c) (out : Bool) (G : Hilbert)
    (D : fieldFamilies x →ₗ[ℂ] G.E) (hd : DenseRange D) (J : PhaseRealization (times out) G x.H)
    (hj : ∀ u : fieldFamilies x, Tendsto (fun t => ‖J.family t (D u) - u.val t‖) (times out) (𝓝 0))
    {d : ℝ} (hd₀ : 0 < d) (A : Op G) (ha : IsSelfAdjoint A)
    (hA : J.Intertwines J (coarseFreeEnergy x d * x.F.energy.P (Iio (2*d))) A)
    {b : ℝ} (hb : 0 < b) : ∀ v, A v = (b : ℂ) • v → v = 0 := by
  have hs : IsSelfAdjoint (coarseFreeEnergy x d * x.F.energy.P (Iio (2*d))) := by
    unfold IsSelfAdjoint
    rw [star_mul, (coarseFreeEnergy_selfAdjoint x hd₀).star_eq,
      (x.F.energy.symm _ measurableSet_Iio).star_eq, (inducedFree_cut_commutes x hd₀).eq]
  apply inducedFree_noEigen D hd J hj hs ha hA _ (fun v hv => inducedFree_cut_noEigen x hd₀ hb v hv)
  intro k e v t
  rw [coarseFreeEnergy, ← boundedInd _ measurableSet_Iio, mul_apply_eq_comp, mul_apply_eq_comp,
    fieldFamily_energyBounded x e (indBB measurableSet_Iio),
    fieldFamily_energyBounded x e (trialEnergyClamp_bounded hd₀)]

end QG.Scalar.Scattering
