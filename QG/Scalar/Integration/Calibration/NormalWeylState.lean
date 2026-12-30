import QG.Boson.Irreducible
import QG.Recognition.JointReadings
import QG.ScalarModel.Information

/-! Normal state identification from the ordinary Weyl characteristic. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology ENNReal

namespace QG.Scalar.Integration

open ScalarModel Recognition Boson

private abbrev DensityIndex := ℕ ⊕ ℕ

private theorem total_idleAxes {H : Hilbert} {ι : Type} :
    Total (fun j : ι × H.E => idleAxis H j.1 j.2) := by
  classical
  rw [totalSpan]
  intro x
  refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x) ?_
  exact Eventually.of_forall fun s =>
    Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨(i, x i), rfl⟩

private theorem amplify_idleAxis {H : Hilbert} {ι : Type}
    (T : Op H) (i : ι) (v : H.E) :
    amplify ι T (idleAxis H i v) = idleAxis H i (T v) := by
  classical
  apply lp.ext
  funext j
  rw [amplifyApply]
  change T (lp.single (E := fun _ : ι => H.E) 2 i v j) = lp.single (E := fun _ : ι => H.E) 2 i (T v) j
  by_cases h : j = i
  · subst j
    simp
  · simp [lp.single_apply, h]

private theorem amplify_commutant {H : Hilbert} (S : Sectors H) {ι : Type}
    (P : Idle H ι →L[ℂ] Idle H ι)
    (hP : ∀ f, Amplitude f → ∀ v,
      P (amplify ι (unitaryOp (S.displacement f)) v) =
        amplify ι (unitaryOp (S.displacement f)) (P v)) (T : Op H) (v : Idle H ι) :
    P (amplify ι T v) = amplify ι T (P v) := by
  have hEntry (i j : ι) : ∃ z : ℂ, ∀ u : H.E, P (idleAxis H i u) j = z • u := by
    let A : Op H := (idleAxis H j).adjoint.comp (P.comp (idleAxis H i))
    have hA (f : Amp) (hf : Amplitude f) (u : H.E) :
        A (S.displacement f u) = S.displacement f (A u) := by
      change (idleAxis H j).adjoint (P (idleAxis H i (S.displacement f u))) =
        S.displacement f ((idleAxis H j).adjoint (P (idleAxis H i u)))
      rw [← show amplify ι (unitaryOp (S.displacement f)) (idleAxis H i u) =
        idleAxis H i (S.displacement f u) from amplify_idleAxis _ i u, hP f hf,
        idleAxisAdjoint, idleAxisAdjoint]
      rfl
    obtain ⟨z, hz⟩ := S.ordinary_commutant A hA
    refine ⟨z, fun u => ?_⟩
    simpa only [A, ContinuousLinearMap.comp_apply, idleAxisAdjoint] using hz u
  have he : P.comp (amplify ι T) = (amplify ι T).comp P := by
    apply onTotal total_idleAxes
    rintro ⟨i, u⟩
    change P (amplify ι T (idleAxis H i u)) = amplify ι T (P (idleAxis H i u))
    rw [amplify_idleAxis]
    apply lp.ext
    funext j
    obtain ⟨z, hz⟩ := hEntry i j
    rw [amplifyApply, hz, hz, map_smul]
  exact DFunLike.congr_fun he v

set_option maxHeartbeats 800000 in
/-- Agreement on all ordinary Weyl operators determines a normal state
on every bounded operator of the original Hilbert space. -/
theorem sameState_of_weyl {H : Hilbert} (S : Sectors H) (ρ σ : State H)
    (h : ∀ f, Amplitude f →
      ρ.read (unitaryOp (S.displacement f)) = σ.read (unitaryOp (S.displacement f))) :
    SameState ρ σ := by
  let I := DensityIndex
  let E := Idle H I
  have hMem (u v : ℕ → H.E) (hu : Summable (fun i => ‖u i‖ ^ 2))
      (hv : Summable (fun i => ‖v i‖ ^ 2)) : Memℓp (Sum.elim u v) 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact Summable.sum (fun j => ‖Sum.elim u v j‖ ^ 2) hu hv
  let x : E := ⟨Sum.elim ρ.vec σ.vec, hMem ρ.vec σ.vec
    ρ.trace_one.summable σ.trace_one.summable⟩
  let y : E := ⟨Sum.elim ρ.vec (fun n => -σ.vec n), hMem ρ.vec (fun n => -σ.vec n)
    ρ.trace_one.summable (by simpa only [norm_neg] using σ.trace_one.summable)⟩
  have hRead (T : Op H) : ⟪y, amplify I T x⟫_ℂ = ρ.read T - σ.read T := by
    apply (lp.hasSum_inner y (amplify I T x)).unique
    let g := Sum.elim (fun n => ⟪ρ.vec n, T (ρ.vec n)⟫_ℂ)
      (fun n => -⟪σ.vec n, T (σ.vec n)⟫_ℂ)
    have hSum : HasSum g (ρ.read T - σ.read T) :=
      HasSum.sum (f := g) (readSum ρ T) ((readSum σ T).neg)
    apply hSum.congr_fun
    rintro (i | i)
    · rfl
    · exact inner_neg_left _ _
  let W (f : ValidAmp) : E →L[ℂ] E := amplify I (unitaryOp (S.displacement f))
  let V := Submodule.span ℂ (Set.range (fun f : ValidAmp => W f x))
  let K := V.topologicalClosure
  let P := K.starProjection
  have hWmul (f g : ValidAmp) (z : E) :
      W f (W g z) = ordinaryPhase f g • W ⟨f + g, amplitude_add f.property g.property⟩ z := by
    apply lp.ext
    funext i
    exact S.displacement_mul f.property g.property (z i)
  have hK (f : ValidAmp) {z : E} (hz : z ∈ K) : W f z ∈ K := by
    have hSpan : V ≤ K.comap (W f).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      change W f (W g x) ∈ K
      rw [hWmul]
      exact K.smul_mem _ (Submodule.le_topologicalClosure V (Submodule.subset_span ⟨_, rfl⟩))
    exact (Submodule.topologicalClosure_minimal V hSpan
      ((Submodule.isClosed_topologicalClosure V).preimage (W f).continuous)) hz
  have hAdj (f : ValidAmp) (u v : E) :
      ⟪W f u, v⟫_ℂ = ⟪u, W ⟨-f, amplitude_neg f.property⟩ v⟫_ℂ := by
    apply (lp.hasSum_inner _ _).unique
    apply (lp.hasSum_inner _ _).congr_fun
    intro i
    change ⟪S.displacement f (u i), v i⟫_ℂ = ⟪u i, S.displacement (-f) (v i)⟫_ℂ
    rw [← S.displacement_symm f.property]
    calc
      _ = ⟪S.displacement f (u i), S.displacement f ((S.displacement f).symm (v i))⟫_ℂ := by
        rw [LinearIsometryEquiv.apply_symm_apply]
      _ = _ := (S.displacement f).inner_map_map _ _
  have hP (f : Amp) (hf : Amplitude f) (z : E) :
      P (W ⟨f, hf⟩ z) = W ⟨f, hf⟩ (P z) := by
    let f' : ValidAmp := ⟨f, hf⟩
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hK f' (K.starProjection_apply_mem z))
    intro u hu
    change ⟪W f' z - W f' (P z), u⟫_ℂ = 0
    rw [← map_sub, hAdj]
    exact K.starProjection_inner_eq_zero z _ (hK _ hu)
  have hX : x ∈ K := by
    apply Submodule.le_topologicalClosure V
    apply Submodule.subset_span
    refine ⟨⟨0, zero_amplitude⟩, ?_⟩
    apply lp.ext
    funext i
    exact S.displacement_zero (x i)
  have hY : K ≤ (innerSL ℂ y).ker := by
    apply Submodule.topologicalClosure_minimal V _ (innerSL ℂ y).isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨f, rfl⟩
    exact (hRead _).trans (sub_eq_zero.mpr (h f f.property))
  intro T
  have hFix : P x = x := K.starProjection_eq_self_iff.mpr hX
  have hTX : amplify I T x ∈ K := K.starProjection_eq_self_iff.mp (by
    rw [amplify_commutant S P hP T x, hFix])
  exact sub_eq_zero.mp ((hRead T).symm.trans (hY hTX))

end QG.Scalar.Integration
