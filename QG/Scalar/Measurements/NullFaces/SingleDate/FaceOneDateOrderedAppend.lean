import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingClosedTensorRead
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerAssembly

/-! Joint ordered position mass under the canonical block append. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.PressureFillingOccupationLocalization (PositionSector exterior)
open QG.Scalar.Binding.PressureFillingTensorRead (interiorRead interior_exterior_mass)
open private appendShellEquiv appendShell_preserving from QG.Scalar.Laboratory.Controls.LabFrameInsertion
open private sectorRep sectorRep_memLp sectorInner_rep from QG.Boson.Completion
open private ambientWave ambientWave_rep ambient_eq sectorRep_smul
  from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private interior interior_measurable from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (mask_ae)

private theorem appendMemLp {n m : ℕ} {f : Sector n} {g : Sector m}
    (hf : ∀ σ, MemLp (fun k => f k σ) 2 volume)
    (hg : ∀ σ, MemLp (fun k => g k σ) 2 volume) (σ : Spins (n+m)) :
    MemLp (fun k => addSlot f g k σ) 2 volume := by
  let e := appendShellEquiv n m
  have hM : MeasurePreserving e.symm := (appendShell_preserving n m).symm e
  let u (k : Shell n) := f k (σ ∘ Fin.castAdd m)
  let v (k : Shell m) := g k (σ ∘ Fin.natAdd n)
  have hu := hf (σ ∘ Fin.castAdd m)
  have hv := hg (σ ∘ Fin.natAdd n)
  have hProd : MemLp (fun k : Shell n × Shell m => u k.1 * v k.2) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (hu.aestronglyMeasurable.comp_fst.mul
      hv.aestronglyMeasurable.comp_snd)).2
    change Integrable (fun k : Shell n × Shell m => ‖u k.1 * v k.2‖ ^ 2)
      ((volume : Measure (Shell n)).prod volume)
    simp only [norm_mul, mul_pow]
    exact (hu.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).mul_prod
      (hv.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  exact hProd.comp_measurePreserving hM

/-- The canonical concatenation of ordered labels on (L^2) sectors. -/
def oneDateAppend {n m : ℕ} (u : PositionSector n) (v : PositionSector m) :
    PositionSector (n+m) :=
  ambientWave (addSlot (sectorRep u) (sectorRep v)) (appendMemLp (sectorRep_memLp u) (sectorRep_memLp v))

theorem oneDateAppend_rep {n m : ℕ} (u : PositionSector n) (v : PositionSector m) :
    sectorRep (oneDateAppend u v) =ᵐ[volume] addSlot (sectorRep u) (sectorRep v) :=
  ambientWave_rep _ _

private theorem append_ae {n m : ℕ} {f f' : Sector n} {g g' : Sector m}
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') :
    addSlot f g =ᵐ[volume] addSlot f' g' := by
  let e := appendShellEquiv n m
  have hM := ((appendShell_preserving n m).symm e).quasiMeasurePreserving
  filter_upwards [(Measure.quasiMeasurePreserving_fst.comp hM).ae hf,
    (Measure.quasiMeasurePreserving_snd.comp hM).ae hg] with k hk hl
  funext σ
  change f (e.symm k).1 _ * g (e.symm k).2 _ = f' (e.symm k).1 _ * g' (e.symm k).2 _
  change f (e.symm k).1 = f' (e.symm k).1 at hk
  change g (e.symm k).2 = g' (e.symm k).2 at hl
  rw [hk, hl]

private theorem append_mass {n m : ℕ} (f : Sector n) (g : Sector m) :
    (sectorInner (addSlot f g) (addSlot f g)).re =
      (sectorInner f f).re * (sectorInner g g).re := by
  let e := appendShellEquiv n m
  rw [QG.Scalar.Scattering.sectorInner_diag_re, QG.Scalar.Scattering.sectorInner_diag_re,
    QG.Scalar.Scattering.sectorInner_diag_re, ← (appendShell_preserving n m).integral_comp',
    ← integral_prod_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    change (∑ s, ‖addSlot f g (e k) s‖ ^ 2) =
      (∑ t, ‖f k.1 t‖ ^ 2) * ∑ u, ‖g k.2 u‖ ^ 2
    rw [← (Fin.appendEquiv (α := Component) n m).sum_comp]
    simp only [Fintype.sum_prod_type, addSlot, e, appendShellEquiv, MeasurableEquiv.coe_mk,
      Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right, norm_mul, mul_pow,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm

theorem oneDateAppend_norm {n m : ℕ} (u : PositionSector n) (v : PositionSector m) :
    ‖oneDateAppend u v‖ = ‖u‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ), ← sectorInner_rep, ← sectorInner_rep, ← sectorInner_rep]
  exact (congrArg Complex.re (QG.Boson.sectorInner_congr (oneDateAppend_rep u v)
    (oneDateAppend_rep u v))).trans (append_mass _ _)

private theorem sectRep_add {n : ℕ} (u v : PositionSector n) :
    sectorRep (u + v) =ᵐ[volume] sectorRep u + sectorRep v := by
  filter_upwards [Lp.coeFn_add u v] with k hk
  exact congrArg WithLp.ofLp hk

/-- Appending a fixed right block gives a continuous linear operator. -/
def oneDateAppendLeft {n m : ℕ} (v : PositionSector m) : PositionSector n →L[ℂ] PositionSector (n+m) :=
  (show PositionSector n →ₗ[ℂ] PositionSector (n+m) from
    { toFun := fun u => oneDateAppend u v
      map_add' := by
        intro u w
        apply ambient_eq
        filter_upwards [(oneDateAppend_rep (u+w) v).trans (append_ae (sectRep_add u w) EventuallyEq.rfl),
          sectRep_add (oneDateAppend u v) (oneDateAppend w v),
          oneDateAppend_rep u v, oneDateAppend_rep w v] with k h₀ h₁ h₂ h₃
        simp only [Pi.add_apply] at h₁
        rw [h₀, h₁, h₂, h₃]
        funext σ
        simp only [addSlot, Pi.add_apply, add_mul]
      map_smul' := by
        intro z u
        apply ambient_eq
        filter_upwards [(oneDateAppend_rep (z • u) v).trans
          (append_ae (sectorRep_smul z u) EventuallyEq.rfl), sectorRep_smul z (oneDateAppend u v),
          oneDateAppend_rep u v] with k h₀ h₁ h₂
        simp only [Pi.smul_apply] at h₁
        simp only [RingHom.id_apply]
        rw [h₀, h₁, h₂]
        funext σ
        simp only [addSlot, Pi.smul_apply, smul_eq_mul, mul_assoc] }).mkContinuous ‖v‖
    fun u => (oneDateAppend_norm u v).le.trans_eq (mul_comm _ _)

/-- Appending a fixed left block gives a continuous linear operator. -/
def oneDateAppendRight {n m : ℕ} (u : PositionSector n) : PositionSector m →L[ℂ] PositionSector (n+m) :=
  (show PositionSector m →ₗ[ℂ] PositionSector (n+m) from
    { toFun := oneDateAppend u
      map_add' := by
        intro v w
        apply ambient_eq
        filter_upwards [(oneDateAppend_rep u (v+w)).trans (append_ae EventuallyEq.rfl (sectRep_add v w)),
          sectRep_add (oneDateAppend u v) (oneDateAppend u w),
          oneDateAppend_rep u v, oneDateAppend_rep u w] with k h₀ h₁ h₂ h₃
        simp only [Pi.add_apply] at h₁
        rw [h₀, h₁, h₂, h₃]
        funext σ
        simp only [addSlot, Pi.add_apply, mul_add]
      map_smul' := by
        intro z v
        apply ambient_eq
        filter_upwards [(oneDateAppend_rep u (z • v)).trans
          (append_ae EventuallyEq.rfl (sectorRep_smul z v)), sectorRep_smul z (oneDateAppend u v),
          oneDateAppend_rep u v] with k h₀ h₁ h₂
        simp only [Pi.smul_apply] at h₁
        simp only [RingHom.id_apply]
        rw [h₀, h₁, h₂]
        funext σ
        simp only [addSlot, Pi.smul_apply, smul_eq_mul, mul_left_comm] }).mkContinuous ‖u‖
    fun v => (oneDateAppend_norm u v).le

private theorem interior_rep (r : ℝ) {n : ℕ} (u : PositionSector n) :
    sectorRep (interiorRead r n u) =ᵐ[volume] (interior r n).indicator (sectorRep u) := by
  filter_upwards [mask_ae (interior_measurable r n) u] with k hk
  funext i
  change (interiorRead r n u k) i = _
  change (interiorRead r n u k) = _ at hk
  rw [hk]
  by_cases h : k ∈ interior r n <;> simp [h, sectorRep]

theorem oneDateAppend_interior {n m : ℕ} (r : ℝ) (u : PositionSector n) (v : PositionSector m) :
    interiorRead r (n+m) (oneDateAppend u v) =
      oneDateAppend (interiorRead r n u) (interiorRead r m v) := by
  apply ambient_eq
  filter_upwards [interior_rep r (oneDateAppend u v), oneDateAppend_rep u v,
    (oneDateAppend_rep (interiorRead r n u) (interiorRead r m v)).trans
      (append_ae (interior_rep r u) (interior_rep r v))] with k h₀ h₁ h₂
  rw [h₀, h₂]
  have hK : k ∈ interior r (n+m) ↔
      (k ∘ Fin.castAdd m) ∈ interior r n ∧ (k ∘ Fin.natAdd n) ∈ interior r m := by
    change (∀ j, ‖k j‖ < r) ↔ (∀ j, ‖k (Fin.castAdd m j)‖ < r) ∧
      (∀ j, ‖k (Fin.natAdd n j)‖ < r)
    exact ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h j => Fin.addCases h.1 h.2 j⟩
  by_cases hn : (fun i => k (Fin.castAdd m i)) ∈ interior r n <;>
    by_cases hm : (fun i => k (Fin.natAdd n i)) ∈ interior r m
  · rw [indicator_of_mem (hK.mpr ⟨hn,hm⟩), h₁]
    funext σ
    simp [addSlot, indicator_of_mem hn, indicator_of_mem hm]
  · rw [indicator_of_notMem (fun h => hm (hK.mp h).2)]
    funext σ
    simp [addSlot, indicator_of_notMem hm]
  · rw [indicator_of_notMem (fun h => hn (hK.mp h).1)]
    funext σ
    simp [addSlot, indicator_of_notMem hn]
  · rw [indicator_of_notMem (fun h => hn (hK.mp h).1)]
    funext σ
    simp [addSlot, indicator_of_notMem hn]

/-- The full configuration exterior is bounded by the sum of the two
block exteriors, with each companion block measured in its whole norm. -/
theorem oneDateAppend_exterior {n m : ℕ} (r : ℝ) (u : PositionSector n) (v : PositionSector m) :
    ‖exterior r (n+m) (oneDateAppend u v)‖ ≤
      ‖exterior r n u‖ * ‖v‖ + ‖u‖ * ‖exterior r m v‖ := by
  have hUV := interior_exterior_mass r (n+m) (oneDateAppend u v)
  have hU := interior_exterior_mass r n u
  have hV := interior_exterior_mass r m v
  rw [oneDateAppend_interior, oneDateAppend_norm, oneDateAppend_norm] at hUV
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hU' : ‖interiorRead r n u‖ ^ 2 = ‖u‖ ^ 2 - ‖exterior r n u‖ ^ 2 := by linarith
  have hV' : ‖interiorRead r m v‖ ^ 2 = ‖v‖ ^ 2 - ‖exterior r m v‖ ^ 2 := by linarith
  have hE : ‖exterior r (n+m) (oneDateAppend u v)‖ ^ 2 =
      (‖u‖ * ‖v‖) ^ 2 - (‖interiorRead r n u‖ * ‖interiorRead r m v‖) ^ 2 := by linarith
  rw [hE, mul_pow, mul_pow, hU', hV']
  nlinarith [mul_nonneg (sq_nonneg ‖exterior r n u‖) (sq_nonneg ‖exterior r m v‖),
    mul_nonneg (mul_nonneg (norm_nonneg (exterior r n u)) (norm_nonneg v))
      (mul_nonneg (norm_nonneg u) (norm_nonneg (exterior r m v)))]

end QG.Scalar.Laboratory
