import QG.Scalar.BlackHoles.Records.Release.OldRegisterSymmetry
import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Registration.Span

/-! Isometric realization of the symmetric packet tensors in the given
physical Fock space. The map is on the algebraic symmetric power and
preserves every linear relation before any finite window is chosen. -/

noncomputable section
open Filter MeasureTheory Set Finsupp
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records.OldRegister

open ScalarModel Boson OldRegisterEffects QG.Scalar.Geometry
open private AmbientSector sectorRep sectorInner_rep from QG.Boson.Completion
open private InnerSpace InnerSpace.E InnerSpace.mk tensorPoint_inner
  orderedPoint orderedPoint_inner ambientWave_rep sectorRep_sum permuted_product
  from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison

abbrev particle : InnerSpace := InnerSpace.mk amplitudeSpace

abbrev block (n : ℕ) := symmetricSpan (V := particle) n ⊤

variable {n : ℕ}

def rep (a : amplitudeSpace) : Amp := frameRep (a : RealFrameAmbient)

theorem rep_valid (a : amplitudeSpace) : Amplitude (rep a) :=
  ⟨fun j => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) j).comp_memLp
    (a : RealFrameAmbient),a.property⟩

theorem rep_point (a : amplitudeSpace) : amplitudePoint (rep_valid a) = a :=
  Subtype.ext (frameRep_ext (frameRep_ampLp (rep_valid a)))

theorem rep_inner (a b : amplitudeSpace) : pairAmp (rep a) (rep b) = ⟪a,b⟫_ℂ := by
  rw [← amplitudePoint_inner (rep_valid a) (rep_valid b),rep_point,rep_point]

/-- The sum, with the same normalization as `symmetricPoint`. -/
def waveSum (a : Fin n → amplitudeSpace) : Sector n :=
  ∑ π : Equiv.Perm (Fin n), productSector (rep ∘ a ∘ π)

theorem waveSum_eq (a : Fin n → amplitudeSpace) :
    waveSum a = (n.factorial : ℂ) • symmetrize (productSector (rep ∘ a)) := by
  funext k σ
  simp only [waveSum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,symmetrize]
  rw [mul_div_cancel₀ _ (by exact_mod_cast n.factorial_ne_zero)]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun π => by
    simpa only [Equiv.inv_apply,Equiv.Perm.inv_def,Equiv.symm_symm,Function.comp_assoc]
      using (permuted_product (rep ∘ a) π.symm k σ).symm

set_option maxHeartbeats 1000000 in
private theorem waveSum_valid (a : Fin n → amplitudeSpace) : SymmetricSector (waveSum a) := by
  have hv := QG.Scalar.Scattering.ordered_symmetrize
    (u := productSector (rep ∘ a))
    ⟨product_mem (fun j => rep_valid (a j)),product_screen (fun j => rep_valid (a j))⟩
  rw [waveSum_eq]
  refine ⟨fun σ => (hv.1 σ).const_smul (n.factorial : ℂ),fun π => ?_,?_⟩
  · filter_upwards [hv.2.1 π] with k hk σ
    exact congrArg ((n.factorial : ℂ) * ·) (hk σ)
  · filter_upwards [hv.2.2] with k hk σ j
    exact screen_smul _ (hk σ j)

private def sumPoint (a : Fin n → amplitudeSpace) : AmbientSector n :=
  ∑ π : Equiv.Perm (Fin n), orderedPoint (rep ∘ a ∘ π) (fun _ => rep_valid _)

private theorem sumPoint_rep (a : Fin n → amplitudeSpace) :
    sectorRep (sumPoint a) =ᵐ[volume] waveSum a := by
  let f := fun π : Equiv.Perm (Fin n) => orderedPoint (rep ∘ a ∘ π) (fun _ => rep_valid _)
  have h (π : Equiv.Perm (Fin n)) :
      sectorRep (f π) =ᵐ[volume] productSector (rep ∘ a ∘ π) := ambientWave_rep _ _
  filter_upwards [sectorRep_sum Finset.univ f,ae_all_iff.mpr h] with k hk he
  change sectorRep (∑ π, f π) k = _
  simp only [hk,waveSum,Finset.sum_apply,he]

def sym (a : Fin n → amplitudeSpace) : block n :=
  ⟨symmetricPoint (V := particle) n a,Submodule.subset_span ⟨a,fun _ => Submodule.mem_top,rfl⟩⟩

theorem sym_inner (a b : Fin n → amplitudeSpace) :
    ⟪sym a,sym b⟫_ℂ = sectorInner (waveSum a) (waveSum b) := by
  rw [← sectorInner_congr (sumPoint_rep a) (sumPoint_rep b),sectorInner_rep]
  change ⟪symmetricPoint (V := particle) n a,symmetricPoint (V := particle) n b⟫_ℂ = _
  simp only [symmetricPoint,sumPoint,inner_sum,sum_inner,tensorPoint_inner,orderedPoint_inner,
    Function.comp_apply,rep_inner]

private theorem sym_spans (n : ℕ) :
    LinearMap.range (linearCombination ℂ (sym (n := n))) = ⊤ := by
  rw [range_linearCombination]
  apply top_unique
  rintro ⟨v,hv⟩ _
  let A := Submodule.span ℂ (Set.range (sym (n := n)))
  have hle : block n ≤ A.map (block n).subtype := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,_,rfl⟩
    exact ⟨sym a,Submodule.subset_span (mem_range_self a),rfl⟩
  obtain ⟨u,hu,he⟩ := hle hv
  exact (show u = ⟨v,hv⟩ from Subtype.ext he) ▸ hu

variable {H : Hilbert} (S : Sectors H)

private def productVector (a : Fin n → amplitudeSpace) : H.E :=
  (Fields.single_sector S (waveSum_valid a)).choose

private theorem productVector_gram (n : ℕ) :
    Matrix.gram ℂ (sym (n := n)) = Matrix.gram ℂ (productVector S (n := n)) := by
  ext a b
  change ⟪sym a,sym b⟫_ℂ = ⟪productVector S a,productVector S b⟫_ℂ
  have ha := (Fields.single_sector S (waveSum_valid a)).choose_spec
  have hb := (Fields.single_sector S (waveSum_valid b)).choose_spec
  unfold productVector
  rw [sym_inner,Fields.sector_only_pairing S hb.2,sectorInner_congr ha.1 hb.1]

/-- Realize every finite sum in the physical sector with its original norm. -/
def realize (n : ℕ) : block n →ₗᵢ[ℂ] H.E :=
  let V := linearCombination ℂ (sym (n := n))
  let W := linearCombination ℂ (productVector S (n := n))
  have h : Function.Surjective V := LinearMap.range_eq_top.mp (sym_spans n)
  W.extendOfIsometry h.denseRange (fun a => (Registration.combination_norm (productVector_gram S n) a).symm)

private theorem realize_sym (a : Fin n → amplitudeSpace) :
    realize S n (sym a) = productVector S a := by
  have h : Function.Surjective (linearCombination ℂ (sym (n := n))) :=
    LinearMap.range_eq_top.mp (sym_spans n)
  simpa only [realize,linearCombination_single,one_smul] using
    LinearMap.extendOfIsometry_eq (linearCombination ℂ (productVector S (n := n))) h.denseRange
      (fun z => (Registration.combination_norm (productVector_gram S n) z).symm) (single a 1)

theorem realize_wave (a : Fin n → amplitudeSpace) :
    S.wave n (realize S n (sym a)) =ᵐ[volume] waveSum a := by
  rw [realize_sym]
  exact (Fields.single_sector S (waveSum_valid a)).choose_spec.1

theorem realize_other (v : block n) (m : ℕ) (hm : m ≠ n) :
    S.wave m (realize S n v) =ᵐ[volume] 0 := by
  obtain ⟨z,rfl⟩ := LinearMap.range_eq_top.mp (sym_spans n) v
  induction z using Finsupp.induction_linear with
  | zero =>
    rw [map_zero,map_zero]
    exact Fields.wave_zero S m
  | add a b ha hb =>
    rw [map_add,map_add]
    exact (S.wave_add m _ _).trans (by simpa only [add_zero] using ha.add hb)
  | single a c =>
    rw [linearCombination_single,map_smul,realize_sym]
    refine (S.wave_smul m c _).trans ?_
    have h : S.wave m (productVector S a) =ᵐ[volume] 0 :=
      (Fields.single_sector S (waveSum_valid a)).choose_spec.2 m hm
    filter_upwards [h] with k hk
    simp only [Pi.smul_apply,hk,Pi.zero_apply,smul_zero]

end QG.Scalar.Records.OldRegister
