import QG.Scalar.Laboratory.Dials.DialSharpPartition
import QG.Scalar.Laboratory.Dials.DialRadialSmoothing
import Mathlib.RingTheory.Finiteness.Lattice

/-! The finite radial assembly carries a genuine finite smooth clock-orthogonal range. -/

noncomputable section

set_option maxHeartbeats 1000000

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Scalar.Microscopic
open private radialPut radialTake radialPut_take radial_measurable from QG.Scalar.Laboratory.Dials.DialRadialAssembly
open private dialScreenPoint dialScreen_rep dialScreen_valid from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private dialGrid_cover_point dialGrid_ae_noEdges from QG.Scalar.Laboratory.Dials.DialSharpPartition
open private annular_zero annular_add annular_const_smul from QG.Scalar.Fields.Reconstruction.ReadingBasis

private def dialScreenAnnular : Submodule ℂ dialScreen where
  carrier := {v | ∃ f, Annular f ∧ ampLp f = (v : RealFrameAmbient)}
  zero_mem' := ⟨0, annular_zero, ampLp_zero⟩
  add_mem' := by
    rintro u v ⟨f, hf, hU⟩ ⟨g, hg, hV⟩
    exact ⟨f + g, annular_add hf hg, by rw [ampLp_add hf.1 hg.1, hU, hV]; rfl⟩
  smul_mem' := by
    rintro z u ⟨f, hf, he⟩
    exact ⟨z • f, annular_const_smul z hf, by rw [ampLp_smul z hf.1, he]; rfl⟩

private def dialScreenOrthogonal {ι : Type*} (e : ι → Amp) : Submodule ℂ dialScreen :=
  ⨅ i, (innerSL ℂ (ampLp (e i))).toLinearMap.ker.comap dialScreen.subtype

private theorem dialScreenOrthogonal_iff {ι : Type*} (e : ι → Amp) (v : dialScreen) :
    v ∈ dialScreenOrthogonal e ↔ ∀ i, ⟪ampLp (e i), (v : RealFrameAmbient)⟫_ℂ = 0 := by
  simp [dialScreenOrthogonal]

private theorem dialGrid_pair_sum {δ : ℝ} (hδ : 0 < δ) (m : ℕ)
    {e : Amp} (he : Amplitude e) (hSupport : ∀ᵐ k : Space3 ∂volume, (m : ℝ) * δ ≤ ‖k‖ → e k = 0)
    (v : dialScreen) :
    (∑ i : Fin m, ⟪ampLp e, (radialTake (dialGridLower δ i) (dialGridUpper δ i) v :
        RealFrameAmbient)⟫_ℂ) = ⟪ampLp e, (v : RealFrameAmbient)⟫_ℂ := by
  let a := dialGridLower (m := m) δ
  let b := dialGridUpper (m := m) δ
  let P (i : Fin m) := (dialRadialBand_isOpen (a i) (b i)).measurableSet
  have hMask : ∀ i : Fin m, frameRep (radialTake (a i) (b i) v : RealFrameAmbient) =ᵐ[volume]
      (dialRadialBand (a i) (b i)).indicator (frameRep (v : RealFrameAmbient)) :=
    fun i => dialScreenMask_rep (P i) v
  have hPieces (i : Fin m) : Integrable (fun k : Space3 => ∑ j, conj (e k j) *
      frameRep (radialTake (a i) (b i) v : RealFrameAmbient) k j) volume :=
    amplitude_integrable he (dialRadialSpace_valid (radialTake (a i) (b i) v))
  have hInner (i : Fin m) :
      ⟪ampLp e, (radialTake (a i) (b i) v : RealFrameAmbient)⟫_ℂ =
        pairAmp e (frameRep (radialTake (a i) (b i) v : RealFrameAmbient)) := by
    let u := radialTake (a i) (b i) v
    rw [← ampLp_inner he (dialRadialSpace_valid u),
      Fields.screen_rep (⟨u, u.property.1⟩ : Fields.screenSpace)]
  change (∑ i : Fin m, ⟪ampLp e, (radialTake (a i) (b i) v : RealFrameAmbient)⟫_ℂ) = _
  simp only [hInner]
  have hV := ampLp_inner he (dialScreen_valid v)
  rw [dialScreen_rep] at hV
  rw [hV]
  unfold pairAmp
  rw [← integral_finsetSum Finset.univ (fun i _ => hPieces i)]
  apply integral_congr_ae
  filter_upwards [hSupport, dialGrid_ae_noEdges δ, ae_all_iff.mpr hMask] with k hk hEdge hMaskK
  by_cases hTop : ‖k‖ < (m : ℝ) * δ
  · obtain ⟨i, hi⟩ := dialGrid_cover_point hδ m k hTop hEdge
    rw [Finset.sum_eq_single i]
    · rw [hMaskK i, indicator_of_mem hi]
    · intro j _ hj
      rw [hMaskK j, indicator_of_notMem (fun h => Set.disjoint_left.mp
        (dialGrid_disjoint hδ m hj) h hi)]
      simp
    · simp
  · rw [hk (le_of_not_gt hTop)]
    simp

/-- The smoothed radial assembly has a finite smooth image on clock-orthogonal
inputs when the grid contains the supports of all clock tests. -/
theorem exists_dialGrid_assembly_range {ι : Type} {δ : ℝ} (hδ : 0 < δ) (m : ℕ)
    (e : ι → Amp) (he : ∀ j, Amplitude (e j))
    (hClock : ∀ j, ∀ᵐ k : Space3 ∂volume, (m : ℝ) * δ ≤ ‖k‖ → e j k = 0)
    (M : ∀ i : Fin m, dialRadialSpace (dialGridLower δ i) (dialGridUpper δ i) →L[ℂ]
      dialRadialSpace (dialGridLower δ i) (dialGridUpper δ i))
    (hFin : ∀ i, Module.Finite ℂ (M i).toLinearMap.range)
    (hSmooth : ∀ i v, M i v ∈ dialRadialPackets (dialGridLower δ i) (dialGridUpper δ i))
    (hPair : ∀ i j v, pairAmp (e j) (frameRep (M i v)) = pairAmp (e j) (frameRep v)) :
    ∃ W : Submodule ℂ dialScreen, Module.Finite ℂ W ∧
      (∀ u : W, ∃ f : RemainderAmplitude e, Annular f.val.val ∧
        ampLp f.val.val = ((u : dialScreen) : RealFrameAmbient)) ∧
      (∀ f : RemainderAmplitude e,
        dialRadialAssembly (dialGridLower δ) (dialGridUpper δ) M
          (dialScreenPoint f.val.val f.val.property) ∈ W) := by
  let a := dialGridLower (m := m) δ
  let b := dialGridUpper (m := m) δ
  let V (i : Fin m) := (M i).toLinearMap.range.map (radialPut (a i) (b i)).toLinearMap
  let V₀ := ⨆ i, V i
  let W := V₀ ⊓ dialScreenOrthogonal e
  let (i : Fin m) : Module.Finite ℂ ((M i).toLinearMap.range) := hFin i
  let (i : Fin m) : Module.Finite ℂ (V i) := by dsimp [V]; infer_instance
  let hFinite : Module.Finite ℂ V₀ := Submodule.finite_iSup V
  let : IsNoetherian ℂ V₀ :=
    @isNoetherian_of_isNoetherianRing_of_finite ℂ V₀ _ _ _ _ hFinite
  have hWle : W ≤ V₀ := inf_le_left
  refine ⟨W, Module.Finite.of_injective (Submodule.inclusion hWle)
    (Submodule.inclusion_injective hWle), ?_, ?_⟩
  · intro u
    have hAnn : V₀ ≤ dialScreenAnnular := by
      apply iSup_le
      intro i y hy
      obtain ⟨z, ⟨v, rfl⟩, rfl⟩ := hy
      obtain ⟨f, hf, -, hRep⟩ := hSmooth i v
      exact ⟨f, hf, hRep⟩
    obtain ⟨f, hf, hRep⟩ := hAnn u.property.1
    refine ⟨⟨⟨f, hf.1⟩, ?_⟩, hf, hRep⟩
    intro j
    rw [← ampLp_inner (he j) hf.1, hRep]
    exact (dialScreenOrthogonal_iff e (u : dialScreen)).mp u.property.2 j
  · intro f
    let v := dialScreenPoint f.val.val f.val.property
    let A := dialRadialAssembly a b M
    change A v ∈ W
    constructor
    · change dialRadialAssembly a b M v ∈ V₀
      rw [dialRadialAssembly, sum_apply]
      exact V₀.sum_mem fun i _ => (le_iSup V i) ⟨M i (radialTake (a i) (b i) v),
        ⟨radialTake (a i) (b i) v, rfl⟩, rfl⟩
    · apply (dialScreenOrthogonal_iff e (A v)).mpr
      intro j
      have hInner (i : Fin m) (z : dialRadialSpace (a i) (b i)) :
          ⟪ampLp (e j), (z : RealFrameAmbient)⟫_ℂ = pairAmp (e j) (frameRep z) := by
        rw [← ampLp_inner (he j) (dialRadialSpace_valid z),
          Fields.screen_rep (⟨z, z.property.1⟩ : Fields.screenSpace)]
      calc
        _ = ∑ i : Fin m, ⟪ampLp (e j), (M i (radialTake (a i) (b i) v) :
            RealFrameAmbient)⟫_ℂ := by
          rw [show A = dialRadialAssembly a b M from rfl, dialRadialAssembly, sum_apply,
            Submodule.coe_sum, inner_sum]
          rfl
        _ = ∑ i : Fin m, ⟪ampLp (e j), (radialTake (a i) (b i) v : RealFrameAmbient)⟫_ℂ :=
          Finset.sum_congr rfl fun i _ => by rw [hInner, hInner, hPair]
        _ = ⟪ampLp (e j), (v : RealFrameAmbient)⟫_ℂ := dialGrid_pair_sum hδ m (he j) (hClock j) v
        _ = 0 := (ampLp_inner (he j) f.val.property).trans (f.property j)

end QG.Scalar.Laboratory
