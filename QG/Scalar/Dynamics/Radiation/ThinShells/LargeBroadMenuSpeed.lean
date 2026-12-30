import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadCompactSpeed

/-! A common order-two menu for all retained opening shell lists. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Einstein (openingSpeed)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- The finite collection of retained lists shares one totally bounded
menu over the signed laboratory time interval. -/
theorem broad_menu_speed {N : ℕ} {c : Constants}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) {δ a : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (I : Finset ℕ) {D : ℝ} (hD : 0 < D)
    {H : Set RealFrameAmbient} (hH : TotallyBounded H) :
    ∃ K : Set RealFrameAmbient, TotallyBounded K ∧
      ∀ {j : ℕ} {M T : Finset ℕ}, j ∈ I → M ⊆ I → T ⊆ I →
      ∀ (f : ℝ → Amp) (hv : ∀ t, Amplitude (f t)),
      (∀ t m, Amplitude (weightAmp (labelWeight m) (f t))) →
      ampLp (weightAmp (labelWeight 2) (f 0)) ∈ H →
      (∀ t ∈ Icc (-1 : ℝ) 1, normAmp (weightAmp (labelWeight 2) (f t)) ≤ D ∧
        HasDerivAt (fun s => ampLp (weightAmp (labelWeight 2) (f s)))
          (ampLp (weightAmp (labelWeight 2)
            (openingSpeed C w δ a j M T (show (1 : ℝ) ≤ 1 from le_rfl) (hv t)))) t) →
      ∀ t ∈ Icc (-1 : ℝ) 1, ampLp (weightAmp (labelWeight 2) (f t)) ∈ K := by
  classical
  let W := weightAmp (labelWeight 2)
  let lab (x : Amp) := ampLp (W x)
  let Admissible (j : ℕ) (M T : Finset ℕ) (f : ℝ → Amp) :=
    ∃ hv : ∀ t, Amplitude (f t),
      (∀ t m, Amplitude (weightAmp (labelWeight m) (f t))) ∧ lab (f 0) ∈ H ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, normAmp (W (f t)) ≤ D ∧
        HasDerivAt (fun s => lab (f s))
          (lab (openingSpeed C w δ a j M T (L := 1) le_rfl (hv t))) t
  let Menu (j : ℕ) (M T : Finset ℕ) : Set RealFrameAmbient :=
    {u | ∃ f : {f // Admissible j M T f}, ∃ t ∈ Icc (-1 : ℝ) 1, lab (f.val t) = u}
  have hMenu (j : ℕ) (M T : Finset ℕ) : TotallyBounded (Menu j M T) := by
    let Paths := {f // Admissible j M T f}
    have hInitial : TotallyBounded (range fun f : Paths => lab (f.val 0)) := hH.subset <| by
      rintro _ ⟨f, rfl⟩
      exact f.property.choose_spec.2.1
    exact broad_compact_speed C w hδ ha j M T hD (fun f : Paths => f.val)
      (fun f => f.property.choose) (fun f => f.property.choose_spec.1) hInitial
      (fun f t ht => (f.property.choose_spec.2.2 t ht).1)
      (fun f t ht => (f.property.choose_spec.2.2 t ht).2)
  let Index : Type := Prod (↥I) (Prod (↥(I.powerset)) (↥(I.powerset)))
  let : Finite Index := by
    dsimp only [Index]
    infer_instance
  let MenuAt (i : Index) := Menu i.1.val i.2.1.val i.2.2.val
  refine ⟨⋃ i, MenuAt i, totallyBounded_iUnion.mpr (fun i => hMenu _ _ _), ?_⟩
  intro j M T hj hM hT f hv hw hf hFlow t ht
  let i : Index := ⟨⟨j, hj⟩, ⟨M, Finset.mem_powerset.mpr hM⟩, ⟨T, Finset.mem_powerset.mpr hT⟩⟩
  exact mem_iUnion.mpr ⟨i, ⟨⟨f, hv, hw, hf, hFlow⟩, t, ht, rfl⟩⟩

end QG.Scalar.Dynamics.Radiation
