import QG.Scalar.Measurements.Area.Modular.AreaFrameAlgebra
import QG.Scalar.Laboratory.Paths.PathFactor
import QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra

/-! A regular Weyl action on the literal interval reads supplies the exact split. -/

noncomputable section

open Set
open scoped InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Approximation QG.Oscillator
open QG.Recognition QG.Witness QG.Scalar.Fields

namespace QG.Scalar.Laboratory

open private split_copy from QG.Scalar.Laboratory.Paths.PathFactor
open private generated_split from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra

/-- A regular finite Weyl action generates the entire first factor of a split
of the original carrier. The second factor retains the action's multiplicity. -/
theorem regularPlane_split_range {H : Hilbert} {n : ℕ} (A : PlaneAction H n)
    (o : H.E) (ho : ‖o‖ = 1) :
    ∃ R : Hilbert, ∃ J : Split (oscillatorSpace n) R H,
      Set.range J.left.pull = generated (Set.range fun a => unitaryOp (A.W a)) := by
  obtain ⟨m, hm⟩ := dense_axes
  let B := splitResolution m hm n 0
  let U : (oscillatorSpace n).E ≃ₗᵢ[ℂ] Osc (n + 0) := LinearIsometryEquiv.refl ℂ _
  obtain ⟨J, hJ, _⟩ := split_copy A B U (hermiteKet_total one_pos B U)
  have hη : ∃ η : A.spectator.E, η ≠ 0 := by
    by_contra! h
    have hone : (1 : Op H) = 0 := by
      apply onTotal (pairTotal J)
      rintro ⟨u, v⟩
      change J.pair u v = 0
      rw [h v]
      exact (pairWith (QG.Scalar.Records.swapLegs J) u).map_zero
    have hz : o = 0 := DFunLike.congr_fun hone o
    simp [hz] at ho
  obtain ⟨η, hη⟩ := hη
  let ζ : A.spectator.E := ((‖η‖⁻¹ : ℝ) : ℂ) • η
  have hζ : ‖ζ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη)]
  let W (z : Label) : Op (oscillatorSpace n) := unitaryOp (disp one_pos B U z)
  have hIrred (T : Op (oscillatorSpace n)) (h : ∀ z, Commute T (W z)) :
      ∃ a : ℂ, ∀ x, T x = a • x := by
    apply weylCoord_commutant T
    intro q p v
    let z : Label := (writeSlice B q, writeSlice B p)
    have e := DFunLike.congr_fun (h z).eq v
    change T (weylCoord 1 (B.project z.1) (B.project z.2) v) =
      weylCoord 1 (B.project z.1) (B.project z.2) (T v) at e
    rw [show B.project z.1 = q from project_written B _,
      show B.project z.2 = p from project_written B _] at e
    exact e
  have hRange : (Set.range fun z => J.left.pull (W z)) =
      Set.range fun a => unitaryOp (A.W a) := by
    simp only [W, hJ]
    exact (PlaneAction.point_onto B).range_comp (fun a => unitaryOp (A.W a))
  exact ⟨A.spectator, J, (generated_split J W ζ hζ hIrred).symm.trans (congrArg generated hRange)⟩

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics}

/-- It suffices to put regular Darboux coordinates on each finite span's existing
Weyl operators. The split and its exact range then follow on the original carrier. -/
theorem physicalFrames_of_intervalPlaneActions (w : Field x) (B : FlatInverse e H I)
    (S : Set Species) {L : ℝ} (hL : 0 < L)
    (ha : ∀ V : Submodule ℝ ScalarModel.Null.Profile, Module.Finite ℝ V →
      (∀ Y ∈ V, smoothList Y I.range ∧ chosen S Y ∧
        ((∀ Z ∈ V, (pairAmp (B.test Y) (B.test Z)).im = 0) → Y = 0)) →
      ∃ n, ∃ A : PlaneAction x.H n,
        Set.range (fun a => unitaryOp (A.W a)) = intervalSpanReads w B L V) :
    ∃ F : Corners x.H (intervalAlgebra w B S L), physicalFrames w B S L F := by
  apply physicalFrames_of_intervalSpanSplits w B S hL
  intro V hFin hV
  obtain ⟨n, A, hA⟩ := ha V hFin hV
  obtain ⟨R, J, hJ⟩ := regularPlane_split_range A x.o (Cutoffs.vacuumNorm x.D)
  exact ⟨oscillatorSpace n, R, J, hJ.trans (congrArg generated hA)⟩

end QG.Scalar.Laboratory
