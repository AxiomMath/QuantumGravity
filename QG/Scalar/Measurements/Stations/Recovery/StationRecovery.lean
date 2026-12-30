import QG.Scalar.Measurements.Stations.QuantumFields.StationCommuting
import QG.Scalar.Measurements.Stations.Recovery.StationFresh
import QG.Scalar.Measurements.Stations.Recovery.StationConditional
import QG.Scalar.Measurements.Stations.Recovery.StationCheckedProduct
import QG.Scalar.Laboratory.Controls.LabTerminalPrivacy

/-! A single finite decoder controls the entire commuting algebra and
every joint comparison. The comparison state is an actual output. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records
open QG.Scalar.Laboratory.ReferenceCompression

set_option autoImplicit false

variable {H K R Z : Hilbert} {M : Algebra K} {ε t δ : ℝ}

private theorem station_error_enlarge {Φ Ψ : Pull H K} (h : ErrorLE Φ Ψ t)
    (ht : t ≤ δ) : ErrorLE Φ Ψ δ := by
  obtain ⟨A,B,hAB,he⟩ := h
  exact ⟨A,B,hAB,he.trans ht⟩

theorem station_private_of_restricted [FiniteDimensional ℂ H.E]
    (Φ : Channel H K) (h : RestrictedPrivacy Φ.pull M t)
    (ht : 0 < t) (htδ : t ≤ δ)
    (hinfo : conditionalModulus (Module.finrank ℂ H.E) t ≤ δ) :
    PrivateAccess Φ.pull M δ := by
  have hL := station_leakage_of_restrictedPrivacy Φ ht h
  obtain ⟨hΦ, σ, hσ⟩ := h
  refine ⟨⟨hΦ, σ, fun n ρ τ hτ hm A hA hB => (hσ n ρ τ hτ hm A hA hB).trans htδ⟩, ?_⟩
  intro n E hE I A B J J' ρ
  obtain ⟨Λ, ξ, r, k, ν, ha, hx, hr, hk, hν, hδ⟩ := hL n E hE I A B J J' ρ
  exact ⟨Λ, ξ, r, k, ν, ha, hx, hr, hk, hν, hδ.trans (ENNReal.ofReal_le_ofReal hinfo)⟩

/-- Restrict a product comparison to the concrete observables preserved
by the dilation. The reference in the matrix test is arbitrary. -/
private theorem station_restricted_of_fresh
    (Φ : Channel H K) (Γ : Channel H Z) (S : Split H R Z) (E : Channel R K)
    {Λ : Pull H Z} {σ : State R} (hΛ : Fresh S σ Λ) (he : ErrorLE Γ.pull Λ t)
    (hΓ : ∀ Y ∈ M, Γ.pull (S.right.pull (E.pull Y)) = Φ.pull Y) :
    RestrictedPrivacy Φ.pull M t := by
  let B := postChannel S.right E
  have hb (Y : Op K) (_ : Y ∈ M) :
      (Λ ∘ B.pull) Y = (pushed E σ).read Y • (1 : Op H) := by
    rw [pushed_reduced E σ Y]
    simpa only [B, Function.comp_apply, postChannel_pull, S.left.total, one_mul] using hΛ.2 1 (E.pull Y)
  obtain ⟨_, ν, hν⟩ := QG.Scalar.Laboratory.labRestrictedPrivacy_of_error_to_blank
    (ErrorLE_post B he) (pushed E σ) hb
  refine ⟨⟨Φ, fun _ => rfl⟩, ν, ?_⟩
  intro n ρ τ hτ hm A hA hbound
  have heq (i j : Fin n) : (Γ.pull ∘ B.pull) (A i j) = Φ.pull (A i j) :=
    hΓ _ (hA i j)
  simpa only [heq] using hν n ρ τ hτ hm A hA hbound

/-- The post-decoding waste itself has small leakage, even before a
finite accessible readout is chosen. -/
theorem station_finished_of_bell [FiniteDimensional ℂ H.E]
    (S : Split H K Z) (Φ : Channel H Z) (u : H.E) (hu : ‖u‖ = 1)
    (hε : 0 ≤ ε) (hBell : BellError (Φ.pull ∘ S.left.pull) ε)
    (ht : 0 < t) (hroot : 32 * Real.sqrt ε ≤ t) (htδ : t ≤ δ)
    (hinfo : conditionalModulus (Module.finrank ℂ H.E) t ≤ δ) :
    (∃ σ Λ, Fresh S σ Λ ∧ ErrorLE Φ.pull Λ δ) ∧
      PrivateAccess (Φ.pull ∘ S.right.pull) Set.univ δ := by
  let B := postChannel Φ S.right
  let σ := pushed B (Density.pure u hu)
  obtain ⟨Λ, hΛ, he⟩ := station_fresh_of_bellError S Φ u hu σ (pushed_reduced B _) hε hBell
  have h := station_error_enlarge he hroot
  refine ⟨⟨σ, Λ, hΛ, station_error_enlarge h htδ⟩,
    station_private_of_restricted B ?_ ht htδ hinfo⟩
  apply QG.Scalar.Laboratory.labRestrictedPrivacy_of_error_to_blank (ErrorLE_post S.right h) σ
  intro Y _
  simpa only [Function.comp_apply, S.left.total, one_mul] using hΛ.2 1 Y

/-- Use one dilation, one unit input and one state of the original
receiver for all accessible commuting channels and all output splits. -/
theorem station_jointDecoder_of_bell {α : Type} [Fintype α]
    (Φ : Channel (Register α) K) (D : Channel K (Register α))
    (u : (Register α).E) (hu : ‖u‖ = 1) (hD : Accessible M D.pull)
    (hε : 0 ≤ ε) (hBell : BellError (Φ.pull ∘ D.pull) ε)
    (hεδ : ε ≤ δ) (ht : 0 < t) (hroot : 32 * Real.sqrt ε ≤ t) (htδ : t ≤ δ)
    (hinfo : conditionalModulus (Module.finrank ℂ (Register α).E) t ≤ δ) :
    JointDecoder Φ.pull M D δ := by
  obtain ⟨R, Z, J, S, V, hV⟩ := stationCommutingDilation_exists D
  let Γ := postChannel Φ (inclusionChannel V)
  have hprod (X : Op (Register α)) (Y : Op K) (hY : Y ∈ commutant M) :
      Γ.pull (S.left.pull X * S.right.pull (J.right.pull Y)) = Φ.pull (D.pull X * Y) := by
    rw [show Γ = postChannel Φ (inclusionChannel V) from rfl, postChannel_pull,
      station_inclusion_pull, hV X Y (fun A => hY _ (hD A))]
  have hleft : (Γ.pull ∘ S.left.pull : Pull (Register α) (Register α)) = Φ.pull ∘ D.pull := by
    funext X
    simpa only [Function.comp_apply, J.right.total, S.right.total, mul_one] using
      hprod X 1 (fun A _ => Commute.one_left A)
  have hright (Y : Op K) (hY : Y ∈ commutant M) :
      Γ.pull (S.right.pull (J.right.pull Y)) = Φ.pull Y := by
    simpa only [S.left.total, D.total, one_mul] using hprod 1 Y hY
  let ρ := Density.pure u hu
  let σ := pushed (postChannel Γ S.right) ρ
  let ν := pushed Φ ρ
  have hσ : Reduced (Γ.pull ∘ S.right.pull) ρ σ := pushed_reduced _ _
  obtain ⟨Λ, hΛ, he⟩ := station_fresh_of_bellError S Γ u hu σ hσ hε (hleft.symm ▸ hBell)
  have he' := station_error_enlarge he hroot
  have hpriv := station_restricted_of_fresh Φ Γ S J.right hΛ he' hright
  refine ⟨⟨Φ, fun _ => rfl⟩, hD, ⟨hBell.1, ?_⟩,
    station_private_of_restricted Φ hpriv ht htδ hinfo, ν, ?_⟩
  · intro I _ v hv
    obtain ⟨T, hT, ξ, hξ, h⟩ := hBell.2 I v hv
    exact ⟨T, hT, ξ, hξ, h.trans hεδ⟩
  · intro A B E hE U
    let C := compress S U (postChannel J.right E)
    refine ⟨Γ.pull ∘ C.pull, Λ ∘ C.pull, ?_, ErrorLE_post C (station_error_enlarge he' htδ)⟩
    intro X Y
    have hν : σ.read (J.right.pull (E.pull Y)) = ν.read (E.pull Y) := by
      rw [hσ, Function.comp_apply, hright _ (hE Y)]
      exact (pushed_reduced Φ ρ _).symm
    simp only [Function.comp_apply, C, compress_product, postChannel_pull]
    exact ⟨hprod X _ (hE Y), (hΛ.2 X _).trans (congrArg (fun a : ℂ => a • X) hν)⟩

end QG.Scalar.Measurements.Stations
