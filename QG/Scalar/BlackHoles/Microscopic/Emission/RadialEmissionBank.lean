import QG.Scalar.BlackHoles.Microscopic.Emission.EmissionBanks
import QG.Scalar.BlackHoles.Microscopic.Emission.RadialRealBankReads

/-! The fixed-profile scalar isometries on the actual 8r and 16r
vacancy labels, including every depth in each reserve. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BindingRanges QG.Scalar.Binding
open QG.Scalar.Microscopic.RadialInsertion
open scoped Classical

namespace QG.Scalar.Microscopic.RadialEmissionBank

open QG.Scalar.Microscopic.EmissionBanks (Key window_eq depthSlot depthPatch radius price)
open private positive_price from QG.Scalar.BlackHoles.Microscopic.Emission.EmissionBanks
open private realTerm from QG.Scalar.BlackHoles.Microscopic.Emission.RadialRealBankReads

private def frameFamily : (even : Bool) → VacancyFrameFamily (if even then 4 else 3)
  | false => vacancyFrameFive
  | true => vacancyFrameSix

private theorem count (even : Bool) :
    (if even then 4 else 3) + 2 = 5 ∨ (if even then 4 else 3) + 2 = 6 := by
  cases even <;> decide

private abbrev slot (i : Key) (d : ℕ) (even : Bool) : ℕ ↪ ℕ :=
  depthSlot (Function.Embedding.refl ℕ) i d even

private theorem cone (i : Key) : radius i ≤ emissionPrice i.1 i.2 / 10 := by
  unfold radius
  linarith [positive_price i]

/-- The physical bank uses this same normalized radial profile at every
momentum and full shape. Its multiplicity lies in the countable shape slots. -/
def profiles (i : Key) :
    EmissionProfile.Pair (Ico (emissionPrice i.1 i.2) (emissionPrice i.1 i.2 + 1)) :=
  ⟨unitStripProfile 5 (emissionPrice i.1 i.2), unitStripProfile 6 (emissionPrice i.1 i.2)⟩

variable {c : Constants} (x : Realized c) (i : Key) (d : ℕ) (even : Bool)
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable (J : K ≃ₛₗᵢ[starRingEnd ℂ] K)
variable (C : K →ₗᵢ[ℂ] lp (fun _ : ℕ => VacancyMomentumFrameL2 (radius i)) 2)

/-- For any explicitly supplied source coefficient isometry, place the
whole source in the assigned depth and parity of the 8r or 16r bank. -/
def embedding : K →ₗᵢ[ℂ] x.H.E :=
  insertRealFrameSum (frameFamily even) c (radius i) (emissionPrice i.1 i.2)
    (count even) (cone i) x (slot i d even) J C

theorem embedding_mate (hJ : Function.Involutive J) (v : K) :
    x.θ.boundary.symmetry.mate (embedding x i d even J C v) =
      embedding x i d even J C (J v) :=
  insertRealFrameSum_mate _ _ _ _ _ _ _ _ _ _ hJ v

private abbrev term (v : K) :=
  realTerm (frameFamily even) c (radius i) (emissionPrice i.1 i.2)
    (count even) (cone i) x (slot i d even) J C v

private theorem term_slot_reads (v : K) (k : ℕ) :
    (vacancyFramePatch x (stripWindow (price i)) (slot i d even k)).reads
      (term x i d even J C v k) := by
  rw [window_eq]
  have hp := insertRealFrameTerm_patch (frameFamily even) c (radius i) (emissionPrice i.1 i.2)
    (count even) (cone i) x (slot i d even) J C v k
  have hz := insertRealFrameTerm_other (frameFamily even) c (radius i) (emissionPrice i.1 i.2)
    (count even) (cone i) x (slot i d even) J C v k
  cases even
  · refine ⟨fun n h5 _ => hz n h5, hp, ?_⟩
    filter_upwards [hz 6 (by decide)] with q hq σ hσ
    exact (hσ (congrFun hq σ)).elim
  · refine ⟨fun n _ h6 => hz n h6, ?_, hp⟩
    filter_upwards [hz 5 (by decide)] with q hq σ hσ
    exact (hσ (congrFun hq σ)).elim

theorem embedding_reads (v : K) : (depthPatch x i d).reads (embedding x i d even J C v) :=
  VacancyPatchBanks.reads_hasSum x (depthPatch x i d) measurableSet_Ico
    (insertRealFrameSum_hasSum (frameFamily even) c (radius i) (emissionPrice i.1 i.2)
      (count even) (cone i) x (slot i d even) J C v)
    (fun k => EmissionBanks.plan_slot_reads x (Function.Embedding.refl ℕ) i d even k
      (term_slot_reads x i d even J C v k))

private theorem profile_reads_zero {n : ℕ} {I : Set ℝ} (P : EmissionProfile.Profile n I)
    {v : x.H.E} (h : x.F.wave n v =ᵐ[volume] 0) : P.reads x v := by
  refine ⟨fun _ _ => 0, measurable_const, ?_⟩
  filter_upwards [h] with k hk
  simp only [hk, Pi.zero_apply, mul_zero]

theorem embedding_radial (v : K) : (profiles i).reads x (embedding x i d even J C v) := by
  have hp := insertRealFrameSum_reads (frameFamily even) c (radius i) (emissionPrice i.1 i.2)
    (count even) (cone i) x (slot i d even) J C v
  have hz := insertRealFrameSum_other (frameFamily even) c (radius i) (emissionPrice i.1 i.2)
    (count even) (cone i) x (slot i d even) J C v
  cases even
  · exact ⟨hp, profile_reads_zero x (profiles i).six (hz 6 (by decide))⟩
  · exact ⟨profile_reads_zero x (profiles i).five (hz 5 (by decide)), hp⟩

end QG.Scalar.Microscopic.RadialEmissionBank
