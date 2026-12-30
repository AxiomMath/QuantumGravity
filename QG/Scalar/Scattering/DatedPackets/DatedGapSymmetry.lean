import QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph
import QG.Scalar.Scattering.DatedPackets.FieldWindowJoin

/-! The spectator factor under the physical Haar, sign and mate projection. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_restFrame
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction
open private physicalSymmetry_matrix from QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private fieldWindowJoin_count from QG.Scalar.Scattering.DatedPackets.FieldWindowJoin

/-- The exact-count part of an exponential vector. -/
def datedGapPower {H : Hilbert} (S : Sectors H) (n : ℕ) (f : Amp) : H.E :=
  orderedCount S n (S.expVec f)

theorem datedGapPower_inner {H : Hilbert} (S : Sectors H) (m : ℕ) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    ⟪datedGapPower S m f, datedGapPower S m g⟫_ℂ =
      sectorInner (exponentialSector f m) (exponentialSector g m) := by
  calc
    _ = sectorInner (S.wave m (datedGapPower S m f)) (S.wave m (datedGapPower S m g)) :=
      sector_only_pairing S (fun _ hk => orderedCount_wave_other S hk _) _
    _ = _ := sectorInner_congr
      ((orderedCount_wave_same S m _).trans (S.exponential hf m))
      ((orderedCount_wave_same S m _).trans (S.exponential hg m))

/-- The fixed-count matrix entry is the one-to-two entry multiplied by
the inner product in the common spectator sector. -/
def DatedGapLift {H : Hilbert} (S : Sectors H) (m : ℕ) (A B : Op H) : Prop :=
  ∀ f g, Amplitude f → Amplitude g →
    ⟪datedGapPower S (2+m) f, A (datedGapPower S (1+m) g)⟫_ℂ =
      ⟪datedGapPower S m f, datedGapPower S m g⟫_ℂ *
        ⟪datedGapPower S 2 f, B (datedGapPower S 1 g)⟫_ℂ

private theorem datedGapPower_rotation {H : Hilbert} (S : Sectors H) (r : Rotation) (n : ℕ)
    {f : Amp} (hf : Amplitude f) :
    (wickVertexDyadic_physicalRotation S r).symm (datedGapPower S n f) =
      datedGapPower S n (transformAmp (wickVertexDyadic_restFrame r⁻¹) f) := by
  rw [wickVertexDyadic_physicalRotation_symm, datedGapPower, ← (fieldWindowJoin_count S n).1]
  change orderedCount S n ((S.fock 1).boost (wickVertexDyadic_restFrame r⁻¹) ((S.fock 1).expVec f)) = _
  rw [(S.fock 1).helicity _ _ hf]
  rfl

private theorem datedGapPower_sign {H : Hilbert} (S : Sectors H) (n : ℕ)
    {f : Amp} (hf : Amplitude f) :
    S.sign (datedGapPower S n f) = datedGapPower S n (signAmp f) := by
  rw [datedGapPower, ← (fieldWindowJoin_count S n).2.1, S.onSign hf]
  rfl

private theorem datedGapPower_mate {H : Hilbert} (S : Sectors H) (n : ℕ)
    {f : Amp} (hf : Amplitude f) :
    S.mate (datedGapPower S n f) = datedGapPower S n (realMate f) := by
  rw [datedGapPower, ← (fieldWindowJoin_count S n).2.2, S.onMate f hf]
  rfl

/-- The original physical symmetry projection preserves the coherent
spectator factorization, including the conjugation in the mate term. -/
theorem DatedGapLift.symmetry {H : Hilbert} {S : Sectors H} {m : ℕ} {A B : Op H}
    (h : DatedGapLift S m A B) :
    DatedGapLift S m (wickVertexDyadic_physicalSymmetry S A) (wickVertexDyadic_physicalSymmetry S B) := by
  let P := datedGapPower S
  let Q (f g : Amp) : ℂ := ⟪P m f, P m g⟫_ℂ
  let avg (L : Op H) (u v : H.E) :=
    ∫ r : Rotation, ⟪(wickVertexDyadic_physicalRotation S r).symm u,
      L ((wickVertexDyadic_physicalRotation S r).symm v)⟫_ℂ ∂rotationHaar
  let signed (L : Op H) (u v : H.E) :=
    (avg L u v + avg L (S.sign u) (S.sign v)) / 2
  have hAvg {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
      avg A (P (2+m) f) (P (1+m) g) = Q f g * avg B (P 2 f) (P 1 g) := by
    dsimp only [avg]
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro r
    change ⟪(wickVertexDyadic_physicalRotation S r).symm (P (2+m) f),
      A ((wickVertexDyadic_physicalRotation S r).symm (P (1+m) g))⟫_ℂ =
        Q f g * ⟪(wickVertexDyadic_physicalRotation S r).symm (P 2 f),
          B ((wickVertexDyadic_physicalRotation S r).symm (P 1 g))⟫_ℂ
    let G := wickVertexDyadic_restFrame r⁻¹
    have hF (n : ℕ) : (wickVertexDyadic_physicalRotation S r).symm (P n f) = P n (transformAmp G f) :=
      datedGapPower_rotation S r n hf
    have hG (n : ℕ) : (wickVertexDyadic_physicalRotation S r).symm (P n g) = P n (transformAmp G g) :=
      datedGapPower_rotation S r n hg
    have hPair : Q (transformAmp G f) (transformAmp G g) = Q f g := by
      change ⟪P m (transformAmp G f), P m (transformAmp G g)⟫_ℂ = ⟪P m f, P m g⟫_ℂ
      rw [← hF, ← hG, LinearIsometryEquiv.inner_map_map]
    rw [hF, hG, hF, hG, ← hPair]
    exact h _ _ (transform_valid G hf) (transform_valid G hg)
  have hSigned {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
      signed A (P (2+m) f) (P (1+m) g) = Q f g * signed B (P 2 f) (P 1 g) := by
    have hF (n : ℕ) : S.sign (P n f) = P n (signAmp f) := datedGapPower_sign S n hf
    have hG (n : ℕ) : S.sign (P n g) = P n (signAmp g) := datedGapPower_sign S n hg
    have hPair : Q (signAmp f) (signAmp g) = Q f g := by
      change ⟪P m (signAmp f), P m (signAmp g)⟫_ℂ = ⟪P m f, P m g⟫_ℂ
      rw [← hF, ← hG, LinearIsometryEquiv.inner_map_map]
    dsimp only [signed]
    rw [hF, hG, hF, hG, hAvg hf hg, hAvg (sign_valid hf) (sign_valid hg), hPair]
    ring
  have hMatrix (L : Op H) (u v : H.E) :
      ⟪u, wickVertexDyadic_physicalSymmetry S L v⟫_ℂ =
        (signed L u v - star (signed L (S.mate u) (S.mate v))) / 2 :=
    physicalSymmetry_matrix S L (fun x y => ⟪x, L y⟫_ℂ) (fun _ _ => rfl) u v
  intro f g hf hg
  have hF (n : ℕ) : S.mate (P n f) = P n (realMate f) := datedGapPower_mate S n hf
  have hG (n : ℕ) : S.mate (P n g) = P n (realMate g) := datedGapPower_mate S n hg
  have hPair : Q (realMate f) (realMate g) = star (Q f g) := by
    change ⟪P m (realMate f), P m (realMate g)⟫_ℂ = star ⟪P m f, P m g⟫_ℂ
    rw [← hF, ← hG]
    exact S.anti _ _
  change ⟪P (2+m) f, wickVertexDyadic_physicalSymmetry S A (P (1+m) g)⟫_ℂ =
    Q f g * ⟪P 2 f, wickVertexDyadic_physicalSymmetry S B (P 1 g)⟫_ℂ
  rw [hMatrix, hMatrix, hF, hG, hF, hG, hSigned hf hg,
    hSigned (mate_valid hf) (mate_valid hg), hPair, star_mul, star_star]
  ring

end QG.Scalar.Scattering
