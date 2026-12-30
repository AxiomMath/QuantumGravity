import QG.Scalar.Scattering.DatedPackets.DatedResidueSlot
import QG.Scalar.Scattering.Products.MarkTransport
import QG.Scalar.Scattering.Products.PoleSpace

/-! The marked residue, its inverse and the clipped residue error preserve species. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

open private sign_congr from QG.Boson.WhiteActions

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
  {w : Field x} {z : Residues p f w} {S : Sectors x.H} {B : WhiteBasis}

private theorem datedResidue_sign
    (hx : x.θ.boundary = (lateShear c).boundary S B) (ha : Assigned x f)
    (hv : z.vacuum = fun j g => x.J (cutMark (lateShear c) S B j g))
    (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    z.z j (signAmp g) =ᵐ[volume] signAmp (z.z j g) := by
  let M := RadialMotion.sign
  let P := x.F.number.P {1}
  let D (v : Amp) := x.energyMap (x.J (cutMark (lateShear c) S B j v))
  have hProjection {v : Amp} (hvalid : Amplitude v) : P (D v) = p.single (z.z j v) := by
    calc
      _ = x.energyMap (pole x (z.vacuum j v)) := by rw [pole_energyMap, hv]
      _ = _ := by rw [z.image j v hvalid, z.spectral _ (z.positive j v hvalid).1]
  have hMotion : M.act x (D g) = D (M.label g) := by
    dsimp only [D]
    rw [spectralProduct_motion ha M, cutMark_motion _ _ _ hx M j hg]
  change z.z j (M.label g) =ᵐ[volume] M.label (z.z j g)
  have hzg := (z.positive j g hg).1
  apply (single_eq_iff p (z.positive j _ (M.label_valid hg)).1 (M.label_valid hzg)).mp
  rw [← hProjection (M.label_valid hg), ← M.single p hzg, ← hProjection hg, ← hMotion]
  exact M.number_commute (measurableSet_singleton 1) (D g)

private theorem datedResidue_undo_sign
    (hx : x.θ.boundary = (lateShear c).boundary S B) (ha : Assigned x f)
    (hv : z.vacuum = fun j g => x.J (cutMark (lateShear c) S B j g))
    (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    z.undo j (signAmp g) =ᵐ[volume] signAmp (z.undo j g) := by
  have hu := (z.positive j g hg).2
  have hsu := (z.positive j (signAmp g) (sign_valid hg)).2
  refine residue_injective z j hsu.1 (sign_valid hu.1) (hsu.2.1.trans ?_)
  exact ((datedResidue_sign hx ha hv j hu.1).trans (sign_congr hu.2.1)).symm

private theorem datedResidue_species_of_sign (T : Amp → Amp)
    (hSign : ∀ {v}, Amplitude v → T (signAmp v) =ᵐ[volume] signAmp (T v))
    (hCongr : ∀ {v w}, Amplitude v → Amplitude w → v =ᵐ[volume] w → T v =ᵐ[volume] T w)
    (hLinear : ∀ {v w}, Amplitude v → Amplitude w → ∀ a : ℂ,
      T (a • v + w) =ᵐ[volume] a • T v + T w)
    {g : Amp} (hg : Amplitude g) :
    (ScalarOnly g → ScalarOnly (T g)) ∧ (TensorOnly g → TensorOnly (T g)) := by
  constructor
  · intro hs
    have hZero : T 0 =ᵐ[volume] 0 := by
      filter_upwards [hLinear zero_amplitude zero_amplitude 1] with k hk
      have he : T 0 k = T 0 k + T 0 k := by simpa only [one_smul, add_zero, Pi.add_apply] using hk
      exact add_left_cancel (he.symm.trans (add_zero _).symm)
    have hNeg : T (-g) =ᵐ[volume] -T g := by
      simpa only [neg_one_smul, add_zero] using
        (hLinear hg zero_amplitude (-1)).trans (EventuallyEq.rfl.add hZero)
    have hOdd : signAmp g =ᵐ[volume] -g := by
      filter_upwards [hs] with k hk
      funext i
      rcases i with ⟨i,j⟩ | ⟨⟩
      · change signAmp g k (tt i j) = -g k (tt i j)
        have hn : tt i j ≠ sc := by simp [tt, sc]
        rw [signAmp, ite_eq_right hn, hk i j, neg_zero]
      · simp [signAmp, sc]
    have hOddT := (hSign hg).symm.trans
      ((hCongr (sign_valid hg) (amplitude_neg hg) hOdd).trans hNeg)
    filter_upwards [hOddT] with k hk i j
    have he : T g k (tt i j) = -T g k (tt i j) := by
      have hn : tt i j ≠ sc := by simp [tt, sc]
      simpa only [signAmp, hn, ite_false, Pi.neg_apply] using congrFun hk (tt i j)
    exact CharZero.neg_eq_self_iff.mp he.symm
  · intro ht
    have hEven : signAmp g =ᵐ[volume] g := by
      filter_upwards [ht] with k hk
      funext i
      by_cases hi : i = sc <;> simp [signAmp, hi, hk]
    have hEvenT := (hSign hg).symm.trans (hCongr (sign_valid hg) hg hEven)
    filter_upwards [hEvenT] with k hk
    have he : -T g k sc = T g k sc := by
      calc
        -T g k sc = signAmp (T g) k sc := (ite_eq_left (rfl : sc = sc)).symm
        _ = _ := congrFun hk sc
    exact CharZero.neg_eq_self_iff.mp he

/-- Each marked residue and its inverse preserve scalar-only and tensor-only amplitudes. -/
theorem datedResidue_species
    (hx : x.θ.boundary = (lateShear c).boundary S B) (ha : Assigned x f)
    (hv : z.vacuum = fun j g => x.J (cutMark (lateShear c) S B j g))
    (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    (ScalarOnly g → ScalarOnly (z.z j g) ∧ ScalarOnly (z.undo j g)) ∧
      (TensorOnly g → TensorOnly (z.z j g) ∧ TensorOnly (z.undo j g)) := by
  have hRes := datedResidue_species_of_sign (z.z j)
    (fun {_} => datedResidue_sign hx ha hv j) (fun {_ _} => residue_congr z j)
    (fun {v w} => z.linear j v w) hg
  have hUndo := datedResidue_species_of_sign (z.undo j)
    (fun {_} => datedResidue_undo_sign hx ha hv j) (fun {_ _} => undo_congr z j)
    (fun {_ _} => undo_linear z j) hg
  exact ⟨fun hs => ⟨hRes.1 hs, hUndo.1 hs⟩, fun ht => ⟨hRes.2 ht, hUndo.2 ht⟩⟩

/-- Applying the inverse residue to the low-ball residue error preserves species. -/
theorem datedResidue_error_species
    (hx : x.θ.boundary = (lateShear c).boundary S B) (ha : Assigned x f)
    (hv : z.vacuum = fun j g => x.J (cutMark (lateShear c) S B j g))
    (j : MarkKind) {g : Amp} (hg : Amplitude g) (L : ℝ) :
    let d := z.undo j (datedResidueError z L j g)
    (ScalarOnly g → ScalarOnly d) ∧ (TensorOnly g → TensorOnly d) := by
  intro d
  let u : Amp := fun k => if ‖k‖ ≤ 1/L then g k else 0
  have hu : Amplitude u := (datedFlight_single_mask p (1/L) hg).1
  have he : Amplitude (datedResidueError z L j g) :=
    amplitude_sub hu (z.positive j u hu).1
  have hRes := datedResidue_species hx ha hv j hu
  have hUndo := datedResidue_species hx ha hv j he
  constructor
  · intro hs
    have hsu : ScalarOnly u := by
      filter_upwards [hs] with k hk a b
      change (if ‖k‖ ≤ 1/L then g k else 0) (tt a b) = 0
      split_ifs
      · exact hk a b
      · rfl
    refine (hUndo.1 ?_).2
    filter_upwards [hsu, (hRes.1 hsu).1] with k hk hz a b
    change u k (tt a b) - z.z j u k (tt a b) = 0
    rw [hk, hz, sub_zero]
  · intro ht
    have htu : TensorOnly u := by
      filter_upwards [ht] with k hk
      change (if ‖k‖ ≤ 1/L then g k else 0) sc = 0
      split_ifs
      · exact hk
      · rfl
    refine (hUndo.2 ?_).2
    filter_upwards [htu, (hRes.2 htu).1] with k hk hz
    change u k sc - z.z j u k sc = 0
    rw [hk, hz, sub_zero]

end QG.Scalar.Scattering
