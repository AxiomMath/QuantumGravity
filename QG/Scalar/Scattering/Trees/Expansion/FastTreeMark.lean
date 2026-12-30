import QG.Scalar.Scattering.Trees.Expansion.FastTreeLabels
import QG.Scalar.Scattering.Products.SingleRange
import QG.Scalar.Scattering.Trees.Expansion.FastTreePhysical

/-! Single waves at the removed slots of an ordered product. -/

noncomputable section
open Finset Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields
open private singleShell_preserving from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {D : RareGapCut}
    {ι : Type} {n m d : ℕ} {g : ℕ → ι → Fin n → Amp}
    {A : Finset (Fin n)} {i : Fin n} {v : ℕ → ι → Sector m}

def fastTreeSingle {H : Hilbert} (S : Sectors H) (v : H.E) : Amp :=
  fun k l => S.wave 1 v (fun _ => k) (fun _ => l)

theorem fastTreeSingle_eq (p : Packets x) (hF : x.F = S.fock c.hbar)
    {f : Amp} (hf : Amplitude f) : f =ᵐ[volume] fastTreeSingle S (p.single f) := by
  have h : S.wave 1 (p.single f) =ᵐ[volume] oneBody f := by
    rw [← show x.F.wave = S.wave by rw [hF]; rfl]
    exact single_wave p hf
  filter_upwards [singleShell_preserving.quasiMeasurePreserving.ae h] with k hk
  funext s
  exact congrFun hk.symm (fun _ => s)

namespace FastTreeLabels

theorem free (h : FastTreeLabels c D g (A.erase i) d v) (hi : i ∈ A)
    (p : Packets x) (hF : x.F = S.fock c.hbar) (hg : ∀ j a l, Amplitude (g j a l)) :
    FastTreeLabels c D g A d (fun j a =>
      fastTreeCons (fastTreeSingle S (p.single (g j a i))) (v j a)) := by
  refine h.cons hi (fun _ => 1) fun j a => ?_
  simpa only [one_mul] using fastTreeSingle_eq p hF (hg j a i)

theorem mark (h : FastTreeLabels c D g (A.erase i) d v) (hi : i ∈ A)
    (p : Packets x) (hF : x.F = S.fock c.hbar) (hg : ∀ j a l, Amplitude (g j a l))
    (l : MarkKind) :
    FastTreeLabels c D g A d (fun j a =>
      fastTreeCons (fastTreeSingle S (markComplex l (orderedShift S) (g j a i))) (v j a)) := by
  refine h.cons hi (datedFlightMark l) fun j a => ?_
  obtain ⟨hvalid,he⟩ := datedFlight_mark p S hF l (hg j a i)
  rw [he]
  exact fastTreeSingle_eq p hF hvalid

end FastTreeLabels

end QG.Scalar.Scattering
