import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptApparatus
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptOrdinaryExchange
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWhiteProjection

/-! One apparatus and one packet frame for both arms of the receipt. -/

noncomputable section

open Filter
open scoped Classical InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Recognition QG.Spectral

namespace QG.Scalar.Binding.ReceiptSwap

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F} {R T a b : ℝ}

open ReceiptApparatus (Memory kit basis)
open ReceiptWhiteProjection (project)
open ReceiptOrdinaryExchange (memoryCoherent memoryCoherent_coefficient)

/-- Construct the frozen exchange and its exact labelled memory. The
physical input is the strong limit of the specified contracted Wick phase. -/
theorem exists_swap (L : Catch s R T a b) (H : Harmonics) (hR : 0 < R)
    {K : Hilbert} (J : Split x.H (Memory L.count) K) (phase : Unitary x.H x.H)
    (hWick : ∀ v, Tendsto (fun n : ℕ => x.J ((x.θ.boundary.cut.joint n).bounded
      (fun a => forward c.hbar 1 (wickAction x (project L c H hR) a)) (ordinary x v)))
        atTop (𝓝 (phase v))) :
    ∃ W : Swap x H L, W.kit = kit L hR J ∧ W.P = project L c H hR ∧ W.phase = phase := by
  obtain ⟨U, hU⟩ := ReceiptOrdinaryExchange.exists_exchange (x := x) J (basis L.count)
    (L.packet c H) (ReceiptFrame.packet_valid L c H hR) (ReceiptFrame.packet_pair L c H hR)
  refine ⟨{
    kit := kit L hR J
    basis := basis L.count
    full := Submodule.dense_iff_topologicalClosure_eq_top.mpr (basis L.count).dense_span
    unit := orthonormal_iff_ite.mp (basis L.count).orthonormal
    price := ReceiptApparatus.kit_price L hR J
    mem := memoryCoherent (basis L.count)
    coherent := memoryCoherent_coefficient (basis L.count)
    W := U
    exchange := hU
    P := project L c H hR
    whiteProjection := ReceiptWhiteProjection.affected_project L c H hR
    phase := phase
    wick := hWick
  }, rfl, rfl, rfl⟩

end QG.Scalar.Binding.ReceiptSwap
