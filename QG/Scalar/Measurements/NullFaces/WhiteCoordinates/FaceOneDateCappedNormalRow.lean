import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedLadderCCR

/-! Normal ordering of one weighted physical row on its iterated Stone domains. -/

noncomputable section

open QG.ScalarModel (Amp Amplitude Hilbert Unitary pairAmp)
open QG.Boson QG.Recognition QG.Spectral

namespace QG.Scalar.Laboratory

private theorem OneDateLadder.graph_sub {H : Hilbert} {S : Sectors H} {f : Amp}
    (L : OneDateLadder S f) {v w a b c d : H.E}
    (hv : L.graph v a b) (hw : L.graph w c d) :
    L.graph (v-w) (a-c) (b-d) := by
  obtain ⟨x, y, hx, hy, rfl, rfl⟩ := hv
  obtain ⟨z, q, hz, hq, rfl, rfl⟩ := hw
  refine ⟨x-z, y-q, graphMem.mpr (L.X.operator.graph.sub_mem (graphMem.mp hx) (graphMem.mp hz)),
    graphMem.mpr (L.Y.operator.graph.sub_mem (graphMem.mp hy) (graphMem.mp hq)), ?_, ?_⟩ <;> module

/-- The transformed creation-after-annihilation row has two number
terms, two pair terms and the scalar from commuting the odd row's
annihilator past its creator. Each premise is a graph at the actual
intermediate vector. -/
theorem oneDateCapped_normalRow {H : Hilbert} {S : Sectors H} {f p q : Amp}
    (L : OneDateLadder S f) (Lpos : OneDateLadder S p) (Lneg : OneDateLadder S q)
    (V : Unitary H H)
    (hCov : ∀ {z a b d e : H.E}, Lpos.graph z a b → Lneg.graph z d e →
      L.graph (V z) (V (a-e)) (V (b-d)))
    {v a b d e aa ba da ea ae be de ee an bn : H.E}
    (ha : Lpos.graph v a b) (hq : Lneg.graph v d e)
    (hpa : Lpos.graph a aa ba) (hqa : Lneg.graph a da ea)
    (hpe : Lpos.graph e ae be) (hqe : Lneg.graph e de ee)
    (hqn : Lneg.graph d an bn) (hqValid : Amplitude q) :
    L.graph (V v) (V (a-e)) (V (b-d)) ∧
    L.graph (V (a-e)) (V ((aa-ae)-(ea-ee)))
      (V ((ba+bn)-(be+da)+pairAmp q q • v)) := by
  refine ⟨hCov ha hq, ?_⟩
  have hNumber : (ba-be)-(da-de) = (ba+bn)-(be+da)+pairAmp q q • v := by
    rw [oneDateLadder_sameLabel_CCR hqValid Lneg hq hqn hqe]
    abel
  rw [← hNumber]
  exact hCov (Lpos.graph_sub hpa hpe) (Lneg.graph_sub hqa hqe)

end QG.Scalar.Laboratory
