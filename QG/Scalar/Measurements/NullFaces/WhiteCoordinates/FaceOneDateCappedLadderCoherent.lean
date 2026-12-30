import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedLiftLadders
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticHermiteMatch

/-! Ordinary ladder domains at degree zero with a coherent spectator. -/

noncomputable section

open QG.ScalarModel (Amp Amplitude Constants Realized Hilbert pairAmp)
open QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields QG.Witness
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.Scalar.Evaporation.TerminalQuadraticGraph QG.Scalar.Evaporation.SortedSlotAlgebra
open QG.Scalar.Evaporation.TerminalQuadraticFockTransfer QG.Scalar.Evaporation.TerminalQuadraticHermiteMatch
open QG.Scalar.Microscopic (RemainderAmplitude physicalCoherent portSum)
open private physicalSectors from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
open private slotSplit_coherent from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private hermite modeGram occupationColumn_apply from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticFockTransfer
open private digit from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticHermiteMatch
open private remainderCoherent from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

private theorem OneDateLadder.graph_smul {H : Hilbert} {S : Sectors H} {f : Amp}
    (L : OneDateLadder S f) (c : ℂ) {v a b : H.E} (hv : L.graph v a b) :
    L.graph (c • v) (c • a) (c • b) := by
  obtain ⟨x, y, hx, hy, rfl, rfl⟩ := hv
  refine ⟨c • x, c • y, graphMem.mpr (L.X.operator.graph.smul_mem c (graphMem.mp hx)),
    graphMem.mpr (L.Y.operator.graph.smul_mem c (graphMem.mp hy)), ?_, ?_⟩ <;> module

/-- On a physical exponential vector the normalized annihilator is its
coherent eigenvalue and the creator has the physical coherent symbol. -/
theorem oneDateLadder_coherent {H : Hilbert} {S : Sectors H} {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (L : OneDateLadder S f) :
    ∃ b, L.graph (S.expVec g) (pairAmp f g • S.expVec g) b ∧
      ∀ {h : Amp}, Amplitude h →
        ⟪S.expVec h, b⟫_ℂ = pairAmp h f * Complex.exp (pairAmp h g) := by
  obtain ⟨x, hx, hX⟩ := ordinary_graph S hf hg L.horizontal
  obtain ⟨y, hy, hY⟩ := ordinary_graph S (amplitude_smul Complex.I hf) hg L.vertical
  refine ⟨(1/2 : ℂ) • (y + Complex.I • x), ⟨x, y, hx, hy, ?_, rfl⟩, ?_⟩
  · have hTotal : Total (fun k : {h : Amp // Amplitude h} => S.expVec k.val) := by
      rw [totalSpan]
      have hRange : Set.range (fun k : {h : Amp // Amplitude h} => S.expVec k.val) =
          S.expVec '' {h | Amplitude h} := by
        ext w
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨k.val, k.property, rfl⟩
        · rintro ⟨h, hh, rfl⟩
          exact ⟨⟨h, hh⟩, rfl⟩
      rw [hRange]
      exact S.expVec_total
    apply eqByTotal hTotal
    intro k
    simp only [inner_smul_right, inner_sub_right,
      hX k.property, hY k.property, S.coherent_pair k.property hg,
      pair_smul_left, pair_smul_right, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  · intro h hh
    rw [inner_smul_right, inner_add_right, inner_smul_right, hX hh, hY hh,
      pair_smul_left, pair_smul_right, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- The original degree-zero Hermite column with a coherent spectator
lies in the exact pair of maximal Stone domains for every valid label,
including each capped weighted label. -/
theorem oneDateLadder_hermiteZero_coherentSpectator {c : Constants} (x : Realized c)
    {n : ℕ} (e : Fin n → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (r : RemainderAmplitude e) {f : Amp} (hf : Amplitude f)
    (L : OneDateLadder (faceFockSectors x.F) f) :
    let v := occupationColumn x e he ho 0 (remainderCoherent e (physicalSectors x.F) r)
    ∃ b, L.graph v (pairAmp f r.val.val • v) b := by
  intro v
  obtain ⟨η, _, hHermite⟩ := chosen_hermite_phase x e he ho
  let S := physicalSectors x.F
  let rr := remainderCoherent e S r
  have hDigit : digit (0 : QG.Oscillator.Occupation n) = 0 :=
    Finsupp.equivFunOnFinite.symm_apply_eq.mpr rfl
  have hV : v = η • (faceFockSectors x.F).expVec r.val.val := by
    change occupationColumn x e he ho 0 rr = η • S.expVec r.val.val
    rw [occupationColumn_apply]
    change pairWith (slotSplit S e he) rr (oscillatorSlot x e he ho (hermite 0)) = _
    rw [hHermite 0]
    change pairWith (slotSplit S e he) rr
      (η • slotNumber S e he (modeGram e ho) (digit 0)) = _
    rw [map_smul, hDigit, slotNumber_zero]
    congr 1
    change (slotSplit S e he).pair _ _ = _
    rw [slotSplit_coherent]
    simp only [physicalCoherent, map_zero, zero_add]
  obtain ⟨b, hb, _⟩ := oneDateLadder_coherent hf r.val.property L
  refine ⟨η • b, ?_⟩
  rw [hV, smul_comm (pairAmp f r.val.val) η]
  exact L.graph_smul η hb

end QG.Scalar.Laboratory
