import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedCoherentIterated
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedLadderWeight

/-! The normal-ordered capped row on the original vacuum Hermite column
with a coherent complementary factor. -/

noncomputable section

open Set QG.Boson QG.Recognition QG.Spectral QG.Witness
open QG.ScalarModel (Amp Amplitude Constants Realized Hilbert Unitary pairAmp)
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.Scalar.Evaporation.TerminalSymplecticPath
open QG.Scalar.Evaporation.TerminalQuadraticGraph
open QG.Scalar.Evaporation.TerminalQuadraticCompactTransport
open QG.Scalar.Evaporation.TerminalQuadraticFrameCoordinates
open QG.Scalar.Evaporation.SortedSlotAlgebra
open QG.Scalar.Evaporation.TerminalQuadraticFockTransfer QG.Scalar.Evaporation.TerminalQuadraticHermiteMatch
open QG.Scalar.Microscopic (RemainderAmplitude physicalCoherent portSum)
open private near_of_log from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticCompactTransport
open private physicalSectors from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
open private slotSplit_coherent from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private hermite modeGram occupationColumn_apply from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticFockTransfer
open private digit from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticHermiteMatch
open private remainderCoherent from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private OneDateLadder.graph_smul from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedLadderCoherent

/-- The normal-ordered coherent symbol for a single row of the transformed
energy. The two subtracted pair terms use the same antilinear label as the
positive contraction. -/
def oneDateNormalRowSymbol (p q r h : Amp) : ℂ :=
  pairAmp h p * pairAmp p r + pairAmp q r * pairAmp h q -
    (pairAmp h p * pairAmp h q + pairAmp p r * pairAmp q r) + pairAmp q q

/-- On a scalar multiple of a coherent vector, the pulled-back
creation-after-annihilation row has the normal-ordered symbol. All
intermediate annihilator and creator domains are attained. -/
theorem oneDateCapped_normalRow_on_coherent {H : Hilbert} {S : Sectors H} {f p q r : Amp}
    (hp : Amplitude p) (hq : Amplitude q) (hr : Amplitude r)
    (L : OneDateLadder S f) (Lpos : OneDateLadder S p) (Lneg : OneDateLadder S q)
    (V : Unitary H H)
    (hCov : ∀ {z a b d e : H.E}, Lpos.graph z a b → Lneg.graph z d e →
      L.graph (V z) (V (a-e)) (V (b-d))) (η : ℂ) :
    ∃ a b d w, L.graph (V (η • S.expVec r)) (V a) (V b) ∧
      L.graph (V a) (V d) (V w) ∧
      ∀ {h : Amp}, Amplitude h →
        ⟪S.expVec h, w⟫_ℂ = η * oneDateNormalRowSymbol p q r h * Complex.exp (pairAmp h r) := by
  obtain ⟨b, hb, hB⟩ := oneDateLadder_coherent hp hr Lpos
  obtain ⟨e, he, hE⟩ := oneDateLadder_coherent hq hr Lneg
  obtain ⟨be, hbe, hBE⟩ := oneDateLadder_on_coherentCreator hp hq hr Lpos hE
  obtain ⟨ee, hee, _⟩ := oneDateLadder_on_coherentCreator hq hq hr Lneg hE
  have hpa := OneDateLadder.graph_smul Lpos (pairAmp p r) hb
  have hqa := OneDateLadder.graph_smul Lneg (pairAmp p r) he
  have hqn := OneDateLadder.graph_smul Lneg (pairAmp q r) he
  obtain ⟨hFirst, hSecond⟩ :=
    oneDateCapped_normalRow L Lpos Lneg V hCov hb he hpa hqa hbe hee hqn hq
  have hFirst' := OneDateLadder.graph_smul L η hFirst
  have hSecond' := OneDateLadder.graph_smul L η hSecond
  simp only [← map_smul] at hFirst' hSecond'
  refine ⟨_, _, _, _, hFirst', hSecond', ?_⟩
  intro h hh
  simp only [inner_smul_right, inner_add_right, inner_sub_right, hB hh, hE hh, hBE hh,
    S.coherent_pair hh hr, oneDateNormalRowSymbol]
  ring

private theorem hermiteZero_coherentVector {c : Constants} (x : Realized c)
    {n : ℕ} (e : Fin n → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (r : RemainderAmplitude e) :
    ∃ η : ℂ, ‖η‖ = 1 ∧
      occupationColumn x e he ho 0 (remainderCoherent e (physicalSectors x.F) r) =
        η • (faceFockSectors x.F).expVec r.val.val := by
  obtain ⟨η, hη, hHermite⟩ := chosen_hermite_phase x e he ho
  let S := physicalSectors x.F
  let rr := remainderCoherent e S r
  have hDigit : digit (0 : QG.Oscillator.Occupation n) = 0 :=
    Finsupp.equivFunOnFinite.symm_apply_eq.mpr rfl
  refine ⟨η, hη, ?_⟩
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

/-- The row of the capped energy, with its square-root physical label,
acts twice on the literal degree-zero Hermite column with a coherent
spectator. Both directions use the same ordered unitary and the
appropriate even and odd labels. -/
theorem oneDateCappedLift_normalHermiteZero {c : Constants} (x : Realized c)
    {ι : Type*} {g : ι → Amp} (P : PhaseChart g)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {J₀ : (E →L[ℝ] E)ˣ} {A Δ : E →L[ℝ] Phase P.n}
    (T : CompactTransport (positionMomentumUnit P.n) J₀ A Δ)
    (hSmall : (transportMajorant (positionMomentumUnit P.n) J₀ A Δ : ℝ) ≤ Real.log (3 / 2))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (U : (Phase P.n →L[ℝ] Phase P.n)ˣ)
    (hU : (↑U : Phase P.n →L[ℝ] Phase P.n) = phaseMap P.n (T.classical.matrix t))
    {n : ℕ} (e : Fin n → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (r : RemainderAmplitude e) {f₀ : Amp} (hf₀ : Amplitude f₀) (h D : ℝ) :
    let S := faceFockSectors x.F
    let f := oneDateCappedLadderWeight h D f₀
    let V := pathLift x P.modes P.valid P.gram T.classical (near_of_log hSmall) t
    let v := occupationColumn x e he ho 0 (remainderCoherent e (physicalSectors x.F) r)
    ∃ η : ℂ, ‖η‖ = 1 ∧ (∀ L : OneDateLadder S f,
      let Row (W : Unitary x.H x.H) (M : Phase P.n →L[ℝ] Phase P.n) :=
        ∃ a b d w, L.graph (W v) (W a) (W b) ∧ L.graph (W a) (W d) (W w) ∧
          ∀ {z : Amp}, Amplitude z → ⟪S.expVec z, w⟫_ℂ = η *
            oneDateNormalRowSymbol (oneDateCappedEvenLabel P M f)
              (oneDateCappedOddLabel P M f) r.val.val z * Complex.exp (pairAmp z r.val.val)
      Row V (↑U⁻¹) ∧ Row V.symm (↑U)) := by
  intro S f V v
  obtain ⟨η, hη, hv⟩ := hermiteZero_coherentVector x e he ho r
  refine ⟨η, hη, fun L => ?_⟩
  have hv' : v = η • S.expVec r.val.val := hv
  have hf : Amplitude f := oneDateCappedLadderWeight_valid hf₀ h D
  obtain ⟨hForward, hInverse⟩ := oneDateCappedLift_ladder P x T hSmall ht U hU hf L
  have hRow (W : Unitary x.H x.H) (M : Phase P.n →L[ℝ] Phase P.n)
      (hCov : ∀ (Lpos : OneDateLadder S (oneDateCappedEvenLabel P M f))
        (Lneg : OneDateLadder S (oneDateCappedOddLabel P M f)) {z a b d e' : x.H.E},
        Lpos.graph z a b → Lneg.graph z d e' →
          L.graph (W z) (W (a-e')) (W (b-d))) :
      ∃ a b d w, L.graph (W v) (W a) (W b) ∧
        L.graph (W a) (W d) (W w) ∧ ∀ {z : Amp}, Amplitude z →
          ⟪S.expVec z, w⟫_ℂ = η * oneDateNormalRowSymbol (oneDateCappedEvenLabel P M f)
            (oneDateCappedOddLabel P M f) r.val.val z * Complex.exp (pairAmp z r.val.val) := by
    have hp := oneDateCappedEvenLabel_valid P M hf
    have hq := oneDateCappedOddLabel_valid P M hf
    obtain ⟨Lpos⟩ := oneDateLadder_exists S hp
    obtain ⟨Lneg⟩ := oneDateLadder_exists S hq
    obtain ⟨a,b,d,w,h₁,h₂,hSym⟩ := oneDateCapped_normalRow_on_coherent hp hq r.val.property
      L Lpos Lneg W (hCov Lpos Lneg) η
    exact ⟨a,b,d,w, by rwa [hv'], h₂, hSym⟩
  exact ⟨hRow V (↑U⁻¹) hForward, hRow V.symm (↑U) hInverse⟩

end QG.Scalar.Laboratory
