import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedLiftStone
import QG.Scalar.Measurements.NullFaces.Operators.FaceMomentumCount
import QG.Scalar.Fields.Operators.OrdinaryGraphLinear

/-! The exact annihilation and creation graphs after the ordered lift. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace NNReal
open QG.ScalarModel (Amp Amplitude Constants Realized Spectrum Stone Graph Hilbert Unitary)
open QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields

namespace QG.Scalar.Laboratory

open QG.Scalar.Evaporation.TerminalSymplecticPath
open QG.Scalar.Evaporation.TerminalQuadraticGraph
open QG.Scalar.Evaporation.TerminalQuadraticCompactTransport
open QG.Scalar.Evaporation.TerminalQuadraticFrameCoordinates
open private near_of_log from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticCompactTransport
open private physicalWeyl_eq from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer

set_option maxHeartbeats 550000

/-- The two real Stone fields used for the physical annihilator and creator. -/
structure OneDateLadder {H : Hilbert} (S : Sectors H) (f : Amp) where
  X : Spectrum H
  Y : Spectrum H
  horizontal : Stone X (fun a : ℝ => S.displacement (a • f))
  vertical : Stone Y (fun a : ℝ => S.displacement (a • (Complex.I • f)))

/-- A pair of normalized ladder outputs on the two maximal Stone graphs. -/
def OneDateLadder.graph {H : Hilbert} {S : Sectors H} {f : Amp}
    (L : OneDateLadder S f) (v a b : H.E) : Prop :=
  ∃ x y, Graph L.X.operator v x ∧ Graph L.Y.operator v y ∧
    a = (1/2 : ℂ) • (y - Complex.I • x) ∧ b = (1/2 : ℂ) • (y + Complex.I • x)

/-- Both Stone realisations exist for every valid physical amplitude. -/
theorem oneDateLadder_exists {H : Hilbert} (S : Sectors H) {f : Amp} (hf : Amplitude f) :
    Nonempty (OneDateLadder S f) := by
  obtain ⟨X, hX⟩ := stone_exists _ (ordinary_line S hf) (ordinary_continuous S hf)
  have hif := amplitude_smul Complex.I hf
  obtain ⟨Y, hY⟩ := stone_exists _ (ordinary_line S hif) (ordinary_continuous S hif)
  exact ⟨⟨X, Y, hX, hY⟩⟩

variable {ι : Type*} {g : ι → Amp} (P : PhaseChart g)

/-- Complex-linear part of the full physical Weyl action. -/
def oneDateCappedEvenLabel (M : Phase P.n →L[ℝ] Phase P.n) (f : Amp) : Amp :=
  (1/2 : ℂ) • (oneDateCappedLiftLabel P M f - Complex.I • oneDateCappedLiftLabel P M (Complex.I • f))

/-- Complex-antilinear part of the full physical Weyl action. -/
def oneDateCappedOddLabel (M : Phase P.n →L[ℝ] Phase P.n) (f : Amp) : Amp :=
  (1/2 : ℂ) • (oneDateCappedLiftLabel P M f + Complex.I • oneDateCappedLiftLabel P M (Complex.I • f))

theorem oneDateCappedEvenLabel_valid (M : Phase P.n →L[ℝ] Phase P.n) {f : Amp} (hf : Amplitude f) :
    Amplitude (oneDateCappedEvenLabel P M f) :=
  amplitude_smul _ (amplitude_sub (oneDateCappedLiftLabel_valid P M hf)
    (amplitude_smul _ (oneDateCappedLiftLabel_valid P M (amplitude_smul _ hf))))

theorem oneDateCappedOddLabel_valid (M : Phase P.n →L[ℝ] Phase P.n) {f : Amp} (hf : Amplitude f) :
    Amplitude (oneDateCappedOddLabel P M f) :=
  amplitude_smul _ (amplitude_add (oneDateCappedLiftLabel_valid P M hf)
    (amplitude_smul _ (oneDateCappedLiftLabel_valid P M (amplitude_smul _ hf))))

private theorem even_odd_add (M : Phase P.n →L[ℝ] Phase P.n) (f : Amp) :
    oneDateCappedEvenLabel P M f + oneDateCappedOddLabel P M f = oneDateCappedLiftLabel P M f := by
  unfold oneDateCappedEvenLabel oneDateCappedOddLabel
  module

private theorem even_odd_sub (M : Phase P.n →L[ℝ] Phase P.n) (f : Amp) :
    Complex.I • oneDateCappedEvenLabel P M f - Complex.I • oneDateCappedOddLabel P M f =
      oneDateCappedLiftLabel P M (Complex.I • f) := by
  unfold oneDateCappedEvenLabel oneDateCappedOddLabel
  simp only [smul_comm Complex.I (1 / 2 : ℂ)]
  rw [← smul_sub]
  simp only [smul_sub, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  module

private theorem toFockStone {c : Constants} (x : Realized c) {f : Amp} (hf : Amplitude f)
    {X : Spectrum x.H} :
    Stone X (fun a : ℝ => (faceFockSectors x.F).displacement (a • f)) ↔
      Stone X (fun a : ℝ => x.F.D (a • f)) := by
  have he : (fun a : ℝ => x.F.D (a • f)) =
      (fun a : ℝ => (faceFockSectors x.F).displacement (a • f)) := by
    funext a
    exact physicalWeyl_eq x.F (amplitude_smul (a : ℂ) hf)
  rw [he]

private theorem ladder_of_stone {H : Hilbert} (S : Sectors H) {f : Amp} (hf : Amplitude f)
    (M : Phase P.n →L[ℝ] Phase P.n) (V : Unitary H H)
    (hV : ∀ {f : Amp}, Amplitude f → ∀ {X Z : Spectrum H},
      Stone X (fun a : ℝ => S.displacement (a • f)) →
      Stone Z (fun a : ℝ => S.displacement (a • oneDateCappedLiftLabel P M f)) →
      ∀ v w : H.E, Graph X.operator (V v) (V w) ↔ Graph Z.operator v w)
    (L : OneDateLadder S f)
    (Lpos : OneDateLadder S (oneDateCappedEvenLabel P M f))
    (Lneg : OneDateLadder S (oneDateCappedOddLabel P M f))
    {v a b d e : H.E} (hpos : Lpos.graph v a b) (hneg : Lneg.graph v d e) :
    L.graph (V v) (V (a-e)) (V (b-d)) := by
  let p := oneDateCappedEvenLabel P M f
  let q := oneDateCappedOddLabel P M f
  have hp : Amplitude p := oneDateCappedEvenLabel_valid P M hf
  have hq : Amplitude q := oneDateCappedOddLabel_valid P M hf
  obtain ⟨a₁, b₁, ha₁, hb₁, rfl, rfl⟩ := hpos
  obtain ⟨a₂, b₂, ha₂, hb₂, rfl, rfl⟩ := hneg
  obtain ⟨X, hX⟩ := stone_exists _ (ordinary_line S (amplitude_add hp hq))
    (ordinary_continuous S (amplitude_add hp hq))
  have hXv : Graph X.operator v (a₁+a₂) :=
    ordinary_graph_add S hp hq Lpos.horizontal Lneg.horizontal hX ha₁ ha₂
  rw [even_odd_add P M f] at hX
  have hiq : Amplitude (Complex.I • q) := amplitude_smul _ hq
  have hip : Amplitude (Complex.I • p) := amplitude_smul _ hp
  obtain ⟨Y₀, hY₀⟩ := stone_exists _ (ordinary_line S (line_valid hiq (-1)))
    (ordinary_continuous S (line_valid hiq (-1)))
  have hY₀v : Graph Y₀.operator v ((-1 : ℝ) • b₂) :=
    ordinary_graph_real_smul S (-1) Lneg.vertical hY₀ hb₂
  obtain ⟨Y, hY⟩ := stone_exists _
    (ordinary_line S (amplitude_add hip (line_valid hiq (-1))))
    (ordinary_continuous S (amplitude_add hip (line_valid hiq (-1))))
  have hYv : Graph Y.operator v (b₁-b₂) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ b₂]
    exact ordinary_graph_add S hip (line_valid hiq (-1)) Lpos.vertical hY₀ hY hb₁ hY₀v
  have hYlabel : Complex.I • p + (-1 : ℝ) • (Complex.I • q) =
      oneDateCappedLiftLabel P M (Complex.I • f) := by
    rw [neg_one_smul, ← sub_eq_add_neg, even_odd_sub P M f]
  rw [hYlabel] at hY
  have hA := (hV hf L.horizontal hX v (a₁+a₂)).mpr hXv
  have hB := (hV (amplitude_smul Complex.I hf) L.vertical hY v (b₁-b₂)).mpr hYv
  refine ⟨V (a₁+a₂), V (b₁-b₂), hA, hB, ?_, ?_⟩
  · simp only [← map_smul, ← map_sub]
    apply congrArg V
    module
  · simp only [← map_smul, ← map_add]
    apply congrArg V
    module

/-- In the forward and inverse directions, the exact lift sends the
physical annihilator to the linear annihilator minus the antilinear
creator and sends the creator to the corresponding conjugate row. -/
theorem oneDateCappedLift_ladder {c : Constants} (x : Realized c)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {J₀ : (E →L[ℝ] E)ˣ} {A Δ : E →L[ℝ] Phase P.n}
    (T : CompactTransport (positionMomentumUnit P.n) J₀ A Δ)
    (hSmall : (transportMajorant (positionMomentumUnit P.n) J₀ A Δ : ℝ) ≤ Real.log (3 / 2))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (U : (Phase P.n →L[ℝ] Phase P.n)ˣ)
    (hU : (↑U : Phase P.n →L[ℝ] Phase P.n) = phaseMap P.n (T.classical.matrix t))
    {f : Amp} (hf : Amplitude f) (L : OneDateLadder (faceFockSectors x.F) f) :
    let V := pathLift x P.modes P.valid P.gram T.classical (near_of_log hSmall) t
    let S := faceFockSectors x.F
    (∀ (Lpos : OneDateLadder S (oneDateCappedEvenLabel P (↑U⁻¹) f))
       (Lneg : OneDateLadder S (oneDateCappedOddLabel P (↑U⁻¹) f)) {v a b d e : x.H.E},
      Lpos.graph v a b → Lneg.graph v d e → L.graph (V v) (V (a-e)) (V (b-d))) ∧
    (∀ (Lpos : OneDateLadder S (oneDateCappedEvenLabel P (↑U) f))
       (Lneg : OneDateLadder S (oneDateCappedOddLabel P (↑U) f)) {v a b d e : x.H.E},
      Lpos.graph v a b → Lneg.graph v d e → L.graph (V.symm v) (V.symm (a-e)) (V.symm (b-d))) := by
  intro V S
  constructor
  · intro Lpos Lneg v a b d e hpos hneg
    refine ladder_of_stone P S hf (↑U⁻¹) V (fun {_} hg {X Z} hX hZ v w => ?_) L Lpos Lneg hpos hneg
    have hGraph := oneDateCappedLift_inverseStoneGraph P x T hSmall ht U hU hg
      ((toFockStone x hg).mp hX)
      ((toFockStone x (oneDateCappedLiftLabel_valid P (↑U⁻¹) hg)).mp hZ)
      freqMeas (V v) (V w)
    change Graph X.operator (V v) (V w) ↔ Graph Z.operator (V.symm (V v)) (V.symm (V w)) at hGraph
    simpa only [V.symm_apply_apply] using hGraph
  · intro Lpos Lneg v a b d e hpos hneg
    refine ladder_of_stone P S hf (↑U) V.symm (fun {_} hg {X Z} hX hZ v w => ?_) L Lpos Lneg hpos hneg
    have hGraph := oneDateCappedLift_stoneGraph P x T hSmall ht U hU hg
      ((toFockStone x hg).mp hX)
      ((toFockStone x (oneDateCappedLiftLabel_valid P (↑U) hg)).mp hZ)
      freqMeas (V.symm v) (V.symm w)
    change Graph X.operator (V.symm v) (V.symm w) ↔ Graph Z.operator (V (V.symm v)) (V (V.symm w)) at hGraph
    simpa only [V.apply_symm_apply] using hGraph

end QG.Scalar.Laboratory
