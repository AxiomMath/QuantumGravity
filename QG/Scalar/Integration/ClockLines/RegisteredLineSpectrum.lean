import QG.Scalar.Integration.ClockLines.RegisteredLineTests

/-! Recover all measurable physical cuts from translation covariance on
the full release measure. The two tests in the density argument use
one incident vector and one travelling vector. -/

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Witness Recognition
open Canonical.ReleasedColumn (JointIndex)
open Canonical.SpatialInput (translate)
open Records (swapLegs)
open QG.Scalar.Binding.OccupiedRecoilCharacter (MomentumLaw)
open QG.Scalar.Binding.OccupiedActions (momentumPreimage momentumPreimage_measurable)
open private momentumSpectral from QG.Scalar.BlackHoles.Microscopic.Clocks.LateMomentum
open private lineTest lineTest_zero lineTest_add lineTest_smul lineTest_limit from QG.Scalar.Integration.ClockLines.RegisteredLineTests

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {c : Constants} (x : Realized c) (S : Split x.H x.H x.H)
    {ν : Measure JointIndex} (A : x.H.E →L[ℂ] Lp x.H.E 2 ν)
    (h : ∀ (Y : Space3) (v : x.H.E), ∀ᵐ p : JointIndex ∂ν,
      A (translate x Y v) p = cis (-⟪Y,p.2.2.2⟫_ℝ) • S.right.pull (translate x Y) (A v p))

local notation "E" => momentumSpectral x

include h in
private theorem lineTest_character (v b : x.H.E) (Y : Space3) :
    lineTest E S A v b (lineCharacters.val Y) := by
  unfold lineTest
  rw [lineCharacters_translate]
  filter_upwards [h Y v] with p hp a
  rw [lineCharacters_shift, map_smul, smul_apply, hp]
  rfl

include h in
private theorem lineTest_borel [SFinite ν] (v b : x.H.E) {f : Space3 → ℂ}
    (hf : IsBoundedBorel f) : lineTest E S A v b f := by
  obtain ⟨ν₀, hfin, hν, _⟩ := exists_isFiniteMeasure_absolutelyContinuous ν
  let _ := (E).finite v
  let _ := (E).finite b
  let ρ := (E).law v + (ν₀.prod ((E).law b)).map (fun z => z.1.2.2.2 + z.2)
  apply lineCharacters.induction ρ (lineTest E S A v b)
    (lineTest_character x S A h v b) (lineTest_zero E S A v b)
  · exact fun _ _ => lineTest_add E S A v b
  · exact fun z _ => lineTest_smul E S A v b z
  · intro u hu ht hl
    exact lineTest_limit E S A v b ν₀ hν ρ (Measure.le_add_right le_rfl)
      (Measure.le_add_left le_rfl) hu hf ht hl

include h in
/-- A bounded multiplier of the incident momentum becomes the same
multiplier of the sum of the measured and travelling momenta. -/
theorem lineMomentum_borel [SFinite ν] (v : x.H.E) {f : Space3 → ℂ} (hf : IsBoundedBorel f) :
    ∀ᵐ p ∂ν, A ((E).bounded f v) p =
      S.right.pull ((E).bounded (f ∘ (p.2.2.2 + ·))) (A v p) := by
  filter_upwards [ae_all_iff.mpr fun n =>
    lineTest_borel x S A h v (denseSeq x.H.E n) hf] with p hp
  apply eqByTotal (pairTotal S)
  rintro ⟨a,b⟩
  let J := pairWith (swapLegs S) a
  let u := A ((E).bounded f v) p
  let w := S.right.pull ((E).bounded (f ∘ (p.2.2.2 + ·))) (A v p)
  have he : (fun z => ⟪J z, u⟫_ℂ) = (fun z => ⟪J z, w⟫_ℂ) :=
    (denseRange_denseSeq x.H.E).equalizer
      (J.continuous.inner continuous_const) (J.continuous.inner continuous_const)
      (funext fun n => hp n a)
  exact congrFun he b

include h in
/-- The converse of the recoil character calculation. This is an identity for every
measurable physical event, on the full coefficient law, with the physical factor ℏ / length
in the momentum preimage. -/
theorem lineMomentum_of_translation [SFinite ν] : MomentumLaw x S A := by
  intro U hU v
  let V := momentumPreimage c U
  have hV : MeasurableSet V := momentumPreimage_measurable hU
  have hleft : (E).bounded (ind V) = x.F.charge.P (Prod.snd ⁻¹' U) := by
    rw [boundedInd E hV]
    exact QG.Scalar.Binding.BindingFirstCopies.momentum_cut_eq x U
  have hright (P : Space3) :
      (E).bounded (ind V ∘ (P + ·)) = QG.Scalar.Binding.RowMomentum.cut x ((P + ·) ⁻¹' V) := by
    have hm : MeasurableSet ((P + ·) ⁻¹' V) := (measurable_const.add measurable_id) hV
    have hi : ind V ∘ (P + ·) = ind ((P + ·) ⁻¹' V) := by
      funext z
      by_cases hz : P + z ∈ V <;> simp [ind, hz]
    rw [hi, boundedInd E hm]
    rfl
  filter_upwards [lineMomentum_borel x S A h v (indBB hV)] with p hp
  rw [hleft, hright] at hp
  exact hp

end QG.Scalar.Integration.RegisteredClockBlocks
