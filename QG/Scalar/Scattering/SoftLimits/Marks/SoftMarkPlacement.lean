import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkMiss
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkSingleton

/-! The three possible locations of one raising in the two-cubic
reading. The two zero-degree columns are the physical injections. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition QG.Scalar.Integration.RegisteredSplitting

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {clock : Fin 2 → ℕ → Op x.H}
    {P Q : Set (Shell 2)} {ρ B r R : ℝ} {a price : ℕ → ℝ}

def softMarkShifted (p : Packets x) (J : Op x.H) (u : Sector 2) (v : Sector 3)
    (X Y : ℕ → x.H.E) : ℂ :=
  ⟪p.inject 3 v,J (X 2)⟫_ℂ + ⟪Y 1,J (X 1)⟫_ℂ + ⟪Y 2,J (p.inject 2 u)⟫_ℂ

namespace DatedFlightColumns

private theorem cubicEnd_low_eq {n k : ℕ} {L b : ℝ}
    (D : ∀ j : Fin n → MarkKind, DatedFlightColumns z S T j)
    (Γ : Fin 2 → Spectrum x.H) (Y : DatedResidueFamily z n L b) (i : EndKind n)
    (t : ℝ) (u : Sector n) (hk : k ≤ 1) :
    cubicEnd D Γ Y i t u k = bareCoefficient D Γ Y i t u k := by
  cases i with
  | none => rfl
  | some j => exact (D j).cubic_low Γ (Y j) t u hk

set_option maxHeartbeats 1100000 in
theorem mixed_placement (D : ∀ j : Fin 2 → MarkKind, DatedFlightColumns z S T j)
    (D' : ∀ j : Fin 3 → MarkKind, DatedFlightColumns z S T j)
    (i : EndKind 2) (j : EndKind 3)
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d) (hΓ : DatedRotation x S Z Γ)
    (hU : ∀ b, windows.DatedWindow C (ramp c) (profile c) S (clock b))
    (hl : ∀ b, windows.DatedLimit x S b (clock b) (Γ b))
    (hρ : 0 < ρ) (ha : Tendsto a atTop (𝓝[>] 0))
    (A : ∀ l, DatedResidueFamily z 2 (a l*ρ)⁻¹ (price l))
    (A' : ∀ l, DatedResidueFamily z 3 (a l*ρ)⁻¹ (price l))
    (hB : 0 < B) (hb : B ≤ c.mass/2) (hard : Hard P Q) (hr : 0 < r)
    (t s : ℕ → ℝ) (U : ℕ → Sector 2) (V : ℕ → Sector 3)
    (hu : ∀ l, supported ((fun q => a l • q) '' P) (U l))
    (hv : ∀ l, supported (softMarkBand Q r R (a l)) (V l))
    (ho : ∀ l, Ordered (cartesian c (U l))) (ho' : ∀ l, Ordered (cartesian c (V l)))
    (h₁ : ∀ l, ∃ δ > (0:ℝ), ∀ᵐ q ∂volume, cartesian c (U l) q ≠ 0 →
      ∀ b, ‖q b‖ ∈ Icc δ (a l*ρ))
    (h₂ : ∀ l, ∃ δ > (0:ℝ), ∀ᵐ q ∂volume, cartesian c (V l) q ≠ 0 →
      ∀ b, ‖q b‖ ∈ Icc δ (a l*ρ)) :
    let L l := bareCoefficient D Γ (A l) i (t l) (U l)
    let L' l := bareCoefficient D' Γ (A' l) j (s l) (V l)
    let J := delayFreeConjugate x (hardShiftGatedSkew hB hb)
    let H := delayFreeConjugate x (hardShiftGatedRaising hB hb)
    (∀ᶠ l in atTop, ∀ t s : ℝ, ∀ k m : ℕ, k+m ≤ 3 →
      ⟪(J s ^ m) (L' l 0),(J t ^ k) (orderedCount S 3 (L l 1))⟫_ℂ = 0 ∧
      ∀ n, ⟪(J s ^ m) (orderedCount S n (L' l 1)),(J t ^ k) (L l 0)⟫_ℂ = 0) ∧
    ∃ X Y : ℕ → ℕ → x.H.E,
      (∀ k m, FastTreeWalk c (datedGapCut c W j₀ windows.d)
        (fun l (_ : Unit) => labTimedSector (t l) (cartesian c (U l))) k
        (fun l _ => S.wave m (x.F.free (t l) (X l k)))) ∧
      (∀ k m, FastTreeWalk c (datedGapCut c W j₀ windows.d)
        (fun l (_ : Unit) => labTimedSector (s l) (cartesian c (V l))) k
        (fun l _ => S.wave m (x.F.free (s l) (Y l k)))) ∧
      ∀ᶠ l in atTop, X l 1 = L l 1 ∧ Y l 1 = L' l 1 ∧
        Y l 2 = cubicEnd D' Γ (A' l) j (s l) (V l) 2 ∧ ∀ d,
        datedSecond (fun k => H d (L l k)) (L' l) =
          softMarkShifted p (H d) (U l) (V l) (X l) (Y l) := by
  intro L L' J H
  obtain ⟨X,hX,hx⟩ := annular_walk D i hT white hF hs hd hΓ hU hl 2 hρ ha A t U ho
    (.of_forall h₁)
  obtain ⟨Y,hY,hy⟩ := annular_walk D' j hT white hF hs hd hΓ hU hl 2 hρ ha A' s V ho'
    (.of_forall h₂)
  have he (l) : L l 0 = p.inject 2 (U l) := bare_zero D Γ (A l) i (t l) hF (ho l)
  have he' (l) : L' l 0 = p.inject 3 (V l) := bare_zero D' Γ (A' l) j (s l) hF (ho' l)
  have hfirst : ∀ᶠ l in atTop, X l 1 = L l 1 ∧ Y l 1 = L' l 1 := by
    filter_upwards [hx,hy] with l h₃ h₄
    exact ⟨(h₃ 1 (by decide)).symm.trans (cubicEnd_low_eq D Γ (A l) i (t l) (U l) le_rfl),
      (h₄ 1 (by decide)).symm.trans (cubicEnd_low_eq D' Γ (A' l) j (s l) (V l) le_rfl)⟩
  refine ⟨?_,X,Y,hX,hY,?_⟩
  · have hmiss := softMark_misses p hF hB hb hard hr ha U V
      (fun l => softMark_supported (hu l) (ho l)) (fun l => softMark_supported (hv l) (ho' l))
      t s (fun l => X l 1) (fun l => Y l 1) (hX 1) (hY 1)
    filter_upwards [hfirst,hmiss] with l h₁ hm t' s' k m hkm
    rw [he l,he' l,← h₁.1,← h₁.2]
    exact hm t' s' k m hkm
  · obtain ⟨_,_,hK⟩ := softMark_mixed_band (R := R) c hard hr
    filter_upwards [hx,hy,hfirst,ha.eventually hK,ha.eventually (softMark_injection_miss p hF hB hb
      hard hr R)] with l h₃ h₄ h₁ hV hmiss
    refine ⟨h₁.1,h₁.2,(h₄ 2 le_rfl).symm,fun d => ?_⟩
    have hu' := hard.1.image (continuous_const_smul (a l))
    have hshift := bare_shifted D D' Γ (A l) (A' l) i j (t l) (s l) hF hu' hV.1
      (hu l) (hv l) (ho l) (ho' l) (H d) (fun b e h g => hmiss b e h g d)
    refine hshift.trans ?_
    rw [datedSecond,softMarkShifted,h₃ 1 (by decide),h₃ 2 le_rfl,h₄ 1 (by decide),h₄ 2 le_rfl,
      cubicEnd_low_eq _ _ _ _ _ _ (by decide : 0 ≤ 1),cubicEnd_low_eq _ _ _ _ _ _ (by decide : 0 ≤ 1),
      bare_zero D Γ (A l) i (t l) hF (ho l),bare_zero D' Γ (A' l) j (s l) hF (ho' l)]

end DatedFlightColumns

end QG.Scalar.Scattering
