import QG.Scalar.Scattering.Delay.DelayPieceProjection
import QG.Scalar.Scattering.Collision.Generators.LiftCoreOperator

/-! Bounded physical energy and finite occupation meet only finitely
many of the selected logarithmic pieces. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Classical

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialDelay

variable {c : Constants} {x : Realized c} {M : UpperMesh}

open private delaySinglePieceSet from QG.Scalar.Scattering.Delay.DelayPieceProjection

private def pieceCoordinate (W : Windows) (n : ℕ) (r : ℝ) : ℝ :=
  Real.log (r^2 / n) / (2 * Real.log (1 + W.δ)) - n * Real.sqrt 2

private theorem pieceCoordinate_mono (W : Windows) {n : ℕ} (hn : 0 < n) :
    MonotoneOn (pieceCoordinate W n) (Ioi 0) := by
  intro r hr s hs hrs
  have hδ : 0 < 2 * Real.log (1 + W.δ) :=
    mul_pos (by norm_num) (Real.log_pos (by linarith [W.ratio.1]))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := div_le_div_of_nonneg_right (pow_le_pow_left₀ hr.le hrs 2) hn'.le
  exact sub_le_sub_right (div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos (sq_pos_of_pos hr) hn') h) hδ.le) _

/-- The logarithmic pieces that can meet the given occupation and
physical energy cutoff. -/
private def delayCorePieces (d : Design c M) (N : ℕ) (D : ℝ) : Finset (ℕ × ℤ) :=
  (Finset.range (N + 1)).biUnion fun n =>
    (Finset.Icc (⌊pieceCoordinate d.windows n d.windows.high⌋ - 1)
      ⌈pieceCoordinate d.windows n (max d.windows.high (D / c.mass))⌉).image (Prod.mk n)

private theorem mem_delayCorePieces (d : Design c M) {N n : ℕ} {D : ℝ} {a : ℤ}
    {k : Shell n} (hk : k ∈ pieceSet c d.windows n a) (hn : n ≤ N)
    (hD : (freeTotal c.hbar k).1 ≤ D) : (n, a) ∈ delayCorePieces d N D := by
  have hpos : 0 < n := by have := hk.1.1; omega
  have hE : 0 < energy c k := d.windows.positive.trans_le hk.1.2.1
  have hmax : energy c k ≤ max d.windows.high (D / c.mass) :=
    (div_le_div_of_nonneg_right hD (delayMass_pos c).le).trans (le_max_right _ _)
  have hlo := pieceCoordinate_mono d.windows hpos d.windows.positive hE hk.1.2.1
  have hup := pieceCoordinate_mono d.windows hpos hE
      (d.windows.positive.trans_le (le_max_left _ _)) hmax
  have hcoord : pieceCoordinate d.windows n (energy c k) ∈ Ico (a : ℝ) (a + 1) := hk.2
  apply Finset.mem_biUnion.mpr
  refine ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), Finset.mem_image.mpr ⟨a, ?_, rfl⟩⟩
  apply Finset.mem_Icc.mpr
  constructor
  · have h := (Int.floor_le (pieceCoordinate d.windows n d.windows.high)).trans
      (hlo.trans hcoord.2.le)
    exact_mod_cast (show (⌊pieceCoordinate d.windows n d.windows.high⌋ : ℝ) - 1 ≤ a by linarith)
  · have h := hcoord.1.trans (hup.trans (Int.le_ceil _))
    exact_mod_cast h

theorem delayPna_zero_outside_corePieces (d : Design c M) {N : ℕ} {D : ℝ} (v : x.H.E)
    (hN : finiteCount x N v) (hD : boundedEnergy x D v) {i : ℕ × ℤ}
    (hi : i ∉ delayCorePieces d N D) : Pna x d i.1 i.2 v = 0 := by
  apply wave_extensionality x.F
  intro m
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have h0 : x.F.wave m (0 : x.H.E) =ᵐ[volume] 0 := by
    simpa [S] using S.wave_smul m 0 v
  have hcount : ∀ᵐ k ∂volume, N < m → x.F.wave m v k = 0 := by
    by_cases hm : N < m
    · exact ((finiteCount_iff N v).mp hN m hm).mono fun k hk _ => hk
    · exact Eventually.of_forall fun _ h => (hm h).elim
  filter_upwards [delayPna_wave x d i.1 i.2 v m, h0,
    (boundedEnergy_iff D v).mp hD m, hcount] with k h₁ h₀ h₂ h₃
  rw [h₀, h₁]
  by_cases hm : i.1 = m
  · obtain ⟨n, a⟩ := i
    change n = m at hm
    subst m
    simp only [delaySinglePieceSet, dite_true]
    by_cases hk : k ∈ pieceSet c d.windows n a
    · rw [indicator_of_mem hk]
      by_contra hv
      have hD' : (freeTotal c.hbar k).1 ≤ D := le_of_not_gt (fun h => hv (h₂ h))
      by_cases hn : n ≤ N
      · exact hi (mem_delayCorePieces d hk hn hD')
      · exact hv (h₃ (Nat.lt_of_not_ge hn))
    · exact indicator_of_notMem hk _
  · simp [delaySinglePieceSet, hm]

end QG.Scalar.Scattering
