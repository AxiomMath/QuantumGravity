import QG.Canonical.StationFlags
import QG.Scalar.Measurements.Stations.Readout.StationReaderScale
import QG.Scalar.Measurements.Stations.Readout.StationReaderError

/-! Square-root width times the installed and fitted errors on good records. -/

noncomputable section
namespace QG.Scalar.Measurements.Stations

open Filter QG.ScalarModel QG.ScalarModel.Shares QG.Canonical QG.Boson
open QG.Canonical.StationFlags
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Keep the actual fitted distance in the error for averaging. The good
record cutoff is only used to justify the logarithm and triangular bound. -/
theorem stationSharpRate {b γ K R M H : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hK : 1 ≤ K) (hR : 0 ≤ R) (hM : 1 ≤ M) (hH : 1 ≤ H) :
    ∃ C ≥ (1:ℝ), ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} (A : StationRows.Layout k),
      (A.rows:ℝ) ≤ γ*N → (k.cols:ℝ)*k.s ≤ γ*(N:ℝ)^2 →
    ∀ {e f x : ℝ}, e ≤ pilotDecay N 6 → f ≤ pilotDecay N 6 →
      0 ≤ x → x ≤ pilotDecay N (31/8) →
    ∃ δ ∈ Set.Icc (0:ℝ) 1,
      let w := (Fintype.card (AxisIndex k.Ports):ℝ)
      let r := (Fintype.card (AxisIndex A.Ports):ℝ)
      let d := Real.sqrt 2 * δ
      let z := Real.sqrt w * d + Real.sqrt r * d
      w*(K*e) ≤ δ ∧ r*(K*f) + R*N*x ≤ δ ∧
      k.s+1 ≤ 2^N ∧ Fintype.card (StationRows.Group k A.rows)+1 ≤ 2^N ∧
      d ≤ 1/2 ∧ (N:ℝ)*(2*M*d) ≤ 1/2 ∧ H*z ≤ 1/8 ∧
      H*z ≤ C*(pilotDecay N (3/2) + pilotDecay N (-5/2)*x) := by
  let Γ := 10*γ^2
  have hΓ : 0 < Γ := by dsimp only [Γ]; positivity
  let L := 2*H*Real.sqrt Γ*Real.sqrt 2
  have hL : 0 ≤ L := by dsimp only [L]; positivity [zero_le_one.trans hH]
  let C := max 1 (max (L*(Γ*K)) (L*R))
  refine ⟨C,le_max_left _ _,?_⟩
  have hDecay : Tendsto (fun N : ℕ => pilotDecay N (5/4)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 5/4)).comp tendsto_natCast_atTop_atTop
  have hFit : Tendsto (fun N : ℕ => L * pilotDecay N (5/4)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hDecay.const_mul L
  filter_upwards [eventually_gt_atTop (0:ℕ), stationReaderScale hb hγ le_rfl hM (le_refl 1),
    stationReaderError (Γ := Γ) hb hK hR (le_refl 0) hΓ hM,
    hFit.eventually_le_const (by norm_num : (0:ℝ) < 1/8)] with N hN hScale hError hFitN
  intro k A hRows hCols e f x he hf hx hGood
  let E := Γ*(N:ℝ)^3*(K*pilotDecay N 6)
  let δ := E + R*N*x
  have hE : 0 ≤ E := by dsimp only [E]; positivity [zero_le_one.trans hK, pilotDecay_pos hN 6]
  have hδ : 0 ≤ δ := add_nonneg hE (by positivity)
  have hδ' : δ ≤ pilotDecay N (11/4) := (hError hx hGood).1
  have hδ₁ : δ ≤ 1 := hδ'.trans (by
    simpa [pilotDecay] using pilotDecay_antitone hN (α := 0) (β := 11/4) (by norm_num))
  refine ⟨δ,⟨hδ,hδ₁⟩,?_⟩
  intro w r d z
  have hCount {m : ℕ} (hm : (m:ℝ) ≤ γ*N) :
      10*(m:ℝ)*((k.cols:ℝ)*k.s) ≤ Γ*(N:ℝ)^3 := calc
    _ ≤ 10*(γ*N)*(γ*(N:ℝ)^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) hCols (by positivity) (by positivity)
    _ = _ := by dsimp only [Γ]; ring
  have hW : w ≤ Γ*(N:ℝ)^3 := by
    simp only [w, AxisIndex, Scale.Ports, Scale.Places, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = 10*(k.rows:ℝ)*((k.cols:ℝ)*k.s) := by ring
      _ ≤ _ := hCount ((Nat.cast_le.mpr A.larger.le).trans hRows)
  have hD : r ≤ Γ*(N:ℝ)^3 := by
    simp only [r, AxisIndex, StationRows.Layout.Ports, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = 10*(A.rows:ℝ)*((k.cols:ℝ)*k.s) := by ring
      _ ≤ _ := hCount hRows
  have hLoss {q y : ℝ} (hq : 0 ≤ q) (hCap : q ≤ Γ*(N:ℝ)^3) (hy : y ≤ pilotDecay N 6) :
      q*(K*y) ≤ E :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (zero_le_one.trans hK)) hq).trans
      (mul_le_mul_of_nonneg_right hCap (mul_nonneg (zero_le_one.trans hK) (pilotDecay_pos hN 6).le))
  obtain ⟨_,_,_,_,_,_,_,hν,_,hHalf,_,hGroup,hTri⟩ := hScale k A.rows hRows hCols
  have hBand : k.s ≤ Fintype.card (StationRows.Group k A.rows) := by
    let i : Fin A.rows := ⟨0,lt_of_le_of_lt (Nat.zero_le _) A.larger⟩
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      (fun t : Fin k.s => ((t,0,i) : StationRows.Group k A.rows))
      (fun _ _ h => congrArg Prod.fst h)
  have hd : d ≤ Real.sqrt 2 * pilotDecay N (11/4) :=
    mul_le_mul_of_nonneg_left hδ' (Real.sqrt_nonneg _)
  have hTri' := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
    (by positivity [zero_le_one.trans hM] : 0 ≤ 2*M)) (Nat.cast_nonneg N)).trans (hTri.trans hHalf)
  refine ⟨(hLoss (Nat.cast_nonneg _) hW he).trans (le_add_of_nonneg_right (by positivity)),
    add_le_add (hLoss (Nat.cast_nonneg _) hD hf) le_rfl,
    (Nat.add_le_add_right hBand 1).trans hGroup,hGroup,hd.trans (hν.trans hHalf),hTri',?_⟩
  have hGrowth : pilotDecay N (-1) = (N:ℝ) := by norm_num [pilotDecay]
  have hCube : (N:ℝ)^3 = pilotDecay N (-3) := by
    rw [← hGrowth, pilotDecay_pow]
    norm_num
  have hSqrt : Real.sqrt (Γ*(N:ℝ)^3) = Real.sqrt Γ * pilotDecay N (-3/2) := by
    rw [Real.sqrt_mul hΓ.le,hCube,show pilotDecay N (-3) = pilotDecay N (-3/2)^2 by
      rw [pilotDecay_pow]; norm_num,Real.sqrt_sq (pilotDecay_pos hN _).le]
  have hZ : H*z ≤ L*(pilotDecay N (-3/2)*δ) := calc
    _ ≤ H*(Real.sqrt (Γ*(N:ℝ)^3)*d + Real.sqrt (Γ*(N:ℝ)^3)*d) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hW) (by dsimp only [d]; positivity))
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hD) (by dsimp only [d]; positivity)))
        (zero_le_one.trans hH)
    _ = _ := by rw [hSqrt]; dsimp only [L,d]; ring
  constructor
  · apply hZ.trans
    calc
      _ ≤ L*(pilotDecay N (-3/2)*pilotDecay N (11/4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ' (pilotDecay_pos hN _).le) hL
      _ = L*pilotDecay N (5/4) := by rw [pilotDecay_mul hN]; norm_num
      _ ≤ _ := hFitN
  · apply hZ.trans
    have hApprox : E = Γ*K*pilotDecay N 3 := by
      calc
        E = Γ*K*((N:ℝ)^3*pilotDecay N 6) := by dsimp only [E]; ring
        _ = _ := by rw [hCube,pilotDecay_mul hN]; norm_num
    calc
      _ = L*(Γ*K)*(pilotDecay N (-3/2)*pilotDecay N 3) +
          L*R*((pilotDecay N (-3/2)*pilotDecay N (-1))*x) := by
            dsimp only [δ]
            rw [hApprox,hGrowth]
            ring
      _ = L*(Γ*K)*pilotDecay N (3/2) + L*R*(pilotDecay N (-5/2)*x) := by
        rw [pilotDecay_mul hN,pilotDecay_mul hN]
        norm_num
      _ ≤ _ := by
        rw [mul_add C]
        exact add_le_add
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
            (pilotDecay_pos hN _).le)
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
            (mul_nonneg (pilotDecay_pos hN _).le hx))

end QG.Scalar.Measurements.Stations
