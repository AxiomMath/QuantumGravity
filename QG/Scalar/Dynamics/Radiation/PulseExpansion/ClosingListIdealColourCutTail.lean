import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCut
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutTailEnergy

/-! The installed colour count defect on full laboratory energy graphs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Spectral QG.Scalar.Fields
open private boundedAdd from QG.Spectral.Continuous
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {N : ℕ} {H : Hilbert}

private theorem idealColourCut_square_split (Sq : Spectrum H) (J : ℝ) (v : H.E) :
    Sq.P (Iio J) v + Sq.P (Ici J) v = v := by
  have h : ind (Iio J) + ind (Ici J) = (1 : ℝ → ℂ) := by
    ext x
    by_cases hx : x < J
    · simp [ind, hx, not_le_of_gt hx]
    · simp [ind, hx, le_of_not_gt hx]
  rw [← boundedInd Sq measurableSet_Iio, ← boundedInd Sq measurableSet_Ici,
    ← boundedAdd Sq (indBB measurableSet_Iio) (indBB measurableSet_Ici), h, boundedOne]

/-- The defect requires only a finite laboratory graph and the norm of the
complement of the strict physical square cap. Vectors on the common
low-energy and low-square-energy input are killed exactly. -/
theorem idealColourCut_split_bound (S : Sectors H) (Δ : Op H)
    {C : ℝ} (hC : 0 ≤ C)
    (hCap : ∀ D : ℝ, 0 ≤ D →
      ‖Δ.comp ((S.fock c.hbar).energy.P (Iic D))‖ ≤ C*(1+D)^250)
    {D : ℝ} (hD : 0 ≤ D) (J : ℝ)
    (hZero : ∀ u : H.E,
      (S.fock c.hbar).energy.P (Iic D) u = u →
      ((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Iio J) u = u → Δ u = 0)
    (p : ℕ) {v z : H.E} (hz : Graph ((S.fock c.hbar).energy.power (252+(p : ℝ))) v z) :
    ‖Δ v‖ ≤ (2:ℝ)^251*C*(1+D)^(-(p:ℝ))*‖z‖ +
      C*(1+D)^250 * ‖((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Ici J) v‖ := by
  let E := (S.fock c.hbar).energy
  let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
  let P := E.P (Iic D)
  let Q := Sq.P (Iio J)
  let T := Sq.P (Ici J)
  have hPQ : P.comp Q = Q.comp P :=
    wickVertexDyadic_observable_event_comp S (ShellObservable.charge c.hbar)
      (relativeEntry_countSquareEnergy c.hbar) (measurable_fst measurableSet_Iic) measurableSet_Iio
  have hPP : P.comp P = P := by
    change E.P (Iic D) * E.P (Iic D) = _
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hQQ : Q.comp Q = Q := by
    change Sq.P (Iio J) * Sq.P (Iio J) = _
    rw [← Sq.inter _ _ measurableSet_Iio measurableSet_Iio, inter_self]
  have hLow : Δ (P (Q v)) = 0 := by
    apply hZero
    · exact DFunLike.congr_fun hPP (Q v)
    · change (Q.comp P) (Q v) = P (Q v)
      rw [← hPQ]
      change P ((Q.comp Q) v) = _
      rw [hQQ]
  have hSq : Δ (P v) = Δ (P (T v)) := by
    have hs := congrArg (Δ.comp P) (idealColourCut_square_split Sq J v)
    change (Δ.comp P) (Q v + T v) = (Δ.comp P) v at hs
    rw [map_add] at hs
    change Δ (P (Q v)) + Δ (P (T v)) = Δ (P v) at hs
    rwa [hLow, zero_add, eq_comm] at hs
  have hSplit := congrArg Δ (idealColourCut_energy_split E D v)
  rw [map_add] at hSplit
  rw [← hSplit, add_comm, hSq]
  exact (norm_add_le _ _).trans
    (add_le_add (idealColourCut_energy_tail E Δ hC hCap hD p hz)
      ((Δ.comp P).le_of_opNorm_le (hCap D hD) (T v)))

/-- Specialization of the finite-order bound to both original colours,
with the chosen reference rows and their full energy compressions. -/
theorem idealColourCut_prefix_split_bound
    (w : SplittingWindows N c) (S : Sectors H)
    (U : Fin 2 → ℕ → ℕ → Op H) (V : ℕ → ℕ → Op H) {C : ℝ} (hC : 0 ≤ C)
    (hCap : ∀ D : ℝ, 0 ≤ D → ∀ i M k,
      ‖(idealColourFinitePrefix w S U i M k - idealColourCutReferencePrefix w S V i M k).comp
        ((S.fock c.hbar).energy.P (Iic D))‖ ≤ C*(1+D)^250)
    (hZero : ∀ᶠ L : ℝ in atTop, ∀ i M k v,
      (S.fock c.hbar).energy.P (Iic (L^(1/1000 : ℝ))) v = v →
      ((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Iio (L^(-1/8 : ℝ))) v = v →
      idealColourFinitePrefix w S U i M k v = idealColourCutReferencePrefix w S V i M k v) :
    ∀ᶠ L : ℝ in atTop, ∀ i M k (p : ℕ) {v z : H.E},
      Graph ((S.fock c.hbar).energy.power (252+(p : ℝ))) v z →
      ‖idealColourFinitePrefix w S U i M k v - idealColourCutReferencePrefix w S V i M k v‖ ≤
        (2:ℝ)^251*C*(1+L^(1/1000 : ℝ))^(-(p:ℝ))*‖z‖ +
        C*(1+L^(1/1000 : ℝ))^250 *
          ‖((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Ici (L^(-1/8 : ℝ))) v‖ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), hZero] with L hL hSame i M k p v z hz
  let Δ := idealColourFinitePrefix w S U i M k - idealColourCutReferencePrefix w S V i M k
  exact idealColourCut_split_bound S Δ hC (fun D hD => hCap D hD i M k)
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (L^(-1/8 : ℝ))
    (fun u he hs => sub_eq_zero.mpr (hSame i M k u he hs)) p hz

/-- For gain j it suffices to use one laboratory graph of order
252 + 1000(j+2) and the square tail at order j+2. The eventual set
works for both colours, all finite indices and every incident vector. -/
theorem idealColourCut_prefix_rapid_finite
    (w : SplittingWindows N c) (S : Sectors H)
    (U : Fin 2 → ℕ → ℕ → Op H) (V : ℕ → ℕ → Op H) {C : ℝ} (hC : 0 ≤ C)
    (hCap : ∀ D : ℝ, 0 ≤ D → ∀ i M k,
      ‖(idealColourFinitePrefix w S U i M k - idealColourCutReferencePrefix w S V i M k).comp
        ((S.fock c.hbar).energy.P (Iic D))‖ ≤ C*(1+D)^250)
    (hZero : ∀ᶠ L : ℝ in atTop, ∀ i M k v,
      (S.fock c.hbar).energy.P (Iic (L^(1/1000 : ℝ))) v = v →
      ((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Iio (L^(-1/8 : ℝ))) v = v →
      idealColourFinitePrefix w S U i M k v = idealColourCutReferencePrefix w S V i M k v)
    (j : ℕ) {A : ℝ → ℝ} (hA : subpower atTop id A 0) :
    ∀ᶠ L : ℝ in atTop, ∀ i M k (v : H.E) {B : ℝ}, 0 ≤ B →
      (S.fock c.hbar).energy.graphBound (252 + (1000*((j : ℝ)+2))) v (A L * B) →
      ‖((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Ici (L^(-1/8 : ℝ))) v‖
        ≤ L^(-((j : ℝ)+2)) * B →
      ‖idealColourFinitePrefix w S U i M k v - idealColourCutReferencePrefix w S V i M k v‖ ≤
        L^(-(j:ℝ)) * B := by
  let K := (2:ℝ)^251*C + C*(2:ℝ)^250
  let p := 1000*(j+2)
  have hA' : ∀ᶠ L : ℝ in atTop, A L ≤ L^(1/2:ℝ) :=
    (hA (1/2) (by norm_num)).mono (by
      intro L h
      simp only [id_eq, zero_add] at h
      exact (le_abs_self _).trans h)
  have hp : (p : ℝ) = 1000*((j:ℝ)+2) := by simp [p]
  filter_upwards [idealColourCut_prefix_split_bound w S U V hC hCap hZero,
    eventually_ge_atTop (1:ℝ), eventually_ge_atTop K, hA'] with L hBound hL hK hAₗ
  intro i M k v B hB hGraph hSquare
  rw [← hp] at hGraph
  obtain ⟨z, hz, hzn⟩ := hGraph
  let D := L^(1/1000:ℝ)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hD : 1 ≤ D := Real.one_le_rpow hL (by norm_num)
  have hWeight₁ : (1+D)^(-(p:ℝ)) ≤ L^(-((j:ℝ)+2)) := by
    calc
      _ ≤ D^(-(p:ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hD) (by linarith)
          (neg_nonpos.mpr (Nat.cast_nonneg p))
      _ = _ := by rw [← Real.rpow_mul hL₀.le, hp]; congr 1; ring
  have hWeight₂ : (1+D)^250 ≤ (2:ℝ)^250*L^(1/4:ℝ) := by
    calc
      _ ≤ (2*D)^250 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast hL₀.le]; norm_num [D]
  have hExp (a : ℝ) (ha : a ≤ 1) :
      L^(-((j:ℝ)+2)) * L^a ≤ L^(-((j:ℝ)+1)) := by
    rw [← Real.rpow_add hL₀]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hHigh : (1+D)^(-(p:ℝ))*‖z‖ ≤ L^(-((j:ℝ)+1))*B := by
    have hz' : ‖z‖ ≤ L^(1/2:ℝ)*B := hzn.trans (mul_le_mul_of_nonneg_right hAₗ hB)
    calc
      _ ≤ L^(-((j:ℝ)+2)) * (L^(1/2:ℝ)*B) :=
        mul_le_mul hWeight₁ hz' (norm_nonneg _) (Real.rpow_nonneg hL₀.le _)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hExp (1/2) (by norm_num)) hB
  have hLow :
      (1+D)^250 * ‖((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Ici (L^(-1/8 : ℝ))) v‖
        ≤ (2:ℝ)^250*(L^(-((j:ℝ)+1))*B) := by
    calc
      _ ≤ ((2:ℝ)^250*L^(1/4:ℝ)) * (L^(-((j:ℝ)+2))*B) :=
        mul_le_mul hWeight₂ hSquare (norm_nonneg _) (by positivity)
      _ = (2:ℝ)^250*((L^(-((j:ℝ)+2))*L^(1/4:ℝ))*B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hExp (1/4) (by norm_num)) hB) (by positivity)
  have hHighC : 0 ≤ (2:ℝ)^251*C := mul_nonneg (pow_nonneg (by norm_num) 251) hC
  calc
    _ ≤ (2:ℝ)^251*C*((1+D)^(-(p:ℝ))*‖z‖) +
        C*((1+D)^250 * ‖((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Ici (L^(-1/8 : ℝ))) v‖) := by
      have h := hBound i M k p hz
      simpa only [mul_assoc] using h
    _ ≤ (2:ℝ)^251*C*(L^(-((j:ℝ)+1))*B) + C*((2:ℝ)^250*(L^(-((j:ℝ)+1))*B)) :=
      add_le_add (mul_le_mul_of_nonneg_left hHigh hHighC)
        (mul_le_mul_of_nonneg_left hLow hC)
    _ = K*(L^(-((j:ℝ)+1))*B) := by dsimp only [K]; ring
    _ ≤ L*(L^(-((j:ℝ)+1))*B) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = _ := by
      rw [← mul_assoc]
      congr 1
      calc
        _ = L^(1:ℝ)*L^(-((j:ℝ)+1)) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hL₀]; congr 1; ring

/-- All subpower laboratory moments and all square-tail powers give any
fixed inverse dilation rate, uniformly on the actual finite prefixes. -/
theorem idealColourCut_prefix_rapid
    (w : SplittingWindows N c) (S : Sectors H)
    (U : Fin 2 → ℕ → ℕ → Op H) (V : ℕ → ℕ → Op H) {C : ℝ} (hC : 0 ≤ C)
    (hCap : ∀ D : ℝ, 0 ≤ D → ∀ i M k,
      ‖(idealColourFinitePrefix w S U i M k - idealColourCutReferencePrefix w S V i M k).comp
        ((S.fock c.hbar).energy.P (Iic D))‖ ≤ C*(1+D)^250)
    (hZero : ∀ᶠ L : ℝ in atTop, ∀ i M k v,
      (S.fock c.hbar).energy.P (Iic (L^(1/1000 : ℝ))) v = v →
      ((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Iio (L^(-1/8 : ℝ))) v = v →
      idealColourFinitePrefix w S U i M k v = idealColourCutReferencePrefix w S V i M k v)
    {A : ℕ → ℝ → ℝ} (hA : ∀ m, subpower atTop id (A m) 0) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ i M k (v : H.E) {B : ℝ}, 0 ≤ B →
      (∀ m : ℕ, (S.fock c.hbar).energy.graphBound (m:ℝ) v (A m L * B)) →
      (∀ m : ℕ, ‖((relativeEntry_countSquareEnergy c.hbar).spectral S).P
        (Ici (L^(-1/8 : ℝ))) v‖ ≤ L^(-(m:ℝ))*B) →
      ‖idealColourFinitePrefix w S U i M k v - idealColourCutReferencePrefix w S V i M k v‖ ≤
        L^(-(j:ℝ)) * B := by
  filter_upwards [idealColourCut_prefix_rapid_finite w S U V hC hCap hZero j
    (hA (252+1000*(j+2)))] with L hL
  intro i M k v B hB hGraph hSquare
  exact hL i M k v hB (by exact_mod_cast hGraph (252+1000*(j+2)))
    (by exact_mod_cast hSquare (j+2))

end QG.Scalar.Dynamics.Radiation
