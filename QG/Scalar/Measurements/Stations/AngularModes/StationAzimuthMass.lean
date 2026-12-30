import QG.Scalar.Measurements.Stations.AngularModes.StationAngularDegreeSum
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularTailMass

/-! The two radial masses of a joined array of azimuthal projection errors. -/

noncomputable section

open QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {N : ℕ} {k : Scale N}

def stationAzimuthCoeff (P : Layout k) (z : P.Ports → Bool → ℝ)
    (d : Fin k.cols × Fin k.s × Fin 5 → ModeIndex → ℝ) (m : ModeIndex)
    (i : Fin P.rows) (s : Bool) : ℝ :=
  ∑ j : Fin k.cols × Fin k.s × Fin 5, z ((i,j.1),j.2) s * d j m

/-- Pointwise decay of arbitrary angular errors controls the joined radial masses. -/
theorem stationAzimuth_mass {δ : ℝ} (hδ : 0 ≤ δ) (r : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ {N : ℕ} {k : Scale N} {C : ℝ}, 0 < N → 0 ≤ C →
      (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
      ∀ (d : Fin k.cols × Fin k.s × Fin 5 → ModeIndex → ℝ),
        (∀ j m, ((N:ℝ)+m.degree)^(2+(r+2)+2) * |d j m| ≤ C) →
        ∀ (P : Layout k) (z : P.Ports → Bool → ℝ),
          let b := stationAzimuthCoeff P z d
          let q := fun m => ∑ i, ((b m i false)^2 + (b m i true)^2)
          let E := (K*C/(N:ℝ)^(r+1))^2 * ∑ j, ∑ s, (z j s)^2
          Summable q ∧ (∑' m, q m) ≤ E ∧
            Summable (fun m => angular m * q m) ∧ (∑' m, angular m * q m) ≤ E := by
  obtain ⟨H,hH,hDegree⟩ := stationAngularDegreeSum 2 (r+2)
  let K := Real.sqrt (δ*5*H)
  refine ⟨K, Real.sqrt_nonneg _, ?_⟩
  intro N k C hN hC hk d hd P z b q E
  have hN₁ : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr hN
  have hN' : 0 < (N:ℝ) := zero_lt_one.trans_le hN₁
  let J := Fin k.cols × Fin k.s × Fin 5
  let v (i : Fin P.rows) (s : Bool) (j : J) := z ((i,j.1),j.2) s
  let Z := ∑ j, ∑ s, (z j s)^2
  let W (m : ModeIndex) := ((m.degree:ℝ)+1)^2
  let X (m : ModeIndex) := ∑ j : J, (d j m)^2
  let B (m : ModeIndex) := Z * ∑ j : J, W m * (d j m)^2
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ (m : ModeIndex) : 0 ≤ q m :=
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hRows : (∑ i, ((∑ j, (v i false j)^2) + ∑ j, (v i true j)^2)) = Z := by
    have hBool (g : Bool → ℝ) : (∑ s, g s) = g false + g true :=
      (Fintype.sum_bool g).trans (add_comm _ _)
    simp only [Z, v, J, Fintype.sum_prod_type, hBool, Finset.sum_add_distrib]
  have hPoint (m : ModeIndex) : q m ≤ Z * X m := by
    have hCS (i : Fin P.rows) (s : Bool) :
        (b m i s)^2 ≤ (∑ j, (v i s j)^2) * X m :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (v i s) (fun j => d j m)
    calc
      _ ≤ ∑ i, ((∑ j, (v i false j)^2) * X m + (∑ j, (v i true j)^2) * X m) :=
        Finset.sum_le_sum fun i _ => add_le_add (hCS i false) (hCS i true)
      _ = _ := by rw [← hRows]; simp only [Finset.sum_mul, add_mul]
  have hColumn (j : J) := hDegree hN₁ hC (d j) (hd j)
  have hB : HasSum B (Z * ∑ j : J, ∑' m, W m * (d j m)^2) :=
    (hasSum_sum (s := Finset.univ) fun j _ => (hColumn j).1.hasSum).mul_left Z
  have hCard : (Fintype.card J:ℝ) = (k.cols:ℝ)*k.s*5 := by
    simp only [J, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  have hScale : (k.cols:ℝ)*k.s*5*(H*(C/(N:ℝ)^(r+2))^2) ≤ (K*C/(N:ℝ)^(r+1))^2 := by
    calc
      _ ≤ δ*(N:ℝ)^2*5*(H*(C/(N:ℝ)^(r+2))^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by norm_num)) (by positivity)
      _ = _ := by
        dsimp only [K]
        rw [div_pow, div_pow, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity),
          pow_succ (N:ℝ) (r+1)]
        field_simp
  have hMass : (∑' m, B m) ≤ E := by
    calc
      _ = Z * ∑ j : J, ∑' m, W m * (d j m)^2 := hB.tsum_eq
      _ ≤ Z * ∑ _j : J, H*(C/(N:ℝ)^(r+2))^2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hColumn j).2) hZ
      _ = Z * ((k.cols:ℝ)*k.s*5*(H*(C/(N:ℝ)^(r+2))^2)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard]
      _ ≤ Z * (K*C/(N:ℝ)^(r+1))^2 := mul_le_mul_of_nonneg_left hScale hZ
      _ = E := mul_comm _ _
  have hWeight (p : ModeIndex → ℝ) (hp : ∀ m, 0 ≤ p m) (hpW : ∀ m, p m ≤ W m) :
      Summable (fun m => p m * q m) ∧ (∑' m, p m * q m) ≤ E := by
    have hLe (m : ModeIndex) : p m * q m ≤ B m := by
      calc
        _ ≤ W m * q m := mul_le_mul_of_nonneg_right (hpW m) (hQ m)
        _ ≤ W m * (Z * X m) := mul_le_mul_of_nonneg_left (hPoint m) (sq_nonneg _)
        _ = B m := by
          dsimp only [B, X]
          rw [← Finset.mul_sum]
          ring
    have hSumm := Summable.of_nonneg_of_le (fun m => mul_nonneg (hp m) (hQ m)) hLe hB.summable
    exact ⟨hSumm, (hSumm.tsum_le_tsum hLe hB.summable).trans hMass⟩
  have hPlain : Summable q ∧ (∑' m, q m) ≤ E := by
    simpa only [one_mul] using hWeight (fun _ => 1) (fun _ => zero_le_one)
      (fun m => one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg m.degree)))
  have hAngular := hWeight angular (fun m => by unfold angular; positivity) (fun m => by
    have hDegreeNonneg : (0:ℝ) ≤ m.degree := Nat.cast_nonneg _
    unfold angular W
    nlinarith)
  exact ⟨hPlain.1, hPlain.2, hAngular.1, hAngular.2⟩

end QG.Scalar.Measurements.Stations
