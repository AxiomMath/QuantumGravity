import QG.Scalar.Measurements.Stations.AngularModes.StationAngularAnnulus
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularDegreeSum
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularTailMass

/-! Joined estimates for the part omitted by a degree projection.
Both estimates include all radial rows, the disk count and the full
correction across the azimuthal bands. -/

open QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 950000

/-- A uniform off-annulus estimate at every polynomial order on the
joined synthesis. The prescribed band may be rounded or enlarged. -/
theorem stationAngularTail {O : Fin 5 → Disk} {p : ℕ}
    (T : ∀ d, StationAngularCutoff (O d) p) :
    ∃ B ≥ (1:ℝ), ∀ {a v d D δ K : ℝ}, 0 < a → 0 < v → 0 < d → 0 < D →
      2*d^2 < v^2 → B*a^2 < D^2 → 0 ≤ δ → 0 ≤ K →
      ∀ q r : ℕ, ∃ C ≥ (0:ℝ), ∀ {l A u Δ ε : ℝ} {W : ℕ → ℝ} {N : ℕ} {k : Scale N}
        (M : StationAngularMenu T l A u Δ K W ε k),
        l+A ≤ a → u+Δ ≤ a → v ≤ u → (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
        ∀ (S : Finset ℕ), (∀ j : ℕ, d*N ≤ (j:ℝ) → (j:ℝ) ≤ D*N → j ∈ S) →
        ∀ (P : Layout k) (z : P.Ports → Bool → ℝ),
          let f := fun m : ModeIndex => ((m.degree:ℝ)+1)^q *
            (if m.degree ∈ S then 0 else M.menu.modeMass P z m)
          Summable f ∧ (∑' m, f m) ≤ (C/(N:ℝ)^r)^2 * ∑ i, ∑ s, (z i s)^2 := by
  obtain ⟨B,hB,hAnnulus⟩ := stationAngularAnnulus T
  refine ⟨B,hB,?_⟩
  intro a v d D δ K ha hv hd hD hlo hhi hδ hK q r
  obtain ⟨C,hC,h⟩ := hAnnulus ha hv hd hD hlo hhi hδ hK (q+(r+1)+2)
  obtain ⟨H,hH,hDegree⟩ := stationAngularDegreeSum q (r+1)
  refine ⟨Real.sqrt (δ*5*H)*C,by positivity,?_⟩
  intro l A u Δ ε W N k M hl hu hvu hc S hS P z f
  have hN : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr M.grid.scale
  have hN' : 0 < (N:ℝ) := zero_lt_one.trans_le hN
  let w := fun m : ModeIndex => if m.degree ∈ S then 0 else ((m.degree:ℝ)+1)^q
  have hw (m) : 0 ≤ w m := by unfold w; split <;> positivity
  have hColumn (i) :
      Summable (fun m => w m * (M.menu.column i m)^2) ∧
      (∑' m, w m * (M.menu.column i m)^2) ≤ H * (C/(N:ℝ)^(r+1))^2 := by
    let g := fun m : ModeIndex => if m.degree ∈ S then 0 else M.menu.column i m
    have he : (fun m => w m * (M.menu.column i m)^2) =
        fun m => ((m.degree:ℝ)+1)^q * (g m)^2 := by
      funext m
      by_cases hm : m.degree ∈ S <;> simp [w,g,hm]
    rw [he]
    apply hDegree hN hC
    intro m
    by_cases hm : m.degree ∈ S
    · simpa only [g,ite_eq_left hm,abs_zero,mul_zero] using hC
    rw [show g m = M.menu.column i m from ite_eq_right hm]
    apply h M hl hu hvu hc i m
    by_contra! hInside
    exact hm (hS m.degree hInside.1 hInside.2)
  have he : f = fun m => w m * M.menu.modeMass P z m := by
    funext m
    by_cases hm : m.degree ∈ S <;> simp [f,w,hm]
  rw [he]
  obtain ⟨hs,hMass⟩ := M.menu.tail_mass w hw hColumn P z
  refine ⟨hs,hMass.trans (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
  calc
    _ ≤ δ*(N:ℝ)^2*5*(H*(C/(N:ℝ)^(r+1))^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by norm_num)) (by positivity)
    _ = _ := by
      rw [div_pow,div_pow,mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity),pow_succ (N:ℝ) r]
      field_simp

end QG.Scalar.Measurements.Stations
