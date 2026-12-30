import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalDistance
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileSeparation
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitScale

/-! The global distance test on each active shell, after both physical
placements of a selected column at the incident count cutoff. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Bump Windows)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- Fix the distance floor before the menu index and incident scale.
The projected smooth shell output satisfies the position test for
both placements and independently meeting incident and visible dyads. -/
theorem newton_global_active {N : ℕ} (c : Constants) (cube : WickVertexCubeFamily N) :
    ∀ᶠ start : ℕ in atTop, ∀ {W : Windows} {w : SplittingWindows N c},
      Scheduled W start w → 25 ≤ w.d →
      ∀ {U}, NewtonColourWindows cube (ramp c) (profile c) w U →
      ∀ (g : Bump) (s : Schedule) {δ a : ℝ}, 0 < δ → 0 < a →
      ∀ {G : ℕ → ℕ → Set (Op completedHilbert)},
        (∀ m j, (G m j).Finite ∧ ∀ R ∈ G m j,
          NewtonHitSelected (newtonGlobalBand c m j) 15 R) →
        ∃ space₀ : ℕ → ℝ, ∀ space ≥ space₀, ∀ m : ℕ, 1 ≤ m →
          ∀ {b A : ℝ}, 0 < b → 0 < A →
          ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, b*L ≤ d → d ≤ A*L → ∀ j j',
            (d/8 ≤ c.mass*r j ∧ c.mass*r j ≤ 8*d) →
            (d/8 ≤ c.mass*r j' ∧ c.mass*r j' ≤ 8*d) →
            ∀ R ∈ G m j, ∀ (a' : Bool) (u : completedHilbert.E), ‖u‖ ≤ L →
              ∀ z i, newtonProfileRegion w z L i →
                let n := ⌈L^4⌉₊
                let v := newtonHitPlacement c s j a' d (R (newtonHitQ n u))
                let S := newtonGlobalSmooth c δ a (r j') (r (w.d+i)) (w.J i)
                let T := w.datedShell completedSectors (U (2*d)) i
                let P : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 10)
                let y := P (S (T (S v)))
                ‖nearTest c g space j y - y‖ ≤ (L^8)⁻¹ * L := by
  filter_upwards [newton_profile_region_hidden c cube] with start hidden
  intro W w hw hdwin U hU g s δ a hδ ha G hG
  obtain ⟨K, hK, hCompress, separated⟩ := hidden hw hdwin hU
  obtain ⟨space₀, distance⟩ := newton_global_distance g s hδ ha hK hCompress hG
  refine ⟨space₀, ?_⟩
  intro space hSpace m hm b A hb hA
  obtain ⟨jmin, test⟩ := eventually_atTop.mp (distance space hSpace)
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  let B := b / (8*c.mass)
  let C := 8*A/c.mass
  let κ := ((m : ℝ)*C)⁻¹
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hmReal : 0 < (m : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hm)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  filter_upwards [newton_hit_scale c hb hA (max m jmin), separated κ hκ,
    eventually_ge_atTop (1 / B^2), eventually_gt_atTop (0 : ℝ)]
    with L scale act hLarge hL
  intro d hdLo hdHi j j' hMeet hMeet' R hR a' u hu z i hi n v S T P y
  obtain ⟨hj, hLo, hHi, _, hCount, hInverse⟩ := scale hdLo hdHi j hMeet
  have hd : 0 < d := (mul_pos hb hL).trans_le hdLo
  have hr : 0 < r j := by unfold r; positivity
  have hVisible : r j' ≤ 64*r j := by
    apply (mul_le_mul_iff_left₀ hMass).mp
    linarith only [hMeet.1, hMeet'.2]
  have hSquare : L ≤ (r j)^2 := calc
    _ ≤ L * (L * B^2) := le_mul_of_one_le_right hL.le ((div_le_iff₀ (pow_pos hB 2)).mp hLarge)
    _ = (B*L)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hB.le hL.le) hLo 2
  have hShell : r (w.d+i) ≤ (r j)^64 := hi.2.2.trans
    ((pow_le_pow_left₀ hL.le hSquare 32).trans_eq (by ring))
  have hThreshold : κ/L ≤ ((m : ℝ)*r j)⁻¹ := calc
    _ = ((m : ℝ)*(C*L))⁻¹ := by dsimp [κ]; field_simp
    _ ≤ _ := inv_anti₀ (mul_pos hmReal hr) (mul_le_mul_of_nonneg_left hHi hmReal.le)
  have hFreq : Measurable (frequency c) := (continuous_const.mul continuous_norm).measurable
  have hV : MeasurableSet {p : Space3 | frequency c p < ((m : ℝ)*r j)⁻¹} :=
    measurableSet_lt hFreq measurable_const
  let O : Op completedHilbert := (1 - nearTest c g space j) *
    (P * (S * (T * (S * (newtonHitPlacement c s j a' d * (R * newtonHitQ n))))))
  have hOp : ‖O‖ ≤ ((r j)^10)⁻¹ := test j ((le_max_right _ _).trans hj)
    m ((le_max_left _ _).trans hj) n hCount R hR j' hVisible i hShell hV
    (act z i hi _ hThreshold hV n) a' d hd
  have hEval : O u = y - nearTest c g space j y := rfl
  rw [norm_sub_rev, ← hEval]
  exact (O.le_of_opNorm_le hOp u).trans (mul_le_mul hInverse hu (norm_nonneg _) (by positivity))

end QG.Scalar.Fields
