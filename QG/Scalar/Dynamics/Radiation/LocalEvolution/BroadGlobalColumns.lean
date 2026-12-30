import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadInstalledRestore

/-! A single spatial choice and simultaneous finite columns for the global generator comparison. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_energy)
open Canonical.RadialDelay (legEnergy)

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

open QG.Scalar.Integration.RegisteredNearby (nearTest)
open Einstein
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

theorem broad_cut_converges (c : Constants) {D : ℝ} {z : completedHilbert.E} (hz : ‖z‖ ≤ D)
    {u : ℝ} (hu : 0 < u) :
    ∀ᶠ m in atTop, ‖newtonHitQ m z-z‖ ≤ u*D ∧ ‖newtonHitQ m z‖ ≤ D := by
  have hD := (norm_nonneg z).trans hz
  rcases hD.eq_or_lt with h | h
  · have hZero := norm_le_zero_iff.mp (hz.trans_eq h.symm)
    exact Eventually.of_forall fun m => by simp [hZero,← h]
  have ht : Tendsto (fun m => newtonHitQ m z) atTop (𝓝 z) :=
    spectrum_Iic_tendsto (base c).F.number z
  filter_upwards [ht.eventually (Metric.ball_mem_nhds z (mul_pos hu h))] with m hm
  rw [dist_eq_norm] at hm
  exact ⟨hm.le,((newtonHitQ m).le_opNorm z).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (newtonHitQ_le m)).trans hz)⟩

/-- The energy centre, reference radius, count and sign can all be
chosen after the support approximation. The floor is independent of
the order and the moving laboratory columns. -/
theorem broad_global_columns (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → TrialOnsets W →
      ∀ {F : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z F →
      ∀ (g : Bump) (s : Schedule) (A : ℕ → Set RealFrameAmbient), (∀ j, TotallyBounded (A j)) →
      ∃ floor : ℕ → ℝ, ∀ space : ℕ → ℝ, floor ≤ space →
        let near := nearTest c g space
        (∀ j, NewtonPositionTransfer c j (near j) 1) ∧
        ∀ p > (0:ℝ), ∀ {L b : ℕ → ℝ} {x : ℕ → Amp},
        Tendsto L atTop atTop → Tendsto b atTop (𝓝 0) → BroadEntry c L b x →
        BroadFrequencyLarge W L x →
        ∀ {R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}, BroadInputs (base c) L R D v →
        ∀ᶠ n in atTop,
          let l := L n
          let u : completedHilbert.E := pulseLabFrame (base c) completedSectors l (broadFrameLabel c L x n) (v n)
          let e := l*xNorm 0 (toEnergy c (x n))^2
          ∃ z : completedHilbert.E, ‖u-z‖ ≤ l^(-p)*D n ∧ ‖z‖ ≤ D n ∧
          ∀ᶠ m in atTop, let w := newtonHitQ m z
            finiteCount (base c) m w ∧ ‖w-u‖ ≤ l^(-p)*D n ∧ ‖w‖ ≤ D n ∧
            BroadHighCap (base c) (l^(1/100:ℝ)/l) (l^(1/100:ℝ)*R n/l) w ∧
            ∀ d : ℝ, l^(99/100:ℝ) ≤ d → d ≤ l → |e-d| ≤ d/4000 →
            (∀ j, d/8 ≤ c.mass*r j → c.mass*r j ≤ 8*d → ampLp (x n) ∈ A j) →
            BroadSoftBand c W l d w ∧ BroadGrid c W Ec l d w ∧
            ∀ i : Bool, BroadPlaced Y s near true i l d (l^(-p)*D n) m w := by
  filter_upwards [broad_lab_space c C] with j₀ spatial
  intro W η Z visible Ec δ a Y hδ ha hW F rot g s A hA
  obtain ⟨floor,hFloor⟩ := spatial Z Y hδ ha hW rot g s A hA
  obtain ⟨floor',hFloor'⟩ := broad_near_floor c g
  refine ⟨fun j => max (floor j) (floor' j),?_⟩
  intro space hs near
  refine ⟨hFloor' space (fun j => (le_max_right _ _).trans (hs j)),?_⟩
  intro p hp L b x hL hb hx hLarge R D v hv
  obtain ⟨q,hq,test⟩ := hFloor space (fun j => (le_max_left _ _).trans (hs j)) p hp
  let a' := max p q
  have ha' : 0 < a' := hp.trans_le (le_max_left _ _)
  filter_upwards [test hL hb hx hLarge hv,hL.eventually_ge_atTop 2,
    hv.soft_band hL hb hx hW hLarge Ec (add_pos ha' zero_lt_one)] with n place hl approx
  intro l u e
  obtain ⟨z,hz,hNorm,cap,supp⟩ := approx
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 2).trans hl
  have hl₀ := zero_lt_one.trans_le hl₁
  have hD := (norm_nonneg _).trans hNorm
  have hScale : 2*(l^(-(a'+1))*D n) ≤ l^(-a')*D n := calc
    _ ≤ l*(l^(-(a'+1))*D n) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by rw [← mul_assoc,mul_comm l,← Real.rpow_add_one hl₀.ne',
      show -(a'+1)+1 = -a' by ring]
  have hOrder {b' : ℝ} (h : b' ≤ a') : l^(-a')*D n ≤ l^(-b')*D n :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hl₁ (neg_le_neg h)) hD
  refine ⟨z,hz.trans (le_trans (by linarith only [norm_nonneg (u-z),hz,hScale] :
      l^(-(a'+1))*D n ≤ l^(-a')*D n) (hOrder (le_max_left _ _))),hNorm,?_⟩
  filter_upwards [broad_cut_converges c hNorm
    (Real.rpow_pos_of_pos hl₀ (-(a'+1)))] with m hm
  intro w
  have hClose : ‖w-u‖ ≤ l^(-a')*D n := by
    rw [two_mul] at hScale
    exact (norm_sub_le_norm_sub_add_norm_sub w z u).trans
      ((add_le_add hm.1 ((norm_sub_rev z u).trans_le hz)).trans hScale)
  have hsupp := broad_count_support m z
  have hCount := newtonHitQ_count c m z
  refine ⟨hCount,hClose.trans (hOrder (le_max_left _ _)),hm.2,
    broad_support_cap c hsupp cap,?_⟩
  intro d hd hd' he hMem
  obtain ⟨hSoft,hGrid⟩ := supp d (by linarith only [hd,Real.rpow_nonneg hl₀.le (99/100:ℝ)])
    (by linarith only [hd',hl₀]) he
  exact ⟨hSoft.restrict hsupp,hGrid.restrict hsupp,fun i =>
    place d hd hd' hMem true i 0 (by rw [abs_zero]; exact inv_nonneg.mpr c.quantum.le)
      hCount (hClose.trans (hOrder (le_max_right _ _)))⟩

end QG.Scalar.Dynamics.Radiation
