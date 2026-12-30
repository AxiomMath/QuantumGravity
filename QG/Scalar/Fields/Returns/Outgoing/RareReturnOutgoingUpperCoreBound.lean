import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCoreBand
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCarrierCellDefect

/-! Weighted energy defect of the installed full signed upper generator. -/

noncomputable section

open Set MeasureTheory QG.Spectral

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical LogMass RadialDelay UpperClock
open private upperOnCore from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCoreDefect
open private collisionColumn collisionColumn_graph from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private upperEnergySymbol_borel from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCellEnergy
open private upper_weighted_clip_of_count_commutation from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCoreBand
open private upperCellEnergy_right upperCellEnergy_left
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredEnergyFlow

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {M : UpperMesh} {ϑ : Cutoff} {d : Design c M}

/-- The original negative count controls the core energy defect with the
square-root width gain and a quadratic exponential in physical energy. -/
def RareReturnUpperCellCoreWidthGain (h : FullCollisionCoreBounds p A)
    {V : CellReserve.Data h.fullSignedRealization M ϑ} (U : UpperClock.Data d V) : Prop :=
  ∀ q : ℕ, ∃ K ≥ (0 : ℝ), ∀ i : ℕ,
    let u := M.edge (i+1)
    RareReturnUpperCellCoreEnergyBound h U i
      (radialNegativeWeight (radialNumber h.fullSignedRealization) 0 q)
      (K * Real.sqrt (u - M.edge i) * Real.exp (K * (1+c.mass*u)^2))

private theorem upper_negative_commute {y : Realized c} (S : Sectors y.H)
    (hF : y.F = S.fock c.hbar) (T : Op y.H)
    (hT : ∀ I : Set ℝ, MeasurableSet I → Commute T (y.F.number.P I)) (q : ℕ) :
    Commute T (radialNegativeWeight (radialNumber y) 0 q) := by
  rw [rareReturn_upper_negative_number_eq S hF, closingInverseNumber, ← hF]
  exact bounded_commutes_of_events y.F.number T hT (closingInverseNumberSymbol_borel q)

set_option maxHeartbeats 2200000 in
/-- The ordinary inverse-count norm bounds the actual compressed
upper generator's energy defect. The original cell width multiplies
the quadratic-exponential collision price with power one half. -/
theorem exists_rareReturn_upperCellCoreEnergyBound (h : FullCollisionCoreBounds p A)
    (hr : OrdinaryBandReserve p A)
    {V : CellReserve.Data h.fullSignedRealization M ϑ} (U : UpperClock.Data d V)
    (S : Sectors h.fullSignedRealization.H)
    (hF : h.fullSignedRealization.F = S.fock c.hbar) (q : ℕ) :
    ∃ C > (0 : ℝ), ∀ i,
      let y := h.fullSignedRealization
      let D := c.mass * M.edge (i+1)
      let w := M.edge (i+1) - M.edge i
      RareReturnUpperCellCoreEnergyBound h U i (radialNegativeWeight (radialNumber y) 0 q)
        (C * Real.sqrt w * Real.exp (C * (1+D)^2)) := by
  let y := h.fullSignedRealization
  let g := h.fullSignedRealization_generator
  let W (j : ℕ) := radialNegativeWeight (radialNumber y) 0 j
  have hW (j : ℕ) : W j = closingInverseNumber S c.hbar j :=
    rareReturn_upper_negative_number_eq S hF j
  have hWN (j : ℕ) : W j = y.F.number.bounded (closingInverseNumberSymbol j) := by
    rw [hW, closingInverseNumber, ← hF]
  obtain ⟨A₁, hA₁, B₁, hB₁⟩ := exists_installed_fullCollision_inverse_number h hr q
  obtain ⟨A₂, hA₂, B₂, hB₂⟩ := exists_installed_fullCollision_clipped_number h hr
  obtain ⟨L, hL, hWidth⟩ := rareReturn_outgoing_upper_weighted_cell_width d V U.frame U.total S hF (q+1)
  let T₀ := 1 + ‖U.total.op‖
  let A₀ := max A₁ A₂
  let C := A₀ * (1 + 3*T₀*L)
  have hT₀ : 0 ≤ T₀ := by dsimp [T₀]; positivity
  have hA₀ : 0 < A₀ := hA₁.trans_le (le_max_left _ _)
  have hA₀C : A₀ ≤ C := le_mul_of_one_le_right hA₀.le
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hT₀) hL))
  refine ⟨C, hA₀.trans_le hA₀C, fun i => ?_⟩
  let d₀ := c.mass * M.edge (i+1)
  let δ := M.edge (i+1) - M.edge i
  have hd₀ : 0 ≤ d₀ :=
    mul_nonneg (planck_pos c).le (M.low.le.trans (M.first ▸ M.ordered.monotone (Nat.zero_le _)))
  have hδ : 0 ≤ δ := sub_nonneg.mpr (M.ordered.monotone (Nat.le_succ _))
  obtain ⟨hB₁₀, hB₁le, hK₁⟩ := hB₁ d₀ hd₀
  obtain ⟨hB₂₀, hB₂le, hK₂⟩ := hB₂ d₀ hd₀
  let R₀ := A₀ * Real.exp (A₀ * (1+d₀)^2)
  have hR₀ : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  have hB_le {B A : ℝ} (hA : A ≤ A₀) (hB : B ≤ A * Real.exp (A * (1+d₀)^2)) :
      B ≤ R₀ := hB.trans (mul_le_mul hA
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA (sq_nonneg _)))
        (Real.exp_nonneg _) hA₀.le)
  let Q := cellProjection y M i
  let D := compress d V U.frame i
  let B := cellRadial (M := M) U.total i
  let E := rareReturnUpperCellEnergy y M i
  let hc : CompressionCount d V U.frame := fun j => (U.delay j).2.2.2.2.1
  let Dc := upperOnCore D (fun _ h => compress_collisionCore U.frame hc i h)
  let Bc := upperOnCore B (fun _ h => cellRadial_collisionCore U.total i h)
  let K := collisionColumn g (1 : Op y.H) (fun v hv => by simpa only [one_apply_eq_self] using hv)
  let Jd := E * D - D * E
  let Jb := E * B - B * E
  let Ec := rareReturnUpperCellEnergyCore y M i
  let Jdc := Ec.comp Dc - Dc.comp Ec
  let Jbc := Ec.comp Bc - Bc.comp Ec
  let a := L * Real.sqrt δ
  have ha : 0 ≤ a := mul_nonneg hL (Real.sqrt_nonneg _)
  have hDnorm : ‖D‖ ≤ 1 := upper_compress_norm_le_one d V U.frame i
  have hBnorm : ‖B‖ ≤ ‖U.total.op‖ := upper_cellRadial_norm_le M U.total i
  have hDstar : D.adjoint = D := by
    let L := LI y d i
    let P := protectedSpace V U.frame i
    have hL : star L = L := (IsSelfAdjoint.of_nonneg (U.delay i).2.1).star_eq
    have hP : star P = P := (U.delay i).1.1.star_eq
    have hLP : L * P = 0 := (U.delay i).2.2.2.1
    have hPL : P * L = 0 := by
      have hs := congrArg star hLP
      rwa [star_mul, hL, hP, star_zero] at hs
    change star ((1-L)*(1-P)) = (1-L)*(1-P)
    rw [star_mul, star_sub, star_sub, star_one, hP, hL]
    simp only [sub_mul, mul_sub, one_mul, mul_one, hLP, hPL, sub_zero]
    abel
  have hDcount (I : Set ℝ) (hI : MeasurableSet I) : Commute D (y.F.number.P I) := by
    obtain ⟨hP, hL⟩ := hc i I hI
    exact ((Commute.one_left _).sub_left hL).mul_left ((Commute.one_left _).sub_left hP)
  have hBcount (I : Set ℝ) (hI : MeasurableSet I) : Commute B (y.F.number.P I) :=
    ((energy_number_commute y (cellEvent_measurable c M i) hI).mul_left
      (carrier_number_commute U.total hI)).mul_left
        (energy_number_commute y (cellEvent_measurable c M i) hI)
  have hEcount (I : Set ℝ) (hI : MeasurableSet I) : Commute E (y.F.number.P I) :=
    (bounded_commutes_of_events y.F.energy _ (fun _ h => (energy_number_commute y h hI).symm)
      (upperEnergySymbol_borel c M i)).symm
  have hEcell : Commute E Q := (upperCellEnergy_right i).trans (upperCellEnergy_left i).symm
  have hDcell : Commute D Q := compress_cell_commute U.frame i
  have hBcell : Commute B Q := cellRadial_commutes_with_cell U.total i
  have hJdcell : Commute Jd Q := (hEcell.mul_left hDcell).sub_left (hDcell.mul_left hEcell)
  have hJbcell : Commute Jb Q := (hEcell.mul_left hBcell).sub_left (hBcell.mul_left hEcell)
  have hDwidth (v : y.H.E) : ‖Jd v‖ ≤ a * ‖W (q+1) v‖ :=
    (le_max_left _ _).trans (by simpa only [← hW (q+1)] using hWidth i v)
  have hBwidth (v : y.H.E) : ‖Jb v‖ ≤ a * ‖W (q+1) v‖ :=
    (le_max_right _ _).trans (by simpa only [← hW (q+1)] using hWidth i v)
  have hf (T : Op y.H) (ht : Commute T Q) {v : y.H.E} (hv : Q v = v) :
      Q (T v) = T v := (DFunLike.congr_fun ht.symm.eq v).trans (congrArg T hv)
  have hBand (v : y.H.E) (hv : Q v = v) : boundedEnergy y d₀ v := by
    rw [← hv]
    exact cellProjection_boundedEnergy y M i v
  have hGraph (v : collisionCoreSubmodule y) : Graph y.K.operator (v : y.H.E) (K v) := by
    simpa only [one_apply_eq_self] using
      (collisionColumn_graph g (1 : Op y.H) (fun z hz => by simpa only [one_apply_eq_self] using hz) v)
  have hInv (v : collisionCoreSubmodule y) (hv : Q v = v) :
      ‖W (q+1) (K v)‖ ≤ R₀ * ‖W q v‖ := by
    obtain ⟨N, _, _, hn⟩ := v.property
    exact (hK₁ N v (K v) (hBand v hv) hn (hGraph v)).trans
      (mul_le_mul_of_nonneg_right (hB_le (le_max_left A₁ A₂) hB₁le) (norm_nonneg _))
  have hClip (v : collisionCoreSubmodule y) (hv : Q v = v) {N : ℕ}
      (hn : finiteCount y N v) :
      ‖K v‖ ≤ R₀ * ‖radialClip (radialNumber y) 0 N 1 v‖ :=
    (hK₂ N v (K v) (hBand v hv) hn (hGraph v)).trans
      (mul_le_mul_of_nonneg_right (hB_le (le_max_right A₁ A₂) hB₂le) (norm_nonneg _))
  have hClipD (N : ℕ) (v : y.H.E) :
      ‖radialClip (radialNumber y) 0 N 1 (Jd v)‖ ≤ a * ‖W q v‖ := by
    rw [hWN]
    apply upper_weighted_clip_of_count_commutation _ a ha
    · intro n
      have hI := measurableSet_singleton (n : ℝ)
      exact ((hEcount _ hI).mul_left (hDcount _ hI)).sub_left
        ((hDcount _ hI).mul_left (hEcount _ hI))
    · simpa only [← hWN] using hDwidth
  have hClipB (N : ℕ) (v : y.H.E) :
      ‖radialClip (radialNumber y) 0 N 1 (Jb v)‖ ≤ a * ‖W q v‖ := by
    rw [hWN]
    apply upper_weighted_clip_of_count_commutation _ a ha
    · intro n
      have hI := measurableSet_singleton (n : ℝ)
      exact ((hEcount _ hI).mul_left (hBcount _ hI)).sub_left
        ((hBcount _ hI).mul_left (hEcount _ hI))
    · simpa only [← hWN] using hBwidth
  have hWD (v : y.H.E) : ‖W q (D v)‖ ≤ ‖W q v‖ := by
    rw [show W q (D v) = D (W q v) from
      DFunLike.congr_fun (upper_negative_commute S hF D hDcount q).symm.eq v]
    exact D.le_of_opNorm_le hDnorm _
      |> fun h => h.trans_eq (one_mul _)
  have hWB (j : ℕ) (v : y.H.E) : ‖W j (B v)‖ ≤ ‖U.total.op‖ * ‖W j v‖ := by
    rw [show W j (B v) = B (W j v) from
      DFunLike.congr_fun (upper_negative_commute S hF B hBcount j).symm.eq v]
    exact B.le_of_opNorm_le hBnorm _
  have hCB (N : ℕ) (v : y.H.E) :
      ‖radialClip (radialNumber y) 0 N 1 (B v)‖ ≤
        ‖U.total.op‖ * ‖radialClip (radialNumber y) 0 N 1 v‖ := by
    let T := radialClip (radialNumber y) 0 N 1
    have hBcomm : Commute B T := radialClip_commute (radialNumber y) 0 N 1 B
      (fun I _ => by
        rw [radialNumber_P_eq]
        exact hBcount _ ((Set.to_countable I).image _).measurableSet)
    change ‖T (B v)‖ ≤ _
    rw [show T (B v) = B (T v) from DFunLike.congr_fun hBcomm.symm.eq v]
    exact B.le_of_opNorm_le hBnorm _
  unfold RareReturnUpperCellCoreEnergyBound
  dsimp only
  intro v hv
  have hDv : Q (Dc v) = Dc v := hf D hDcell hv
  have hBDv : Q (Bc (Dc v)) = Bc (Dc v) := hf B hBcell hDv
  have hJdv : Q (Jdc v) = Jdc v := hf Jd hJdcell hv
  have hJbv : Q (Jbc (Dc v)) = Jbc (Dc v) := hf Jb hJbcell hDv
  have hBJdv : Q (Bc (Jdc v)) = Bc (Jdc v) := hf B hBcell hJdv
  let H := a * R₀ * ‖W q v‖
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hL₁ : ‖Jd (B (K (Dc v)))‖ ≤ ‖U.total.op‖ * H := by
    have h₁ := hInv (Dc v) hDv
    have h₂ := hWD v
    have h₃ := hWB (q+1) (K (Dc v))
    have h₄ := hDwidth (B (K (Dc v)))
    change ‖W q (Dc v)‖ ≤ ‖W q v‖ at h₂
    dsimp only [H]
    calc
      _ ≤ a * ‖W (q+1) (B (K (Dc v)))‖ := h₄
      _ ≤ a * (‖U.total.op‖ * (R₀ * ‖W q v‖)) := by gcongr; exact h₃.trans (by gcongr; exact h₁.trans (by gcongr))
      _ = _ := by ring
  have hL₂ : ‖Jd (K (Bc (Dc v)))‖ ≤ ‖U.total.op‖ * H := by
    have h₁ := hInv (Bc (Dc v)) hBDv
    have h₂ := hWD v
    have h₃ := hWB q (Dc v)
    change ‖W q (Dc v)‖ ≤ ‖W q v‖ at h₂
    dsimp only [H]
    calc
      _ ≤ a * ‖W (q+1) (K (Bc (Dc v)))‖ := hDwidth _
      _ ≤ a * (R₀ * (‖U.total.op‖ * ‖W q v‖)) := by
        apply mul_le_mul_of_nonneg_left (h₁.trans ?_) ha
        exact mul_le_mul_of_nonneg_left
          (h₃.trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))) hR₀
      _ = _ := by ring
  have hL₃ : ‖Jb (K (Dc v))‖ ≤ H := by
    have h₁ := hInv (Dc v) hDv
    have h₂ := hWD v
    change ‖W q (Dc v)‖ ≤ ‖W q v‖ at h₂
    exact (hBwidth _).trans ((mul_le_mul_of_nonneg_left
      (h₁.trans (mul_le_mul_of_nonneg_left h₂ hR₀)) ha).trans_eq (mul_assoc _ _ _).symm)
  have hR₁ : ‖B (K (Jdc v))‖ ≤ ‖U.total.op‖ * H := by
    obtain ⟨N, _, _, hn⟩ := (Jdc v).property
    refine (B.le_of_opNorm_le hBnorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (hClip _ hJdv hn).trans ((mul_le_mul_of_nonneg_left (hClipD N v) hR₀).trans_eq
      (by dsimp only [H]; ring))
  have hR₂ : ‖K (Jbc (Dc v))‖ ≤ H := by
    obtain ⟨N, _, _, hn⟩ := (Jbc (Dc v)).property
    have h₂ := hWD v
    change ‖W q (Dc v)‖ ≤ ‖W q v‖ at h₂
    exact (hClip _ hJbv hn).trans ((mul_le_mul_of_nonneg_left
      ((hClipB N (Dc v)).trans (mul_le_mul_of_nonneg_left h₂ ha)) hR₀).trans_eq
        (by dsimp only [H]; ring))
  have hR₃ : ‖K (Bc (Jdc v))‖ ≤ ‖U.total.op‖ * H := by
    obtain ⟨N, _, _, hn⟩ := (Bc (Jdc v)).property
    exact (hClip _ hBJdv hn).trans ((mul_le_mul_of_nonneg_left
      ((hCB N (Jdc v)).trans (mul_le_mul_of_nonneg_left (hClipD N v) (norm_nonneg _))) hR₀).trans_eq
        (by dsimp only [H]; ring))
  have hDefect := rareReturn_upper_cellAction_energy_defect g U.frame hc U.total i v
  dsimp only at hDefect
  rw [show (compress d V U.frame i).adjoint = D from hDstar] at hDefect
  change E (upperCellAction g U.frame hc U.total i v) -
      upperCellAction g U.frame hc U.total i (Ec v) =
    (-(1/4 : ℂ)) •
      (Jd (B (K (Dc v)) + K (Bc (Dc v))) +
        D (Jb (K (Dc v)) + B (K (Jdc v)) + K (Jbc (Dc v)) + K (Bc (Jdc v)))) at hDefect
  change ‖E (upperCellAction g U.frame hc U.total i v) -
      upperCellAction g U.frame hc U.total i (Ec v)‖ ≤ _
  rw [hDefect, norm_smul]
  have hSum : ‖Jd (B (K (Dc v)) + K (Bc (Dc v))) +
      D (Jb (K (Dc v)) + B (K (Jdc v)) + K (Jbc (Dc v)) + K (Bc (Jdc v)))‖ ≤
      (4*‖U.total.op‖ + 2) * H := by
    rw [map_add Jd]
    refine (norm_add_le _ _).trans ?_
    have hDop (w : y.H.E) : ‖D w‖ ≤ ‖w‖ :=
      (D.le_of_opNorm_le hDnorm w).trans_eq (one_mul _)
    have h₁ := (norm_add_le (Jd (B (K (Dc v)))) (Jd (K (Bc (Dc v))))).trans
      (add_le_add hL₁ hL₂)
    have h₂ := (hDop _).trans (norm_add_le
      (Jb (K (Dc v)) + B (K (Jdc v)) + K (Jbc (Dc v))) (K (Bc (Jdc v))))
    have h₃ := norm_add_le (Jb (K (Dc v)) + B (K (Jdc v))) (K (Jbc (Dc v)))
    have h₄ := norm_add_le (Jb (K (Dc v))) (B (K (Jdc v)))
    linarith only [h₁, h₂, h₃, h₄, hL₃, hR₁, hR₂, hR₃]
  rw [norm_neg, norm_div, norm_one, Complex.norm_ofNat]
  calc
    _ ≤ (1/4 : ℝ) * ((4*‖U.total.op‖ + 2) * H) :=
      mul_le_mul_of_nonneg_left hSum (by norm_num)
    _ ≤ T₀ * H := by
      dsimp only [T₀]
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hH
      linarith
    _ = (A₀*(T₀*L)) * Real.sqrt δ * Real.exp (A₀ * (1+d₀)^2) * ‖W q v‖ := by
      dsimp only [H, a, R₀]
      ring
    _ ≤ C * Real.sqrt δ * Real.exp (C * (1+d₀)^2) * ‖W q v‖ := by
      have hCoeff : A₀ * (T₀*L) ≤ C := by
        dsimp only [C]
        apply mul_le_mul_of_nonneg_left _ hA₀.le
        linarith [mul_nonneg hT₀ hL]
      gcongr

end QG.Scalar.Fields
