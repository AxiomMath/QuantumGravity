import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBand
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftGuardFlight

/-! The raw physical energy insertion on the large displaced range. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral
open private softLabel_maximum from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSmooth
open private softBand_cap_power from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBand

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

private theorem softEnergy_transfer (U : Unitary x.H x.H)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy U univ 1 1) :
    ∃ C ≥ (0 : ℝ), ∀ {z a u e : x.H.E} {P Q D : ℝ},
      Graph x.F.energy.operator a u →
      Graph x.F.energy.operator (U a) (U u + e) →
      x.F.energy.graphBound 2 z P → x.F.energy.graphBound 2 a Q →
      ‖z-a‖ ≤ D →
      ∃ v k, Graph x.F.energy.operator z v ∧ Graph x.F.energy.operator (U z) (U v + k) ∧
        ‖k‖ ≤ ‖e‖ + C * Real.sqrt (D * (P+Q)) := by
  obtain ⟨K, hK, hOrder⟩ := hOrder
  refine ⟨K+1, by positivity, ?_⟩
  intro z a u e P Q D ha hUa hz ha₂ hzDist
  let E := x.F.energy
  let r := z-a
  obtain ⟨w, hw, hwN⟩ := hz
  obtain ⟨b, hb, hbN⟩ := ha₂
  have hRemainder : Graph (E.power 2) r (w-b) := graphSub hw hb
  have hNorm : ‖w-b‖ ≤ P+Q := (norm_sub_le _ _).trans (add_le_add hwN hbN)
  obtain ⟨s, hs, hsN⟩ := powerMidpoint (freeOrbit x.F c.quantum).positive
    (by norm_num : (0 : ℝ) ≤ 2) ((powerZero E r r).mpr rfl) hRemainder
  rw [show (0 + 2 : ℝ)/2 = 1 by norm_num] at hs
  have hRoot : ‖s‖ ≤ Real.sqrt (D*(P+Q)) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (mul_nonneg ((norm_nonneg _).trans hzDist) ((norm_nonneg _).trans hNorm))]
    exact hsN.trans (mul_le_mul hzDist hNorm (norm_nonneg _) ((norm_nonneg _).trans hzDist))
  obtain ⟨t, ht, htN⟩ := hOrder r (mem_univ _) s hs
  have hr : Graph E.operator r (s-r) :=
    (powerOne E _ _).mp (by rwa [sub_add_cancel])
  have hUr : Graph E.operator (U r) (t-U r) :=
    (powerOne E _ _).mp (by rwa [sub_add_cancel])
  have hSum : a+r = z := by dsimp only [r]; abel
  have hzRaw := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp ha) (graphMem.mp hr))
  rw [hSum] at hzRaw
  have hUz := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp hUa) (graphMem.mp hUr))
  rw [← map_add U a r, hSum] at hUz
  have hValue : U u + e + (t-U r) = U (u+(s-r)) + (e + (t-U s)) := by
    simp only [map_add, map_sub]
    abel
  rw [hValue] at hUz
  refine ⟨_, _, hzRaw, hUz, (norm_add_le _ _).trans ?_⟩
  apply add_le_add_right
  rw [add_mul, one_mul]
  exact (norm_sub_le _ _).trans (by
    rw [U.norm_map]
    exact add_le_add (htN.trans (mul_le_mul_of_nonneg_left hRoot hK)) hRoot)

private theorem softEnergy_capped_raw {D : ℝ} (hD : 0 < D)
    {v : x.H.E} (hv : boundedEnergy x D v) : ∃ w, Graph x.F.energy.operator v w := by
  have he : 32*(D/32) = D := by ring
  refine ⟨coarseFreeEnergy x (D/32) v, ?_⟩
  simpa only [he, show x.F.energy.P (Iic D) v = v from hv] using
    coarseFreeEnergy_graph x (b := D/32) (div_pos hD (by norm_num)) v

/-- The raw energy commutator is rapid on the large displaced range of the smooth clock. -/
theorem softEnergy_radial_smooth (R : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hLower : ∀ m : ℕ, AppliedLowerGain R S (1/2) 0 m)
    (hUpper : RareReturnUpperInsertionGain R S)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1) :
    ∃ ε > (0 : ℝ), ∀ (M : ℕ → ℝ), (∀ m, 0 ≤ M m) →
      ∀ {η : ℝ}, 0 < η → ∀ j : ℕ, ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {y : Amp}, SmoothEnergy y → (∀ m, xNorm m y ≤ M m) → Amplitude (toAmp c y) →
      xNorm 1 y ^ 2 * (1+(R.d.windows.stage (L^5) : ℝ)) ≤ ε →
      let d := 1 + L^2 * normAmp y^2
      L^η < d → ∀ {v : x.H.E}, boundedEnergy x (min (d*L^(-η)) (L^(91/100 : ℝ))) v →
      let z := S.scaling L (S.displacement (L • toAmp c y) v)
      ∃ u e, Graph x.F.energy.operator z u ∧
        Graph x.F.energy.operator (f.radial z) (f.radial u + e) ∧
        ‖e‖ ≤ K * L^(-(j : ℝ)) * ‖v‖ := by
  obtain ⟨δ, hδ, hGuard⟩ := softGuard_radial_energy R S hF hLower hUpper
  obtain ⟨C, hC, hTransfer⟩ := softEnergy_transfer f.radial hOrder
  have hLen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  refine ⟨δ*c.hbar/(2*c.length^2), by positivity [c.quantum], ?_⟩
  intro M hM η hη j
  let q := 2*j+6
  obtain ⟨m, hm⟩ := exists_nat_ge ((j : ℝ)/(η/4))
  have hm' : (j : ℝ) ≤ (η/4)*(m : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ (show 0 < η/4 by positivity)).mp hm
  obtain ⟨K₀, hK₀, hRaw⟩ := hGuard m
  obtain ⟨A, _, hA, hLabel⟩ := softLabel_effectiveSize c M hM
  obtain ⟨K₁, hK₁, hPower⟩ := soft_scaled_power S hF 2 (show (0 : ℝ) < 1 by norm_num)
    (A := fun L => |A 4 L|) (by simpa only [subpower, abs_abs] using hA 4)
  let B := (1+c.mass)^2
  refine ⟨K₀+C*Real.sqrt (3*(K₁+B)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), softLabel_maximum M, hRaw, hPower,
    softLeg_scaledExclusion S hF hη A hA q,
    softGuard_stageProjection S hF R.d.windows hδ A hA q,
    soft_scaled_high_tail S hF A hA q] with L hL hMax hRaw hPower hLeg hSquare hTail
  intro y hy hY ha hSmall d hd v hv z
  let g := L • toAmp c y
  have hL₀ := zero_lt_one.trans_le hL
  have hL9 : L^(91/100 : ℝ) ≤ L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (91/100:ℝ) ≤ 1)
  have hL3 : L ≤ L^(3:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1:ℝ) ≤ 3)
  have hv₉ := boundedEnergy_mono (min_le_right ..) hv
  obtain ⟨hdPair,hWeight,hSq⟩ := hLabel L hL y hy hY ha
  have hdPair' : 1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re = d := hdPair
  have hg : Amplitude g := line_valid ha L
  have hdTop : d ≤ L^(3:ℝ) := hMax hY
  have hw (m : ℕ) : Amplitude (weightAmp (softConcentrationWeight c m) g) ∧
      normAmp (weightAmp (softConcentrationWeight c m) g) ≤ Real.sqrt d * A m L := by
    rw [← hdPair']
    exact ⟨(hWeight m).2.1, (hWeight m).2.2.2⟩
  have hCapSquare : responseCoherentSquareCenter (toAmp c y) ≤
      (δ/(1+(R.d.windows.stage (L^5) : ℝ)))/c.length^2/2 := by
    apply hSq.trans
    rw [div_le_iff₀ c.quantum]
    apply (mul_le_mul_iff_left₀ (show 0 < 1+(R.d.windows.stage (L^5) : ℝ) by positivity)).mp
    exact hSmall.trans_eq (by field_simp)
  have hScale : x.F.scaling L = S.scaling L := by rw [hF]; rfl
  rw [← hdPair'] at hd hdTop hw hv
  obtain ⟨h, hh, _, w, hwDist, hwNorm, _, hwFloor, hwLeg⟩ := hLeg hg hd hdTop hw hv
  have hTail' := hTail hg hdTop hw hv₉
  rw [hScale] at hwDist hTail'
  let J := (δ/(1+(R.d.windows.stage (L^5) : ℝ)))/c.length^2
  let Q := (responseSquareObservable.spectral S).P (Iio J)
  let a := x.F.energy.P (Iic (c.mass*L^3)) (Q w)
  obtain ⟨_, haCap, haFloor, _, haSquare, haLeg, haNorm, haDist⟩ :=
    hSquare ha hCapSquare (fun m => ⟨(hWeight m).1,(hWeight m).2.2.1⟩)
      hv₉ hwDist hwNorm hwFloor hwLeg
  have haCap' : boundedEnergy x (c.mass*L^3) a := haCap
  have hMass := planck_pos c
  obtain ⟨aE, haE⟩ := softEnergy_capped_raw (by positivity : 0 < c.mass*L^3) haCap'
  obtain ⟨e, he, heN⟩ := hRaw haCap' haSquare haE
  have hNear : ‖z-a‖ ≤ 3 * L^(-(q : ℝ)) * ‖v‖ :=
    haDist.trans ((add_le_add le_rfl hTail').trans_eq (by ring))
  have hGain : ‖e‖ ≤ K₀ * L^(-(j : ℝ)) * ‖v‖ := by
    have hInv := softCount_inverseNumber S hF hL₀ hh m haLeg haFloor
    rw [mul_assoc]
    apply heN.trans
    apply mul_le_mul_of_nonneg_left _ hK₀
    apply hInv.trans
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) haNorm
      (norm_nonneg _) (by positivity)
  have haPow : x.F.energy.graphBound 2 a (B*L^6*‖v‖) := by
    have hCeil : 1+c.mass*L^3 ≤ (1+c.mass)*L^3 := by
      rw [add_mul, one_mul]
      exact add_le_add_left (one_le_pow₀ hL) _
    obtain ⟨b,hb,hbN⟩ := softBand_cap_power (by positivity) hCeil 2 haCap'
    refine ⟨b,hb,hbN.trans ?_⟩
    exact (mul_le_mul_of_nonneg_right haNorm (by positivity)).trans_eq
      (by dsimp only [B]; ring)
  have hzPow : x.F.energy.graphBound 2 z (K₁*L^6*‖v‖) := by
    have hW : normAmp (weightAmp (softConcentrationWeight c 4) g) ≤
        Real.sqrt (L^(3:ℝ)) * |A 4 L| := by
      exact (hw 4).2.trans
        ((mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdTop) (abs_nonneg _)))
    have hz := hPower hL3 hg hdTop (hw 4).1 hW (boundedEnergy_mono hL9 hv₉)
    rw [hScale, Real.rpow_one, div_mul_cancel₀ _ hL₀.ne'] at hz
    have hPow : (L^(3:ℝ))^2 = L^6 := by
      rw [← Real.rpow_natCast (L^(3:ℝ)) 2, ← Real.rpow_mul hL₀.le,
        ← Real.rpow_natCast L 6]
      norm_num
    rwa [hPow] at hz
  obtain ⟨u, r, hu, hr, hrN⟩ := hTransfer haE he hzPow haPow hNear
  refine ⟨u,r,hu,hr,hrN.trans ?_⟩
  have hRoot : Real.sqrt ((3*L^(-(q : ℝ))*‖v‖) * (K₁*L^6*‖v‖ + B*L^6*‖v‖)) =
      Real.sqrt (3*(K₁+B)) * L^(-(j : ℝ)) * ‖v‖ := by
    have hCancel : L^(-(q : ℝ)) * L^6 = (L^(-(j : ℝ)))^2 := by
      rw [← Real.rpow_natCast L 6, ← Real.rpow_add hL₀,
        ← Real.rpow_natCast (L^(-(j : ℝ))) 2, ← Real.rpow_mul hL₀.le]
      congr 1
      dsimp only [q]
      push_cast
      ring
    calc
      _ = Real.sqrt (3*(K₁+B) * (L^(-(q : ℝ))*L^6) * ‖v‖^2) := by congr 1; ring
      _ = _ := by rw [hCancel, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)]
  rw [hRoot]
  exact (add_le_add_left hGain _).trans_eq (by ring)

end QG.Scalar.Dynamics.Radiation
