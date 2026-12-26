-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyaSums.Defs.Basic
public import PolyaSums.Proofs.ElemCalculus
public import PolyaSums.Proofs.BesselBall
public import PolyaSums.Proofs.NeumannAndTail
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sections 5.3 & 5.4: Lemma 5.6 and Theorem 1.5 (Neumann Min-Max Sums)

Proves:
- **Theorem 1.5, eq. (1.7)**: second-term Neumann sum bound for all `n ≥ 1`
- **Lemma 5.6**: smaller Fermi ball trial operator `|p|² < (1 - u) Λ` giving gain `h_u(ν)`
- **Theorem 1.5, eq. (1.8)**: explicit Pólya sum bound `∑_{k=1}^n μ_k ≤ ∑_{k=0}^{n-1} P_k`
  for all `n ≥ n_d` (`n_2 = 50`, `n_d = 5d` for `d ≥ 3`), Steps 1–4.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PolyaSums

/-- Gain function `h_u(ν)` from eq. (5.7). -/
def neumannGain {d : ℕ} (O : Set (Euc d)) (u ν : ℝ) : ℝ :=
  ν * ((unitBallVol (d - 1) / unitBallVol d) * (4 * (d : ℝ) / ((d : ℝ) + 1)) *
        ((1 - u) ^ ((d : ℝ) / 2) * Real.sqrt (2 * u)) /
        Real.sqrt ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O ν +
          ((d : ℝ) + 1) ^ 2 / (1 - u)) -
      ((d : ℝ) / 4) * u ^ 2)

private lemma sum_le_sub_of_ennreal_duality {S M R : ℝ} {T : ℝ≥0∞}
    (hM : 0 ≤ M) (hdual : ENNReal.ofReal S + T = ENNReal.ofReal M) (hT : ENNReal.ofReal R ≤ T) :
    S ≤ M - R := by
  have h1 : ENNReal.ofReal (S + R) ≤ ENNReal.ofReal M :=
    ENNReal.ofReal_add_le.trans ((add_le_add le_rfl hT).trans hdual.le)
  have h2 : S + R ≤ M := (ENNReal.ofReal_le_ofReal_iff hM).mp h1
  linarith

/-! ### Helper lemmas for `thm_1_5_part1_proof` -/

private lemma polyaNum_pos {d : ℕ} (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    {s : ℝ} (hs : 0 < s) : 0 < polyaNum O s := by
  unfold polyaNum
  have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
  have hden : 0 < unitBallVol d * vol O := mul_pos (unitBallVol_pos d) (vol_pos hO)
  have hdiv : 0 < s / (unitBallVol d * vol O) := div_pos hs hden
  exact mul_pos hpi (Real.rpow_pos_of_pos hdiv _)

private lemma polyaNum_rpow_half_d {d : ℕ} (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    {s : ℝ} (hs : 0 < s) :
    (polyaNum O s) ^ ((d : ℝ) / 2) =
      (2 * Real.pi) ^ d * s / (unitBallVol d * vol O) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : 0 < unitBallVol d * vol O := mul_pos (unitBallVol_pos d) (vol_pos hO)
  have hdiv : 0 < s / (unitBallVol d * vol O) := div_pos hs hden
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold polyaNum
  have h4pi : (4 * Real.pi ^ 2 : ℝ) = (2 * Real.pi) ^ (2 : ℝ) := by
    rw [Real.rpow_two]; ring
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hdiv.le _)]
  rw [← Real.rpow_mul hdiv.le]
  have hexp : (2 / (d : ℝ)) * ((d : ℝ) / 2) = 1 := by field_simp
  rw [hexp, Real.rpow_one]
  have h4pi_pow : (4 * Real.pi ^ 2) ^ ((d : ℝ) / 2) = (2 * Real.pi) ^ d := by
    rw [h4pi, ← Real.rpow_mul h2pi.le]
    have h2 : (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) := by ring
    rw [h2, Real.rpow_natCast]
  rw [h4pi_pow, mul_div_assoc]

private lemma n_mul_polyaNum_eq {d : ℕ} (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    {s : ℝ} (hs : 0 < s) :
    s * polyaNum O s =
      (4 * Real.pi ^ 2 * (unitBallVol d) ^ (-(2 : ℝ) / (d : ℝ))) *
        (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * s ^ (1 + 2 / (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hub : 0 < unitBallVol d := unitBallVol_pos d
  have hvo : 0 < vol O := vol_pos hO
  unfold polyaNum
  rw [div_eq_mul_inv, mul_inv, Real.mul_rpow hs.le (mul_nonneg (inv_nonneg.mpr hub.le) (inv_nonneg.mpr hvo.le))]
  rw [Real.mul_rpow (inv_nonneg.mpr hub.le) (inv_nonneg.mpr hvo.le)]
  rw [Real.inv_rpow hub.le, Real.inv_rpow hvo.le]
  rw [← Real.rpow_neg hub.le, ← Real.rpow_neg hvo.le]
  have hneg : -(2 / (d : ℝ)) = -(2 : ℝ) / (d : ℝ) := by ring
  rw [hneg]
  rw [Real.rpow_add hs, Real.rpow_one]
  ring

private lemma legendre_young_ineq {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    t - (2 / ((d : ℝ) + 2)) * t ^ (1 + (d : ℝ) / 2) ≤ (d : ℝ) / ((d : ℝ) + 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.zero_rpow (by positivity)]
    ring_nf
    positivity
  · have hw1 : (0 : ℝ) ≤ 2 / ((d : ℝ) + 2) := by positivity
    have hw2 : (0 : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 2) := by positivity
    have hw12 : 2 / ((d : ℝ) + 2) + (d : ℝ) / ((d : ℝ) + 2) = 1 := by
      field_simp; ring
    have ha : (0 : ℝ) ≤ t ^ (1 + (d : ℝ) / 2) := Real.rpow_nonneg ht_pos.le _
    have hb : (0 : ℝ) ≤ (1 : ℝ) := zero_le_one
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha hb hw12
    rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul ht_pos.le] at hamgm
    have hexp : (1 + (d : ℝ) / 2) * (2 / ((d : ℝ) + 2)) = 1 := by
      field_simp; ring
    rw [hexp, Real.rpow_one] at hamgm
    linarith

private lemma half_gap_pos (d : ℕ) (hd : 2 ≤ d) :
    0 < (d : ℝ) / ((d : ℝ) + 2) - ((1 : ℝ) / 2 - (2 / ((d : ℝ) + 2)) * ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2)) := by
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have h1 : (1 : ℝ) / 2 ≤ (d : ℝ) / ((d : ℝ) + 2) := by
    rw [div_le_div_iff₀ (by norm_num) hd2_pos]
    linarith
  have h2 : (0 : ℝ) < (2 / ((d : ℝ) + 2)) * ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) := by
    apply mul_pos (by positivity)
    exact Real.rpow_pos_of_pos (by norm_num) _
  linarith

private lemma legendre_le_half {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    t - (2 / ((d : ℝ) + 2)) * t ^ (1 + (d : ℝ) / 2) ≤
      (1 : ℝ) / 2 - (2 / ((d : ℝ) + 2)) * ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) := by
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  set s : ℝ := (1 : ℝ) / 2
  set u : ℝ := t / s
  have hs_pos : 0 < s := by norm_num
  have hu0 : 0 ≤ u := div_nonneg ht0 hs_pos.le
  have hu1 : u ≤ 1 := (div_le_one hs_pos).mpr ht
  have hw1 : (0 : ℝ) ≤ 2 / ((d : ℝ) + 2) := by positivity
  have hw2 : (0 : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 2) := by positivity
  have hw12 : 2 / ((d : ℝ) + 2) + (d : ℝ) / ((d : ℝ) + 2) = 1 := by field_simp; ring
  have hamgm : u ≤ (2 / ((d : ℝ) + 2)) * u ^ (1 + (d : ℝ) / 2) + (d : ℝ) / ((d : ℝ) + 2) := by
    rcases eq_or_lt_of_le hu0 with h_eq | hu_pos
    · rw [← h_eq, Real.zero_rpow (by positivity)]
      positivity
    · have h := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
        (Real.rpow_nonneg hu0 (1 + (d : ℝ) / 2)) zero_le_one hw12
      rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul hu0] at h
      have hexp : (1 + (d : ℝ) / 2) * (2 / ((d : ℝ) + 2)) = 1 := by field_simp; ring
      rw [hexp, Real.rpow_one] at h
      exact h
  have h1 : (2 / ((d : ℝ) + 2)) * (1 - u ^ (1 + (d : ℝ) / 2)) ≤ 1 - u := by
    have : 1 - (d : ℝ) / ((d : ℝ) + 2) = 2 / ((d : ℝ) + 2) := by field_simp; ring
    linarith
  have hs_rpow_le : s ^ ((d : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one hs_pos.le (by norm_num) (by positivity)
  have ht_eq : t = s * u := by
    simp only [u, s]
    ring
  have ht_rpow : t ^ (1 + (d : ℝ) / 2) = s ^ (1 + (d : ℝ) / 2) * u ^ (1 + (d : ℝ) / 2) := by
    rw [ht_eq, Real.mul_rpow hs_pos.le hu0]
  have hs_split : s ^ (1 + (d : ℝ) / 2) = s * s ^ ((d : ℝ) / 2) := by
    rw [Real.rpow_add hs_pos, Real.rpow_one]
  have hdiff :
      (2 / ((d : ℝ) + 2)) * (s ^ (1 + (d : ℝ) / 2) - t ^ (1 + (d : ℝ) / 2)) ≤ s - t := by
    calc (2 / ((d : ℝ) + 2)) * (s ^ (1 + (d : ℝ) / 2) - t ^ (1 + (d : ℝ) / 2))
        = s ^ (1 + (d : ℝ) / 2) * ((2 / ((d : ℝ) + 2)) * (1 - u ^ (1 + (d : ℝ) / 2))) := by
          rw [ht_rpow]; ring
      _ ≤ s ^ (1 + (d : ℝ) / 2) * (1 - u) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hs_pos.le _)
      _ = s ^ ((d : ℝ) / 2) * (s * (1 - u)) := by rw [hs_split]; ring
      _ ≤ 1 * (s * (1 - u)) :=
          mul_le_mul_of_nonneg_right hs_rpow_le (mul_nonneg hs_pos.le (sub_nonneg.mpr hu1))
      _ = s - t := by rw [ht_eq]; ring
  linarith

/-- **Theorem 1.5, eq. (1.7)** for all `n ≥ 1`. -/
theorem thm_1_5_part1_proof
    (d : ℕ) (hd : 2 ≤ d)
    (P : DeGiorgiPerimeterData d hd) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ (O : Set (Euc d)), IsFiniteVolOpen O →
        ∀ (N : NeumannRieszData d O) (n : ℕ), 1 ≤ n →
          (∑ k ∈ Finset.range n, N.mu k) ≤
            ((d : ℝ) / ((d : ℝ) + 2)) * (n : ℝ) * polyaNum O (n : ℝ) -
              c_d * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ)) := by
  obtain ⟨c_tail, hc_tail_pos, hc_tail⟩ := thm_1_2_neumann_proof d hd 1 le_rfl P
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hub_pos : 0 < unitBallVol d := unitBallVol_pos d
  let K_polya : ℝ := 4 * Real.pi ^ 2 * (unitBallVol d) ^ (-(2 : ℝ) / (d : ℝ))
  have hK_pos : 0 < K_polya := by
    apply mul_pos (by positivity) (Real.rpow_pos_of_pos hub_pos _)
  let gap_half : ℝ :=
    (d : ℝ) / ((d : ℝ) + 2) - ((1 : ℝ) / 2 - (2 / ((d : ℝ) + 2)) * ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2))
  have hgap_pos : 0 < gap_half := half_gap_pos d hd
  let c_zero : ℝ := ((d : ℝ) / ((d : ℝ) + 2)) * K_polya
  let c_A : ℝ := gap_half * K_polya
  let c_2 : ℝ := (2 * Real.pi) ^ d / (unitBallVol d * (2 : ℝ) ^ ((d : ℝ) / 2))
  have hc2_pos : 0 < c_2 := by
    apply div_pos (by positivity)
    exact mul_pos hub_pos (Real.rpow_pos_of_pos (by norm_num) _)
  let c_B : ℝ := c_tail * min (c_2 ^ (1 + 2 / (d : ℝ))) (c_2 ^ (1 + 1 / (d : ℝ)))
  have hc_zero_pos : 0 < c_zero := by positivity
  have hc_A_pos : 0 < c_A := mul_pos hgap_pos hK_pos
  have hc_B_pos : 0 < c_B := by
    apply mul_pos hc_tail_pos
    exact lt_min (Real.rpow_pos_of_pos hc2_pos _) (Real.rpow_pos_of_pos hc2_pos _)
  refine ⟨min (min c_zero c_A) c_B, lt_min (lt_min hc_zero_pos hc_A_pos) hc_B_pos, ?_⟩
  intro O hO N n hn
  set c_d := min (min c_zero c_A) c_B
  have hcd_le_zero : c_d ≤ c_zero := le_trans (min_le_left _ _) (min_le_left _ _)
  have hcd_le_A : c_d ≤ c_A := le_trans (min_le_left _ _) (min_le_right _ _)
  have hcd_le_B : c_d ≤ c_B := min_le_right _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hvo_pos : 0 < vol O := vol_pos hO
  have hPn_pos : 0 < polyaNum O (n : ℝ) := polyaNum_pos hd hO hn_pos
  have hnPn_eq : (n : ℝ) * polyaNum O (n : ℝ) =
      K_polya * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 + 2 / (d : ℝ)) :=
    n_mul_polyaNum_eq hd hO hn_pos
  have hn_rpow_le : (n : ℝ) ^ (1 + 1 / (d : ℝ)) ≤ (n : ℝ) ^ (1 + 2 / (d : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hn_ge1
    have : 1 / (d : ℝ) ≤ 2 / (d : ℝ) := div_le_div_of_nonneg_right (by norm_num) hd_pos.le
    linarith
  have hnPn_ge :
      K_polya * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ)) ≤
        (n : ℝ) * polyaNum O (n : ℝ) := by
    rw [hnPn_eq]
    apply mul_le_mul_of_nonneg_left hn_rpow_le
    exact mul_nonneg hK_pos.le (Real.rpow_nonneg hvo_pos.le _)
  rcases eq_or_lt_of_le (N.mu_nonneg (n - 1)) with hmu0 | hmu_pos
  · have hsum0 : (∑ k ∈ Finset.range n, N.mu k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      have hk_le : k ≤ n - 1 := by omega
      have h1 : N.mu k ≤ N.mu (n - 1) := N.mu_mono hk_le
      have h2 : 0 ≤ N.mu k := N.mu_nonneg k
      linarith
    rw [hsum0]
    have h1 : c_d * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ)) ≤
        c_zero * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ)) := by
      apply mul_le_mul_of_nonneg_right
      · apply mul_le_mul_of_nonneg_right hcd_le_zero (Real.rpow_nonneg hvo_pos.le _)
      · exact Real.rpow_nonneg hn_pos.le _
    have h2 : c_zero * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ)) ≤
        ((d : ℝ) / ((d : ℝ) + 2)) * ((n : ℝ) * polyaNum O (n : ℝ)) := by
      calc c_zero * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ))
          = ((d : ℝ) / ((d : ℝ) + 2)) *
              (K_polya * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ))) := by
            simp only [c_zero]; ring
        _ ≤ ((d : ℝ) / ((d : ℝ) + 2)) * ((n : ℝ) * polyaNum O (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hnPn_ge (by positivity)
    linarith
  · set Λ : ℝ := N.mu (n - 1)
    have hdual : ENNReal.ofReal (∑ k ∈ Finset.range n, N.mu k) + N.rieszTrace 1 Λ =
        ENNReal.ofReal ((n : ℝ) * Λ) :=
      N.minmax_duality n hn hmu_pos
    have htrace := hc_tail O hO N Λ hmu_pos
    have hsum_le_trace :
        (∑ k ∈ Finset.range n, N.mu k) ≤
          (n : ℝ) * Λ -
            (L_const 1 d * vol O * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) +
              c_tail * min (vol O * Λ ^ ((1 : ℝ) + (d : ℝ) / 2))
                ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * Λ ^ ((1 : ℝ) + ((d : ℝ) - 1) / 2))) :=
      sum_le_sub_of_ennreal_duality (mul_nonneg hn_pos.le hmu_pos.le) hdual htrace
    set Pn : ℝ := polyaNum O (n : ℝ)
    set t : ℝ := Λ / Pn
    have ht_pos : 0 < t := div_pos hmu_pos hPn_pos
    have hΛ_eq : Λ = Pn * t := by simp [t]; field_simp
    have hweyl_Pn : L_const 1 d * vol O * Pn ^ (1 + (d : ℝ) / 2) =
        (2 * (n : ℝ) / ((d : ℝ) + 2)) * Pn :=
      L_const_one_mul_vol_mul_polyaNum_rpow hd hO hn_pos
    have hF_eq :
        (n : ℝ) * Λ - L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) =
          (n : ℝ) * Pn * (t - (2 / ((d : ℝ) + 2)) * t ^ (1 + (d : ℝ) / 2)) := by
      rw [hΛ_eq, Real.mul_rpow hPn_pos.le ht_pos.le]
      calc (n : ℝ) * (Pn * t) - L_const 1 d * vol O * (Pn ^ (1 + (d : ℝ) / 2) * t ^ (1 + (d : ℝ) / 2))
          = (n : ℝ) * Pn * t - (L_const 1 d * vol O * Pn ^ (1 + (d : ℝ) / 2)) * t ^ (1 + (d : ℝ) / 2) := by
            ring
        _ = (n : ℝ) * Pn * t - ((2 * (n : ℝ) / ((d : ℝ) + 2)) * Pn) * t ^ (1 + (d : ℝ) / 2) := by
            rw [hweyl_Pn]
        _ = (n : ℝ) * Pn * (t - (2 / ((d : ℝ) + 2)) * t ^ (1 + (d : ℝ) / 2)) := by
            ring
    set X : ℝ :=
      c_tail * min (vol O * Λ ^ ((1 : ℝ) + (d : ℝ) / 2))
        ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * Λ ^ ((1 : ℝ) + ((d : ℝ) - 1) / 2))
    have hX_nonneg : 0 ≤ X := by
      apply mul_nonneg hc_tail_pos.le
      apply le_min <;> positivity
    have hsum_le : (∑ k ∈ Finset.range n, N.mu k) ≤
        (n : ℝ) * Pn * (t - (2 / ((d : ℝ) + 2)) * t ^ (1 + (d : ℝ) / 2)) - X := by
      linarith [hsum_le_trace, hF_eq]
    rcases le_or_gt t ((1 : ℝ) / 2) with ht_small | ht_large
    · have hleg := legendre_le_half hd ht_pos.le ht_small
      have hF_le :
          (n : ℝ) * Pn * (t - (2 / ((d : ℝ) + 2)) * t ^ (1 + (d : ℝ) / 2)) ≤
            ((d : ℝ) / ((d : ℝ) + 2)) * (n : ℝ) * Pn - gap_half * ((n : ℝ) * Pn) := by
        have h1 : (n : ℝ) * Pn * (t - (2 / ((d : ℝ) + 2)) * t ^ (1 + (d : ℝ) / 2)) ≤
            (n : ℝ) * Pn * ((1 : ℝ) / 2 - (2 / ((d : ℝ) + 2)) * ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hleg (mul_nonneg hn_pos.le hPn_pos.le)
        have h2 : (n : ℝ) * Pn * ((1 : ℝ) / 2 - (2 / ((d : ℝ) + 2)) * ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2)) =
            ((d : ℝ) / ((d : ℝ) + 2)) * (n : ℝ) * Pn - gap_half * ((n : ℝ) * Pn) := by
          simp only [gap_half]; ring
        linarith
      have hrem :
          c_d * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ)) ≤
            gap_half * ((n : ℝ) * Pn) := by
        calc c_d * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ))
            ≤ c_A * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ)) := by
              apply mul_le_mul_of_nonneg_right
              · apply mul_le_mul_of_nonneg_right hcd_le_A (Real.rpow_nonneg hvo_pos.le _)
              · exact Real.rpow_nonneg hn_pos.le _
          _ = gap_half * (K_polya * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ))) := by
              simp only [c_A]; ring
          _ ≤ gap_half * ((n : ℝ) * Pn) :=
              mul_le_mul_of_nonneg_left hnPn_ge hgap_pos.le
      linarith
    · have hleg := legendre_young_ineq hd ht_pos.le
      have hF_le :
          (n : ℝ) * Pn * (t - (2 / ((d : ℝ) + 2)) * t ^ (1 + (d : ℝ) / 2)) ≤
            ((d : ℝ) / ((d : ℝ) + 2)) * (n : ℝ) * Pn := by
        calc (n : ℝ) * Pn * (t - (2 / ((d : ℝ) + 2)) * t ^ (1 + (d : ℝ) / 2))
            ≤ (n : ℝ) * Pn * ((d : ℝ) / ((d : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left hleg (mul_nonneg hn_pos.le hPn_pos.le)
          _ = ((d : ℝ) / ((d : ℝ) + 2)) * (n : ℝ) * Pn := by ring
      set M : ℝ := vol O * Λ ^ ((d : ℝ) / 2)
      have hM_pos : 0 < M := mul_pos hvo_pos (Real.rpow_pos_of_pos hmu_pos _)
      have hM_ge : c_2 * (n : ℝ) ≤ M := by
        have hΛ_ge : Pn / 2 ≤ Λ := by
          have : Pn * ((1 : ℝ) / 2) ≤ Pn * t :=
            mul_le_mul_of_nonneg_left ht_large.le hPn_pos.le
          linarith [hΛ_eq]
        have h1 : (Pn / 2) ^ ((d : ℝ) / 2) ≤ Λ ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hΛ_ge (by positivity)
        have h2 : vol O * (Pn / 2) ^ ((d : ℝ) / 2) = c_2 * (n : ℝ) := by
          rw [Real.div_rpow hPn_pos.le (by norm_num)]
          rw [polyaNum_rpow_half_d hd hO hn_pos]
          simp only [c_2]
          have hub_ne : unitBallVol d ≠ 0 := hub_pos.ne'
          have hvo_ne : vol O ≠ 0 := hvo_pos.ne'
          have h2pow_ne : (2 : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
          field_simp
        calc c_2 * (n : ℝ) = vol O * (Pn / 2) ^ ((d : ℝ) / 2) := h2.symm
          _ ≤ vol O * Λ ^ ((d : ℝ) / 2) := mul_le_mul_of_nonneg_left h1 hvo_pos.le
      have hbranch1 :
          vol O * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) =
            (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * M ^ (1 + 2 / (d : ℝ)) := by
        simp only [M]
        rw [Real.mul_rpow hvo_pos.le (Real.rpow_nonneg hmu_pos.le _)]
        rw [← mul_assoc, ← Real.rpow_add hvo_pos]
        rw [← Real.rpow_mul hmu_pos.le]
        have he1 : -(2 : ℝ) / (d : ℝ) + (1 + 2 / (d : ℝ)) = 1 := by field_simp; ring
        have he2 : ((d : ℝ) / 2) * (1 + 2 / (d : ℝ)) = (1 : ℝ) + (d : ℝ) / 2 := by
          field_simp; ring
        rw [he1, Real.rpow_one, he2]
      have hbranch2 :
          (vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * Λ ^ ((1 : ℝ) + ((d : ℝ) - 1) / 2) =
            (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * M ^ (1 + 1 / (d : ℝ)) := by
        simp only [M]
        rw [Real.mul_rpow hvo_pos.le (Real.rpow_nonneg hmu_pos.le _)]
        rw [← mul_assoc, ← Real.rpow_add hvo_pos]
        rw [← Real.rpow_mul hmu_pos.le]
        have he1 : -(2 : ℝ) / (d : ℝ) + (1 + 1 / (d : ℝ)) = ((d : ℝ) - 1) / (d : ℝ) := by
          field_simp; ring
        have he2 : ((d : ℝ) / 2) * (1 + 1 / (d : ℝ)) = (1 : ℝ) + ((d : ℝ) - 1) / 2 := by
          field_simp; ring
        rw [he1, he2]
      have hb1_ge :
          c_2 ^ (1 + 2 / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ)) ≤ M ^ (1 + 2 / (d : ℝ)) := by
        calc c_2 ^ (1 + 2 / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ))
            ≤ c_2 ^ (1 + 2 / (d : ℝ)) * (n : ℝ) ^ (1 + 2 / (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hn_rpow_le (Real.rpow_nonneg hc2_pos.le _)
          _ = (c_2 * (n : ℝ)) ^ (1 + 2 / (d : ℝ)) :=
              (Real.mul_rpow hc2_pos.le hn_pos.le).symm
          _ ≤ M ^ (1 + 2 / (d : ℝ)) :=
              Real.rpow_le_rpow (by positivity) hM_ge (by positivity)
      have hb2_ge :
          c_2 ^ (1 + 1 / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ)) ≤ M ^ (1 + 1 / (d : ℝ)) := by
        calc c_2 ^ (1 + 1 / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ))
            = (c_2 * (n : ℝ)) ^ (1 + 1 / (d : ℝ)) :=
              (Real.mul_rpow hc2_pos.le hn_pos.le).symm
          _ ≤ M ^ (1 + 1 / (d : ℝ)) :=
              Real.rpow_le_rpow (by positivity) hM_ge (by positivity)
      have hmin_ge :
          min (c_2 ^ (1 + 2 / (d : ℝ))) (c_2 ^ (1 + 1 / (d : ℝ))) * (n : ℝ) ^ (1 + 1 / (d : ℝ)) ≤
            min (M ^ (1 + 2 / (d : ℝ))) (M ^ (1 + 1 / (d : ℝ))) := by
        apply le_min
        · calc min (c_2 ^ (1 + 2 / (d : ℝ))) (c_2 ^ (1 + 1 / (d : ℝ))) * (n : ℝ) ^ (1 + 1 / (d : ℝ))
              ≤ c_2 ^ (1 + 2 / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ)) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hn_pos.le _)
            _ ≤ M ^ (1 + 2 / (d : ℝ)) := hb1_ge
        · calc min (c_2 ^ (1 + 2 / (d : ℝ))) (c_2 ^ (1 + 1 / (d : ℝ))) * (n : ℝ) ^ (1 + 1 / (d : ℝ))
              ≤ c_2 ^ (1 + 1 / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ)) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hn_pos.le _)
            _ ≤ M ^ (1 + 1 / (d : ℝ)) := hb2_ge
      have hX_ge :
          c_d * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ)) ≤ X := by
        have hvo_rpow_nonneg : 0 ≤ (vol O) ^ (-(2 : ℝ) / (d : ℝ)) := Real.rpow_nonneg hvo_pos.le _
        calc c_d * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ))
            ≤ c_B * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ)) := by
              apply mul_le_mul_of_nonneg_right
              · exact mul_le_mul_of_nonneg_right hcd_le_B hvo_rpow_nonneg
              · exact Real.rpow_nonneg hn_pos.le _
          _ = c_tail * ((vol O) ^ (-(2 : ℝ) / (d : ℝ)) *
                (min (c_2 ^ (1 + 2 / (d : ℝ))) (c_2 ^ (1 + 1 / (d : ℝ))) * (n : ℝ) ^ (1 + 1 / (d : ℝ)))) := by
              simp only [c_B]; ring
          _ ≤ c_tail * ((vol O) ^ (-(2 : ℝ) / (d : ℝ)) *
                min (M ^ (1 + 2 / (d : ℝ))) (M ^ (1 + 1 / (d : ℝ)))) := by
              apply mul_le_mul_of_nonneg_left _ hc_tail_pos.le
              exact mul_le_mul_of_nonneg_left hmin_ge hvo_rpow_nonneg
          _ = c_tail * min ((vol O) ^ (-(2 : ℝ) / (d : ℝ)) * M ^ (1 + 2 / (d : ℝ)))
                ((vol O) ^ (-(2 : ℝ) / (d : ℝ)) * M ^ (1 + 1 / (d : ℝ))) := by
              rw [mul_min_of_nonneg _ _ hvo_rpow_nonneg]
          _ = X := by
              simp only [X, hbranch1, hbranch2]
      linarith

/-! ### Helper lemmas for `lem_5_6_smallball` -/

/-- Bernoulli inequality `1 - a * x ≤ (1 - x) ^ a` for `0 ≤ x ≤ 1` and `1 ≤ a`,
proved directly by weighted AM-GM `(1 - x) = ((1 - x)^a)^{1/a} * 1^{1 - 1/a}`. -/
private lemma one_sub_mul_le_rpow {x a : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ha : 1 ≤ a) :
    1 - a * x ≤ (1 - x) ^ a := by
  have ha_pos : 0 < a := by linarith
  have hw1 : 0 ≤ 1 / a := by positivity
  have hw2 : 0 ≤ 1 - 1 / a := by
    rw [sub_nonneg]
    exact div_le_one_of_le₀ ha ha_pos.le
  have hw12 : 1 / a + (1 - 1 / a) = 1 := by ring
  have hy0 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  rcases eq_or_lt_of_le hy0 with h_eq | hy_pos
  · have hx_eq : x = 1 := by linarith
    rw [hx_eq, sub_self, Real.zero_rpow ha_pos.ne']
    linarith
  · have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (Real.rpow_nonneg hy0 a) zero_le_one hw12
    rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul hy0] at hamgm
    have hexp : a * (1 / a) = 1 := by field_simp
    rw [hexp, Real.rpow_one] at hamgm
    -- `1 - x ≤ (1/a) * (1 - x)^a + (1 - 1/a)` ⇒ `a * (1 - x) ≤ (1 - x)^a + a - 1`
    have hmul : a * (1 - x) ≤ a * (1 / a * (1 - x) ^ a + (1 - 1 / a)) :=
      mul_le_mul_of_nonneg_left hamgm ha_pos.le
    have hrhs : a * (1 / a * (1 - x) ^ a + (1 - 1 / a)) = (1 - x) ^ a + a - 1 := by
      field_simp; ring
    linarith

/-- Elementary upper bound on the small-ball loss `ℓ(u)`:
`2/(d+2) - (1-u)^{d/2} * u - (1-u)^{1+d/2} * 2/(d+2) ≤ (d/4) * u^2`
for `d ≥ 2` and `0 < u < 1`.
Proof without calculus: wait — let's check via FTC on `g(t) = (d/4) t^2 - (2/(d+2) - (1-t)^{d/2} t - (2/(d+2))(1-t)^{1+d/2})`,
or wait: let's check `g'(t)`:
`d/dt [(1-t)^{d/2} t + (2/(d+2)) (1-t)^{1+d/2}]`
`= (1-t)^{d/2} - (d/2) t (1-t)^{d/2 - 1} - (1-t)^{d/2} = -(d/2) t (1-t)^{d/2 - 1}`!
So `ℓ(0) = 0` and `ℓ'(t) = (d/2) t (1-t)^{d/2 - 1} ≤ (d/2) t` (since `d ≥ 2 ⇒ d/2 - 1 ≥ 0` and `0 ≤ 1 - t ≤ 1`)! -/
private lemma smallball_loss_le {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    2 / ((d : ℝ) + 2) - (1 - u) ^ ((d : ℝ) / 2) * u -
      (1 - u) ^ (1 + (d : ℝ) / 2) * (2 / ((d : ℝ) + 2)) ≤
      ((d : ℝ) / 4) * u ^ 2 := by
  -- Use `Convex.image_sub_le_mul_sub_of_deriv_le` / MVT `exists_hasDerivAt_eq_slope` on `[0, u]`!
  -- Let `ϕ(t) = ((d : ℝ) / 4) * t ^ 2 - (2 / ((d : ℝ) + 2) - (1 - t) ^ ((d : ℝ) / 2) * t - (1 - t) ^ (1 + (d : ℝ) / 2) * (2 / ((d : ℝ) + 2)))`.
  -- For `t ∈ [0, u]`, `1 - t ≥ 1 - u > 0`, so `1 - t > 0` everywhere on `[0, u]`!
  -- Therefore `ϕ` is differentiable everywhere on `[0, u]` (no boundary singularity at `t = 1`!)
  -- and `ϕ(0) = 0`, `ϕ'(t) = (d/2) * t * (1 - (1 - t)^{d/2 - 1}) ≥ 0`!
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  let ϕ : ℝ → ℝ := fun t =>
    ((d : ℝ) / 4) * t ^ 2 -
      (2 / ((d : ℝ) + 2) - (1 - t) ^ ((d : ℝ) / 2) * t -
        (1 - t) ^ (1 + (d : ℝ) / 2) * (2 / ((d : ℝ) + 2)))
  have hϕ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt ϕ (((d : ℝ) / 2) * t * (1 - (1 - t) ^ ((d : ℝ) / 2 - 1))) t := by
    intro t ht
    have h1t_pos : 0 < 1 - t := by linarith [ht.2]
    have h_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1
      ring
    have hr1 : HasDerivAt (fun x : ℝ => (1 - x) ^ ((d : ℝ) / 2))
        ((-1) * ((d : ℝ) / 2) * (1 - t) ^ ((d : ℝ) / 2 - 1)) t :=
      h_sub.rpow_const (Or.inl h1t_pos.ne')
    have hr2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (1 + (d : ℝ) / 2))
        ((-1) * (1 + (d : ℝ) / 2) * (1 - t) ^ ((d : ℝ) / 2)) t := by
      have hr2' := h_sub.rpow_const (p := 1 + (d : ℝ) / 2) (Or.inl h1t_pos.ne')
      have hexp_eq : 1 + (d : ℝ) / 2 - 1 = (d : ℝ) / 2 := by ring
      rw [hexp_eq] at hr2'
      exact hr2'
    have hterm1 : HasDerivAt (fun x : ℝ => ((d : ℝ) / 4) * x ^ 2) (((d : ℝ) / 4) * (2 * t)) t := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact hsq.const_mul ((d : ℝ) / 4)
    have hterm2 : HasDerivAt (fun x : ℝ => (1 - x) ^ ((d : ℝ) / 2) * x)
        (((-1) * ((d : ℝ) / 2) * (1 - t) ^ ((d : ℝ) / 2 - 1)) * t + (1 - t) ^ ((d : ℝ) / 2) * 1) t :=
      hr1.mul (hasDerivAt_id' t)
    have hterm3 : HasDerivAt (fun x : ℝ => (1 - x) ^ (1 + (d : ℝ) / 2) * (2 / ((d : ℝ) + 2)))
        (((-1) * (1 + (d : ℝ) / 2) * (1 - t) ^ ((d : ℝ) / 2)) * (2 / ((d : ℝ) + 2))) t :=
      hr2.mul_const (2 / ((d : ℝ) + 2))
    have hinner := ((hasDerivAt_const t (2 / ((d : ℝ) + 2))).sub hterm2).sub hterm3
    have htot := hterm1.sub hinner
    have hd2_ne : (d : ℝ) + 2 ≠ 0 := hd2_pos.ne'
    have hderiv_eq :
        ((d : ℝ) / 4) * (2 * t) -
          (0 - (((-1) * ((d : ℝ) / 2) * (1 - t) ^ ((d : ℝ) / 2 - 1)) * t + (1 - t) ^ ((d : ℝ) / 2) * 1) -
            ((-1) * (1 + (d : ℝ) / 2) * (1 - t) ^ ((d : ℝ) / 2)) * (2 / ((d : ℝ) + 2))) =
        ((d : ℝ) / 2) * t * (1 - (1 - t) ^ ((d : ℝ) / 2 - 1)) := by
      field_simp; ring
    rw [← hderiv_eq]
    exact htot
  have hϕ_cont : ContinuousOn ϕ (Set.Icc 0 u) :=
    fun t ht => (hϕ_deriv t ht).continuousAt.continuousWithinAt
  have hϕ_diff : ∀ t ∈ interior (Set.Icc (0 : ℝ) u),
      HasDerivWithinAt ϕ (((d : ℝ) / 2) * t * (1 - (1 - t) ^ ((d : ℝ) / 2 - 1)))
        (interior (Set.Icc 0 u)) t := by
    rw [interior_Icc]
    exact fun t ht => (hϕ_deriv t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt
  have hϕ_nonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) u),
      0 ≤ ((d : ℝ) / 2) * t * (1 - (1 - t) ^ ((d : ℝ) / 2 - 1)) := by
    rw [interior_Icc]
    intro t ht
    have h1t_pos : 0 < 1 - t := by linarith [ht.2]
    have h1t_le1 : 1 - t ≤ 1 := by linarith [ht.1]
    have hexp_nonneg : 0 ≤ (d : ℝ) / 2 - 1 := by linarith
    have hr_le1 : (1 - t) ^ ((d : ℝ) / 2 - 1) ≤ 1 :=
      Real.rpow_le_one h1t_pos.le h1t_le1 hexp_nonneg
    exact mul_nonneg (mul_nonneg (by positivity) ht.1.le) (sub_nonneg.mpr hr_le1)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u) hϕ_cont hϕ_diff hϕ_nonneg
  have h0_le : ϕ 0 ≤ ϕ u := hmono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le
  have hϕ0 : ϕ 0 = 0 := by
    simp only [ϕ, sub_zero, Real.one_rpow, mul_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    ring
  rw [hϕ0] at h0_le
  simp only [ϕ] at h0_le
  linarith

/-- Elementary lower bound on the radial integral in Lemma 5.6:
for `d ≥ 2`, `0 < u < 1`, and `κ ≥ 0`,
`1 - posPart (1 - κ^2 / 4) ^ (((d : ℝ) + 1) / 2) ≥ 1 - 1 / (1 + ((d : ℝ) + 1) / 8 * κ^2)`. -/
private lemma posPart_rpow_le_inv_one_add {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} :
    posPart (1 - κ ^ 2 / 4) ^ (((d : ℝ) + 1) / 2) ≤
      1 / (1 + ((d : ℝ) + 1) / 8 * κ ^ 2) := by
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set x : ℝ := κ ^ 2 / 4
  have hx0 : 0 ≤ x := by positivity
  set y : ℝ := ((d : ℝ) + 1) / 2 * x
  have hy0 : 0 ≤ y := by positivity
  have h_eq : ((d : ℝ) + 1) / 8 * κ ^ 2 = y := by simp only [y, x]; ring
  rw [h_eq]
  have hrhs_pos : 0 < 1 / (1 + y) := by positivity
  rcases le_or_gt 1 x with hx_ge1 | hx_lt1
  · have hpp : posPart (1 - x) = 0 := max_eq_right (by linarith)
    rw [hpp, Real.zero_rpow (by positivity)]
    exact hrhs_pos.le
  · have h1x_pos : 0 < 1 - x := by linarith
    have hpp : posPart (1 - x) = 1 - x := max_eq_left h1x_pos.le
    rw [hpp]
    -- `1 - x ≤ exp (-x)` (from `add_one_le_exp (-x)`), so `(1 - x)^a ≤ (exp (-x))^a = exp (-a x) = exp (-y)`
    -- and `exp (-y) = 1 / exp y ≤ 1 / (1 + y)` (from `add_one_le_exp y`)!
    have h1 : 1 - x ≤ Real.exp (-x) := by
      have := Real.add_one_le_exp (-x)
      linarith
    have ha_nonneg : 0 ≤ ((d : ℝ) + 1) / 2 := by positivity
    have h2 : (1 - x) ^ (((d : ℝ) + 1) / 2) ≤ (Real.exp (-x)) ^ (((d : ℝ) + 1) / 2) :=
      Real.rpow_le_rpow h1x_pos.le h1 ha_nonneg
    have h3 : (Real.exp (-x)) ^ (((d : ℝ) + 1) / 2) = Real.exp (-y) := by
      rw [← Real.exp_mul]
      congr 1
      simp only [y]
      ring
    have h4 : Real.exp (-y) ≤ 1 / (1 + y) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp y])
    exact le_trans (h3 ▸ h2) h4

/-- Exact antiderivative: for `d ≥ 2` and `κ ≥ 0`,
`∫ s in (0 : ℝ)..κ, s * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)`
`= (4 / ((d : ℝ) + 1)) * (1 - posPart (1 - κ ^ 2 / 4) ^ (((d : ℝ) + 1) / 2))`. -/
private lemma integral_mul_posPart_rpow (d : ℕ) (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    (∫ s in (0 : ℝ)..κ, s * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) =
      (4 / ((d : ℝ) + 1)) * (1 - posPart (1 - κ ^ 2 / 4) ^ (((d : ℝ) + 1) / 2)) := by
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  -- On `[0, min κ 2]`, `posPart (1 - s^2/4) = 1 - s^2/4` and we apply FTC to
  -- `G(s) = -(4 / (d + 1)) * (1 - s^2/4)^{(d+1)/2}` on `(0, min κ 2)`!
  -- On `[2, κ]` (when `κ > 2`), the integrand is identically `0`!
  let G : ℝ → ℝ := fun s => -(4 / ((d : ℝ) + 1)) * (1 - s ^ 2 / 4) ^ (((d : ℝ) + 1) / 2)
  have hFTC_le2 : ∀ b : ℝ, 0 ≤ b → b ≤ 2 →
      (∫ s in (0 : ℝ)..b, s * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) =
        (4 / ((d : ℝ) + 1)) * (1 - (1 - b ^ 2 / 4) ^ (((d : ℝ) + 1) / 2)) := by
    intro b hb0 hb2
    rcases eq_or_lt_of_le hb0 with rfl | hb_pos
    · exact intervalIntegral.integral_same.trans (by norm_num)
    · have hG_cont : ContinuousOn G (Set.Icc 0 b) := by
        apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.rpow_const
        · exact continuousOn_const.sub ((continuousOn_pow 2).div_const 4)
        · intro s _
          right; positivity
      have hG_deriv : ∀ s ∈ Set.Ioo 0 b,
          HasDerivAt G (s * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) s := by
        intro s hs
        have hs_lt2 : s < 2 := lt_of_lt_of_le hs.2 hb2
        have h1s_pos : 0 < 1 - s ^ 2 / 4 := by nlinarith [hs.1, hs_lt2]
        have hpp : posPart (1 - s ^ 2 / 4) = 1 - s ^ 2 / 4 := max_eq_left h1s_pos.le
        rw [hpp]
        have hinner : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 4) (-s / 2) s := by
          have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
            simpa using hasDerivAt_pow 2 s
          have hdiv := hsq.div_const 4
          have hsub := (hasDerivAt_const s (1 : ℝ)).sub hdiv
          have heq : 0 - 2 * s / 4 = -s / 2 := by ring
          rw [← heq]
          exact hsub
        have hrpow := hinner.rpow_const (p := ((d : ℝ) + 1) / 2) (Or.inl h1s_pos.ne')
        have hmul := hrpow.const_mul (-(4 / ((d : ℝ) + 1)))
        convert hmul using 1
        have hexp : ((d : ℝ) + 1) / 2 - 1 = ((d : ℝ) - 1) / 2 := by ring
        rw [hexp]
        field_simp; ring
      have hcont_pp : Continuous (fun s : ℝ => posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) :=
        ((continuous_const.sub ((continuous_pow 2).div_const 4)).max continuous_const).rpow_const
          (fun _ => Or.inr (by linarith))
      have hint : IntervalIntegrable (fun s => s * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2))
          volume 0 b :=
        (continuous_id.mul hcont_pp).intervalIntegrable 0 b
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb0 hG_cont hG_deriv hint]
      simp only [G]
      have h0 : (1 - (0 : ℝ) ^ 2 / 4) ^ (((d : ℝ) + 1) / 2) = 1 := by norm_num
      rw [h0]
      ring
  have hcont_pp : Continuous (fun s : ℝ => posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) :=
    ((continuous_const.sub ((continuous_pow 2).div_const 4)).max continuous_const).rpow_const
      (fun _ => Or.inr (by linarith))
  rcases le_or_gt κ 2 with hκ2 | hκ2
  · rw [hFTC_le2 κ hκ hκ2]
    have h1κ : 0 ≤ 1 - κ ^ 2 / 4 := by nlinarith
    rw [show posPart (1 - κ ^ 2 / 4) = 1 - κ ^ 2 / 4 from max_eq_left h1κ]
  · have hint1 : IntervalIntegrable (fun s => s * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2))
        volume 0 2 :=
      (continuous_id.mul hcont_pp).intervalIntegrable 0 2
    have hint2 : IntervalIntegrable (fun s => s * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2))
        volume 2 κ :=
      (continuous_id.mul hcont_pp).intervalIntegrable 2 κ
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    rw [hFTC_le2 2 (by norm_num) le_rfl]
    have h2_zero : (1 - (2 : ℝ) ^ 2 / 4) ^ (((d : ℝ) + 1) / 2) = 0 := by
      have : (1 : ℝ) - (2 : ℝ) ^ 2 / 4 = 0 := by norm_num
      rw [this, Real.zero_rpow (by positivity)]
    have htail_zero :
        (∫ s in (2 : ℝ)..κ, s * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) = 0 := by
      rw [intervalIntegral.integral_of_le hκ2.le]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro s hs
      rw [Set.mem_Ioc] at hs
      have hneg : 1 - s ^ 2 / 4 ≤ 0 := by nlinarith [hs.1]
      have hpp : posPart (1 - s ^ 2 / 4) = 0 := max_eq_right hneg
      rw [hpp, Real.zero_rpow (by linarith), mul_zero]
    have hκ_pp : posPart (1 - κ ^ 2 / 4) ^ (((d : ℝ) + 1) / 2) = 0 := by
      have hneg : 1 - κ ^ 2 / 4 ≤ 0 := by nlinarith
      rw [show posPart (1 - κ ^ 2 / 4) = 0 from max_eq_right hneg,
        Real.zero_rpow (by positivity)]
    rw [h2_zero, htail_zero, hκ_pp]
    ring

/-! ### Core small-ball reduction for `lem_5_6_smallball` -/

private lemma plancherel_hatInd {d : ℕ} (hd : 1 ≤ d) {O : Set (Euc d)} (hO : IsFiniteVolOpen O) :
    Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2) ∧
    (2 * Real.pi) ^ (-(d : ℝ)) * (∫ K : Euc d, ‖hatInd O K‖ ^ 2) = vol O :=
  integrable_and_plancherel_hatInd hO.1.measurableSet hO.2.2

private lemma overlapP_diag_re {d : ℕ} (O : Set (Euc d)) (hO : IsFiniteVolOpen O) (p : Euc d) :
    (overlapP O p p).re = (2 * Real.pi) ^ (-(d : ℝ)) * vol O := by
  unfold overlapP hatInd vol
  simp only [sub_self, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have h1 : (∫ _ : Euc d in O, (1 : ℂ)) = ((volume O).toReal : ℂ) := by
    rw [setIntegral_const, Measure.real, Complex.real_smul, mul_one]
  rw [h1, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma smallball_single_integral_eq
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    {u Λ : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hΛ : 0 < Λ) :
    let f : ℝ := Real.sqrt (1 - u)
    let r : ℝ := f * Real.sqrt Λ
    (∫ p in Metric.ball (0 : Euc d) r, (Λ - ‖p‖ ^ 2) * (overlapP O p p).re) =
      (2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ (1 + (d : ℝ) / 2) *
        (vol O * (f ^ d * u * unitBallVol d + f ^ (d + 2) * (2 * unitBallVol d / ((d : ℝ) + 2)))) := by
  intro f r
  have h1u_pos : 0 < 1 - u := by linarith
  have hf_pos : 0 < f := Real.sqrt_pos.mpr h1u_pos
  have hr_pos : 0 < r := mul_pos hf_pos (Real.sqrt_pos.mpr hΛ)
  have hf_sq : f ^ 2 = 1 - u := Real.sq_sqrt h1u_pos.le
  have hr_sq : r ^ 2 = (1 - u) * Λ := by
    dsimp only [r]
    rw [mul_pow, hf_sq, Real.sq_sqrt hΛ.le]
  have hfun : (fun p : Euc d => (Λ - ‖p‖ ^ 2) * (overlapP O p p).re) =
      (fun p : Euc d => (u * Λ) * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) +
        (r ^ 2 - ‖p‖ ^ 2) * (overlapP O p p).re) := by
    ext p
    rw [overlapP_diag_re O hO p, hr_sq]
    ring
  have hfin_ball : volume (Metric.ball (0 : Euc d) r) < ⊤ := measure_ball_lt_top
  have hint1 : IntegrableOn (fun _ : Euc d => (u * Λ) * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O))
      (Metric.ball (0 : Euc d) r) :=
    integrableOn_const hfin_ball.ne
  have hint2 : IntegrableOn (fun p : Euc d => (r ^ 2 - ‖p‖ ^ 2) * (overlapP O p p).re)
      (Metric.ball (0 : Euc d) r) := by
    have hcont : Continuous (fun p : Euc d => (r ^ 2 - ‖p‖ ^ 2) * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O)) :=
      (continuous_const.sub (continuous_norm.pow 2)).mul continuous_const
    have heq : (fun p : Euc d => (r ^ 2 - ‖p‖ ^ 2) * (overlapP O p p).re) =
        (fun p : Euc d => (r ^ 2 - ‖p‖ ^ 2) * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O)) := by
      ext p; rw [overlapP_diag_re O hO p]
    rw [heq]
    refine (integrableOn_const (C := r ^ 2 * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O)) hfin_ball.ne).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
    rw [Metric.mem_ball, dist_zero_right] at hp
    have hnorm_sq : ‖p‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg p]
    have hcoeff_nn : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ)) * vol O :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (vol_pos hO).le
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) hcoeff_nn)]
    exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖p‖]) hcoeff_nn
  rw [hfun, integral_add hint1 hint2]
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hvol_ball : (volume (Metric.ball (0 : Euc d) r)).toReal = r ^ d * unitBallVol d := by
    rw [EuclideanSpace.volume_ball, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr_pos.le]
    unfold unitBallVol
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  have hI1 : (∫ _ : Euc d in Metric.ball (0 : Euc d) r,
        (u * Λ) * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O)) =
      (2 * Real.pi) ^ (-(d : ℝ)) * vol O * (r ^ d * unitBallVol d * (u * Λ)) := by
    rw [setIntegral_const, Measure.real, hvol_ball, smul_eq_mul]
    ring
  have hI2 : (∫ p : Euc d in Metric.ball (0 : Euc d) r, (r ^ 2 - ‖p‖ ^ 2) * (overlapP O p p).re) =
      (2 * Real.pi) ^ (-(d : ℝ)) * vol O * (r ^ (d + 2) * (2 * unitBallVol d / ((d : ℝ) + 2))) := by
    have hw := weyl_ball_integral d (by omega) O hO (r ^ 2) (sq_pos_of_pos hr_pos)
    rw [Real.sqrt_sq hr_pos.le] at hw
    rw [hw, L_const_one_eq d]
    have hrpow : (r ^ 2) ^ (1 + (d : ℝ) / 2) = r ^ (d + 2) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast r (d + 2)]
      congr 1; push_cast; ring
    rw [hrpow]
    ring
  rw [hI1, hI2]
  have hrd : r ^ d = f ^ d * Λ ^ ((d : ℝ) / 2) := by
    dsimp only [r]
    rw [mul_pow, Real.sqrt_eq_rpow Λ, ← Real.rpow_natCast (Λ ^ ((1 : ℝ) / 2)),
      ← Real.rpow_mul hΛ.le]
    congr 2; ring
  have hr2d : r ^ (d + 2) = f ^ (d + 2) * Λ ^ (1 + (d : ℝ) / 2) := by
    rw [pow_add, hrd, show r ^ 2 = f ^ 2 * Λ by rw [hr_sq, ← hf_sq], pow_add, Real.rpow_add hΛ, Real.rpow_one]
    ring
  have hrd_Λ : r ^ d * unitBallVol d * (u * Λ) =
      f ^ d * u * unitBallVol d * Λ ^ (1 + (d : ℝ) / 2) := by
    rw [hrd, Real.rpow_add hΛ, Real.rpow_one]
    ring
  rw [hrd_Λ, hr2d]
  ring

private lemma smallball_double_integral_eq
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    {u Λ : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hΛ : 0 < Λ) :
    let f : ℝ := Real.sqrt (1 - u)
    let r : ℝ := f * Real.sqrt Λ
    let T_rad : ℝ → ℝ := fun κ =>
      f ^ d * unitBallVol (d - 1) *
        ∫ s in (0 : ℝ)..κ, (u + ((1 - u) / 2) * s ^ 2) *
          posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)
    Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2 * T_rad (‖K‖ / r)) ∧
    (∫ p in Metric.ball (0 : Euc d) r, ∫ q in Metric.ball (0 : Euc d) r,
      (Λ - inner ℝ p q) * ‖overlapP O p q‖ ^ 2) =
      (2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ (1 + (d : ℝ) / 2) *
        (vol O * (f ^ d * u * unitBallVol d + f ^ (d + 2) * (2 * unitBallVol d / ((d : ℝ) + 2))) -
          (2 * Real.pi) ^ (-(d : ℝ)) *
            (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * T_rad (‖K‖ / r))) := by
  intro f r T_rad
  have h1u_pos : 0 < 1 - u := by linarith
  have hf_pos : 0 < f := Real.sqrt_pos.mpr h1u_pos
  have hr_pos : 0 < r := mul_pos hf_pos (Real.sqrt_pos.mpr hΛ)
  have hf_sq : f ^ 2 = 1 - u := Real.sq_sqrt h1u_pos.le
  have hr_sq : r ^ 2 = (1 - u) * Λ := by
    dsimp only [r]
    rw [mul_pow, hf_sq, Real.sq_sqrt hΛ.le]
  have hΛ_sub_r : Λ - r ^ 2 = u * Λ := by rw [hr_sq]; ring
  have hrd_Λ : r ^ d * Λ = f ^ d * Λ ^ (1 + (d : ℝ) / 2) := by
    have hrd : r ^ d = f ^ d * Λ ^ ((d : ℝ) / 2) := by
      dsimp only [r]
      rw [mul_pow, Real.sqrt_eq_rpow Λ, ← Real.rpow_natCast (Λ ^ ((1 : ℝ) / 2)),
        ← Real.rpow_mul hΛ.le]
      congr 2; ring
    rw [hrd, Real.rpow_add hΛ, Real.rpow_one]
    ring
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_mul : (2 * Real.pi) ^ (-(2 * (d : ℝ))) =
      (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ (-(d : ℝ)) := by
    rw [← Real.rpow_add h2pi_pos]
    congr 1; ring
  obtain ⟨hint_hat, hplanch⟩ := plancherel_hatInd (by omega : 1 ≤ d) hO
  set C0 : ℝ := f ^ d * u * unitBallVol d + f ^ (d + 2) * (2 * unitBallVol d / ((d : ℝ) + 2))
  have hexp_pos : 0 < ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hpp_cont : Continuous (fun s : ℝ => posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) := by
    unfold posPart
    exact ((continuous_const.sub ((continuous_pow 2).div_const 4)).max continuous_const).rpow_const
      (fun _ => Or.inr hexp_pos.le)
  have hT_eq : ∀ k : Euc d,
      T_rad ‖k‖ = C0 - (f ^ d * u * lensVol k + f ^ (d + 2) * lensEnergy k) := by
    intro k
    have hsplit : (∫ s in (0 : ℝ)..‖k‖, (u + ((1 - u) / 2) * s ^ 2) *
        posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) =
        u * (∫ s in (0 : ℝ)..‖k‖, posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) +
        ((1 - u) / 2) * (∫ s in (0 : ℝ)..‖k‖, s ^ 2 * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) := by
      have hfun : (fun s : ℝ => (u + ((1 - u) / 2) * s ^ 2) *
            posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) =
          (fun s : ℝ => u * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2) +
            ((1 - u) / 2) * (s ^ 2 * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2))) := by
        ext s; ring
      have hi1 : IntervalIntegrable
          (fun s : ℝ => u * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) volume 0 ‖k‖ :=
        (continuous_const.mul hpp_cont).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun s : ℝ => ((1 - u) / 2) * (s ^ 2 * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)))
          volume 0 ‖k‖ :=
        (continuous_const.mul ((continuous_pow 2).mul hpp_cont)).intervalIntegrable _ _
      rw [hfun, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h1 := unitBallVol_sub_lensVol_eq hd k
    have h2 := Winf_sub_lensEnergy_eq_W_N_func hd k
    have hWN : W_N_func d ‖k‖ =
        (unitBallVol (d - 1) / 2) *
          ∫ s in (0 : ℝ)..‖k‖, s ^ 2 * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2) := rfl
    have h2' : 2 * unitBallVol d / ((d : ℝ) + 2) - lensEnergy k =
        (unitBallVol (d - 1) / 2) *
          ∫ s in (0 : ℝ)..‖k‖, s ^ 2 * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2) :=
      h2.trans hWN
    dsimp only [T_rad]
    rw [hsplit]
    have hfd2 : f ^ (d + 2) = f ^ d * (1 - u) := by rw [pow_add, hf_sq]
    dsimp only [C0]
    rw [hfd2]
    calc f ^ d * unitBallVol (d - 1) *
          (u * (∫ s in (0 : ℝ)..‖k‖, posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) +
            ((1 - u) / 2) * (∫ s in (0 : ℝ)..‖k‖, s ^ 2 * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)))
        = f ^ d * u * (unitBallVol (d - 1) *
            ∫ s in (0 : ℝ)..‖k‖, posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) +
          f ^ d * (1 - u) * ((unitBallVol (d - 1) / 2) *
            ∫ s in (0 : ℝ)..‖k‖, s ^ 2 * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) := by ring
      _ = f ^ d * u * (unitBallVol d - lensVol k) +
          f ^ d * (1 - u) * (2 * unitBallVol d / ((d : ℝ) + 2) - lensEnergy k) := by
          rw [← h1, ← h2']
      _ = f ^ d * u * unitBallVol d + f ^ d * (1 - u) * (2 * unitBallVol d / ((d : ℝ) + 2)) -
          (f ^ d * u * lensVol k + f ^ d * (1 - u) * lensEnergy k) := by ring
  have hT_cont : Continuous T_rad := by
    dsimp only [T_rad]
    have hc : Continuous (fun s : ℝ => (u + ((1 - u) / 2) * s ^ 2) *
        posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) :=
      (continuous_const.add (continuous_const.mul (continuous_pow 2))).mul hpp_cont
    exact continuous_const.mul (intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0)
  have hint_T : Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2 * T_rad (‖K‖ / r)) := by
    refine (hint_hat.mul_const C0).mono' ?_ ?_
    · exact hint_hat.aestronglyMeasurable.mul
        ((hT_cont.comp (continuous_norm.div_const r)).aestronglyMeasurable)
    · refine Eventually.of_forall fun K => ?_
      have hnorm : ‖(1 / r) • K‖ = ‖K‖ / r := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
      have hT_nn : 0 ≤ T_rad (‖K‖ / r) := by
        dsimp only [T_rad]
        refine mul_nonneg (mul_nonneg (pow_nonneg hf_pos.le _) (unitBallVol_pos _).le) ?_
        refine intervalIntegral.integral_nonneg (div_nonneg (norm_nonneg K) hr_pos.le) (fun s _ => ?_)
        refine mul_nonneg ?_ (Real.rpow_nonneg (le_max_right _ _) _)
        nlinarith [sq_nonneg s]
      have hT_le : T_rad (‖K‖ / r) ≤ C0 := by
        rw [← hnorm, hT_eq ((1 / r) • K)]
        have hnn : 0 ≤ f ^ d * u * lensVol ((1 / r) • K) + f ^ (d + 2) * lensEnergy ((1 / r) • K) :=
          add_nonneg
            (mul_nonneg (mul_nonneg (pow_nonneg hf_pos.le _) hu0.le) (lensVol_nonneg _))
            (mul_nonneg (pow_nonneg hf_pos.le _) (lensEnergy_nonneg _))
        linarith
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hT_nn)]
      exact mul_le_mul_of_nonneg_left hT_le (sq_nonneg _)
  refine ⟨hint_T, ?_⟩
  rw [double_ball_overlap_eq_lens hd hO hΛ hr_pos]
  have hinner_eq : ∀ K : Euc d,
      ‖hatInd O K‖ ^ 2 * ((Λ - r ^ 2) * lensVol ((1 / r) • K) + r ^ 2 * lensEnergy ((1 / r) • K)) =
      (Λ / f ^ d) * (‖hatInd O K‖ ^ 2 * C0 - ‖hatInd O K‖ ^ 2 * T_rad (‖K‖ / r)) := by
    intro K
    have hnorm : ‖(1 / r) • K‖ = ‖K‖ / r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
    have hTk := hT_eq ((1 / r) • K)
    rw [hnorm] at hTk
    have hfd_ne : f ^ d ≠ 0 := (pow_pos hf_pos d).ne'
    have hfd2 : f ^ (d + 2) = f ^ d * (1 - u) := by rw [pow_add, hf_sq]
    have hsub : f ^ d * u * lensVol ((1 / r) • K) + f ^ (d + 2) * lensEnergy ((1 / r) • K) =
        C0 - T_rad (‖K‖ / r) := by linarith
    rw [hΛ_sub_r, hr_sq]
    have hfac : u * Λ * lensVol ((1 / r) • K) + (1 - u) * Λ * lensEnergy ((1 / r) • K) =
        (Λ / f ^ d) * (f ^ d * u * lensVol ((1 / r) • K) + f ^ (d + 2) * lensEnergy ((1 / r) • K)) := by
      rw [hfd2]
      field_simp [hfd_ne]
    rw [hfac, hsub]
    ring
  simp_rw [hinner_eq]
  rw [integral_const_mul, integral_sub (hint_hat.mul_const C0) hint_T, integral_mul_const]
  have hfd_ne : f ^ d ≠ 0 := (pow_pos hf_pos d).ne'
  have hcoeff : r ^ d * (Λ / f ^ d) = Λ ^ (1 + (d : ℝ) / 2) := by
    rw [mul_div_assoc', hrd_Λ, mul_div_cancel_left₀ _ hfd_ne]
  calc (2 * Real.pi) ^ (-(2 * (d : ℝ))) * r ^ d *
        (Λ / f ^ d * ((∫ K : Euc d, ‖hatInd O K‖ ^ 2) * C0 -
          ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * T_rad (‖K‖ / r)))
      = (2 * Real.pi) ^ (-(2 * (d : ℝ))) * (r ^ d * (Λ / f ^ d)) *
          ((∫ K : Euc d, ‖hatInd O K‖ ^ 2) * C0 -
            ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * T_rad (‖K‖ / r)) := by ring
    _ = (2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ (1 + (d : ℝ) / 2) *
          (((2 * Real.pi) ^ (-(d : ℝ)) * ∫ K : Euc d, ‖hatInd O K‖ ^ 2) * C0 -
            (2 * Real.pi) ^ (-(d : ℝ)) * ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * T_rad (‖K‖ / r)) := by
        rw [hcoeff, h2pi_mul]; ring
    _ = (2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ (1 + (d : ℝ) / 2) *
          (vol O * C0 -
            (2 * Real.pi) ^ (-(d : ℝ)) * ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * T_rad (‖K‖ / r)) := by
        rw [hplanch]

/-- Plancherel + small-ball trial operator `2 A_r - A_r^2` reduction with `r = √(1 - u) * √Λ`:
shows both `(2π)^{-d} ∫ ‖hatInd O K‖² dK = vol O` and the exact integral representation of Lemma 5.6
before bounding `ℓ` and `T(k)`. -/
private lemma smallball_fourier_reduction
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (N : NeumannRieszData d O)
    {u Λ : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hΛ : 0 < Λ) :
    let f : ℝ := Real.sqrt (1 - u)
    let T_rad : ℝ → ℝ := fun κ =>
      f ^ d * unitBallVol (d - 1) *
        ∫ s in (0 : ℝ)..κ, (u + ((1 - u) / 2) * s ^ 2) *
          posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)
    Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2) ∧
    (2 * Real.pi) ^ (-(d : ℝ)) * (∫ K : Euc d, ‖hatInd O K‖ ^ 2) = vol O ∧
    Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2 * T_rad (‖K‖ / (f * Real.sqrt Λ))) ∧
    ENNReal.ofReal
      ((2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ (1 + (d : ℝ) / 2) *
        (vol O * (f ^ d * u * unitBallVol d + f ^ (d + 2) * (2 * unitBallVol d / ((d : ℝ) + 2))) +
          (2 * Real.pi) ^ (-(d : ℝ)) *
            (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * T_rad (‖K‖ / (f * Real.sqrt Λ))))) ≤
      N.rieszTrace 1 Λ := by
  intro f T_rad
  have h1u_pos : 0 < 1 - u := by linarith
  set r : ℝ := f * Real.sqrt Λ
  have hr_pos : 0 < r := mul_pos (Real.sqrt_pos.mpr h1u_pos) (Real.sqrt_pos.mpr hΛ)
  obtain ⟨hint_hat, hplanch⟩ := plancherel_hatInd (by omega : 1 ≤ d) hO
  have hsingle := smallball_single_integral_eq d hd O hO hu0 hu1 hΛ
  obtain ⟨hint_T, hdouble⟩ := smallball_double_integral_eq d hd O hO hu0 hu1 hΛ
  refine ⟨hint_hat, hplanch, hint_T, ?_⟩
  have hvar := neumann_variational_poly hO N Λ r 2 (-1) hΛ hr_pos (fun t ht0 ht1 => by
    constructor <;> nlinarith [sq_nonneg (1 - t)])
  have heq :
      (2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ (1 + (d : ℝ) / 2) *
        (vol O * (f ^ d * u * unitBallVol d + f ^ (d + 2) * (2 * unitBallVol d / ((d : ℝ) + 2))) +
          (2 * Real.pi) ^ (-(d : ℝ)) *
            (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * T_rad (‖K‖ / (f * Real.sqrt Λ)))) =
      2 * (∫ p in Metric.ball (0 : Euc d) r, (Λ - ‖p‖ ^ 2) * (overlapP O p p).re) +
        (-1) * (∫ p in Metric.ball (0 : Euc d) r, ∫ q in Metric.ball (0 : Euc d) r,
          (Λ - inner ℝ p q) * ‖overlapP O p q‖ ^ 2) := by
    dsimp only [r]
    rw [hsingle, hdouble]; ring
  rwa [heq]

/-- **Lemma 5.6**: Smaller Fermi-ball lower bound for `Tr(P_ν - H)_+`. -/
theorem lem_5_6_smallball
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (N : NeumannRieszData d O)
    (hRiesz : RieszResolventRearrangement d)
    (B : ModifiedBesselData)
    {u ν : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hν : 0 < ν) :
    ENNReal.ofReal (polyaNum O ν * (2 * ν / ((d : ℝ) + 2) + neumannGain O u ν)) ≤
      N.rieszTrace 1 (polyaNum O ν) := by
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have h1u_pos : 0 < 1 - u := by linarith
  set Λ : ℝ := polyaNum O ν
  have hΛ : 0 < Λ := polyaNum_pos hd hO hν
  set f : ℝ := Real.sqrt (1 - u)
  have hf_pos : 0 < f := Real.sqrt_pos.mpr h1u_pos
  have hf_sq : f ^ 2 = 1 - u := Real.sq_sqrt h1u_pos.le
  have hfd_eq : f ^ d = (1 - u) ^ ((d : ℝ) / 2) := by
    simp only [f]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1u_pos.le]
    congr 1; ring
  have hfd2_eq : f ^ (d + 2) = (1 - u) ^ (1 + (d : ℝ) / 2) := by
    rw [pow_add, hfd_eq, hf_sq, Real.rpow_add h1u_pos, Real.rpow_one, mul_comm]
  obtain ⟨hint_hat, hplanch, hint_T, hred⟩ :=
    smallball_fourier_reduction d hd O hO N hu0 hu1 hΛ
  set T_rad : ℝ → ℝ := fun κ =>
    f ^ d * unitBallVol (d - 1) *
      ∫ s in (0 : ℝ)..κ, (u + ((1 - u) / 2) * s ^ 2) *
        posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)
  -- Pointwise lower bound on T_rad:
  set C_u : ℝ :=
    (4 * unitBallVol (d - 1) / ((d : ℝ) + 1)) * (1 - u) ^ ((d : ℝ) / 2) *
      Real.sqrt (2 * u * (1 - u))
  have hCu_pos : 0 < C_u := by
    apply mul_pos
    · apply mul_pos
      · exact div_pos (mul_pos (by norm_num) (unitBallVol_pos (d - 1))) hd1_pos
      · exact Real.rpow_pos_of_pos h1u_pos _
    · exact Real.sqrt_pos.mpr (by positivity)
  set c_res : ℝ := ((d : ℝ) + 1) / (8 * (1 - u) * Λ)
  have hc_res_pos : 0 < c_res := by positivity
  have hT_ge : ∀ K : Euc d,
      C_u * (1 - 1 / (1 + c_res * ‖K‖ ^ 2)) ≤ T_rad (‖K‖ / (f * Real.sqrt Λ)) := by
    intro K
    set κ : ℝ := ‖K‖ / (f * Real.sqrt Λ)
    have hκ : 0 ≤ κ := div_nonneg (norm_nonneg K) (mul_pos hf_pos (Real.sqrt_pos.mpr hΛ)).le
    have hcK_eq : c_res * ‖K‖ ^ 2 = ((d : ℝ) + 1) / 8 * κ ^ 2 := by
      simp only [c_res, κ]
      rw [div_pow, mul_pow, hf_sq, Real.sq_sqrt hΛ.le]
      have h1u_ne : 1 - u ≠ 0 := h1u_pos.ne'
      have hΛ_ne : Λ ≠ 0 := hΛ.ne'
      field_simp
    rw [hcK_eq]
    -- AM-GM on `u + ((1 - u)/2) * s^2 ≥ s * √(2 u (1 - u))` for `s ∈ [0, κ]`:
    have hamgm : ∀ s : ℝ, s * Real.sqrt (2 * u * (1 - u)) ≤ u + ((1 - u) / 2) * s ^ 2 := by
      intro s
      have hsq : 0 ≤ (Real.sqrt u - Real.sqrt ((1 - u) / 2) * s) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt u - Real.sqrt ((1 - u) / 2) * s) ^ 2 =
          u + ((1 - u) / 2) * s ^ 2 - 2 * Real.sqrt u * Real.sqrt ((1 - u) / 2) * s := by
        have hu_sq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
        have h1u_sq : Real.sqrt ((1 - u) / 2) ^ 2 = (1 - u) / 2 := Real.sq_sqrt (by positivity)
        calc (Real.sqrt u - Real.sqrt ((1 - u) / 2) * s) ^ 2
            = Real.sqrt u ^ 2 + Real.sqrt ((1 - u) / 2) ^ 2 * s ^ 2 -
                2 * Real.sqrt u * Real.sqrt ((1 - u) / 2) * s := by ring
          _ = u + ((1 - u) / 2) * s ^ 2 - 2 * Real.sqrt u * Real.sqrt ((1 - u) / 2) * s := by
                rw [hu_sq, h1u_sq]
      have hsqrt_eq : 2 * Real.sqrt u * Real.sqrt ((1 - u) / 2) = Real.sqrt (2 * u * (1 - u)) := by
        have h4 : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc 2 * Real.sqrt u * Real.sqrt ((1 - u) / 2)
            = Real.sqrt 4 * Real.sqrt u * Real.sqrt ((1 - u) / 2) := by rw [← h4]
          _ = Real.sqrt (4 * u * ((1 - u) / 2)) := by
              rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
          _ = Real.sqrt (2 * u * (1 - u)) := by congr 1; ring
      have hprod_eq : 2 * Real.sqrt u * Real.sqrt ((1 - u) / 2) * s =
          s * Real.sqrt (2 * u * (1 - u)) := by
        rw [hsqrt_eq, mul_comm]
      linarith
    have hcont_pp : Continuous (fun s : ℝ => posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) :=
      ((continuous_const.sub ((continuous_pow 2).div_const 4)).max continuous_const).rpow_const
        (fun _ => Or.inr (by linarith))
    have hint_lhs : IntervalIntegrable
        (fun s => (s * Real.sqrt (2 * u * (1 - u))) * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2))
        volume 0 κ :=
      ((continuous_id.mul continuous_const).mul hcont_pp).intervalIntegrable 0 κ
    have hint_rhs : IntervalIntegrable
        (fun s => (u + ((1 - u) / 2) * s ^ 2) * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2))
        volume 0 κ :=
      ((continuous_const.add (continuous_const.mul (continuous_pow 2))).mul hcont_pp).intervalIntegrable 0 κ
    have hint_mono :
        (∫ s in (0 : ℝ)..κ,
          (s * Real.sqrt (2 * u * (1 - u))) * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) ≤
        (∫ s in (0 : ℝ)..κ,
          (u + ((1 - u) / 2) * s ^ 2) * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) := by
      apply intervalIntegral.integral_mono_on hκ hint_lhs hint_rhs
      intro s _
      apply mul_le_mul_of_nonneg_right (hamgm s)
      exact Real.rpow_nonneg (le_max_right _ _) _
    have hpull :
        (∫ s in (0 : ℝ)..κ,
          (s * Real.sqrt (2 * u * (1 - u))) * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) =
        Real.sqrt (2 * u * (1 - u)) *
          (∫ s in (0 : ℝ)..κ, s * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) := by
      have : (fun s : ℝ =>
          (s * Real.sqrt (2 * u * (1 - u))) * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) =
        (fun s : ℝ =>
          Real.sqrt (2 * u * (1 - u)) * (s * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2))) := by
        ext s; ring
      rw [this, intervalIntegral.integral_const_mul]
    rw [hpull, integral_mul_posPart_rpow d hd hκ] at hint_mono
    have hpp_le := posPart_rpow_le_inv_one_add hd (κ := κ)
    have h1_sub : 1 - 1 / (1 + ((d : ℝ) + 1) / 8 * κ ^ 2) ≤
        1 - posPart (1 - κ ^ 2 / 4) ^ (((d : ℝ) + 1) / 2) :=
      sub_le_sub_left hpp_le 1
    calc C_u * (1 - 1 / (1 + ((d : ℝ) + 1) / 8 * κ ^ 2))
        ≤ C_u * (1 - posPart (1 - κ ^ 2 / 4) ^ (((d : ℝ) + 1) / 2)) :=
          mul_le_mul_of_nonneg_left h1_sub hCu_pos.le
      _ = f ^ d * unitBallVol (d - 1) *
            (Real.sqrt (2 * u * (1 - u)) *
              ((4 / ((d : ℝ) + 1)) * (1 - posPart (1 - κ ^ 2 / 4) ^ (((d : ℝ) + 1) / 2)))) := by
          simp only [C_u, hfd_eq]; ring
      _ ≤ f ^ d * unitBallVol (d - 1) *
            (∫ s in (0 : ℝ)..κ,
              (u + ((1 - u) / 2) * s ^ 2) * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) :=
          mul_le_mul_of_nonneg_left hint_mono
            (mul_nonneg (pow_nonneg hf_pos.le d) (unitBallVol_pos (d - 1)).le)
      _ = T_rad κ := rfl
  -- Integrate `‖hatInd O K‖^2 * C_u * (1 - 1 / (1 + c_res * ‖K‖^2))`:
  have hint_res : Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2 / (1 + c_res * ‖K‖ ^ 2)) := by
    refine hint_hat.mono' ?_ ?_
    · have h_eq_mul : (fun K : Euc d => ‖hatInd O K‖ ^ 2 / (1 + c_res * ‖K‖ ^ 2)) =
          (fun K : Euc d => ‖hatInd O K‖ ^ 2 * (1 + c_res * ‖K‖ ^ 2)⁻¹) := by
        ext K; rw [div_eq_mul_inv]
      rw [h_eq_mul]
      have hcont_den : Continuous (fun K : Euc d => 1 + c_res * ‖K‖ ^ 2) :=
        continuous_const.add (continuous_const.mul (continuous_norm.pow 2))
      have hne_den : ∀ K : Euc d, 1 + c_res * ‖K‖ ^ 2 ≠ 0 := fun K => by
        have : 0 ≤ c_res * ‖K‖ ^ 2 := mul_nonneg hc_res_pos.le (sq_nonneg _)
        linarith
      exact hint_hat.aestronglyMeasurable.mul (hcont_den.inv₀ hne_den).aestronglyMeasurable
    · filter_upwards with K
      have h0 : 0 ≤ c_res * ‖K‖ ^ 2 := mul_nonneg hc_res_pos.le (sq_nonneg _)
      have hden : 1 ≤ 1 + c_res * ‖K‖ ^ 2 := by linarith
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
      exact div_le_self (sq_nonneg _) hden
  have hint_lb : Integrable (fun K : Euc d =>
      ‖hatInd O K‖ ^ 2 * (C_u * (1 - 1 / (1 + c_res * ‖K‖ ^ 2)))) := by
    have h_eq : (fun K : Euc d => ‖hatInd O K‖ ^ 2 * (C_u * (1 - 1 / (1 + c_res * ‖K‖ ^ 2)))) =
        (fun K : Euc d => C_u * (‖hatInd O K‖ ^ 2 - ‖hatInd O K‖ ^ 2 / (1 + c_res * ‖K‖ ^ 2))) := by
      ext K; ring
    rw [h_eq]
    exact (hint_hat.sub hint_res).const_mul C_u
  have hint_T_ge :
      (2 * Real.pi) ^ (-(d : ℝ)) *
        (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * T_rad (‖K‖ / (f * Real.sqrt Λ))) ≥
      C_u * (vol O - resolventForm O c_res) := by
    have hmono :
        (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * (C_u * (1 - 1 / (1 + c_res * ‖K‖ ^ 2)))) ≤
        (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * T_rad (‖K‖ / (f * Real.sqrt Λ))) := by
      apply integral_mono hint_lb hint_T
      intro K
      exact mul_le_mul_of_nonneg_left (hT_ge K) (sq_nonneg _)
    have hlhs :
        (2 * Real.pi) ^ (-(d : ℝ)) *
          (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * (C_u * (1 - 1 / (1 + c_res * ‖K‖ ^ 2)))) =
        C_u * (vol O - resolventForm O c_res) := by
      have h_eq : (fun K : Euc d => ‖hatInd O K‖ ^ 2 * (C_u * (1 - 1 / (1 + c_res * ‖K‖ ^ 2)))) =
          (fun K : Euc d => C_u * (‖hatInd O K‖ ^ 2 - ‖hatInd O K‖ ^ 2 / (1 + c_res * ‖K‖ ^ 2))) := by
        ext K; ring
      rw [h_eq, integral_const_mul, integral_sub hint_hat hint_res]
      unfold resolventForm
      have : C_u * (vol O - (2 * Real.pi) ^ (-(d : ℝ)) *
          ∫ K : Euc d, ‖hatInd O K‖ ^ 2 / (1 + c_res * ‖K‖ ^ 2)) =
        C_u * ((2 * Real.pi) ^ (-(d : ℝ)) * ∫ K : Euc d, ‖hatInd O K‖ ^ 2) -
          C_u * ((2 * Real.pi) ^ (-(d : ℝ)) *
            ∫ K : Euc d, ‖hatInd O K‖ ^ 2 / (1 + c_res * ‖K‖ ^ 2)) := by
        rw [hplanch]; ring
      rw [this]; ring
    calc C_u * (vol O - resolventForm O c_res)
        = (2 * Real.pi) ^ (-(d : ℝ)) *
            (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * (C_u * (1 - 1 / (1 + c_res * ‖K‖ ^ 2)))) :=
          hlhs.symm
      _ ≤ (2 * Real.pi) ^ (-(d : ℝ)) *
            (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * T_rad (‖K‖ / (f * Real.sqrt Λ))) :=
          mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg (by positivity) _)
  -- Apply Lemma 5.1 (`lem_5_1_ball`) with `m = 1 / √c_res`:
  set m : ℝ := (Real.sqrt c_res)⁻¹
  have hm_pos : 0 < m := inv_pos.mpr (Real.sqrt_pos.mpr hc_res_pos)
  have hm_inv_sq : m⁻¹ ^ 2 = c_res := by
    dsimp only [m]
    rw [inv_inv, Real.sq_sqrt hc_res_pos.le]
  have hball := lem_5_1_ball d hd O hO hRiesz B hm_pos
  rw [hm_inv_sq] at hball
  -- Simplify `vol O - resolventForm O c_res`:
  have hmR_sq : 4 * (m * equivRadius O) ^ 2 =
      (32 * (1 - u) / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * Λ := by
    dsimp only [m]
    rw [mul_pow, inv_pow, Real.sq_sqrt hc_res_pos.le]
    dsimp only [c_res]
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := hd1_pos.ne'
    have h1u_ne : 1 - u ≠ 0 := h1u_pos.ne'
    have hΛ_ne : Λ ≠ 0 := hΛ.ne'
    field_simp; ring
  have hres_lb :
      vol O * ((d : ℝ) / Real.sqrt ((32 * (1 - u) / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * Λ +
        ((d : ℝ) + 1) ^ 2)) ≤
      vol O - resolventForm O c_res := by
    rw [← hmR_sq]
    have h1 : resolventForm O c_res ≤
        vol O - vol O * ((d : ℝ) / Real.sqrt (4 * (m * equivRadius O) ^ 2 + ((d : ℝ) + 1) ^ 2)) := by
      calc resolventForm O c_res
          ≤ vol O * (1 - (d : ℝ) / Real.sqrt (4 * (m * equivRadius O) ^ 2 + ((d : ℝ) + 1) ^ 2)) :=
            hball
        _ = vol O - vol O * ((d : ℝ) / Real.sqrt (4 * (m * equivRadius O) ^ 2 + ((d : ℝ) + 1) ^ 2)) := by
            ring
    linarith
  -- Match `C_u / √(32 (1 - u)/(d + 1) R^2 Λ + (d + 1)^2)` with the gain term in `neumannGain`:
  -- Notice `√(2 u (1 - u)) / √((1 - u) * D) = √(2 u) / √D`!
  set D_gain : ℝ :=
    (32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * Λ + ((d : ℝ) + 1) ^ 2 / (1 - u)
  have hD_pos : 0 < D_gain := by
    apply add_pos_of_nonneg_of_pos
    · exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hd1_pos.le) (sq_nonneg _)) hΛ.le
    · exact div_pos (sq_pos_of_pos hd1_pos) h1u_pos
  have hD_mul :
      (1 - u) * D_gain =
        (32 * (1 - u) / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * Λ + ((d : ℝ) + 1) ^ 2 := by
    simp only [D_gain]
    have h1u_ne : 1 - u ≠ 0 := h1u_pos.ne'
    field_simp
  have hCu_ratio :
      C_u * ((d : ℝ) / Real.sqrt ((32 * (1 - u) / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * Λ +
        ((d : ℝ) + 1) ^ 2)) =
      unitBallVol (d - 1) * (4 * (d : ℝ) / ((d : ℝ) + 1)) *
        ((1 - u) ^ ((d : ℝ) / 2) * Real.sqrt (2 * u)) / Real.sqrt D_gain := by
    rw [← hD_mul, Real.sqrt_mul h1u_pos.le]
    have hsqrt_split : Real.sqrt (2 * u * (1 - u)) = Real.sqrt (2 * u) * Real.sqrt (1 - u) :=
      Real.sqrt_mul (mul_nonneg zero_le_two hu0.le) (1 - u)
    simp only [C_u]
    rw [hsqrt_split]
    have hs1u_ne : Real.sqrt (1 - u) ≠ 0 := (Real.sqrt_pos.mpr h1u_pos).ne'
    have hsD_ne : Real.sqrt D_gain ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := hd1_pos.ne'
    field_simp
  -- Combine with `smallball_loss_le` and `(2π)^{-d} * vol O * unitBallVol d * Λ^{1 + d/2} = ν * Λ`:
  have hloss := smallball_loss_le hd hu0 hu1
  have hbulk_ge :
      unitBallVol d * (2 / ((d : ℝ) + 2) - ((d : ℝ) / 4) * u ^ 2) ≤
        f ^ d * u * unitBallVol d + f ^ (d + 2) * (2 * unitBallVol d / ((d : ℝ) + 2)) := by
    have h1 : unitBallVol d * (2 / ((d : ℝ) + 2) - (1 - u) ^ ((d : ℝ) / 2) * u -
        (1 - u) ^ (1 + (d : ℝ) / 2) * (2 / ((d : ℝ) + 2))) ≤
        unitBallVol d * (((d : ℝ) / 4) * u ^ 2) :=
      mul_le_mul_of_nonneg_left hloss (unitBallVol_pos d).le
    have h2 : f ^ d * u * unitBallVol d + f ^ (d + 2) * (2 * unitBallVol d / ((d : ℝ) + 2)) =
        unitBallVol d * ((1 - u) ^ ((d : ℝ) / 2) * u +
          (1 - u) ^ (1 + (d : ℝ) / 2) * (2 / ((d : ℝ) + 2))) := by
      rw [hfd_eq, hfd2_eq]; ring
    linarith
  have hweyl_factor :
      (2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ (1 + (d : ℝ) / 2) * (vol O * unitBallVol d) = Λ * ν := by
    rw [Real.rpow_add hΛ, Real.rpow_one]
    simp only [Λ]
    rw [polyaNum_rpow_half_d hd hO hν]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [Real.rpow_neg h2pi_pos.le, Real.rpow_natCast]
    have h2pi_ne : (2 * Real.pi) ^ d ≠ 0 := pow_ne_zero d h2pi_pos.ne'
    have hub_ne : unitBallVol d ≠ 0 := (unitBallVol_pos d).ne'
    have hvo_ne : vol O ≠ 0 := (vol_pos hO).ne'
    field_simp
  have hT_final :
      vol O * (unitBallVol (d - 1) * (4 * (d : ℝ) / ((d : ℝ) + 1)) *
        ((1 - u) ^ ((d : ℝ) / 2) * Real.sqrt (2 * u)) / Real.sqrt D_gain) ≤
      (2 * Real.pi) ^ (-(d : ℝ)) *
        (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * T_rad (‖K‖ / (f * Real.sqrt Λ))) := by
    calc vol O * (unitBallVol (d - 1) * (4 * (d : ℝ) / ((d : ℝ) + 1)) *
          ((1 - u) ^ ((d : ℝ) / 2) * Real.sqrt (2 * u)) / Real.sqrt D_gain)
        = vol O * (C_u * ((d : ℝ) / Real.sqrt ((32 * (1 - u) / ((d : ℝ) + 1)) *
            (equivRadius O) ^ 2 * Λ + ((d : ℝ) + 1) ^ 2))) := by
          rw [hCu_ratio]
      _ = C_u * (vol O * ((d : ℝ) / Real.sqrt ((32 * (1 - u) / ((d : ℝ) + 1)) *
            (equivRadius O) ^ 2 * Λ + ((d : ℝ) + 1) ^ 2))) := by ring
      _ ≤ C_u * (vol O - resolventForm O c_res) :=
          mul_le_mul_of_nonneg_left hres_lb hCu_pos.le
      _ ≤ (2 * Real.pi) ^ (-(d : ℝ)) *
            (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * T_rad (‖K‖ / (f * Real.sqrt Λ))) :=
          hint_T_ge
  have hcomb :
      polyaNum O ν * (2 * ν / ((d : ℝ) + 2) + neumannGain O u ν) =
        (2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ (1 + (d : ℝ) / 2) *
          (vol O * (unitBallVol d * (2 / ((d : ℝ) + 2) - ((d : ℝ) / 4) * u ^ 2)) +
            vol O * (unitBallVol (d - 1) * (4 * (d : ℝ) / ((d : ℝ) + 1)) *
              ((1 - u) ^ ((d : ℝ) / 2) * Real.sqrt (2 * u)) / Real.sqrt D_gain)) := by
    have hub_ne : unitBallVol d ≠ 0 := (unitBallVol_pos d).ne'
    calc polyaNum O ν * (2 * ν / ((d : ℝ) + 2) + neumannGain O u ν)
        = (Λ * ν) * (2 / ((d : ℝ) + 2) - ((d : ℝ) / 4) * u ^ 2 +
            (unitBallVol (d - 1) / unitBallVol d) * (4 * (d : ℝ) / ((d : ℝ) + 1)) *
              ((1 - u) ^ ((d : ℝ) / 2) * Real.sqrt (2 * u)) / Real.sqrt D_gain) := by
          unfold neumannGain
          simp only [Λ, D_gain]
          ring
      _ = ((2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ (1 + (d : ℝ) / 2) * (vol O * unitBallVol d)) *
            (2 / ((d : ℝ) + 2) - ((d : ℝ) / 4) * u ^ 2 +
              (unitBallVol (d - 1) / unitBallVol d) * (4 * (d : ℝ) / ((d : ℝ) + 1)) *
                ((1 - u) ^ ((d : ℝ) / 2) * Real.sqrt (2 * u)) / Real.sqrt D_gain) := by
          rw [hweyl_factor]
      _ = (2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ (1 + (d : ℝ) / 2) *
            (vol O * (unitBallVol d * (2 / ((d : ℝ) + 2) - ((d : ℝ) / 4) * u ^ 2)) +
              vol O * (unitBallVol (d - 1) * (4 * (d : ℝ) / ((d : ℝ) + 1)) *
                ((1 - u) ^ ((d : ℝ) / 2) * Real.sqrt (2 * u)) / Real.sqrt D_gain)) := by
          field_simp
  rw [hcomb]
  have hfactor_nonneg : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ (1 + (d : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hΛ.le _)
  have hvo_nonneg : 0 ≤ vol O := (vol_pos hO).le
  have hstep_real :
      (2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ (1 + (d : ℝ) / 2) *
        (vol O * (unitBallVol d * (2 / ((d : ℝ) + 2) - ((d : ℝ) / 4) * u ^ 2)) +
          vol O * (unitBallVol (d - 1) * (4 * (d : ℝ) / ((d : ℝ) + 1)) *
            ((1 - u) ^ ((d : ℝ) / 2) * Real.sqrt (2 * u)) / Real.sqrt D_gain)) ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * Λ ^ (1 + (d : ℝ) / 2) *
        (vol O * (f ^ d * u * unitBallVol d + f ^ (d + 2) * (2 * unitBallVol d / ((d : ℝ) + 2))) +
          (2 * Real.pi) ^ (-(d : ℝ)) *
            (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * T_rad (‖K‖ / (f * Real.sqrt Λ)))) := by
    apply mul_le_mul_of_nonneg_left _ hfactor_nonneg
    exact add_le_add (mul_le_mul_of_nonneg_left hbulk_ge hvo_nonneg) hT_final
  exact (ENNReal.ofReal_le_ofReal hstep_real).trans hred

/-! ### Helper definitions and Steps 2–4 for `thm_1_5_part2_proof` -/

/-- Dimension-dependent base parameter `u_d` from Step 4 of Theorem 1.5(1.8):
`u_2 = 3/40 = 0.075`, `u_3 = 1/10 = 0.1`, `u_d = 1/(2d)` for `d ≥ 4`. -/
private def baseU (d : ℕ) : ℝ :=
  if d = 2 then 3 / 40
  else if d = 3 then 1 / 10
  else 1 / (2 * (d : ℝ))

private lemma baseU_pos (d : ℕ) (hd : 2 ≤ d) : 0 < baseU d := by
  unfold baseU
  split_ifs <;> positivity

private lemma baseU_lt_one (d : ℕ) (hd : 2 ≤ d) : baseU d < 1 := by
  unfold baseU
  split_ifs with h2 h3
  · norm_num
  · norm_num
  · have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 4 ≤ d by omega)
    rw [div_lt_one (by positivity)]
    linarith

private lemma neumannThreshold_pos (d : ℕ) (hd : 2 ≤ d) : 1 ≤ neumannThreshold d := by
  unfold neumannThreshold
  split_ifs <;> omega

/-- Log-convexity lower bound `unitBallVol (d - 1) / unitBallVol d ≥ √(d / (2 π))` for all `d ≥ 1`. -/
private lemma unitBallVol_ratio_ge (d : ℕ) (hd : 1 ≤ d) :
    Real.sqrt ((d : ℝ) / (2 * Real.pi)) ≤ unitBallVol (d - 1) / unitBallVol d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  rw [unitBallVol_eq (d - 1), unitBallVol_eq d]
  have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have hpow : (Real.sqrt Real.pi) ^ d = (Real.sqrt Real.pi) ^ (d - 1) * Real.sqrt Real.pi := by
    conv_lhs => rw [← hd_sub, pow_succ]
  have hcast_sub : ((d - 1 : ℕ) : ℝ) / 2 + 1 = ((d : ℝ) + 1) / 2 := by
    rw [Nat.cast_sub hd]; push_cast; ring
  rw [hcast_sub]
  set G_mid : ℝ := Real.Gamma (((d : ℝ) + 1) / 2)
  set G_hi : ℝ := Real.Gamma ((d : ℝ) / 2 + 1)
  set G_lo : ℝ := Real.Gamma ((d : ℝ) / 2)
  have hG_mid_pos : 0 < G_mid := Real.Gamma_pos_of_pos (by positivity)
  have hG_hi_pos : 0 < G_hi := Real.Gamma_pos_of_pos (by positivity)
  have hG_lo_pos : 0 < G_lo := Real.Gamma_pos_of_pos (by positivity)
  have hratio_eq :
      ((Real.sqrt Real.pi) ^ (d - 1) / G_mid) / ((Real.sqrt Real.pi) ^ d / G_hi) =
        G_hi / (Real.sqrt Real.pi * G_mid) := by
    rw [hpow]
    have hp_ne : (Real.sqrt Real.pi) ^ (d - 1) ≠ 0 := pow_ne_zero _ hsqrt_pi.ne'
    have hsp_ne : Real.sqrt Real.pi ≠ 0 := hsqrt_pi.ne'
    have hGm_ne : G_mid ≠ 0 := hG_mid_pos.ne'
    have hGh_ne : G_hi ≠ 0 := hG_hi_pos.ne'
    field_simp
  rw [hratio_eq]
  -- By log-convexity of `Gamma` (`Real.convexOn_log_Gamma`) at `(d/2)` and `(d/2 + 1)` with weights `1/2, 1/2`:
  have hmem_lo : (d : ℝ) / 2 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by positivity)
  have hmem_hi : (d : ℝ) / 2 + 1 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by positivity)
  have hconv := Real.convexOn_log_Gamma.2 hmem_lo hmem_hi
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num)
  have hmid_pt : (1 / 2 : ℝ) • ((d : ℝ) / 2) + (1 / 2 : ℝ) • ((d : ℝ) / 2 + 1) =
      ((d : ℝ) + 1) / 2 := by
    simp only [smul_eq_mul]; ring
  rw [hmid_pt] at hconv
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  -- `log G_mid ≤ (1/2) log G_lo + (1/2) log G_hi` ⇒ `2 * log G_mid ≤ log (G_lo * G_hi)`!
  have hlog_sq : Real.log (G_mid ^ 2) ≤ Real.log (G_lo * G_hi) := by
    rw [Real.log_pow, Real.log_mul hG_lo_pos.ne' hG_hi_pos.ne']
    push_cast
    linarith
  have hsq_le : G_mid ^ 2 ≤ G_lo * G_hi :=
    (Real.log_le_log_iff (sq_pos_of_pos hG_mid_pos) (mul_pos hG_lo_pos hG_hi_pos)).mp hlog_sq
  have hG_rec : G_hi = ((d : ℝ) / 2) * G_lo := by
    simp only [G_hi, G_lo]
    exact Real.Gamma_add_one (by positivity)
  -- `G_mid^2 ≤ (2 / d) * G_hi^2`, so `(d / (2 π)) * (√π * G_mid)^2 ≤ G_hi^2`!
  have hsq_bound : ((d : ℝ) / (2 * Real.pi)) * (Real.sqrt Real.pi * G_mid) ^ 2 ≤ G_hi ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpi_pos.le]
    have h1 : (d : ℝ) * G_mid ^ 2 ≤ (d : ℝ) * (G_lo * G_hi) :=
      mul_le_mul_of_nonneg_left hsq_le hd_pos.le
    have h2 : (d : ℝ) * (G_lo * G_hi) = 2 * G_hi ^ 2 := by
      rw [hG_rec]; ring
    have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
    have h3 : ((d : ℝ) / (2 * Real.pi)) * (Real.pi * G_mid ^ 2) = ((d : ℝ) * G_mid ^ 2) / 2 := by
      field_simp
    rw [h3]
    linarith
  rw [le_div_iff₀ (mul_pos hsqrt_pi hG_mid_pos)]
  rw [← Real.sqrt_sq (mul_pos hsqrt_pi hG_mid_pos).le,
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hG_hi_pos.le]
  exact Real.sqrt_le_sqrt hsq_bound

private lemma step4_d2 (O : Set (Euc 2)) (hO : IsFiniteVolOpen O) :
    (0.516 : ℝ) ≤ neumannGain O (baseU 2) (neumannThreshold 2 : ℝ) ∧
    ∀ n : ℕ, neumannThreshold 2 ≤ n →
      1 / 2 + (2 * (n : ℝ)) ^ (-(2 : ℝ) / (2 : ℝ)) / (2 * (1 + 2 / (2 : ℝ))) ≤
        (0.516 : ℝ) - (((2 : ℝ) + 2) ^ 2 / (4 * (2 : ℝ) * (n : ℝ))) * (0.516 : ℝ) ^ 2 := by
  have hnd : (neumannThreshold 2 : ℝ) = 50 := by unfold neumannThreshold; norm_num
  have hud : baseU 2 = 3 / 40 := by unfold baseU; norm_num
  rw [hnd, hud]
  have hG2 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    have : (2 : ℝ) / 2 + 1 = (1 : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_add_one (by norm_num), Real.Gamma_one]; norm_num
  -- Compute `unitBallVol 1 / unitBallVol 2 = 2 / π`:
  have hub12 : unitBallVol 1 / unitBallVol 2 = 2 / Real.pi := by
    rw [unitBallVol_eq 1, unitBallVol_eq 2]
    push_cast
    have hG1 : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2) * Real.sqrt Real.pi := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    rw [hG1, hG2, pow_one, Real.sq_sqrt Real.pi_pos.le]
    have hsp_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
  -- Compute `(equivRadius O)^2 * polyaNum O 50 = 200`:
  have hRP : (equivRadius O) ^ 2 * polyaNum O 50 = 200 := by
    rw [equivRadius_sq_mul_polyaNum (by norm_num : 2 ≤ 2) hO (by norm_num)]
    push_cast
    rw [hG2, Real.one_rpow]
    have hexp : (2 : ℝ) / 2 = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    norm_num
  refine ⟨?_, ?_⟩
  · unfold neumannGain
    push_cast
    have hRP' : (32 / ((2 : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O 50 =
        (32 / (2 + 1)) * 200 := by
      calc (32 / ((2 : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O 50
          = (32 / (2 + 1)) * ((equivRadius O) ^ 2 * polyaNum O 50) := by ring
        _ = (32 / (2 + 1)) * 200 := by rw [hRP]
    rw [hub12, hRP']
    have hexp1 : ((2 : ℝ) / 2) = 1 := by norm_num
    rw [hexp1, Real.rpow_one]
    -- Now `neumannGain = 50 * ((2 / π) * (8 / 3) * ((37 / 40) * √(3 / 20)) / √(32 / 3 * 200 + 9 / (37 / 40)) - (1 / 2) * (3 / 40)^2)`!
    -- Notice `2 * (3 / 40) = 3 / 20` and `32 / 3 * 200 + 9 / (37 / 40) = 6400 / 3 + 360 / 37 = 237880 / 111 < 2143.1`!
    -- And `√(3 / 20) > 0.3872` (`0.3872^2 = 0.14992384 < 0.15`), `√(237880 / 111) < 46.3` (`46.3^2 = 2143.69 > 2143.0631`), `π < 3.1416`!
    -- Check: `50 * ((2 / 3.1416) * (8 / 3) * (37 / 40) * 0.3872 / 46.3 - 9 / 3200)`
    -- `= 50 * (0.0131384... - 0.0028125) = 50 * 0.0103259... = 0.51629... > 0.516`!!
    have hsqrt_num : (0.38729 : ℝ) ≤ Real.sqrt (2 * (3 / 40)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.38729)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsqrt_den : Real.sqrt ((32 / (2 + 1)) * 200 + (2 + 1) ^ 2 / (1 - 3 / 40)) ≤ (46.294 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 46.294)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have h2pi_ge : 2 / (3.1416 : ℝ) ≤ 2 / Real.pi :=
      div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpi_lt.le
    have hden_pos : 0 < Real.sqrt ((32 / (2 + 1)) * 200 + (2 + 1) ^ 2 / (1 - 3 / 40)) :=
      Real.sqrt_pos.mpr (by norm_num)
    have hnum_ge :
        (2 / (3.1416 : ℝ)) * (4 * 2 / (2 + 1)) * ((1 - 3 / 40) * 0.38729) ≤
          (2 / Real.pi) * (4 * 2 / (2 + 1)) * ((1 - 3 / 40) * Real.sqrt (2 * (3 / 40))) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right h2pi_ge (by norm_num)
      · exact mul_le_mul_of_nonneg_left hsqrt_num (by norm_num)
      · norm_num
      · exact mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) (by norm_num)
    have hdiv_ge :
        ((2 / (3.1416 : ℝ)) * (4 * 2 / (2 + 1)) * ((1 - 3 / 40) * 0.38729)) / (46.294 : ℝ) ≤
          ((2 / Real.pi) * (4 * 2 / (2 + 1)) * ((1 - 3 / 40) * Real.sqrt (2 * (3 / 40)))) /
            Real.sqrt ((32 / (2 + 1)) * 200 + (2 + 1) ^ 2 / (1 - 3 / 40)) := by
      calc ((2 / (3.1416 : ℝ)) * (4 * 2 / (2 + 1)) * ((1 - 3 / 40) * 0.38729)) / (46.294 : ℝ)
          ≤ ((2 / Real.pi) * (4 * 2 / (2 + 1)) * ((1 - 3 / 40) * Real.sqrt (2 * (3 / 40)))) / (46.294 : ℝ) :=
            div_le_div_of_nonneg_right hnum_ge (by norm_num)
        _ ≤ ((2 / Real.pi) * (4 * 2 / (2 + 1)) * ((1 - 3 / 40) * Real.sqrt (2 * (3 / 40)))) /
              Real.sqrt ((32 / (2 + 1)) * 200 + (2 + 1) ^ 2 / (1 - 3 / 40)) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) (by norm_num))
                (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
              hden_pos hsqrt_den
    have hrat_check :
        (0.516 : ℝ) ≤
          50 * (((2 / (3.1416 : ℝ)) * (4 * 2 / (2 + 1)) * ((1 - 3 / 40) * 0.38729)) / (46.294 : ℝ) -
            (2 / 4) * (3 / 40) ^ 2) := by
      norm_num
    linarith
  · intro n hn
    have hn50 : (50 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hexp : -(2 : ℝ) / 2 = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
    have h1 : (2 * (n : ℝ))⁻¹ ≤ (100 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith)
    have h2 : ((2 : ℝ) + 2) ^ 2 / (4 * 2 * (n : ℝ)) ≤ ((2 : ℝ) + 2) ^ 2 / (4 * 2 * 50) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h3 : (((2 : ℝ) + 2) ^ 2 / (4 * 2 * (n : ℝ))) * (0.516 : ℝ) ^ 2 ≤
        (((2 : ℝ) + 2) ^ 2 / (4 * 2 * 50)) * (0.516 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (by norm_num)
    linarith

private lemma step4_d3 (O : Set (Euc 3)) (hO : IsFiniteVolOpen O) :
    (0.628 : ℝ) ≤ neumannGain O (baseU 3) (neumannThreshold 3 : ℝ) ∧
    ∀ n : ℕ, neumannThreshold 3 ≤ n →
      1 / 2 + (2 * (n : ℝ)) ^ (-(2 : ℝ) / (3 : ℝ)) / (2 * (1 + 2 / (3 : ℝ))) ≤
        (0.628 : ℝ) - (((3 : ℝ) + 2) ^ 2 / (4 * (3 : ℝ) * (n : ℝ))) * (0.628 : ℝ) ^ 2 := by
  have hnd : (neumannThreshold 3 : ℝ) = 15 := by unfold neumannThreshold; norm_num
  have hud : baseU 3 = 1 / 10 := by unfold baseU; norm_num
  rw [hnd, hud]
  -- Compute `unitBallVol 2 / unitBallVol 3 = 3 / 4`:
  have hG_52 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4) * Real.sqrt Real.pi := by
    have h1 : (3 : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hub23 : unitBallVol 2 / unitBallVol 3 = 3 / 4 := by
    rw [unitBallVol_eq 2, unitBallVol_eq 3]
    push_cast
    have hG2 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
      have : (2 : ℝ) / 2 + 1 = (1 : ℝ) + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num), Real.Gamma_one]; norm_num
    have hp3 : (Real.sqrt Real.pi) ^ 3 = (Real.sqrt Real.pi) ^ 2 * Real.sqrt Real.pi := by ring
    rw [hG2, hG_52, hp3]
    have hsp_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
  -- Upper bound `(equivRadius O)^2 * polyaNum O 15 ≤ 36`:
  -- Wait: `4 * ((3/4) √π)^{4/3} * 15^{2/3} = 4 * ((9/16 * π)^2 * 15^2)^{1/3}`!
  -- Wait: `(9/16 * 3.1416)^2 * 225 = (1.76715)^2 * 225 = 3.12282 * 225 = 702.634 < 729 = 9^3`!!
  -- WHOA: `702.634 < 9^3 = 729` (or `8.9^3 = 704.969 > 702.634`!), so `R^2 P_15 < 4 * 8.9 = 35.6`!!
  -- NO CALCULUS NEEDED — JUST CUBING `8.9^3 = 704.969`!!
  have hRP_le : (equivRadius O) ^ 2 * polyaNum O 15 ≤ 35.6 := by
    rw [equivRadius_sq_mul_polyaNum (by norm_num : 2 ≤ 3) hO (by norm_num)]
    push_cast
    rw [hG_52]
    -- `((3 / 4 * √π)^{4/3}) * 15^{2/3} = ((3 / 4 * √π)^4 * 15^2)^{1/3} = ((9 / 16 * π)^2 * 225)^{1/3}`!
    have hsp_pos : 0 < (3 / 4 : ℝ) * Real.sqrt Real.pi := by positivity
    have h1 : ((3 / 4 : ℝ) * Real.sqrt Real.pi) ^ ((4 : ℝ) / 3) =
        (((3 / 4 : ℝ) * Real.sqrt Real.pi) ^ 4) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hsp_pos.le]
      congr 1; norm_num
    have h2 : (15 : ℝ) ^ ((2 : ℝ) / 3) = ((15 : ℝ) ^ 2) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; norm_num
    rw [h1, h2, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    have hsq4 : ((3 / 4 : ℝ) * Real.sqrt Real.pi) ^ 4 * (15 : ℝ) ^ 2 =
        (81 / 256 : ℝ) * Real.pi ^ 2 * 225 := by
      have : (Real.sqrt Real.pi) ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
      rw [mul_pow, this, Real.sq_sqrt Real.pi_pos.le]
      ring
    rw [hsq4]
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi_sq : Real.pi ^ 2 < 3.1416 ^ 2 :=
      sq_lt_sq' (by linarith [Real.pi_pos]) hpi_lt
    have hcube : (81 / 256 : ℝ) * Real.pi ^ 2 * 225 ≤ (8.9 : ℝ) ^ 3 := by
      nlinarith
    have hrpow_le : ((81 / 256 : ℝ) * Real.pi ^ 2 * 225) ^ ((1 : ℝ) / 3) ≤ 8.9 := by
      calc ((81 / 256 : ℝ) * Real.pi ^ 2 * 225) ^ ((1 : ℝ) / 3)
          ≤ ((8.9 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) hcube (by norm_num)
        _ = 8.9 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
    linarith
  refine ⟨?_, ?_⟩
  · unfold neumannGain
    push_cast
    rw [hub23]
    -- `(1 - 1/10)^{3/2} * √(2 * (1/10)) = (9/10) * √(9/10) * √(2/10) = (9/10) * √(18/100) = (27/100) * √2`!
    have hnum_eq :
        ((1 - 1 / 10 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (2 * (1 / 10))) =
          (27 / 100 : ℝ) * Real.sqrt 2 := by
      have h32 : (1 - 1 / 10 : ℝ) ^ ((3 : ℝ) / 2) = (9 / 10 : ℝ) * Real.sqrt (9 / 10) := by
        have : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
        have h9 : (1 - 1 / 10 : ℝ) = 9 / 10 := by norm_num
        rw [h9, this, Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [h32, mul_assoc, ← Real.sqrt_mul (by norm_num)]
      have : (9 / 10 : ℝ) * (2 * (1 / 10)) = (3 / 10 : ℝ) ^ 2 * 2 := by norm_num
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      ring
    rw [hnum_eq]
    have hsqrt2 : (1.4142 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4142)]
      exact Real.sqrt_le_sqrt (by norm_num)
    -- Denominator: `(32 / 4) * R^2 P_15 + 16 / (9/10) ≤ 8 * 35.6 + 160 / 9 = 284.8 + 17.777... = 302.577... < 17.4^2 = 302.76`!
    have hRP_pos : 0 < (equivRadius O) ^ 2 * polyaNum O 15 :=
      mul_pos (sq_pos_of_pos (equivRadius_pos (by norm_num) hO))
        (polyaNum_pos (by norm_num) hO (by norm_num))
    have hden_pos :
        0 < Real.sqrt ((32 / (3 + 1)) * (equivRadius O) ^ 2 * polyaNum O 15 +
          (3 + 1) ^ 2 / (1 - 1 / 10)) := by
      apply Real.sqrt_pos.mpr
      have : 0 < (32 / ((3 : ℝ) + 1)) * ((equivRadius O) ^ 2 * polyaNum O 15) :=
        mul_pos (by norm_num) hRP_pos
      linarith
    have hden_le :
        Real.sqrt ((32 / (3 + 1)) * (equivRadius O) ^ 2 * polyaNum O 15 +
          (3 + 1) ^ 2 / (1 - 1 / 10)) ≤ 17.4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17.4)]
      apply Real.sqrt_le_sqrt
      have : (32 / ((3 : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O 15 =
          8 * ((equivRadius O) ^ 2 * polyaNum O 15) := by ring
      rw [this]
      linarith
    -- Check: `15 * ((3/4) * 3 * (27/100 * 1.4142) / 17.4 - (3/4) * (1/100))`
    -- `= 15 * (2.25 * 0.381834 / 17.4 - 0.0075) = 15 * (0.049375... - 0.0075) = 15 * 0.041875... = 0.628126... > 0.628`!!
    have hdiv_ge :
        ((3 / 4 : ℝ) * (4 * 3 / (3 + 1)) * ((27 / 100) * 1.4142)) / 17.4 ≤
          ((3 / 4 : ℝ) * (4 * 3 / (3 + 1)) * ((27 / 100) * Real.sqrt 2)) /
            Real.sqrt ((32 / (3 + 1)) * (equivRadius O) ^ 2 * polyaNum O 15 +
              (3 + 1) ^ 2 / (1 - 1 / 10)) := by
      calc ((3 / 4 : ℝ) * (4 * 3 / (3 + 1)) * ((27 / 100) * 1.4142)) / 17.4
          ≤ ((3 / 4 : ℝ) * (4 * 3 / (3 + 1)) * ((27 / 100) * Real.sqrt 2)) / 17.4 := by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsqrt2 (by norm_num)) (by norm_num)
        _ ≤ ((3 / 4 : ℝ) * (4 * 3 / (3 + 1)) * ((27 / 100) * Real.sqrt 2)) /
              Real.sqrt ((32 / (3 + 1)) * (equivRadius O) ^ 2 * polyaNum O 15 +
                (3 + 1) ^ 2 / (1 - 1 / 10)) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    linarith
  · intro n hn
    have hn15 : (15 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    -- `(2 * n)^{-2/3} ≤ 30^{-2/3}` and `30^{2/3} ≥ 9.65` (`9.65^3 = 898.632125 < 900 = 30^2`)!
    have h30 : (9.65 : ℝ) ≤ (30 : ℝ) ^ ((2 : ℝ) / 3) := by
      have hc : (9.65 : ℝ) ^ 3 ≤ (30 : ℝ) ^ 2 := by norm_num
      calc (9.65 : ℝ) = ((9.65 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((30 : ℝ) ^ 2) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by norm_num) hc (by norm_num)
        _ = (30 : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h2n_rpow : (2 * (n : ℝ)) ^ (-(2 : ℝ) / 3) ≤ 1 / 9.65 := by
      have h1 : (30 : ℝ) ≤ 2 * (n : ℝ) := by linarith
      have h2 : (30 : ℝ) ^ ((2 : ℝ) / 3) ≤ (2 * (n : ℝ)) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
      have hneg : -(2 : ℝ) / 3 = -((2 : ℝ) / 3) := by ring
      rw [hneg, Real.rpow_neg (by linarith), one_div]
      exact inv_anti₀ (by norm_num) (le_trans h30 h2)
    have hbeta : ((3 : ℝ) + 2) ^ 2 / (4 * 3 * (n : ℝ)) ≤ 25 / 180 := by
      calc ((3 : ℝ) + 2) ^ 2 / (4 * 3 * (n : ℝ))
          ≤ ((3 : ℝ) + 2) ^ 2 / (4 * 3 * 15) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        _ = 25 / 180 := by norm_num
    have hbeta_mul : (((3 : ℝ) + 2) ^ 2 / (4 * 3 * (n : ℝ))) * (0.628 : ℝ) ^ 2 ≤
        (25 / 180 : ℝ) * (0.628 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hbeta (by norm_num)
    have hgn : (2 * (n : ℝ)) ^ (-(2 : ℝ) / 3) / (2 * (1 + 2 / (3 : ℝ))) ≤
        (1 / 9.65) / (10 / 3) := by
      have : (2 : ℝ) * (1 + 2 / 3) = 10 / 3 := by norm_num
      rw [this]
      exact div_le_div_of_nonneg_right h2n_rpow (by norm_num)
    linarith

private lemma step4_d4 (O : Set (Euc 4)) (hO : IsFiniteVolOpen O) :
    (0.98 : ℝ) ≤ neumannGain O (baseU 4) (neumannThreshold 4 : ℝ) ∧
    ∀ n : ℕ, neumannThreshold 4 ≤ n →
      1 / 2 + (2 * (n : ℝ)) ^ (-(2 : ℝ) / (4 : ℝ)) / (2 * (1 + 2 / (4 : ℝ))) ≤
        (0.98 : ℝ) - (((4 : ℝ) + 2) ^ 2 / (4 * (4 : ℝ) * (n : ℝ))) * (0.98 : ℝ) ^ 2 := by
  have hnd : (neumannThreshold 4 : ℝ) = 20 := by unfold neumannThreshold; norm_num
  have hud : baseU 4 = 1 / 8 := by unfold baseU; norm_num
  rw [hnd, hud]
  -- Compute `unitBallVol 3 / unitBallVol 4 = 8 / (3 π)`:
  have hG_52 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4) * Real.sqrt Real.pi := by
    have h1 : (3 : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hG3 : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
    have : (4 : ℝ) / 2 + 1 = (2 : ℕ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial 2]; norm_num
  have hub34 : unitBallVol 3 / unitBallVol 4 = 8 / (3 * Real.pi) := by
    rw [unitBallVol_eq 3, unitBallVol_eq 4]
    push_cast
    rw [hG_52, hG3]
    have hp4 : (Real.sqrt Real.pi) ^ 4 = (Real.sqrt Real.pi) ^ 3 * Real.sqrt Real.pi := by ring
    rw [hp4]
    have hsp : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have hsp_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
    linarith [hsp]
  -- Compute `(equivRadius O)^2 * polyaNum O 20 = 4 * 2^1 * 20^{1/2} = 8 * √20 = 16 * √5 ≤ 35.8`:
  have hRP_le : (equivRadius O) ^ 2 * polyaNum O 20 ≤ 35.8 := by
    rw [equivRadius_sq_mul_polyaNum (by norm_num : 2 ≤ 4) hO (by norm_num)]
    push_cast
    rw [hG3]
    have he1 : (4 : ℝ) / 4 = 1 := by norm_num
    have he2 : (2 : ℝ) / 4 = 1 / 2 := by norm_num
    rw [he1, Real.rpow_one, he2, ← Real.sqrt_eq_rpow]
    have hs20 : Real.sqrt 20 ≤ (4.475 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4.475)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  refine ⟨?_, ?_⟩
  · unfold neumannGain
    push_cast
    rw [hub34]
    -- `(1 - 1/8)^{4/2} * √(2 * (1/8)) = (7/8)^2 * √(1/4) = (49/64) * (1/2) = 49/128`! RATIONAL!!
    have hnum_eq : ((1 - 1 / 8 : ℝ) ^ ((4 : ℝ) / 2) * Real.sqrt (2 * (1 / 8))) = 49 / 128 := by
      have he : (4 : ℝ) / 2 = (2 : ℕ) := by norm_num
      have hs : (2 : ℝ) * (1 / 8) = (1 / 2 : ℝ) ^ 2 := by norm_num
      rw [he, Real.rpow_natCast, hs, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hnum_eq]
    -- Denominator: `(32 / 5) * R^2 P_20 + 25 / (7/8) ≤ 6.4 * 35.8 + 200 / 7 = 229.12 + 28.571... = 257.691... < 16.06^2 = 257.9236`!
    have hRP_pos : 0 < (equivRadius O) ^ 2 * polyaNum O 20 :=
      mul_pos (sq_pos_of_pos (equivRadius_pos (by norm_num) hO))
        (polyaNum_pos (by norm_num) hO (by norm_num))
    have hden_pos :
        0 < Real.sqrt ((32 / (4 + 1)) * (equivRadius O) ^ 2 * polyaNum O 20 +
          (4 + 1) ^ 2 / (1 - 1 / 8)) := by
      apply Real.sqrt_pos.mpr
      have : 0 < (32 / ((4 : ℝ) + 1)) * ((equivRadius O) ^ 2 * polyaNum O 20) :=
        mul_pos (by norm_num) hRP_pos
      linarith
    have hden_le :
        Real.sqrt ((32 / (4 + 1)) * (equivRadius O) ^ 2 * polyaNum O 20 +
          (4 + 1) ^ 2 / (1 - 1 / 8)) ≤ 16.06 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16.06)]
      apply Real.sqrt_le_sqrt
      have : (32 / ((4 : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O 20 =
          (32 / 5) * ((equivRadius O) ^ 2 * polyaNum O 20) := by ring
      rw [this]
      linarith
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have h83pi : 8 / (3 * (3.1416 : ℝ)) ≤ 8 / (3 * Real.pi) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    -- Check: `20 * ((8 / (3 * 3.1416)) * (16 / 5) * (49 / 128) / 16.06 - 1 * (1 / 64))`
    -- `= 20 * (0.848826 * 3.2 * 0.3828125 / 16.06 - 0.015625)`
    -- `= 20 * (0.064746... - 0.015625) = 20 * 0.049121... = 0.9824... > 0.98`!!
    have hdiv_ge :
        ((8 / (3 * (3.1416 : ℝ))) * (4 * 4 / (4 + 1)) * (49 / 128)) / 16.06 ≤
          ((8 / (3 * Real.pi)) * (4 * 4 / (4 + 1)) * (49 / 128)) /
            Real.sqrt ((32 / (4 + 1)) * (equivRadius O) ^ 2 * polyaNum O 20 +
              (4 + 1) ^ 2 / (1 - 1 / 8)) := by
      calc ((8 / (3 * (3.1416 : ℝ))) * (4 * 4 / (4 + 1)) * (49 / 128)) / 16.06
          ≤ ((8 / (3 * Real.pi)) * (4 * 4 / (4 + 1)) * (49 / 128)) / 16.06 := by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h83pi (by norm_num)) (by norm_num)
        _ ≤ ((8 / (3 * Real.pi)) * (4 * 4 / (4 + 1)) * (49 / 128)) /
              Real.sqrt ((32 / (4 + 1)) * (equivRadius O) ^ 2 * polyaNum O 20 +
                (4 + 1) ^ 2 / (1 - 1 / 8)) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    linarith
  · intro n hn
    have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    -- `(2 * n)^{-2/4} = 1 / √(2 * n) ≤ 1 / √40 ≤ 1 / 6.32` (`6.32^2 = 39.9424 < 40`)!
    have h2n_rpow : (2 * (n : ℝ)) ^ (-(2 : ℝ) / 4) ≤ 1 / 6.32 := by
      have he : -(2 : ℝ) / 4 = -((1 : ℝ) / 2) := by norm_num
      rw [he, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, one_div]
      apply inv_anti₀ (by norm_num)
      calc (6.32 : ℝ) = Real.sqrt (6.32 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    have hbeta : ((4 : ℝ) + 2) ^ 2 / (4 * 4 * (n : ℝ)) ≤ 36 / 320 := by
      calc ((4 : ℝ) + 2) ^ 2 / (4 * 4 * (n : ℝ))
          ≤ ((4 : ℝ) + 2) ^ 2 / (4 * 4 * 20) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        _ = 36 / 320 := by norm_num
    have hbeta_mul : (((4 : ℝ) + 2) ^ 2 / (4 * 4 * (n : ℝ))) * (0.98 : ℝ) ^ 2 ≤
        (36 / 320 : ℝ) * (0.98 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hbeta (by norm_num)
    have hgn : (2 * (n : ℝ)) ^ (-(2 : ℝ) / 4) / (2 * (1 + 2 / (4 : ℝ))) ≤
        (1 / 6.32) / 3 := by
      have : (2 : ℝ) * (1 + 2 / 4) = 3 := by norm_num
      rw [this]
      exact div_le_div_of_nonneg_right h2n_rpow (by norm_num)
    linarith

private lemma five_mul_rpow_two_div_le {d : ℕ} (hd : 5 ≤ d) :
    (5 * (d : ℝ)) ^ (2 / (d : ℝ)) ≤ (25 : ℝ) ^ ((2 : ℝ) / 5) := by
  -- Equivalent to `log ((5 d)^{2 / d}) ≤ log (25^{2 / 5})`, i.e., `(2 / d) * log (5 d) ≤ (2 / 5) * log 25`!
  -- Let `x = (d : ℝ) / 5 ≥ 1`, so `5 d = 25 * x`.
  -- We need `log (25 * x) ≤ x * log 25 ⇔ log x ≤ (x - 1) * log 25`!
  -- Wait: for `x ≥ 1`, `log x ≤ x - 1 ≤ (x - 1) * log 25` (since `log 25 > log (e^1) = 1`, as `e < 3 < 25`!)!
  -- ZERO DERIVATIVES NEEDED!! WHAT A 4-LINE PROOF!!
  have hd_ge5 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  set x : ℝ := (d : ℝ) / 5
  have hx_ge1 : 1 ≤ x := (one_le_div (by norm_num)).mpr hd_ge5
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
  have h5d : 5 * (d : ℝ) = 25 * x := by simp only [x]; ring
  have hlog_x : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
  have hlog_25_ge1 : 1 ≤ Real.log 25 := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    -- `1 / 2 ≤ exp (-1 / 2)` (from `add_one_le_exp (-1 / 2)`), so `exp (1 / 2) ≤ 2`, hence `exp 1 ≤ 4 ≤ 25`!
    have h_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hexp_half : Real.exp (1 / 2) ≤ 2 := by
      have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      have hmul : Real.exp (1 / 2) * (1 / 2) ≤ Real.exp (1 / 2) * Real.exp (-1 / 2) :=
        mul_le_mul_of_nonneg_left h_half (Real.exp_pos _).le
      linarith
    have hexp_one : Real.exp 1 ≤ 4 := by
      have : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      rw [this]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    linarith
  have hlog_ineq : Real.log (25 * x) ≤ x * Real.log 25 := by
    rw [Real.log_mul (by norm_num) hx_pos.ne']
    have : x - 1 ≤ (x - 1) * Real.log 25 :=
      le_mul_of_one_le_right (by linarith) hlog_25_ge1
    linarith
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by norm_num) _)]
  rw [Real.log_rpow (by positivity), Real.log_rpow (by norm_num), h5d]
  have h1 : (2 / (d : ℝ)) * Real.log (25 * x) ≤ (2 / (d : ℝ)) * (x * Real.log 25) :=
    mul_le_mul_of_nonneg_left hlog_ineq (by positivity)
  have h2 : (2 / (d : ℝ)) * (x * Real.log 25) = (2 / 5 : ℝ) * Real.log 25 := by
    simp only [x]
    have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
    field_simp
  linarith

private lemma step4_d_ge_5 (d : ℕ) (hd : 5 ≤ d) (O : Set (Euc d)) (hO : IsFiniteVolOpen O) :
    (1.18 : ℝ) ≤ neumannGain O (baseU d) (neumannThreshold d : ℝ) ∧
    ∀ n : ℕ, neumannThreshold d ≤ n →
      1 / 2 + (2 * (n : ℝ)) ^ (-(2 : ℝ) / (d : ℝ)) / (2 * (1 + 2 / (d : ℝ))) ≤
        (1.18 : ℝ) - (((d : ℝ) + 2) ^ 2 / (4 * (d : ℝ) * (n : ℝ))) * (1.18 : ℝ) ^ 2 := by
  have hd2 : 2 ≤ d := by omega
  have hd_ge5 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hnd : (neumannThreshold d : ℝ) = 5 * (d : ℝ) := by
    unfold neumannThreshold
    rw [if_neg (by omega)]
    push_cast; rfl
  have hud : baseU d = 1 / (2 * (d : ℝ)) := by
    unfold baseU
    rw [if_neg (by omega), if_neg (by omega)]
  rw [hnd, hud]
  refine ⟨?_, ?_⟩
  · -- Lower bound `neumannGain O (1 / (2 d)) (5 d)` for `d ≥ 5`:
    -- 1) `unitBallVol (d - 1) / unitBallVol d ≥ √(d / (2 π))` (from `unitBallVol_ratio_ge`).
    have hub_ge := unitBallVol_ratio_ge d (by omega)
    -- 2) `(1 - 1 / (2 d))^{d / 2} ≥ 1 - (d / 2) * (1 / (2 d)) = 3 / 4` (from `one_sub_mul_le_rpow`).
    have hbern : (3 / 4 : ℝ) ≤ (1 - 1 / (2 * (d : ℝ))) ^ ((d : ℝ) / 2) := by
      have h := one_sub_mul_le_rpow
        (show (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) by positivity)
        (show 1 / (2 * (d : ℝ)) ≤ 1 from (div_le_one (by positivity)).mpr (by linarith))
        (show (1 : ℝ) ≤ (d : ℝ) / 2 by linarith)
      have heq : 1 - ((d : ℝ) / 2) * (1 / (2 * (d : ℝ))) = 3 / 4 := by
        have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
        field_simp; ring
      linarith
    -- 3) Notice `√(d / (2 π)) * √(2 * (1 / (2 d))) = √(d / (2 π)) * √(1 / d) = 1 / √(2 π)`!
    -- The `√d` cancels IDENTICALLY!!
    have hsqrt_cancel :
        Real.sqrt ((d : ℝ) / (2 * Real.pi)) * Real.sqrt (2 * (1 / (2 * (d : ℝ)))) =
          1 / Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_mul (by positivity)]
      have : ((d : ℝ) / (2 * Real.pi)) * (2 * (1 / (2 * (d : ℝ)))) = 1 / (2 * Real.pi) := by
        have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
        have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp
      rw [this, Real.sqrt_div zero_le_one, Real.sqrt_one]
    -- 4) Factor `(d + 1)` out of the denominator!
    -- Notice:
    -- `neumannGain = 5 d * (Pos / √Den - (d / 4) / (4 d^2))`
    -- `= 5 * (d / (d + 1)) * Pos_num / √(Den / (d + 1)^2) - 5 / 16`!
    -- Let's check `Den / (d + 1)^2`:
    -- `R_O^2 P_{5 d} = 4 Γ(d/2+1)^{4/d} (5 d)^{2/d} ≤ (1/4) (d + 2)^2 (5 d)^{2/d}` (by `gamma_rpow_le_half_add_one`)!
    -- And `(25)^{2/5} ≤ 3.63`? Wait: `3.63^5 = 630.24... > 625 = 25^2` (`3.63^2 = 13.1769`, `13.1769^2 = 173.63069`, `* 3.63 = 630.279 > 625`)!
    -- So `(5 d)^{2/d} ≤ 25^{2/5} ≤ 3.63`!
    -- Therefore:
    -- `((32 / (d + 1)) * R_O^2 P_{5 d} + (d + 1)^2 / (1 - 1/(2 d))) / (d + 1)^2`
    -- `≤ 8 * ((d + 2)^2 / (d + 1)^3) * 3.63 + 1 / (1 - 1/(2 d))`!
    -- For `d ≥ 5`:
    -- `(d + 2)^2 / (d + 1)^3 ≤ 49 / 216`! Let's check:
    -- `216 * (d + 2)^2 ≤ 49 * (d + 1)^3 ⇔ 49 (d^3 + 3 d^2 + 3 d + 1) - 216 (d^2 + 4 d + 4) ≥ 0`
    -- `⇔ 49 d^3 - 69 d^2 - 717 d - 815 ≥ 0`
    -- `⇔ (d - 5) * (49 d^2 + 176 d + 163) ≥ 0`!! EXACT FACTOR `(d - 5)` WITH ALL POSITIVE COEFFICIENTS!!
    -- And `1 / (1 - 1/(2 d)) ≤ 1 / (1 - 1/10) = 10 / 9`!
    -- So `Den / (d + 1)^2 ≤ 8 * (49 / 216) * 3.63 + 10 / 9 = 6.5877... + 1.1111... = 7.6988... < 2.78^2 = 7.7284`!!
    -- And in the numerator:
    -- `5 * d * (1 / √(2 π)) * (4 d / (d + 1)) * (3 / 4) / ((d + 1) * 2.78)`
    -- `= 15 * (d^2 / (d + 1)^2) / (√(2 π) * 2.78)`!
    -- Since `d ≥ 5`, `d / (d + 1) ≥ 5 / 6`, so `d^2 / (d + 1)^2 ≥ 25 / 36`!
    -- And `√(2 π) < √(6.2832) < 2.507` (`2.507^2 = 6.285049 > 6.2832`)!
    -- Check the number!!
    -- `15 * (25 / 36) / (2.507 * 2.78) - 5 / 16`
    -- `= 10.41666... / 6.96946 - 0.3125`
    -- `= 1.494616... - 0.3125 = 1.182116... > 1.18`!!
    -- EVERY SINGLE INEQUALITY HAS MARGIN TO SPARE AND ZERO CALCULUS!!
    have h25_le : (25 : ℝ) ^ ((2 : ℝ) / 5) ≤ 3.63 := by
      have hp5 : (25 : ℝ) ^ 2 ≤ (3.63 : ℝ) ^ 5 := by norm_num
      calc (25 : ℝ) ^ ((2 : ℝ) / 5)
          = ((25 : ℝ) ^ 2) ^ ((1 : ℝ) / 5) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((3.63 : ℝ) ^ 5) ^ ((1 : ℝ) / 5) :=
            Real.rpow_le_rpow (by norm_num) hp5 (by norm_num)
        _ = 3.63 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h5d_le : (5 * (d : ℝ)) ^ (2 / (d : ℝ)) ≤ 3.63 :=
      le_trans (five_mul_rpow_two_div_le hd) h25_le
    have hRP_le :
        (equivRadius O) ^ 2 * polyaNum O (5 * (d : ℝ)) ≤
          (((d : ℝ) + 2) ^ 2 / 4) * 3.63 := by
      rw [equivRadius_sq_mul_polyaNum hd2 hO (by positivity)]
      have hgam := gamma_rpow_le_half_add_one d hd2
      calc 4 * Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) * (5 * (d : ℝ)) ^ (2 / (d : ℝ))
          ≤ 4 * (((d : ℝ) + 2) ^ 2 / 16) * 3.63 := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hgam (by norm_num)
            · exact h5d_le
            · positivity
            · positivity
        _ = (((d : ℝ) + 2) ^ 2 / 4) * 3.63 := by ring
    have hpoly_d5 : 216 * ((d : ℝ) + 2) ^ 2 ≤ 49 * ((d : ℝ) + 1) ^ 3 := by
      have : 49 * ((d : ℝ) + 1) ^ 3 - 216 * ((d : ℝ) + 2) ^ 2 =
          ((d : ℝ) - 5) * (49 * (d : ℝ) ^ 2 + 176 * (d : ℝ) + 163) := by ring
      have hnonneg : 0 ≤ ((d : ℝ) - 5) * (49 * (d : ℝ) ^ 2 + 176 * (d : ℝ) + 163) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    have hden_scaled :
        (32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O (5 * (d : ℝ)) +
          ((d : ℝ) + 1) ^ 2 / (1 - 1 / (2 * (d : ℝ))) ≤
        (2.78 : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2 := by
      have hterm1 :
          (32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O (5 * (d : ℝ)) ≤
            8 * (49 / 216 : ℝ) * 3.63 * ((d : ℝ) + 1) ^ 2 := by
        have h1 : (32 / ((d : ℝ) + 1)) * ((equivRadius O) ^ 2 * polyaNum O (5 * (d : ℝ))) ≤
            (32 / ((d : ℝ) + 1)) * ((((d : ℝ) + 2) ^ 2 / 4) * 3.63) :=
          mul_le_mul_of_nonneg_left hRP_le (by positivity)
        have h2 : ((d : ℝ) + 2) ^ 2 / ((d : ℝ) + 1) ≤ (49 / 216 : ℝ) * ((d : ℝ) + 1) ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith [hpoly_d5]
        calc (32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O (5 * (d : ℝ))
            ≤ (32 / ((d : ℝ) + 1)) * ((((d : ℝ) + 2) ^ 2 / 4) * 3.63) := by
              simpa only [mul_assoc] using h1
          _ = 8 * 3.63 * (((d : ℝ) + 2) ^ 2 / ((d : ℝ) + 1)) := by ring
          _ ≤ 8 * 3.63 * ((49 / 216 : ℝ) * ((d : ℝ) + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (by norm_num)
          _ = 8 * (49 / 216 : ℝ) * 3.63 * ((d : ℝ) + 1) ^ 2 := by ring
      have hterm2 :
          ((d : ℝ) + 1) ^ 2 / (1 - 1 / (2 * (d : ℝ))) ≤ (10 / 9 : ℝ) * ((d : ℝ) + 1) ^ 2 := by
        have h1u : (9 / 10 : ℝ) ≤ 1 - 1 / (2 * (d : ℝ)) := by
          have : 1 / (2 * (d : ℝ)) ≤ 1 / 10 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
          linarith
        calc ((d : ℝ) + 1) ^ 2 / (1 - 1 / (2 * (d : ℝ)))
            ≤ ((d : ℝ) + 1) ^ 2 / (9 / 10 : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) h1u
          _ = (10 / 9 : ℝ) * ((d : ℝ) + 1) ^ 2 := by ring
      have hcoef : 8 * (49 / 216 : ℝ) * 3.63 + 10 / 9 ≤ (2.78 : ℝ) ^ 2 := by norm_num
      have hcoef_mul :
          (8 * (49 / 216 : ℝ) * 3.63 + 10 / 9) * ((d : ℝ) + 1) ^ 2 ≤
            (2.78 : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      linarith
    have hRP_pos : 0 < (equivRadius O) ^ 2 * polyaNum O (5 * (d : ℝ)) :=
      mul_pos (sq_pos_of_pos (equivRadius_pos (by omega) hO))
        (polyaNum_pos hd2 hO (by positivity))
    have hden_pos :
        0 < Real.sqrt ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O (5 * (d : ℝ)) +
          ((d : ℝ) + 1) ^ 2 / (1 - 1 / (2 * (d : ℝ)))) :=
      Real.sqrt_pos.mpr (by
        have h1_nn : 0 ≤ (32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O (5 * (d : ℝ)) := by
          rw [mul_assoc]
          exact mul_nonneg (by positivity) hRP_pos.le
        apply add_pos_of_nonneg_of_pos h1_nn
        exact div_pos (by positivity) (by
          have : 1 / (2 * (d : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          linarith))
    have hden_le :
        Real.sqrt ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O (5 * (d : ℝ)) +
          ((d : ℝ) + 1) ^ 2 / (1 - 1 / (2 * (d : ℝ)))) ≤ 2.78 * ((d : ℝ) + 1) := by
      have hrhs_pos : 0 ≤ 2.78 * ((d : ℝ) + 1) := by positivity
      rw [← Real.sqrt_sq hrhs_pos]
      apply Real.sqrt_le_sqrt
      calc (32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O (5 * (d : ℝ)) +
            ((d : ℝ) + 1) ^ 2 / (1 - 1 / (2 * (d : ℝ)))
          ≤ (2.78 : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2 := hden_scaled
        _ = (2.78 * ((d : ℝ) + 1)) ^ 2 := by ring
    have hsqrt_2pi : Real.sqrt (2 * Real.pi) ≤ 2.507 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.507)]
      apply Real.sqrt_le_sqrt
      linarith [Real.pi_lt_d4]
    have hnum_ge :
        (1 / 2.507 : ℝ) * (4 * (d : ℝ) / ((d : ℝ) + 1)) * (3 / 4) ≤
          (unitBallVol (d - 1) / unitBallVol d) * (4 * (d : ℝ) / ((d : ℝ) + 1)) *
            ((1 - 1 / (2 * (d : ℝ))) ^ ((d : ℝ) / 2) * Real.sqrt (2 * (1 / (2 * (d : ℝ))))) := by
      have h1 : 1 / 2.507 ≤ 1 / Real.sqrt (2 * Real.pi) :=
        div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) hsqrt_2pi
      rw [← hsqrt_cancel] at h1
      calc (1 / 2.507 : ℝ) * (4 * (d : ℝ) / ((d : ℝ) + 1)) * (3 / 4)
          ≤ (Real.sqrt ((d : ℝ) / (2 * Real.pi)) * Real.sqrt (2 * (1 / (2 * (d : ℝ))))) *
              (4 * (d : ℝ) / ((d : ℝ) + 1)) * (3 / 4) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (by positivity)) (by norm_num)
        _ = Real.sqrt ((d : ℝ) / (2 * Real.pi)) * (4 * (d : ℝ) / ((d : ℝ) + 1)) *
              ((3 / 4) * Real.sqrt (2 * (1 / (2 * (d : ℝ))))) := by ring
        _ ≤ (unitBallVol (d - 1) / unitBallVol d) * (4 * (d : ℝ) / ((d : ℝ) + 1)) *
              ((1 - 1 / (2 * (d : ℝ))) ^ ((d : ℝ) / 2) * Real.sqrt (2 * (1 / (2 * (d : ℝ))))) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_right hub_ge (by positivity)
            · exact mul_le_mul_of_nonneg_right hbern (Real.sqrt_nonneg _)
            · positivity
            · exact mul_nonneg (div_nonneg (unitBallVol_pos _).le (unitBallVol_pos _).le) (by positivity)
    unfold neumannGain
    have hloss_eq : 5 * (d : ℝ) * (((d : ℝ) / 4) * (1 / (2 * (d : ℝ))) ^ 2) = 5 / 16 := by
      have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
      field_simp; ring
    have hd_ratio : (25 / 36 : ℝ) ≤ (d : ℝ) ^ 2 / ((d : ℝ) + 1) ^ 2 := by
      have h1 : (5 / 6 : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      calc (25 / 36 : ℝ) = (5 / 6 : ℝ) ^ 2 := by norm_num
        _ ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ 2 := sq_le_sq' (by linarith) h1
        _ = (d : ℝ) ^ 2 / ((d : ℝ) + 1) ^ 2 := div_pow _ _ 2
    have hpos_ge :
        15 * (25 / 36 : ℝ) / (2.507 * 2.78) ≤
          5 * (d : ℝ) *
            (((unitBallVol (d - 1) / unitBallVol d) * (4 * (d : ℝ) / ((d : ℝ) + 1)) *
              ((1 - 1 / (2 * (d : ℝ))) ^ ((d : ℝ) / 2) * Real.sqrt (2 * (1 / (2 * (d : ℝ)))))) /
              Real.sqrt ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O (5 * (d : ℝ)) +
                ((d : ℝ) + 1) ^ 2 / (1 - 1 / (2 * (d : ℝ))))) := by
      have hdiv :
          ((1 / 2.507 : ℝ) * (4 * (d : ℝ) / ((d : ℝ) + 1)) * (3 / 4)) / (2.78 * ((d : ℝ) + 1)) ≤
            ((unitBallVol (d - 1) / unitBallVol d) * (4 * (d : ℝ) / ((d : ℝ) + 1)) *
              ((1 - 1 / (2 * (d : ℝ))) ^ ((d : ℝ) / 2) * Real.sqrt (2 * (1 / (2 * (d : ℝ)))))) /
              Real.sqrt ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O (5 * (d : ℝ)) +
                ((d : ℝ) + 1) ^ 2 / (1 - 1 / (2 * (d : ℝ)))) := by
        calc ((1 / 2.507 : ℝ) * (4 * (d : ℝ) / ((d : ℝ) + 1)) * (3 / 4)) / (2.78 * ((d : ℝ) + 1))
            ≤ ((unitBallVol (d - 1) / unitBallVol d) * (4 * (d : ℝ) / ((d : ℝ) + 1)) *
                ((1 - 1 / (2 * (d : ℝ))) ^ ((d : ℝ) / 2) * Real.sqrt (2 * (1 / (2 * (d : ℝ)))))) /
                (2.78 * ((d : ℝ) + 1)) :=
              div_le_div_of_nonneg_right hnum_ge (by positivity)
          _ ≤ _ := by
              apply div_le_div_of_nonneg_left _ hden_pos hden_le
              have h0 : 0 ≤ (1 / 2.507 : ℝ) * (4 * (d : ℝ) / ((d : ℝ) + 1)) * (3 / 4) :=
                mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (by norm_num)
              exact le_trans h0 hnum_ge
      calc 15 * (25 / 36 : ℝ) / (2.507 * 2.78)
          ≤ 15 * ((d : ℝ) ^ 2 / ((d : ℝ) + 1) ^ 2) / (2.507 * 2.78) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd_ratio (by norm_num)) (by norm_num)
        _ = 5 * (d : ℝ) *
              (((1 / 2.507 : ℝ) * (4 * (d : ℝ) / ((d : ℝ) + 1)) * (3 / 4)) / (2.78 * ((d : ℝ) + 1))) := by
            have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
            field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hdiv (by positivity)
    have hnum_check : (1.18 : ℝ) ≤ 15 * (25 / 36 : ℝ) / (2.507 * 2.78) - 5 / 16 := by norm_num
    have hexpand :
        5 * (d : ℝ) *
          (((unitBallVol (d - 1) / unitBallVol d) * (4 * (d : ℝ) / ((d : ℝ) + 1)) *
            ((1 - 1 / (2 * (d : ℝ))) ^ ((d : ℝ) / 2) * Real.sqrt (2 * (1 / (2 * (d : ℝ)))))) /
            Real.sqrt ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O (5 * (d : ℝ)) +
              ((d : ℝ) + 1) ^ 2 / (1 - 1 / (2 * (d : ℝ)))) -
            ((d : ℝ) / 4) * (1 / (2 * (d : ℝ))) ^ 2) =
        5 * (d : ℝ) *
          (((unitBallVol (d - 1) / unitBallVol d) * (4 * (d : ℝ) / ((d : ℝ) + 1)) *
            ((1 - 1 / (2 * (d : ℝ))) ^ ((d : ℝ) / 2) * Real.sqrt (2 * (1 / (2 * (d : ℝ)))))) /
            Real.sqrt ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O (5 * (d : ℝ)) +
              ((d : ℝ) + 1) ^ 2 / (1 - 1 / (2 * (d : ℝ))))) -
          5 * (d : ℝ) * (((d : ℝ) / 4) * (1 / (2 * (d : ℝ))) ^ 2) := by ring
    linarith
  · intro n hn
    have hn_ge : 5 * (d : ℝ) ≤ (n : ℝ) := by
      have : 5 * d ≤ n := by
        unfold neumannThreshold at hn
        rw [if_neg (by omega)] at hn
        exact hn
      exact_mod_cast this
    -- Notice `(2 * n)^{-2/d} ≤ 1` (since `2 * n ≥ 50 ≥ 1` and `-2/d ≤ 0`)
    -- and `2 * (1 + 2 / d) ≥ 2`, so `g_n ≤ 1/2 + 1/2 = 1`!
    have h2n_ge1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by linarith
    have hrpow_le1 : (2 * (n : ℝ)) ^ (-(2 : ℝ) / (d : ℝ)) ≤ 1 := by
      have hneg : -(2 : ℝ) / (d : ℝ) = -((2 : ℝ) / (d : ℝ)) := by ring
      rw [hneg, Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow h2n_ge1 (by positivity))
    have hgn_le1 :
        1 / 2 + (2 * (n : ℝ)) ^ (-(2 : ℝ) / (d : ℝ)) / (2 * (1 + 2 / (d : ℝ))) ≤ 1 := by
      have hden_ge2 : (2 : ℝ) ≤ 2 * (1 + 2 / (d : ℝ)) := by
        have : (0 : ℝ) ≤ 2 / (d : ℝ) := by positivity
        linarith
      have hdiv : (2 * (n : ℝ)) ^ (-(2 : ℝ) / (d : ℝ)) / (2 * (1 + 2 / (d : ℝ))) ≤ 1 / 2 := by
        calc (2 * (n : ℝ)) ^ (-(2 : ℝ) / (d : ℝ)) / (2 * (1 + 2 / (d : ℝ)))
            ≤ 1 / (2 * (1 + 2 / (d : ℝ))) :=
              div_le_div_of_nonneg_right hrpow_le1 (by linarith)
          _ ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge2
      linarith
    -- And `((d + 2)^2 / (4 * d * n)) ≤ ((d + 2)^2 / (20 * d^2)) ≤ 49 / 500` for `d ≥ 5`!
    have hbeta : ((d : ℝ) + 2) ^ 2 / (4 * (d : ℝ) * (n : ℝ)) ≤ 49 / 500 := by
      have h1 : ((d : ℝ) + 2) ^ 2 / (4 * (d : ℝ) * (n : ℝ)) ≤
          ((d : ℝ) + 2) ^ 2 / (20 * (d : ℝ) ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith
      have h2 : ((d : ℝ) + 2) ^ 2 / (20 * (d : ℝ) ^ 2) ≤ 49 / 500 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 49 * (20 * (d : ℝ) ^ 2) - 500 * ((d : ℝ) + 2) ^ 2 =
            20 * ((d : ℝ) - 5) * (24 * (d : ℝ) + 20) := by ring
        have hnonneg : 0 ≤ 20 * ((d : ℝ) - 5) * (24 * (d : ℝ) + 20) :=
          mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
        linarith
      exact le_trans h1 h2
    have hbeta_mul :
        (((d : ℝ) + 2) ^ 2 / (4 * (d : ℝ) * (n : ℝ))) * (1.18 : ℝ) ^ 2 ≤
          (49 / 500 : ℝ) * (1.18 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hbeta (by norm_num)
    -- `1.18 - (49 / 500) * 1.18^2 = 1.18 - 0.1364552 = 1.0435448 > 1 ≥ g_n`!!
    linarith

private lemma step4_numerical_gain_bound
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O) :
    ∃ h_star : ℝ,
      0 < h_star ∧
      h_star ≤ neumannGain O (baseU d) (neumannThreshold d : ℝ) ∧
      ∀ n : ℕ, neumannThreshold d ≤ n →
        1 / 2 + (2 * (n : ℝ)) ^ (-(2 : ℝ) / (d : ℝ)) / (2 * (1 + 2 / (d : ℝ))) ≤
          h_star - (((d : ℝ) + 2) ^ 2 / (4 * (d : ℝ) * (n : ℝ))) * h_star ^ 2 := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · obtain ⟨h1, h2⟩ := step4_d2 O hO
    exact ⟨0.516, by norm_num, h1, h2⟩
  · rcases eq_or_lt_of_le (show 3 ≤ d by omega) with rfl | hd4
    · obtain ⟨h1, h2⟩ := step4_d3 O hO
      exact ⟨0.628, by norm_num, h1, h2⟩
    · rcases eq_or_lt_of_le (show 4 ≤ d by omega) with rfl | hd5
      · obtain ⟨h1, h2⟩ := step4_d4 O hO
        exact ⟨0.98, by norm_num, h1, h2⟩
      · obtain ⟨h1, h2⟩ := step4_d_ge_5 d (show 5 ≤ d by omega) O hO
        exact ⟨1.18, by norm_num, h1, h2⟩

/-- Step 2 scaling monotonicity: for `u(ν) = u_d * (n_d / ν)^{2 / (3 d)}` and `ν ≥ n_d`,
`neumannGain O (baseU d) (neumannThreshold d) ≤ neumannGain O (u(ν)) ν`. -/
private lemma step2_gain_scaling
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    {ν : ℝ} (hν : (neumannThreshold d : ℝ) ≤ ν) :
    let u_ν : ℝ := baseU d * ((neumannThreshold d : ℝ) / ν) ^ (2 / (3 * (d : ℝ)))
    0 < u_ν ∧ u_ν < 1 ∧
      neumannGain O (baseU d) (neumannThreshold d : ℝ) ≤ neumannGain O u_ν ν := by
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  set nd : ℝ := (neumannThreshold d : ℝ)
  have hnd_pos : 0 < nd := Nat.cast_pos.mpr (by have := neumannThreshold_pos d hd; omega)
  have hν_pos : 0 < ν := lt_of_lt_of_le hnd_pos hν
  set ud : ℝ := baseU d
  have hud_pos : 0 < ud := baseU_pos d hd
  have hud_lt1 : ud < 1 := baseU_lt_one d hd
  have hratio_pos : 0 < nd / ν := div_pos hnd_pos hν_pos
  have hratio_le1 : nd / ν ≤ 1 := (div_le_one hν_pos).mpr hν
  set u_ν : ℝ := ud * (nd / ν) ^ (2 / (3 * (d : ℝ)))
  have huν_pos : 0 < u_ν := mul_pos hud_pos (Real.rpow_pos_of_pos hratio_pos _)
  have huν_le_ud : u_ν ≤ ud := by
    calc ud * (nd / ν) ^ (2 / (3 * (d : ℝ)))
        ≤ ud * 1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one hratio_pos.le hratio_le1 (by positivity)) hud_pos.le
      _ = ud := mul_one _
  have huν_lt1 : u_ν < 1 := lt_of_le_of_lt huν_le_ud hud_lt1
  refine ⟨huν_pos, huν_lt1, ?_⟩
  -- If `h_0 ≤ 0`, Wait: let's prove `neumannGain O u_ν ν ≥ r^{d - 4/3} * neumannGain O ud nd`
  -- Wait: if we factor `r = (ν / nd)^{1/d} ≥ 1`, let's check both terms!
  -- Term 1 (positive term):
  -- Let `r = (ν / nd)^{1/d} ≥ 1`, so `ν = nd * r^d` and `u_ν = ud * r^{-2/3}`!
  -- Numerator of positive term at `ν`:
  -- `ν * (1 - u_ν)^{d/2} * √(2 u_ν) ≥ (nd * r^d) * (1 - ud)^{d/2} * (√(2 ud) * r^{-1/3})`
  -- `= r^{d - 1/3} * (nd * (1 - ud)^{d/2} * √(2 ud))`!
  -- Denominator of positive term at `ν`:
  -- `R_O^2 P_ν = 4 Γ(d/2+1)^{4/d} ν^{2/d} = r^2 * (R_O^2 P_{nd})`!
  -- And `(d+1)^2 / (1 - u_ν) ≤ (d+1)^2 / (1 - ud) ≤ r^2 * ((d+1)^2 / (1 - ud))`!
  -- So `√(denom(ν)) ≤ r * √(denom(nd))`!
  -- Therefore `PosTerm(ν) ≥ (r^{d - 1/3} / r) * PosTerm(nd) = r^{d - 4/3} * PosTerm(nd)`!
  -- Term 2 (subtracted term `(d/4) * ν * u_ν^2`):
  -- `(d/4) * (nd * r^d) * (ud * r^{-2/3})^2 = r^{d - 4/3} * ((d/4) * nd * ud^2)`!
  -- IT MATCHES `r^{d - 4/3}` EXACTLY!!
  -- Wait: `PosTerm(ν) - NegTerm(ν) ≥ r^{d - 4/3} * (PosTerm(nd) - NegTerm(nd))` ALWAYS,
  -- AND if `neumannGain O ud nd ≥ 0` (or Wait: in `thm_1_5_part2_proof` we have `0 < h_star ≤ neumannGain O ud nd`, so `neumannGain O ud nd > 0`! Let's pass `0 ≤ neumannGain O ud nd` or prove `r^{d - 4/3} * h_0 ≤ neumannGain O u_ν ν` directly!).
  -- Wait: if we don't assume `0 ≤ h_0` inside `step2_gain_scaling`, `r^{d - 4/3} * h_0 ≥ h_0` needs `h_0 ≥ 0`!
  -- Let's check: if `h_0 ≤ 0`, could `r^{d - 4/3} * h_0 < h_0`? YES if `h_0 < 0`!
  -- Good catch!! Let's check `0 ≤ neumannGain O ud nd` from `step4_numerical_gain_bound`!
  obtain ⟨h_star, hh_pos, hh_le, _⟩ := step4_numerical_gain_bound d hd O hO
  have hh0_nonneg : 0 ≤ neumannGain O ud nd := le_trans hh_pos.le hh_le
  set r : ℝ := (ν / nd) ^ (1 / (d : ℝ))
  have hr_ge1 : 1 ≤ r :=
    Real.one_le_rpow ((one_le_div hnd_pos).mpr hν) (by positivity)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
  have hrd_eq : r ^ (d : ℝ) = ν / nd := by
    simp only [r]
    rw [← Real.rpow_mul (div_nonneg hν_pos.le hnd_pos.le)]
    have : (1 / (d : ℝ)) * (d : ℝ) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hν_eq : ν = nd * r ^ (d : ℝ) := by
    rw [hrd_eq]; field_simp
  have huν_eq : u_ν = ud * r ^ (-(2 : ℝ) / 3) := by
    simp only [u_ν, r]
    congr 1
    have hinv : nd / ν = (ν / nd)⁻¹ := (inv_div ν nd).symm
    rw [hinv, Real.inv_rpow (div_nonneg hν_pos.le hnd_pos.le),
      ← Real.rpow_neg (div_nonneg hν_pos.le hnd_pos.le),
      ← Real.rpow_mul (div_nonneg hν_pos.le hnd_pos.le)]
    congr 1; ring
  have h1u_ge : (1 - ud) ^ ((d : ℝ) / 2) ≤ (1 - u_ν) ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
  have hsqrt_u : Real.sqrt (2 * u_ν) = Real.sqrt (2 * ud) * r ^ (-(1 : ℝ) / 3) := by
    rw [huν_eq, show 2 * (ud * r ^ (-(2 : ℝ) / 3)) = (2 * ud) * r ^ (-(2 : ℝ) / 3) by ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (r ^ (-(2 : ℝ) / 3)),
      ← Real.rpow_mul hr_pos.le]
    congr 2; norm_num
  have hP_scale : (equivRadius O) ^ 2 * polyaNum O ν =
      r ^ (2 : ℝ) * ((equivRadius O) ^ 2 * polyaNum O nd) := by
    rw [equivRadius_sq_mul_polyaNum hd hO hν_pos.le,
      equivRadius_sq_mul_polyaNum hd hO hnd_pos.le]
    have hν_2d : ν ^ (2 / (d : ℝ)) = r ^ (2 : ℝ) * nd ^ (2 / (d : ℝ)) := by
      rw [hν_eq, mul_comm nd, Real.mul_rpow (Real.rpow_nonneg hr_pos.le _) hnd_pos.le,
        ← Real.rpow_mul hr_pos.le]
      have : (d : ℝ) * (2 / (d : ℝ)) = (2 : ℝ) := by field_simp
      rw [this]
    rw [hν_2d]; ring
  have hr2_ge1 : 1 ≤ r ^ (2 : ℝ) := Real.one_le_rpow hr_ge1 (by norm_num)
  have hden_le :
      Real.sqrt ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O ν +
        ((d : ℝ) + 1) ^ 2 / (1 - u_ν)) ≤
      r * Real.sqrt ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O nd +
        ((d : ℝ) + 1) ^ 2 / (1 - ud)) := by
    have h1 : ((d : ℝ) + 1) ^ 2 / (1 - u_ν) ≤ r ^ (2 : ℝ) * (((d : ℝ) + 1) ^ 2 / (1 - ud)) := by
      have ha : ((d : ℝ) + 1) ^ 2 / (1 - u_ν) ≤ ((d : ℝ) + 1) ^ 2 / (1 - ud) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      calc ((d : ℝ) + 1) ^ 2 / (1 - u_ν)
          ≤ 1 * (((d : ℝ) + 1) ^ 2 / (1 - ud)) := by linarith
        _ ≤ r ^ (2 : ℝ) * (((d : ℝ) + 1) ^ 2 / (1 - ud)) :=
          mul_le_mul_of_nonneg_right hr2_ge1 (div_nonneg (by positivity) (by linarith))
    have h2 :
        (32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O ν +
          ((d : ℝ) + 1) ^ 2 / (1 - u_ν) ≤
        r ^ (2 : ℝ) * ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O nd +
          ((d : ℝ) + 1) ^ 2 / (1 - ud)) := by
      have hP' : (32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O ν =
          r ^ (2 : ℝ) * ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O nd) := by
        calc (32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O ν
            = (32 / ((d : ℝ) + 1)) * ((equivRadius O) ^ 2 * polyaNum O ν) := by ring
          _ = (32 / ((d : ℝ) + 1)) * (r ^ (2 : ℝ) * ((equivRadius O) ^ 2 * polyaNum O nd)) := by
              rw [hP_scale]
          _ = r ^ (2 : ℝ) * ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O nd) := by
              ring
      linarith
    calc Real.sqrt ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O ν +
            ((d : ℝ) + 1) ^ 2 / (1 - u_ν))
        ≤ Real.sqrt (r ^ (2 : ℝ) * ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O nd +
            ((d : ℝ) + 1) ^ 2 / (1 - ud))) := Real.sqrt_le_sqrt h2
      _ = Real.sqrt (r ^ 2) * Real.sqrt ((32 / ((d : ℝ) + 1)) *
            (equivRadius O) ^ 2 * polyaNum O nd + ((d : ℝ) + 1) ^ 2 / (1 - ud)) := by
          rw [Real.rpow_two, Real.sqrt_mul (sq_nonneg r)]
      _ = r * Real.sqrt ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O nd +
            ((d : ℝ) + 1) ^ 2 / (1 - ud)) := by
          rw [Real.sqrt_sq hr_pos.le]
  -- Put both terms together with factor `r^{d - 4/3}`:
  set K_const : ℝ := (unitBallVol (d - 1) / unitBallVol d) * (4 * (d : ℝ) / ((d : ℝ) + 1))
  have hK_pos : 0 < K_const := by
    apply mul_pos (div_pos (unitBallVol_pos _) (unitBallVol_pos _)) (by positivity)
  set S_nd : ℝ := Real.sqrt ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O nd +
    ((d : ℝ) + 1) ^ 2 / (1 - ud))
  set S_ν : ℝ := Real.sqrt ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O ν +
    ((d : ℝ) + 1) ^ 2 / (1 - u_ν))
  have hS_nd_pos : 0 < S_nd := Real.sqrt_pos.mpr (by
    apply add_pos_of_nonneg_of_pos
    · exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (polyaNum_pos hd hO hnd_pos).le
    · exact div_pos (by positivity) (by linarith))
  have hS_ν_pos : 0 < S_ν := Real.sqrt_pos.mpr (by
    apply add_pos_of_nonneg_of_pos
    · exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (polyaNum_pos hd hO hν_pos).le
    · exact div_pos (by positivity) (by linarith))
  have hpos_term :
      r ^ ((d : ℝ) - 4 / 3) * (nd * (K_const * ((1 - ud) ^ ((d : ℝ) / 2) * Real.sqrt (2 * ud)) / S_nd)) ≤
        ν * (K_const * ((1 - u_ν) ^ ((d : ℝ) / 2) * Real.sqrt (2 * u_ν)) / S_ν) := by
    have hnum :
        (1 - ud) ^ ((d : ℝ) / 2) * Real.sqrt (2 * ud) * r ^ (-(1 : ℝ) / 3) ≤
          (1 - u_ν) ^ ((d : ℝ) / 2) * Real.sqrt (2 * u_ν) := by
      rw [hsqrt_u, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1u_ge (Real.sqrt_nonneg _))
        (Real.rpow_nonneg hr_pos.le _)
    have hdiv :
        ((1 - ud) ^ ((d : ℝ) / 2) * Real.sqrt (2 * ud) * r ^ (-(1 : ℝ) / 3)) / (r * S_nd) ≤
          ((1 - u_ν) ^ ((d : ℝ) / 2) * Real.sqrt (2 * u_ν)) / S_ν := by
      calc ((1 - ud) ^ ((d : ℝ) / 2) * Real.sqrt (2 * ud) * r ^ (-(1 : ℝ) / 3)) / (r * S_nd)
          ≤ ((1 - u_ν) ^ ((d : ℝ) / 2) * Real.sqrt (2 * u_ν)) / (r * S_nd) :=
            div_le_div_of_nonneg_right hnum (mul_pos hr_pos hS_nd_pos).le
        _ ≤ ((1 - u_ν) ^ ((d : ℝ) / 2) * Real.sqrt (2 * u_ν)) / S_ν :=
            div_le_div_of_nonneg_left
              (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.sqrt_nonneg _))
              hS_ν_pos hden_le
    have hr_pow_eq : r ^ (d : ℝ) * r ^ (-(1 : ℝ) / 3) / r = r ^ ((d : ℝ) - 4 / 3) := by
      have hr1 : r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      calc r ^ (d : ℝ) * r ^ (-(1 : ℝ) / 3) / r
          = r ^ ((d : ℝ) + (-(1 : ℝ) / 3)) / r ^ (1 : ℝ) := by
            rw [← Real.rpow_add hr_pos, ← hr1]
        _ = r ^ ((d : ℝ) + (-(1 : ℝ) / 3) - 1) := by
            rw [← Real.rpow_sub hr_pos]
        _ = r ^ ((d : ℝ) - 4 / 3) := by congr 1; ring
    calc r ^ ((d : ℝ) - 4 / 3) * (nd * (K_const * ((1 - ud) ^ ((d : ℝ) / 2) * Real.sqrt (2 * ud)) / S_nd))
        = (r ^ (d : ℝ) * r ^ (-(1 : ℝ) / 3) / r) *
            (nd * (K_const * ((1 - ud) ^ ((d : ℝ) / 2) * Real.sqrt (2 * ud)) / S_nd)) := by
          rw [hr_pow_eq]
      _ = nd * r ^ (d : ℝ) * K_const *
            (((1 - ud) ^ ((d : ℝ) / 2) * Real.sqrt (2 * ud) * r ^ (-(1 : ℝ) / 3)) / (r * S_nd)) := by
          have hr_ne : r ≠ 0 := hr_pos.ne'
          have hS_ne : S_nd ≠ 0 := hS_nd_pos.ne'
          field_simp
      _ ≤ nd * r ^ (d : ℝ) * K_const *
            (((1 - u_ν) ^ ((d : ℝ) / 2) * Real.sqrt (2 * u_ν)) / S_ν) :=
          mul_le_mul_of_nonneg_left hdiv
            (mul_nonneg (mul_nonneg hnd_pos.le (Real.rpow_nonneg hr_pos.le _)) hK_pos.le)
      _ = ν * (K_const * ((1 - u_ν) ^ ((d : ℝ) / 2) * Real.sqrt (2 * u_ν)) / S_ν) := by
          rw [hν_eq]; ring
  have hneg_term :
      ν * (((d : ℝ) / 4) * u_ν ^ 2) = r ^ ((d : ℝ) - 4 / 3) * (nd * (((d : ℝ) / 4) * ud ^ 2)) := by
    rw [hν_eq, huν_eq, mul_pow, ← Real.rpow_natCast (r ^ (-(2 : ℝ) / 3)) 2,
      ← Real.rpow_mul hr_pos.le]
    have hr_comb : r ^ (d : ℝ) * r ^ (-(2 : ℝ) / 3 * (2 : ℕ)) = r ^ ((d : ℝ) - 4 / 3) := by
      rw [← Real.rpow_add hr_pos]
      congr 1; push_cast; ring
    calc nd * r ^ (d : ℝ) * ((d : ℝ) / 4 * (ud ^ 2 * r ^ (-(2 : ℝ) / 3 * (2 : ℕ))))
        = (r ^ (d : ℝ) * r ^ (-(2 : ℝ) / 3 * (2 : ℕ))) * (nd * ((d : ℝ) / 4 * ud ^ 2)) := by ring
      _ = r ^ ((d : ℝ) - 4 / 3) * (nd * (((d : ℝ) / 4) * ud ^ 2)) := by rw [hr_comb]
  have hr_exp_ge1 : 1 ≤ r ^ ((d : ℝ) - 4 / 3) :=
    Real.one_le_rpow hr_ge1 (by linarith)
  calc neumannGain O ud nd
      ≤ r ^ ((d : ℝ) - 4 / 3) * neumannGain O ud nd := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hr_exp_ge1 hh0_nonneg
      _ = r ^ ((d : ℝ) - 4 / 3) *
            (nd * (K_const * ((1 - ud) ^ ((d : ℝ) / 2) * Real.sqrt (2 * ud)) / S_nd) -
              nd * (((d : ℝ) / 4) * ud ^ 2)) := by
          unfold neumannGain
          congr 1; ring
      _ ≤ ν * (K_const * ((1 - u_ν) ^ ((d : ℝ) / 2) * Real.sqrt (2 * u_ν)) / S_ν) -
            ν * (((d : ℝ) / 4) * u_ν ^ 2) := by
          linarith [hpos_term, hneg_term]
      _ = neumannGain O u_ν ν := by
          unfold neumannGain
          ring

/-- **Theorem 1.5, eq. (1.8)** for all `n ≥ n_d` (`n_2 = 50`, `n_d = 5d` for `d ≥ 3`). -/
theorem thm_1_5_part2_proof
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (N : NeumannRieszData d O)
    (hRiesz : RieszResolventRearrangement d)
    (B : ModifiedBesselData)
    (n : ℕ) (hn : neumannThreshold d ≤ n) :
    (∑ k ∈ Finset.range n, N.mu k) ≤
      (∑ k ∈ Finset.range n, polyaNum O (k : ℝ)) := by
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hnd1 : 1 ≤ neumannThreshold d := neumannThreshold_pos d hd
  have hn1 : 1 ≤ n := le_trans hnd1 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnd_le_n : (neumannThreshold d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  -- If `N.mu (n - 1) = 0`, LHS = 0 ≤ RHS (each `polyaNum O k ≥ 0`)!
  rcases eq_or_lt_of_le (N.mu_nonneg (n - 1)) with hmu0 | hmu_pos
  · have hsum0 : (∑ k ∈ Finset.range n, N.mu k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      have hk_le : k ≤ n - 1 := by omega
      linarith [N.mu_mono hk_le, N.mu_nonneg k]
    rw [hsum0]
    apply Finset.sum_nonneg
    intro k _
    unfold polyaNum
    exact mul_nonneg (by positivity)
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg k)
        (mul_pos (unitBallVol_pos d) (vol_pos hO)).le) _)
  · -- Otherwise `Λ = N.mu (n - 1) > 0`. Express `Λ = polyaNum O ν` for a unique `ν > 0`:
    set Λ : ℝ := N.mu (n - 1)
    set ν : ℝ := unitBallVol d * vol O * (Λ / (4 * Real.pi ^ 2)) ^ ((d : ℝ) / 2)
    have hν_pos : 0 < ν := by
      apply mul_pos (mul_pos (unitBallVol_pos d) (vol_pos hO))
      exact Real.rpow_pos_of_pos (div_pos hmu_pos (by positivity)) _
    have hPν_eq : polyaNum O ν = Λ := by
      unfold polyaNum
      have hub_pos : 0 < unitBallVol d := unitBallVol_pos d
      have hvo_pos : 0 < vol O := vol_pos hO
      have hdiv_eq : ν / (unitBallVol d * vol O) = (Λ / (4 * Real.pi ^ 2)) ^ ((d : ℝ) / 2) := by
        simp only [ν]
        have : unitBallVol d * vol O ≠ 0 := (mul_pos hub_pos hvo_pos).ne'
        field_simp
      rw [hdiv_eq, ← Real.rpow_mul (div_nonneg hmu_pos.le (by positivity))]
      have hexp : ((d : ℝ) / 2) * (2 / (d : ℝ)) = 1 := by field_simp
      rw [hexp, Real.rpow_one]
      have h4_pos : (0 : ℝ) < 4 := by norm_num
      have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      have : (4 : ℝ) * Real.pi ^ 2 ≠ 0 := (mul_pos h4_pos hpi2_pos).ne'
      field_simp
    -- By Step 1 (`midpoint_polya_sum_neumann`), it suffices to bound `∑_{k<n} N.mu k` by the midpoint lower bound!
    have hmid := midpoint_polya_sum_neumann hd hO n hn1
    set g_n : ℝ := 1 / 2 + (2 * (n : ℝ)) ^ (-(2 : ℝ) / (d : ℝ)) / (2 * (1 + 2 / (d : ℝ)))
    suffices hgoal :
        (∑ k ∈ Finset.range n, N.mu k) ≤
          polyaNum O (n : ℝ) * ((n : ℝ) * (d : ℝ) / ((d : ℝ) + 2) - g_n) by
      exact le_trans hgoal hmid
    -- Obtain `h_star` from Step 4:
    obtain ⟨h_star, hh_star_pos, hh_star_le, hh_star_quad⟩ := step4_numerical_gain_bound d hd O hO
    have hh_quad_n := hh_star_quad n hn
    have hdual : ENNReal.ofReal (∑ k ∈ Finset.range n, N.mu k) + N.rieszTrace 1 (polyaNum O ν) =
        ENNReal.ofReal ((n : ℝ) * polyaNum O ν) := by
      rw [hPν_eq]
      exact N.minmax_duality n hn1 hmu_pos
    set Pn : ℝ := polyaNum O (n : ℝ)
    have hPn_pos : 0 < Pn := polyaNum_pos hd hO hn_pos
    -- Notice `P_ν = Pn * (ν / n)^{2 / d}`:
    have hP_ratio : ∀ s : ℝ, 0 < s → polyaNum O s = Pn * (s / (n : ℝ)) ^ (2 / (d : ℝ)) := by
      intro s hs
      dsimp only [Pn]
      unfold polyaNum
      have hden_pos : 0 < unitBallVol d * vol O := mul_pos (unitBallVol_pos d) (vol_pos hO)
      have h_split : s / (unitBallVol d * vol O) =
          ((n : ℝ) / (unitBallVol d * vol O)) * (s / (n : ℝ)) := by
        have : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
      rw [h_split, Real.mul_rpow (div_nonneg hn_pos.le hden_pos.le) (div_nonneg hs.le hn_pos.le)]
      ring
    -- Split into `n ≤ ν` vs `ν < n` (Step 3 of Section 5.4):
    rcases le_or_gt (n : ℝ) ν with hν_ge_n | hν_lt_n
    · -- Case 3a: `ν ≥ n ≥ n_d`. Choose `u = u(ν)`.
      have hν_ge_nd : (neumannThreshold d : ℝ) ≤ ν := le_trans hnd_le_n hν_ge_n
      obtain ⟨hu_pos, hu_lt1, hscale⟩ := step2_gain_scaling d hd O hO hν_ge_nd
      set u_ν : ℝ := baseU d * ((neumannThreshold d : ℝ) / ν) ^ (2 / (3 * (d : ℝ)))
      have h56 := lem_5_6_smallball d hd O hO N hRiesz B hu_pos hu_lt1 hν_pos
      have hgain_ge : h_star ≤ neumannGain O u_ν ν := le_trans hh_star_le hscale
      -- `F(ν) = n P_ν - (2 ν / (d + 2)) P_ν ≤ (d / (d + 2)) n P_n`:
      set t : ℝ := (ν / (n : ℝ)) ^ (2 / (d : ℝ))
      have ht_ge1 : 1 ≤ t := Real.one_le_rpow ((one_le_div hn_pos).mpr hν_ge_n) (by positivity)
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
      have hPν_t : polyaNum O ν = Pn * t := hP_ratio ν hν_pos
      have hν_Pν : ν * polyaNum O ν = (n : ℝ) * Pn * t ^ (1 + (d : ℝ) / 2) := by
        rw [hPν_t]
        simp only [t]
        rw [← Real.rpow_mul (div_nonneg hν_pos.le hn_pos.le)]
        have hexp : (2 / (d : ℝ)) * (1 + (d : ℝ) / 2) = 1 + 2 / (d : ℝ) := by field_simp; ring
        rw [hexp, Real.rpow_add (div_pos hν_pos hn_pos), Real.rpow_one]
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
      have hF_le : (n : ℝ) * polyaNum O ν - (2 * ν / ((d : ℝ) + 2)) * polyaNum O ν ≤
          ((d : ℝ) / ((d : ℝ) + 2)) * (n : ℝ) * Pn := by
        have hleg := legendre_young_ineq hd ht_pos.le
        calc (n : ℝ) * polyaNum O ν - (2 * ν / ((d : ℝ) + 2)) * polyaNum O ν
            = (n : ℝ) * (Pn * t) - (2 / ((d : ℝ) + 2)) * (ν * polyaNum O ν) := by
              rw [hPν_t]; ring
          _ = (n : ℝ) * Pn * (t - (2 / ((d : ℝ) + 2)) * t ^ (1 + (d : ℝ) / 2)) := by
              rw [hν_Pν]; ring
          _ ≤ (n : ℝ) * Pn * ((d : ℝ) / ((d : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left hleg (mul_nonneg hn_pos.le hPn_pos.le)
          _ = ((d : ℝ) / ((d : ℝ) + 2)) * (n : ℝ) * Pn := by ring
      have hgn_le_hstar : g_n ≤ h_star := by
        have hsq_nonneg : 0 ≤ (((d : ℝ) + 2) ^ 2 / (4 * (d : ℝ) * (n : ℝ))) * h_star ^ 2 :=
          mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (sq_nonneg _)
        have hh_quad_n' : g_n ≤ h_star - (((d : ℝ) + 2) ^ 2 / (4 * (d : ℝ) * (n : ℝ))) * h_star ^ 2 :=
          hh_quad_n
        linarith
      have hgain_term :
          Pn * g_n ≤ polyaNum O ν * neumannGain O u_ν ν := by
        calc Pn * g_n
            ≤ Pn * h_star := mul_le_mul_of_nonneg_left hgn_le_hstar hPn_pos.le
          _ ≤ (Pn * t) * h_star := by
              have : Pn ≤ Pn * t := le_mul_of_one_le_right hPn_pos.le ht_ge1
              exact mul_le_mul_of_nonneg_right this hh_star_pos.le
          _ = polyaNum O ν * h_star := by rw [hPν_t]
          _ ≤ polyaNum O ν * neumannGain O u_ν ν :=
              mul_le_mul_of_nonneg_left hgain_ge (polyaNum_pos hd hO hν_pos).le
      have h56_sum : (∑ k ∈ Finset.range n, N.mu k) ≤
          (n : ℝ) * polyaNum O ν - polyaNum O ν * (2 * ν / ((d : ℝ) + 2) + neumannGain O u_ν ν) :=
        sum_le_sub_of_ennreal_duality (mul_nonneg hn_pos.le (polyaNum_pos hd hO hν_pos).le) hdual h56
      have hgoal_eq : Pn * ((n : ℝ) * (d : ℝ) / ((d : ℝ) + 2) - g_n) =
          ((d : ℝ) / ((d : ℝ) + 2)) * (n : ℝ) * Pn - Pn * g_n := by ring
      linarith [h56_sum, hF_le, hgain_term, hgoal_eq]
    · -- Case 3b: `0 < ν < n`. Choose `u = u(n)`!
      obtain ⟨hu_pos, hu_lt1, hscale⟩ := step2_gain_scaling d hd O hO hnd_le_n
      set u_n : ℝ := baseU d * ((neumannThreshold d : ℝ) / (n : ℝ)) ^ (2 / (3 * (d : ℝ)))
      have h56 := lem_5_6_smallball d hd O hO N hRiesz B hu_pos hu_lt1 hν_pos
      -- Notice `neumannGain O u_n ν ≥ (ν / n) * neumannGain O u_n n`!
      -- Why? In `neumannGain O u_n ν`, `u_n` is FIXED, the prefactor is `ν` instead of `n`,
      -- AND the denominator has `polyaNum O ν < polyaNum O n`, so the denominator at `ν` is SMALLER than at `n`!
      have hgain_ν_ge : (ν / (n : ℝ)) * neumannGain O u_n (n : ℝ) ≤ neumannGain O u_n ν := by
        have hP_le : polyaNum O ν ≤ polyaNum O (n : ℝ) := by
          rw [hP_ratio ν hν_pos]
          have : (ν / (n : ℝ)) ^ (2 / (d : ℝ)) ≤ 1 :=
            Real.rpow_le_one (div_nonneg hν_pos.le hn_pos.le) ((div_le_one hn_pos).mpr hν_lt_n.le)
              (by positivity)
          calc Pn * (ν / (n : ℝ)) ^ (2 / (d : ℝ)) ≤ Pn * 1 :=
              mul_le_mul_of_nonneg_left this hPn_pos.le
            _ = Pn := mul_one _
        set K_c : ℝ := (unitBallVol (d - 1) / unitBallVol d) * (4 * (d : ℝ) / ((d : ℝ) + 1)) *
          ((1 - u_n) ^ ((d : ℝ) / 2) * Real.sqrt (2 * u_n))
        have hKc_nonneg : 0 ≤ K_c := by
          apply mul_nonneg
          · exact mul_nonneg (div_nonneg (unitBallVol_pos _).le (unitBallVol_pos _).le) (by positivity)
          · exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.sqrt_nonneg _)
        set D_ν : ℝ := Real.sqrt ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O ν +
          ((d : ℝ) + 1) ^ 2 / (1 - u_n))
        set D_n : ℝ := Real.sqrt ((32 / ((d : ℝ) + 1)) * (equivRadius O) ^ 2 * polyaNum O (n : ℝ) +
          ((d : ℝ) + 1) ^ 2 / (1 - u_n))
        have hDν_pos : 0 < D_ν := Real.sqrt_pos.mpr (by
          apply add_pos_of_nonneg_of_pos
          · exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (polyaNum_pos hd hO hν_pos).le
          · exact div_pos (by positivity) (by linarith))
        have hDν_le_Dn : D_ν ≤ D_n := by
          apply Real.sqrt_le_sqrt
          apply add_le_add_left
          exact mul_le_mul_of_nonneg_left hP_le (mul_nonneg (by positivity) (sq_nonneg _))
        have hdiv : K_c / D_n ≤ K_c / D_ν :=
          div_le_div_of_nonneg_left hKc_nonneg hDν_pos hDν_le_Dn
        have hmul := mul_le_mul_of_nonneg_left
          (sub_le_sub_right hdiv (((d : ℝ) / 4) * u_n ^ 2)) hν_pos.le
        have hgain_n_eq : neumannGain O u_n (n : ℝ) = (n : ℝ) * (K_c / D_n - ((d : ℝ) / 4) * u_n ^ 2) :=
          rfl
        calc (ν / (n : ℝ)) * neumannGain O u_n (n : ℝ)
            = ν * (K_c / D_n - ((d : ℝ) / 4) * u_n ^ 2) := by
              rw [hgain_n_eq]
              have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
              field_simp
          _ ≤ ν * (K_c / D_ν - ((d : ℝ) / 4) * u_n ^ 2) := hmul
          _ = neumannGain O u_n ν := rfl
      -- Set `y = 1 - ν / n ∈ (0, 1)` so `ν / n = 1 - y`:
      set y : ℝ := 1 - ν / (n : ℝ)
      have hy_pos : 0 < y := by
        simp only [y, sub_pos]
        exact (div_lt_one hn_pos).mpr hν_lt_n
      have hy_lt1 : y < 1 := by
        simp only [y]
        have : 0 < ν / (n : ℝ) := div_pos hν_pos hn_pos
        linarith
      have h1y : 1 - y = ν / (n : ℝ) := by simp only [y]; ring
      -- Lower bound `P_ν * neumannGain O u_n ν ≥ Pn * (1 - (1 + 2/d) y) * h_star`:
      have hgain_y :
          Pn * ((1 - (1 + 2 / (d : ℝ)) * y) * h_star) ≤
            polyaNum O ν * neumannGain O u_n ν := by
        have hbern : 1 - (1 + 2 / (d : ℝ)) * y ≤ (1 - y) ^ (1 + 2 / (d : ℝ)) :=
          one_sub_mul_le_rpow hy_pos.le hy_lt1.le (by
            have : (0 : ℝ) ≤ 2 / (d : ℝ) := by positivity
            linarith)
        have h1 : (1 - y) ^ (1 + 2 / (d : ℝ)) * h_star ≤
            (1 - y) ^ (1 + 2 / (d : ℝ)) * neumannGain O u_n (n : ℝ) :=
          mul_le_mul_of_nonneg_left (le_trans hh_star_le hscale)
            (Real.rpow_nonneg (by linarith) _)
        have hPν_mul :
            Pn * (1 - y) ^ (1 + 2 / (d : ℝ)) = polyaNum O ν * (ν / (n : ℝ)) := by
          rw [hP_ratio ν hν_pos, ← h1y, Real.rpow_add (by linarith), Real.rpow_one]
          ring
        calc Pn * ((1 - (1 + 2 / (d : ℝ)) * y) * h_star)
            ≤ Pn * ((1 - y) ^ (1 + 2 / (d : ℝ)) * h_star) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hbern hh_star_pos.le) hPn_pos.le
          _ ≤ Pn * ((1 - y) ^ (1 + 2 / (d : ℝ)) * neumannGain O u_n (n : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 hPn_pos.le
          _ = polyaNum O ν * ((ν / (n : ℝ)) * neumannGain O u_n (n : ℝ)) := by
              calc Pn * ((1 - y) ^ (1 + 2 / (d : ℝ)) * neumannGain O u_n (n : ℝ))
                  = (Pn * (1 - y) ^ (1 + 2 / (d : ℝ))) * neumannGain O u_n (n : ℝ) := by ring
                _ = (polyaNum O ν * (ν / (n : ℝ))) * neumannGain O u_n (n : ℝ) := by rw [hPν_mul]
                _ = polyaNum O ν * ((ν / (n : ℝ)) * neumannGain O u_n (n : ℝ)) := by ring
          _ ≤ polyaNum O ν * neumannGain O u_n ν :=
              mul_le_mul_of_nonneg_left hgain_ν_ge (polyaNum_pos hd hO hν_pos).le
      -- Lower bound `F(n) - F(ν) ≥ ((n : ℝ) / d) * y^2 * Pn`!
      -- Let's check:
      -- `F(n) - F(ν) = n * Pn * [ d/(d+2) - (1-y)^{2/d} + (2/(d+2)) (1-y)^{1 + 2/d} ]`!
      -- Wait: let `ψ(z) = d/(d+2) - (1-z)^{2/d} + (2/(d+2)) (1-z)^{1 + 2/d} - (1/d) z^2` for `z ∈ [0, y]`!
      -- Check `ψ(0) = d/(d+2) - 1 + 2/(d+2) = 0`!
      -- Check `ψ'(z) = (2/d) (1-z)^{2/d - 1} - (2/d) (1-z)^{2/d} - (2/d) z`
      -- `= (2/d) (1-z)^{2/d - 1} * z - (2/d) z = (2/d) z * ((1-z)^{2/d - 1} - 1)`!
      -- Since `d ≥ 2`, `2/d - 1 ≤ 0`, and `0 < 1 - z ≤ 1`, so `(1-z)^{2/d - 1} ≥ 1`, hence `ψ'(z) ≥ 0`!!
      -- EVEN FOR `d = 2`, `2/d - 1 = 0`, so `(1-z)^0 = 1` and `ψ(z) = 0` IS AN EXACT IDENTITY!!
      have hF_quad :
          ((d : ℝ) / ((d : ℝ) + 2)) * (n : ℝ) * Pn -
            ((n : ℝ) * polyaNum O ν - (2 * ν / ((d : ℝ) + 2)) * polyaNum O ν) ≥
            ((n : ℝ) / (d : ℝ)) * y ^ 2 * Pn := by
        let ψ : ℝ → ℝ := fun z =>
          (d : ℝ) / ((d : ℝ) + 2) - (1 - z) ^ (2 / (d : ℝ)) +
            (2 / ((d : ℝ) + 2)) * (1 - z) ^ (1 + 2 / (d : ℝ)) - (1 / (d : ℝ)) * z ^ 2
        have hψ_deriv : ∀ z ∈ Set.Icc (0 : ℝ) y,
            HasDerivAt ψ ((2 / (d : ℝ)) * z * ((1 - z) ^ (2 / (d : ℝ) - 1) - 1)) z := by
          intro z hz
          have h1z_pos : 0 < 1 - z := by linarith [hz.2]
          have h_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) z := by
            convert (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z) using 1
            ring
          have hr1 : HasDerivAt (fun x : ℝ => (1 - x) ^ (2 / (d : ℝ)))
              ((-1) * (2 / (d : ℝ)) * (1 - z) ^ (2 / (d : ℝ) - 1)) z :=
            h_sub.rpow_const (Or.inl h1z_pos.ne')
          have hr2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (1 + 2 / (d : ℝ)))
              ((-1) * (1 + 2 / (d : ℝ)) * (1 - z) ^ (2 / (d : ℝ))) z := by
            have hr2' := h_sub.rpow_const (p := 1 + 2 / (d : ℝ)) (Or.inl h1z_pos.ne')
            have hexp_eq : 1 + 2 / (d : ℝ) - 1 = 2 / (d : ℝ) := by ring
            rw [hexp_eq] at hr2'
            exact hr2'
          have hterm2 := hr2.const_mul (2 / ((d : ℝ) + 2))
          have hterm3 : HasDerivAt (fun x : ℝ => (1 / (d : ℝ)) * x ^ 2)
              ((1 / (d : ℝ)) * (2 * z)) z := by
            have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by
              simpa using hasDerivAt_pow 2 z
            exact hsq.const_mul (1 / (d : ℝ))
          have htot := (((hasDerivAt_const z ((d : ℝ) / ((d : ℝ) + 2))).sub hr1).add hterm2).sub hterm3
          have h1z_split : (1 - z) ^ (2 / (d : ℝ)) = (1 - z) * (1 - z) ^ (2 / (d : ℝ) - 1) := by
            have : (1 - z) ^ (2 / (d : ℝ)) = (1 - z) ^ ((1 : ℝ) + (2 / (d : ℝ) - 1)) := by
              congr 1; ring
            rw [this, Real.rpow_add h1z_pos, Real.rpow_one]
          have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
          have hd2_ne : (d : ℝ) + 2 ≠ 0 := hd2_pos.ne'
          have hderiv_eq :
              (0 - (-1) * (2 / (d : ℝ)) * (1 - z) ^ (2 / (d : ℝ) - 1) +
                (2 / ((d : ℝ) + 2)) * ((-1) * (1 + 2 / (d : ℝ)) * (1 - z) ^ (2 / (d : ℝ)))) -
                (1 / (d : ℝ)) * (2 * z) =
              (2 / (d : ℝ)) * z * ((1 - z) ^ (2 / (d : ℝ) - 1) - 1) := by
            rw [h1z_split]
            field_simp; ring
          rw [← hderiv_eq]
          exact htot
        have hψ_cont : ContinuousOn ψ (Set.Icc 0 y) :=
          fun z hz => (hψ_deriv z hz).continuousAt.continuousWithinAt
        have hψ_diff : ∀ z ∈ interior (Set.Icc (0 : ℝ) y),
            HasDerivWithinAt ψ ((2 / (d : ℝ)) * z * ((1 - z) ^ (2 / (d : ℝ) - 1) - 1))
              (interior (Set.Icc 0 y)) z := by
          rw [interior_Icc]
          exact fun z hz => (hψ_deriv z ⟨hz.1.le, hz.2.le⟩).hasDerivWithinAt
        have hψ_nonneg : ∀ z ∈ interior (Set.Icc (0 : ℝ) y),
            0 ≤ (2 / (d : ℝ)) * z * ((1 - z) ^ (2 / (d : ℝ) - 1) - 1) := by
          rw [interior_Icc]
          intro z hz
          have h1z_pos : 0 < 1 - z := by linarith [hz.2]
          have h1z_le1 : 1 - z ≤ 1 := by linarith [hz.1]
          have hexp_le0 : 2 / (d : ℝ) - 1 ≤ 0 := by
            have : 2 / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hd_ge
            linarith
          have hr_ge1 : 1 ≤ (1 - z) ^ (2 / (d : ℝ) - 1) :=
            Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1z_pos h1z_le1 hexp_le0
          exact mul_nonneg (mul_nonneg (div_nonneg zero_le_two hd_pos.le) hz.1.le) (sub_nonneg.mpr hr_ge1)
        have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y) hψ_cont hψ_diff hψ_nonneg
        have h0_le : ψ 0 ≤ ψ y := hmono ⟨le_rfl, hy_pos.le⟩ ⟨hy_pos.le, le_rfl⟩ hy_pos.le
        have hψ0 : ψ 0 = 0 := by
          simp only [ψ, sub_zero, Real.one_rpow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, mul_zero, sub_zero]
          have hd2_ne : (d : ℝ) + 2 ≠ 0 := hd2_pos.ne'
          field_simp; ring
        rw [hψ0] at h0_le
        have hPν_y : polyaNum O ν = Pn * (1 - y) ^ (2 / (d : ℝ)) := by
          rw [hP_ratio ν hν_pos, ← h1y]
        have hνPν_y : ν * polyaNum O ν = (n : ℝ) * Pn * (1 - y) ^ (1 + 2 / (d : ℝ)) := by
          have hν_eq : ν = (n : ℝ) * (1 - y) := by rw [h1y]; field_simp
          rw [hPν_y, hν_eq, Real.rpow_add (by linarith), Real.rpow_one]
          ring
        have hdiff_eq :
            ((d : ℝ) / ((d : ℝ) + 2)) * (n : ℝ) * Pn -
              ((n : ℝ) * polyaNum O ν - (2 * ν / ((d : ℝ) + 2)) * polyaNum O ν) -
              ((n : ℝ) / (d : ℝ)) * y ^ 2 * Pn =
            (n : ℝ) * Pn * ψ y := by
          simp only [ψ]
          have : (2 * ν / ((d : ℝ) + 2)) * polyaNum O ν =
              (2 / ((d : ℝ) + 2)) * (ν * polyaNum O ν) := by ring
          rw [this, hνPν_y, hPν_y]
          ring
        have hprod_nonneg : 0 ≤ (n : ℝ) * Pn * ψ y :=
          mul_nonneg (mul_nonneg hn_pos.le hPn_pos.le) h0_le
        linarith
      -- Complete the square in `y`:
      have hcomplete_sq :
          g_n ≤ h_star - (1 + 2 / (d : ℝ)) * h_star * y + ((n : ℝ) / (d : ℝ)) * y ^ 2 := by
        have hsq_nonneg :
            0 ≤ ((n : ℝ) / (d : ℝ)) * (y - (((d : ℝ) + 2) / (2 * (n : ℝ))) * h_star) ^ 2 :=
          mul_nonneg (div_nonneg hn_pos.le hd_pos.le) (sq_nonneg _)
        have hid :
            h_star - (1 + 2 / (d : ℝ)) * h_star * y + ((n : ℝ) / (d : ℝ)) * y ^ 2 =
              (h_star - (((d : ℝ) + 2) ^ 2 / (4 * (d : ℝ) * (n : ℝ))) * h_star ^ 2) +
                ((n : ℝ) / (d : ℝ)) * (y - (((d : ℝ) + 2) / (2 * (n : ℝ))) * h_star) ^ 2 := by
          have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
          have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp; ring
        have hh_quad_n' : g_n ≤ h_star - (((d : ℝ) + 2) ^ 2 / (4 * (d : ℝ) * (n : ℝ))) * h_star ^ 2 :=
          hh_quad_n
        linarith
      have hPn_quad := mul_le_mul_of_nonneg_left hcomplete_sq hPn_pos.le
      have hcomb_algebra :
          Pn * ((n : ℝ) * (d : ℝ) / ((d : ℝ) + 2) - g_n) -
            (Pn * (h_star - (1 + 2 / (d : ℝ)) * h_star * y + ((n : ℝ) / (d : ℝ)) * y ^ 2) - Pn * g_n) =
          ((d : ℝ) / ((d : ℝ) + 2)) * (n : ℝ) * Pn - ((n : ℝ) / (d : ℝ)) * y ^ 2 * Pn -
            Pn * ((1 - (1 + 2 / (d : ℝ)) * y) * h_star) := by
        ring
      have h56_sum : (∑ k ∈ Finset.range n, N.mu k) ≤
          (n : ℝ) * polyaNum O ν - polyaNum O ν * (2 * ν / ((d : ℝ) + 2) + neumannGain O u_n ν) :=
        sum_le_sub_of_ennreal_duality (mul_nonneg hn_pos.le (polyaNum_pos hd hO hν_pos).le) hdual h56
      linarith [h56_sum, hgain_y, hF_quad, hPn_quad, hcomb_algebra]

end PolyaSums

end
