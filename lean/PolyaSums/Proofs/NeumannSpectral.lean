-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyaSums.Defs.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Section 2.3 & Section 5.4: Spectral Decomposition and Trace Formulas for the Trial Operator `A_r`

Given an open set `O ⊂ ℝ^d` of positive finite volume and a momentum radius `r > 0`, defines the
positive self-adjoint trace-class integral operator
  `A_r = ∫_{‖p‖ < r} |u_p⟩⟨u_p| dp`
on `L²(O)`, proves `0 ≤ A_r ≤ 1` from Plancherel, constructs its orthonormal eigenfunctions
`f̃_j ∈ C¹(ℝ^d) ∩ H¹(O)` with eigenvalues `0 ≤ α_j ≤ 1`, proves the exact momentum-integral trace
formulas for `Tr((Λ - H) A_r)` and `Tr((Λ - H) A_r²)`, and derives `neumann_variational_poly`
(Proposition 2.2 and Lemma 5.6) directly from the classical Berezin–Lieb variational principle
`NeumannRieszData.berezin_lieb_var`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal FourierTransform ContDiff

namespace PolyaSums

/-! ### 1. Elementary Hilbert-space tools (weak sequential compactness & Parseval) -/

private lemma complex_inner_eq (x y : ℂ) : inner ℂ x y = star x * y := mul_comm _ _

private lemma gradNormSq_nonneg {d : ℕ} (f : Euc d → ℂ) (x : Euc d) : 0 ≤ gradNormSq f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma exists_weak_subseq_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : ℕ → H) (hu : ∀ n, ‖u n‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (f : H), StrictMono φ ∧ ‖f‖ ≤ 1 ∧
      f ∈ (Submodule.span ℂ (Set.range u)).topologicalClosure ∧
      ∀ v : H, Tendsto (fun m => inner ℂ v (u (φ m))) atTop (nhds (inner ℂ v f)) := by
  -- Step 1: Recursive extraction of nested subsequences `ψ k` so `m ↦ ⟨u k, u (ψ (k+1) m)⟩` converges.
  have hstep : ∀ (k : ℕ) (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        ∃ c : ℂ, Tendsto (fun m => inner ℂ (u k) (u (σ (τ m)))) atTop (nhds c) := by
    intro k σ _
    have hmem : ∀ m, inner ℂ (u k) (u (σ m)) ∈ Metric.closedBall (0 : ℂ) 1 := by
      intro m
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖inner ℂ (u k) (u (σ m))‖ ≤ ‖u k‖ * ‖u (σ m)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul (hu k) (hu (σ m)) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    obtain ⟨c, -, τ, hτ_mono, hτ_lim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hmem
    exact ⟨τ, hτ_mono, c, hτ_lim⟩
  -- Build nested pair `(ψ k, hmono k)` by `Nat.rec` so `build (k + 1)` reduces definitionally.
  let build : (k : ℕ) → { σ : ℕ → ℕ // StrictMono σ } :=
    Nat.rec ⟨id, strictMono_id⟩ fun k prev =>
      let τ := Classical.choose (hstep k prev.1 prev.2)
      let hτ := (Classical.choose_spec (hstep k prev.1 prev.2)).1
      ⟨prev.1 ∘ τ, prev.2.comp hτ⟩
  -- Helper: for `k ≤ n`, `build n` factors through `build k` via a `StrictMono` map.
  have hfactor : ∀ k d : ℕ, ∃ η : ℕ → ℕ, StrictMono η ∧ (build (k + d)).1 = (build k).1 ∘ η := by
    intro k d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨η, hη_mono, hη_eq⟩ := ih
      let τ := Classical.choose (hstep (k + d) (build (k + d)).1 (build (k + d)).2)
      have hτ_mono : StrictMono τ :=
        (Classical.choose_spec (hstep (k + d) (build (k + d)).1 (build (k + d)).2)).1
      refine ⟨η ∘ τ, hη_mono.comp hτ_mono, ?_⟩
      change (build (k + d)).1 ∘ τ = (build k).1 ∘ (η ∘ τ)
      rw [hη_eq]; rfl
  -- Diagonal subsequence `φ k = (build k).1 k`.
  let φ : ℕ → ℕ := fun k => (build k).1 k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    let τ := Classical.choose (hstep k (build k).1 (build k).2)
    have hτ_mono : StrictMono τ :=
      (Classical.choose_spec (hstep k (build k).1 (build k).2)).1
    have hlt : k < τ (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self k) (hτ_mono.id_le (k + 1))
    exact (build k).2 hlt
  -- For every `k`, `m ↦ inner ℂ (u k) (u (φ m))` converges.
  have hconv_base : ∀ k : ℕ, ∃ c : ℂ,
      Tendsto (fun m => inner ℂ (u k) (u (φ m))) atTop (nhds c) := by
    intro k
    obtain ⟨c, hc⟩ := (Classical.choose_spec (hstep k (build k).1 (build k).2)).2
    refine ⟨c, ?_⟩
    rw [← tendsto_add_atTop_iff_nat (k + 1)]
    have htail : ∀ m : ℕ, ∃ j : ℕ, m + (k + 1) ≤ j ∧ φ (m + (k + 1)) = (build (k + 1)).1 j := by
      intro m
      obtain ⟨η, hη_mono, hη_eq⟩ := hfactor (k + 1) m
      refine ⟨η (m + (k + 1)), hη_mono.id_le _, ?_⟩
      dsimp only [φ]
      rw [Nat.add_comm m (k + 1), hη_eq]; rfl
    choose j hj_ge hj_eq using htail
    have hj_tendsto : Tendsto j atTop atTop :=
      Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨b, fun m hm => le_trans (by omega) (hj_ge m)⟩
    have hlim : Tendsto (fun m => inner ℂ (u k) (u ((build (k + 1)).1 (j m)))) atTop (nhds c) :=
      hc.comp hj_tendsto
    simpa only [hj_eq] using hlim
  -- Consequently, for every `k`, `m ↦ inner ℂ (u (φ m)) (u k)` converges (conjugate-linear).
  have hconv_base_conj : ∀ k : ℕ, ∃ c : ℂ,
      Tendsto (fun m => inner ℂ (u (φ m)) (u k)) atTop (nhds c) := by
    intro k
    obtain ⟨c, hc⟩ := hconv_base k
    refine ⟨star c, ?_⟩
    have hlim := (continuous_star.tendsto c).comp hc
    refine hlim.congr fun m => ?_
    change star (inner ℂ (u k) (u (φ m))) = inner ℂ (u (φ m)) (u k)
    exact inner_conj_symm (u (φ m)) (u k)
  -- Step 2: Closed span `M` of `range u`.
  let M : Submodule ℂ H := (Submodule.span ℂ (Set.range u)).topologicalClosure
  have hM_closed : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have hconv_span : ∀ v ∈ Submodule.span ℂ (Set.range u),
      ∃ c : ℂ, Tendsto (fun m => inner ℂ (u (φ m)) v) atTop (nhds c) := by
    intro v hv
    refine Submodule.span_induction (p := fun v _ => ∃ c : ℂ,
        Tendsto (fun m => inner ℂ (u (φ m)) v) atTop (nhds c)) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨k, rfl⟩
      exact hconv_base_conj k
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
      refine ⟨cx + cy, ?_⟩
      simpa only [inner_add_right] using hcx.add hcy
    · rintro a x _ ⟨cx, hcx⟩
      refine ⟨a * cx, ?_⟩
      simpa only [inner_smul_right] using hcx.const_mul a
  -- Step 3: Cauchy on `M` by uniform bound `‖u _‖ ≤ 1`.
  have hcauchy_M : ∀ v ∈ M, CauchySeq (fun m => inner ℂ (u (φ m)) v) := by
    intro v hv
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hv' : v ∈ closure (Submodule.span ℂ (Set.range u) : Set H) := hv
    rw [Metric.mem_closure_iff] at hv'
    obtain ⟨w, hw_mem, hw_dist⟩ := hv' (ε / 3) (by positivity)
    obtain ⟨c, hc⟩ := hconv_span w hw_mem
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdiff_m : ‖inner ℂ (u (φ m)) v - inner ℂ (u (φ m)) w‖ < ε / 3 := by
      rw [← inner_sub_right]
      calc ‖inner ℂ (u (φ m)) (v - w)‖ ≤ ‖u (φ m)‖ * ‖v - w‖ := norm_inner_le_norm _ _
        _ ≤ 1 * ‖v - w‖ := mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)
        _ = dist v w := by rw [one_mul, dist_eq_norm]
        _ < ε / 3 := hw_dist
    have hdiff_n : ‖inner ℂ (u (φ n)) v - inner ℂ (u (φ n)) w‖ < ε / 3 := by
      rw [← inner_sub_right]
      calc ‖inner ℂ (u (φ n)) (v - w)‖ ≤ ‖u (φ n)‖ * ‖v - w‖ := norm_inner_le_norm _ _
        _ ≤ 1 * ‖v - w‖ := mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)
        _ = dist v w := by rw [one_mul, dist_eq_norm]
        _ < ε / 3 := hw_dist
    have hmid : dist (inner ℂ (u (φ m)) w) (inner ℂ (u (φ n)) w) < ε / 3 := hN m hm n hn
    rw [dist_eq_norm] at hmid ⊢
    have htri : inner ℂ (u (φ m)) v - inner ℂ (u (φ n)) v =
        (inner ℂ (u (φ m)) v - inner ℂ (u (φ m)) w) +
        (inner ℂ (u (φ m)) w - inner ℂ (u (φ n)) w) -
        (inner ℂ (u (φ n)) v - inner ℂ (u (φ n)) w) := by ring
    rw [htri]
    calc ‖(inner ℂ (u (φ m)) v - inner ℂ (u (φ m)) w) +
            (inner ℂ (u (φ m)) w - inner ℂ (u (φ n)) w) -
            (inner ℂ (u (φ n)) v - inner ℂ (u (φ n)) w)‖
        ≤ ‖(inner ℂ (u (φ m)) v - inner ℂ (u (φ m)) w) +
            (inner ℂ (u (φ m)) w - inner ℂ (u (φ n)) w)‖ +
          ‖inner ℂ (u (φ n)) v - inner ℂ (u (φ n)) w‖ := norm_sub_le _ _
      _ ≤ ‖inner ℂ (u (φ m)) v - inner ℂ (u (φ m)) w‖ +
          ‖inner ℂ (u (φ m)) w - inner ℂ (u (φ n)) w‖ +
          ‖inner ℂ (u (φ n)) v - inner ℂ (u (φ n)) w‖ := add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  -- Step 4: Bounded linear functional on `M` -> Riesz representation `f₀ ∈ M`.
  let L_fun : M → ℂ := fun v => limUnder atTop (fun m => inner ℂ (u (φ m)) (v : H))
  have hL_tendsto : ∀ v : M, Tendsto (fun m => inner ℂ (u (φ m)) (v : H)) atTop (nhds (L_fun v)) :=
    fun v => (hcauchy_M v.1 v.2).tendsto_limUnder
  have hL_add : ∀ x y : M, L_fun (x + y) = L_fun x + L_fun y := fun x y =>
    tendsto_nhds_unique (hL_tendsto (x + y))
      (by simpa only [Submodule.coe_add, inner_add_right] using (hL_tendsto x).add (hL_tendsto y))
  have hL_smul : ∀ (a : ℂ) (x : M), L_fun (a • x) = a * L_fun x := fun a x =>
    tendsto_nhds_unique (hL_tendsto (a • x))
      (by simpa only [Submodule.coe_smul, inner_smul_right] using (hL_tendsto x).const_mul a)
  have hL_norm : ∀ v : M, ‖L_fun v‖ ≤ 1 * ‖v‖ := by
    intro v
    rw [one_mul]
    have hle : ∀ m, ‖inner ℂ (u (φ m)) (v : H)‖ ≤ ‖v‖ := fun m => by
      calc ‖inner ℂ (u (φ m)) (v : H)‖ ≤ ‖u (φ m)‖ * ‖(v : H)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * ‖(v : H)‖ := mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)
        _ = ‖v‖ := one_mul _
    exact le_of_tendsto ((hL_tendsto v).norm) (Eventually.of_forall hle)
  let L : M →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := L_fun, map_add' := hL_add, map_smul' := hL_smul } 1 hL_norm
  let f₀ : M := (InnerProductSpace.toDual ℂ M).symm L
  have hf₀_norm : ‖(f₀ : H)‖ ≤ 1 := by
    change ‖f₀‖ ≤ 1
    rw [show ‖f₀‖ = ‖L‖ from (InnerProductSpace.toDual ℂ M).symm.norm_map L]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one hL_norm
  have hf₀_inner : ∀ v : M, inner ℂ (f₀ : H) (v : H) = L_fun v := by
    intro v
    change inner ℂ f₀ v = L v
    exact InnerProductSpace.toDual_symm_apply (x := v) (y := L)
  -- Step 5: Extend weak convergence from `M` to all of `H` via orthogonal projection onto `M`.
  refine ⟨φ, (f₀ : H), hφ_mono, hf₀_norm, f₀.2, fun v => ?_⟩
  have hv_decomp : v = (M.starProjection v : H) + (v - (M.starProjection v : H)) := by abel
  have horth : v - (M.starProjection v : H) ∈ Mᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hinner_m : ∀ m, inner ℂ (u (φ m)) v = inner ℂ (u (φ m)) (M.starProjection v : H) := by
    intro m
    have hu_mem : u (φ m) ∈ M :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ m, rfl⟩)
    have h0 : inner ℂ (u (φ m)) (v - (M.starProjection v : H)) = 0 :=
      (Submodule.mem_orthogonal M _).mp horth (u (φ m)) hu_mem
    conv_lhs => rw [hv_decomp]
    rw [inner_add_right, h0, add_zero]
  have hinner_f : inner ℂ (f₀ : H) v = inner ℂ (f₀ : H) (M.starProjection v : H) := by
    have h0 : inner ℂ (f₀ : H) (v - (M.starProjection v : H)) = 0 :=
      (Submodule.mem_orthogonal M _).mp horth (f₀ : H) f₀.2
    conv_lhs => rw [hv_decomp]
    rw [inner_add_right, h0, add_zero]
  let pm : M := ⟨M.starProjection v, Submodule.starProjection_apply_mem M v⟩
  have hconj_lim : Tendsto (fun m => inner ℂ (u (φ m)) v) atTop (nhds (inner ℂ (f₀ : H) v)) := by
    simp_rw [hinner_m, hinner_f]
    change Tendsto (fun m => inner ℂ (u (φ m)) (pm : H)) atTop (nhds (inner ℂ (f₀ : H) (pm : H)))
    rw [hf₀_inner pm]
    exact hL_tendsto pm
  have hlim : Tendsto (fun m => star (inner ℂ (u (φ m)) v)) atTop (nhds (star (inner ℂ (f₀ : H) v))) :=
    (continuous_star.tendsto _).comp hconj_lim
  have hlim' : Tendsto (fun m => inner ℂ v (u (φ m))) atTop (nhds (inner ℂ v (f₀ : H))) := by
    have hs : star (inner ℂ (f₀ : H) v) = inner ℂ v (f₀ : H) := inner_conj_symm v (f₀ : H)
    rw [hs] at hlim
    exact hlim.congr fun m => inner_conj_symm v (u (φ m))
  exact hlim'

/-- Bessel's inequality and exact Parseval identity for an orthogonal sequence `(e : ℕ → H)`
whose nonzero entries are unit vectors, on `S = (span ℂ (range e)).topologicalClosure`. -/
private lemma orthonormal_zero_bessel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : ℕ → H)
    (hunit : ∀ j, e j = 0 ∨ ‖e j‖ = 1)
    (horth : ∀ j k, j ≠ k → inner ℂ (e j) (e k) = 0)
    (v : H) (F : Finset ℕ) :
    ‖v - ∑ j ∈ F, inner ℂ (e j) v • e j‖ ^ 2 =
      ‖v‖ ^ 2 - ∑ j ∈ F, ‖inner ℂ (e j) v‖ ^ 2 := by
  set s : H := ∑ j ∈ F, inner ℂ (e j) v • e j
  have hinner_vs : inner ℂ v s = ∑ j ∈ F, ((‖inner ℂ (e j) v‖ ^ 2 : ℝ) : ℂ) := by
    simp only [s, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← inner_conj_symm v (e j), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hinner_ss : inner ℂ s s = ∑ j ∈ F, ((‖inner ℂ (e j) v‖ ^ 2 : ℝ) : ℂ) := by
    simp only [s, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_eq_single j]
    · rcases hunit j with h0 | h1
      · simp [h0]
      · rw [inner_self_eq_norm_sq_to_K, h1]
        simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_one, one_pow, mul_one]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro k _ hkj
      rw [horth k j hkj, mul_zero]
    · intro hj'; exact absurd hj hj'
  have hre_norm : ∀ x : H, (inner ℂ x x).re = ‖x‖ ^ 2 := fun x => by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hexp : inner ℂ (v - s) (v - s) =
      inner ℂ v v - inner ℂ v s - inner ℂ s v + inner ℂ s s := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have hinner_sv : inner ℂ s v = inner ℂ v s := by
    rw [← inner_conj_symm s v, hinner_vs]
    simp [map_sum]
  rw [← hre_norm (v - s), hexp, hinner_sv, hinner_vs, hinner_ss]
  simp only [Complex.add_re, Complex.sub_re, hre_norm v, Complex.re_sum, Complex.ofReal_re]
  ring

private lemma orthonormal_zero_parseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : ℕ → H)
    (hunit : ∀ j, e j = 0 ∨ ‖e j‖ = 1)
    (horth : ∀ j k, j ≠ k → inner ℂ (e j) (e k) = 0)
    {v : H} (hv : v ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure) :
    HasSum (fun j : ℕ => ‖inner ℂ (e j) v‖ ^ 2) (‖v‖ ^ 2) := by
  have hle : ∀ F : Finset ℕ, ∑ j ∈ F, ‖inner ℂ (e j) v‖ ^ 2 ≤ ‖v‖ ^ 2 := fun F => by
    have h := orthonormal_zero_bessel e hunit horth v F
    linarith [sq_nonneg ‖v - ∑ j ∈ F, inner ℂ (e j) v • e j‖]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => sq_nonneg _)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hv' : v ∈ closure (Submodule.span ℂ (Set.range e) : Set H) := hv
  rw [Metric.mem_closure_iff] at hv'
  obtain ⟨w, hw_mem, hw_dist⟩ := hv' (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  -- Express `w ∈ span ℂ (range e)` as a finite linear combination of `e j` for `j < N`.
  have hw_fin : ∃ N : ℕ, w ∈ Submodule.span ℂ (e '' (Finset.range N : Set ℕ)) := by
    refine Submodule.span_induction (p := fun w _ =>
        ∃ N : ℕ, w ∈ Submodule.span ℂ (e '' (Finset.range N : Set ℕ))) ?_ ?_ ?_ ?_ hw_mem
    · rintro _ ⟨k, rfl⟩
      refine ⟨k + 1, Submodule.subset_span ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_self k)), rfl⟩⟩
    · exact ⟨0, Submodule.zero_mem _⟩
    · rintro x y _ _ ⟨Nx, hNx⟩ ⟨Ny, hNy⟩
      refine ⟨max Nx Ny, Submodule.add_mem _ ?_ ?_⟩
      · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono (le_max_left _ _)))) hNx
      · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono (le_max_right _ _)))) hNy
    · rintro a x _ ⟨Nx, hNx⟩
      exact ⟨Nx, Submodule.smul_mem _ a hNx⟩
  obtain ⟨N, hN⟩ := hw_fin
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle (Finset.range n))), neg_sub,
    ← orthonormal_zero_bessel e hunit horth v (Finset.range n)]
  set s : H := ∑ j ∈ Finset.range n, inner ℂ (e j) v • e j
  -- Show `v - s` is orthogonal to `e j` for all `j < n`, hence to `s - w`!
  have horth_ej : ∀ j < n, inner ℂ (e j) (v - s) = 0 := by
    intro j hj
    rw [inner_sub_right]
    simp only [s, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single j]
    · rcases hunit j with h0 | h1
      · simp [h0]
      · rw [inner_self_eq_norm_sq_to_K, h1]; simp
    · intro k _ hkj; rw [horth j k (Ne.symm hkj), mul_zero]
    · intro hj'; exact absurd (Finset.mem_range.mpr hj) hj'
  have hs_mem : s ∈ Submodule.span ℂ (e '' (Finset.range n : Set ℕ)) :=
    Submodule.sum_mem _ fun j hj =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩)
  have hw_mem_n : w ∈ Submodule.span ℂ (e '' (Finset.range n : Set ℕ)) :=
    Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono hn))) hN
  have hsw_orth : inner ℂ (s - w) (v - s) = 0 := by
    have hmem : s - w ∈ Submodule.span ℂ (e '' (Finset.range n : Set ℕ)) :=
      Submodule.sub_mem _ hs_mem hw_mem_n
    refine Submodule.span_induction (p := fun z _ => inner ℂ z (v - s) = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨j, hj, rfl⟩
      exact horth_ej j (Finset.mem_range.mp (Finset.mem_coe.mp hj))
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro a x _ hx; rw [inner_smul_left, hx, mul_zero]
  have hpyth : ‖v - w‖ ^ 2 = ‖v - s‖ ^ 2 + ‖s - w‖ ^ 2 := by
    have hsplit : v - w = (v - s) + (s - w) := by abel
    rw [hsplit]
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (x := v - s) (y := s - w)
      (by rw [← inner_conj_symm, hsw_orth, map_zero])
    linarith
  have hvs_le : ‖v - s‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by linarith [sq_nonneg ‖s - w‖]
  have hvw_lt : ‖v - w‖ ^ 2 < ε := by
    rw [← dist_eq_norm]
    have hsq : dist v w ^ 2 < Real.sqrt ε ^ 2 :=
      sq_lt_sq' (by linarith [dist_nonneg (x := v) (y := w), Real.sqrt_pos.mpr hε]) hw_dist
    rwa [Real.sq_sqrt hε.le] at hsq
  linarith

/-! ### 2. Plancherel identity on `L²(O)` -/

private lemma coeFn_fourier_toLp_ae_eq' {d : ℕ} {f : Euc d → ℂ}
    (hL1 : Integrable f volume) (hL2 : MemLp f 2 volume) :
    ((𝓕 (hL2.toLp f) : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ) =ᵐ[volume] 𝓕 f := by
  set F₂ : Euc d → ℂ := ((𝓕 (hL2.toLp f) : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ)
  have hF₁_cont : Continuous (𝓕 f) := by
    change Continuous (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (Euc d)) f)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hL1
  have hloc : LocallyIntegrable (fun ξ : Euc d => F₂ ξ - 𝓕 f ξ) volume :=
    ((Lp.memLp (𝓕 (hL2.toLp f))).locallyIntegrable (by norm_num)).sub hF₁_cont.locallyIntegrable
  have hzero : (fun ξ : Euc d => F₂ ξ - 𝓕 f ξ) =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro g hg_smooth hg_cpt
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
    have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    let ψ : SchwartzMap (Euc d) ℂ := hg₁.toSchwartzMap hg₂
    have hψ_apply : ∀ ξ : Euc d, ψ ξ = (g ξ : ℂ) := fun _ => rfl
    have h1_int : Integrable (fun ξ : Euc d => g ξ • F₂ ξ) volume := by
      have hψ_L2 : MemLp (fun ξ : Euc d => ψ ξ) 2 volume := ψ.memLp 2 volume
      have hmul : Integrable (fun ξ : Euc d => ψ ξ • F₂ ξ) volume :=
        hψ_L2.integrable_mul (Lp.memLp (𝓕 (hL2.toLp f)))
      refine hmul.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [hψ_apply, Complex.real_smul, smul_eq_mul]
    have h2_int : Integrable (fun ξ : Euc d => g ξ • 𝓕 f ξ) volume :=
      (hg_smooth.continuous.smul hF₁_cont).integrable_of_hasCompactSupport hg_cpt.smul_right
    have hsub : (∫ ξ : Euc d, g ξ • (F₂ ξ - 𝓕 f ξ)) =
        (∫ ξ : Euc d, g ξ • F₂ ξ) - (∫ ξ : Euc d, g ξ • 𝓕 f ξ) := by
      simp_rw [smul_sub]; exact integral_sub h1_int h2_int
    rw [hsub, sub_eq_zero]
    have hL : (∫ ξ : Euc d, g ξ • F₂ ξ) =
        ((𝓕 (hL2.toLp f) : Lp ℂ 2 (volume : Measure (Euc d))) : TemperedDistribution (Euc d) ℂ) ψ := by
      rw [Lp.toTemperedDistribution_apply]; congr 1
    have hR : ((𝓕 (hL2.toLp f) : Lp ℂ 2 (volume : Measure (Euc d))) : TemperedDistribution (Euc d) ℂ) ψ =
        ∫ x : Euc d, (𝓕 (ψ : Euc d → ℂ) x) • f x := by
      rw [← Lp.fourier_toTemperedDistribution_eq (hL2.toLp f),
        TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (hL2.coeFn_toLp.mono fun x hx => ?_)
      dsimp only; rw [hx]; rfl
    have hflip : (∫ x : Euc d, (𝓕 (ψ : Euc d → ℂ) x) • f x) =
        ∫ ξ : Euc d, (ψ ξ) • 𝓕 f ξ := by
      have hfl := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Euc d))
        Real.continuous_fourierChar continuous_inner (ψ.integrable (μ := volume)) hL1
      have hLflip : (innerₗ (Euc d)).flip = innerₗ (Euc d) := by
        ext x y; exact real_inner_comm x y
      rw [hLflip] at hfl
      exact hfl
    rw [hL, hR, hflip]; congr 1
  exact hzero.mono fun ξ hξ => sub_eq_zero.mp hξ

private lemma plancherel_L2_restrict {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    (g : Lp (α := Euc d) ℂ 2 (volume.restrict O)) :
    Integrable (fun p : Euc d => ‖∫ x in O, star (planeWave O p x) * (g : Euc d → ℂ) x‖ ^ 2) ∧
    (∫ p : Euc d, ‖∫ x in O, star (planeWave O p x) * (g : Euc d → ℂ) x‖ ^ 2) = ‖g‖ ^ 2 := by
  have hOm : MeasurableSet O := hO.1.measurableSet
  let f : Euc d → ℂ := O.indicator (g : Euc d → ℂ)
  have hf_L2 : MemLp f 2 volume := (memLp_indicator_iff_restrict hOm.nullMeasurableSet).mpr (Lp.memLp g)
  have hf_L1 : Integrable f volume := by
    have h1 : MemLp (O.indicator (fun _ => (1 : ℂ))) 2 volume :=
      memLp_indicator_const 2 hOm.nullMeasurableSet (1 : ℂ) (Or.inr hO.2.2.ne)
    refine (hf_L2.integrable_mul h1).congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ O <;> simp [f, hx]
  have hae := coeFn_fourier_toLp_ae_eq' hf_L1 hf_L2
  have hmem_F : MemLp (𝓕 f) 2 volume := (Lp.memLp (𝓕 (hf_L2.toLp f))).ae_eq hae
  have hInt_F : Integrable (fun ξ : Euc d => ‖𝓕 f ξ‖ ^ 2) volume :=
    hmem_F.integrable_norm_pow (by norm_num)
  have hnorm_F : (∫ ξ : Euc d, ‖𝓕 f ξ‖ ^ 2) = ‖g‖ ^ 2 := by
    have hplanch : ‖𝓕 (hf_L2.toLp f)‖ ^ 2 = ‖hf_L2.toLp f‖ ^ 2 := by rw [Lp.norm_fourier_eq]
    have hlhs : ‖𝓕 (hf_L2.toLp f)‖ ^ 2 = ∫ ξ : Euc d, ‖𝓕 f ξ‖ ^ 2 := by
      have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (𝓕 (hf_L2.toLp f))
      rw [L2.inner_def] at h1
      have h2 : (∫ ξ : Euc d, @inner ℂ ℂ _
          (((𝓕 (hf_L2.toLp f) : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ) ξ)
          (((𝓕 (hf_L2.toLp f) : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ) ξ)) =
          ((∫ ξ : Euc d, ‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [show ((∫ ξ : Euc d, ‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) = ∫ ξ : Euc d, ((‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) from
          (Complex.ofRealCLM.integral_comp_comm hInt_F).symm]
        refine integral_congr_ae (hae.mono fun ξ hξ => ?_)
        dsimp only; rw [hξ]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (𝓕 f ξ)).trans (by simp)
      exact Complex.ofReal_injective (by rw [← h2, h1]; simp)
    have hrhs : ‖hf_L2.toLp f‖ ^ 2 = ‖g‖ ^ 2 := by
      have hg_sq : Integrable (fun x : Euc d => ‖(g : Euc d → ℂ) x‖ ^ 2) (volume.restrict O) :=
        (Lp.memLp g).integrable_norm_pow (by norm_num)
      have hf_sq : Integrable (fun x : Euc d => ‖f x‖ ^ 2) volume :=
        hf_L2.integrable_norm_pow (by norm_num)
      have hnorm_g : ‖g‖ ^ 2 = ∫ x in O, ‖(g : Euc d → ℂ) x‖ ^ 2 := by
        have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g
        rw [L2.inner_def] at h1
        have h2 : (∫ x in O, @inner ℂ ℂ _ ((g : Euc d → ℂ) x) ((g : Euc d → ℂ) x)) =
            ((∫ x in O, ‖(g : Euc d → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
          rw [show ((∫ x in O, ‖(g : Euc d → ℂ) x‖ ^ 2 : ℝ) : ℂ) =
              ∫ x in O, ((‖(g : Euc d → ℂ) x‖ ^ 2 : ℝ) : ℂ) from
            (Complex.ofRealCLM.integral_comp_comm hg_sq).symm]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((g : Euc d → ℂ) x)).trans (by simp)
        exact Complex.ofReal_injective (by rw [← h2, h1]; simp)
      have hnorm_f : ‖hf_L2.toLp f‖ ^ 2 = ∫ x : Euc d, ‖f x‖ ^ 2 := by
        have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf_L2.toLp f)
        rw [L2.inner_def] at h1
        have h2 : (∫ x : Euc d, @inner ℂ ℂ _
            (((hf_L2.toLp f : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ) x)
            (((hf_L2.toLp f : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ) x)) =
            ((∫ x : Euc d, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
          rw [show ((∫ x : Euc d, ‖f x‖ ^ 2 : ℝ) : ℂ) = ∫ x : Euc d, ((‖f x‖ ^ 2 : ℝ) : ℂ) from
            (Complex.ofRealCLM.integral_comp_comm hf_sq).symm]
          refine integral_congr_ae (hf_L2.coeFn_toLp.mono fun x hx => ?_)
          dsimp only; rw [hx]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f x)).trans (by simp)
        exact Complex.ofReal_injective (by rw [← h2, h1]; simp)
      rw [hnorm_f, hnorm_g]
      have hfeq : (fun x : Euc d => ‖f x‖ ^ 2) = O.indicator (fun x => ‖(g : Euc d → ℂ) x‖ ^ 2) := by
        ext x; by_cases hx : x ∈ O <;> simp [f, hx]
      rw [hfeq, integral_indicator hOm]
    linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
  have hpw_eq : ∀ p : Euc d,
      (∫ x in O, star (planeWave O p x) * (g : Euc d → ℂ) x) =
        (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • p) := by
    intro p
    rw [Real.fourier_eq, ← integral_const_mul, ← integral_indicator hOm]
    congr 1; ext x
    by_cases hx : x ∈ O
    · simp only [Set.indicator_of_mem hx, planeWave, f, Circle.smul_def,
        Real.fourierChar_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
        smul_eq_mul, map_one, mul_one]
      rw [← Complex.exp_conj]
      have hconj : (starRingEnd ℂ) (Complex.I * (inner ℝ p x : ℂ)) =
          ↑(2 * Real.pi * (-inner ℝ x ((2 * Real.pi)⁻¹ • p))) * Complex.I := by
        rw [map_mul, Complex.conj_I, Complex.conj_ofReal, real_inner_smul_right, real_inner_comm]
        push_cast; field_simp [h2pi_ne]
      rw [hconj]; ring
    · simp [Set.indicator_of_notMem hx, f]
  have hpow : ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2pi_pos.le]; congr 1; push_cast; ring
  have hfn_eq : (fun p : Euc d => ‖∫ x in O, star (planeWave O p x) * (g : Euc d → ℂ) x‖ ^ 2) =
      fun p => (2 * Real.pi) ^ (-(d : ℝ)) * ‖𝓕 f ((2 * Real.pi)⁻¹ • p)‖ ^ 2 := by
    ext p; rw [hpw_eq p, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), hpow]
  rw [hfn_eq]
  refine ⟨(hInt_F.comp_smul (inv_ne_zero h2pi_ne)).const_mul _, ?_⟩
  rw [integral_const_mul,
    Measure.integral_comp_smul volume (fun ξ : Euc d => ‖𝓕 f ξ‖ ^ 2) (2 * Real.pi)⁻¹,
    finrank_euclideanSpace_fin, inv_pow, inv_inv,
    abs_of_pos (pow_pos h2pi_pos d), smul_eq_mul, ← mul_assoc]
  have hcancel : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h2pi_pos, neg_add_cancel, Real.rpow_zero]
  rw [hcancel, one_mul, hnorm_F]

/-! ### 3. Plane-wave kernel operator `A_r` on `L²(O)` and its spectral decomposition -/

private def upFn (d : ℕ) (p x : Euc d) : ℂ :=
  ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) * Complex.exp (Complex.I * (inner ℝ p x : ℂ))

private lemma norm_upFn (d : ℕ) (p x : Euc d) :
    ‖upFn d p x‖ = (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
  unfold upFn
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hexp : Complex.I * (inner ℝ p x : ℂ) = ((inner ℝ p x : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma upFn_eq_planeWave {d : ℕ} {O : Set (Euc d)} (p : Euc d) {x : Euc d} (hx : x ∈ O) :
    upFn d p x = planeWave O p x := by
  simp [upFn, planeWave, hx]

private lemma upFn_memLp {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (p : Euc d) :
    MemLp (upFn d p) 2 (volume.restrict O) := by
  have : IsFiniteMeasure (volume.restrict O) := ⟨by simpa using hO.2.2⟩
  have hcont : Continuous (upFn d p) :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
  exact MemLp.of_bound hcont.aestronglyMeasurable ((2 * Real.pi) ^ (-(d : ℝ) / 2))
    (Eventually.of_forall fun x => (norm_upFn d p x).le)

private def upLp {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (p : Euc d) :
    Lp (α := Euc d) ℂ 2 (volume.restrict O) :=
  (upFn_memLp hO p).toLp (upFn d p)

private lemma inner_upLp_eq {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    (p : Euc d) (g : Lp (α := Euc d) ℂ 2 (volume.restrict O)) :
    inner ℂ (upLp hO p) g = ∫ x in O, star (upFn d p x) * (g : Euc d → ℂ) x := by
  rw [L2.inner_def]
  refine integral_congr_ae ((upFn_memLp hO p).coeFn_toLp.mono fun x hx => ?_)
  dsimp only [upLp]; rw [hx, complex_inner_eq]

private lemma inner_upLp_eq_planeWave {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    (p : Euc d) (g : Lp (α := Euc d) ℂ 2 (volume.restrict O)) :
    inner ℂ (upLp hO p) g = ∫ x in O, star (planeWave O p x) * (g : Euc d → ℂ) x := by
  rw [inner_upLp_eq]
  refine setIntegral_congr_fun hO.1.measurableSet fun x hx => ?_
  rw [upFn_eq_planeWave p hx]

private lemma inner_upLp_upLp {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (p q : Euc d) :
    inner ℂ (upLp hO p) (upLp hO q) = overlapP O p q := by
  rw [inner_upLp_eq]
  have h1 : (∫ x in O, star (upFn d p x) * (upLp hO q : Euc d → ℂ) x) =
      ∫ x in O, star (upFn d p x) * upFn d q x :=
    integral_congr_ae ((upFn_memLp hO q).coeFn_toLp.mono fun x hx => by dsimp only [upLp]; rw [hx])
  rw [h1]
  unfold overlapP hatInd upFn
  rw [← integral_const_mul]
  congr 1; ext x
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hpow : ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) * ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) =
      (2 * Real.pi) ^ (-(d : ℝ)) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hexp_mul : Complex.exp (-Complex.I * (inner ℝ p x : ℂ)) *
      Complex.exp (Complex.I * (inner ℝ q x : ℂ)) =
      Complex.exp (-Complex.I * (inner ℝ (p - q) x : ℂ)) := by
    rw [← Complex.exp_add, inner_sub_left]; congr 1; push_cast; ring
  have hpow_c : (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) = (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) := by
    exact_mod_cast hpow
  calc (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (inner ℝ p x : ℂ)) *
        ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (inner ℝ q x : ℂ)))
      = ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * (inner ℝ p x : ℂ)) * Complex.exp (Complex.I * (inner ℝ q x : ℂ))) := by ring
    _ = (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (inner ℝ (p - q) x : ℂ)) := by rw [hpow_c, hexp_mul]

private lemma norm_upLp_sq {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (p : Euc d) :
    ‖upLp hO p‖ ^ 2 = (overlapP O p p).re := by
  have h := inner_upLp_upLp hO p p
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h
  have hre := congrArg Complex.re h
  simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using hre

private lemma overlapP_diag_re {d : ℕ} {O : Set (Euc d)} (_hO : IsFiniteVolOpen O) (p : Euc d) :
    (overlapP O p p).re = (2 * Real.pi) ^ (-(d : ℝ)) * vol O := by
  unfold overlapP hatInd vol
  simp only [sub_self, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    setIntegral_const, Measure.real, Complex.real_smul, mul_one, ← Complex.ofReal_mul,
    Complex.ofReal_re]

private lemma continuous_upLp {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) :
    Continuous (upLp hO) := by
  rw [continuous_iff_seqContinuous]
  intro u p hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n => ‖upLp hO (u n) - upLp hO p‖ ^ 2) atTop (nhds 0) := by
    have hnorm_eq : ∀ n, ‖upLp hO (u n) - upLp hO p‖ ^ 2 =
        ∫ x in O, ‖upFn d (u n) x - upFn d p x‖ ^ 2 := by
      intro n
      have hmem : MemLp (fun x => upFn d (u n) x - upFn d p x) 2 (volume.restrict O) :=
        (upFn_memLp hO (u n)).sub (upFn_memLp hO p)
      have hsq_int : Integrable (fun x => ‖upFn d (u n) x - upFn d p x‖ ^ 2) (volume.restrict O) :=
        hmem.integrable_norm_pow (by norm_num)
      have hae : ((upLp hO (u n) - upLp hO p : Lp ℂ 2 (volume.restrict O)) : Euc d → ℂ) =ᵐ[volume.restrict O]
          fun x => upFn d (u n) x - upFn d p x := by
        filter_upwards [Lp.coeFn_sub (upLp hO (u n)) (upLp hO p),
          (upFn_memLp hO (u n)).coeFn_toLp, (upFn_memLp hO p).coeFn_toLp] with x h1 h2 h3
        rw [h1, Pi.sub_apply]
        dsimp only [upLp]; rw [h2, h3]
      have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (upLp hO (u n) - upLp hO p)
      rw [L2.inner_def] at h1
      have h2 : (∫ x in O, @inner ℂ ℂ _
          (((upLp hO (u n) - upLp hO p : Lp ℂ 2 (volume.restrict O)) : Euc d → ℂ) x)
          (((upLp hO (u n) - upLp hO p : Lp ℂ 2 (volume.restrict O)) : Euc d → ℂ) x)) =
          ((∫ x in O, ‖upFn d (u n) x - upFn d p x‖ ^ 2 : ℝ) : ℂ) := by
        rw [show ((∫ x in O, ‖upFn d (u n) x - upFn d p x‖ ^ 2 : ℝ) : ℂ) =
            ∫ x in O, ((‖upFn d (u n) x - upFn d p x‖ ^ 2 : ℝ) : ℂ) from
          (Complex.ofRealCLM.integral_comp_comm hsq_int).symm]
        refine integral_congr_ae (hae.mono fun x hx => ?_)
        dsimp only; rw [hx]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).trans (by simp)
      exact Complex.ofReal_injective (by rw [← h2, h1]; simp)
    simp_rw [hnorm_eq]
    rw [show (0 : ℝ) = ∫ _ in O, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence
      (fun _ => (2 * (2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ 2) ?_ ?_ ?_ ?_
    · intro n
      have hcont : Continuous (fun x => ‖upFn d (u n) x - upFn d p x‖ ^ 2) := by
        have hc1 : Continuous (upFn d (u n)) :=
          continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
        have hc2 : Continuous (upFn d p) :=
          continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
        exact (hc1.sub hc2).norm.pow 2
      exact hcont.aestronglyMeasurable
    · exact integrableOn_const hO.2.2.ne
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : ‖upFn d (u n) x - upFn d p x‖ ≤ 2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
        calc ‖upFn d (u n) x - upFn d p x‖
            ≤ ‖upFn d (u n) x‖ + ‖upFn d p x‖ := norm_sub_le _ _
          _ = 2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) := by rw [norm_upFn, norm_upFn]; ring
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    · refine Eventually.of_forall fun x => ?_
      have hc : Continuous (fun q : Euc d => ‖upFn d q x - upFn d p x‖ ^ 2) :=
        ((continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.inner continuous_const))))).sub continuous_const).norm.pow 2
      have h0 : ‖upFn d p x - upFn d p x‖ ^ 2 = 0 := by simp
      have hlim := (hc.tendsto p).comp hu
      simpa only [Function.comp_def, h0] using hlim
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

private def opAr {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (g : Lp (α := Euc d) ℂ 2 (volume.restrict O)) :
    Lp (α := Euc d) ℂ 2 (volume.restrict O) :=
  ∫ p in Metric.ball (0 : Euc d) r, inner ℂ (upLp hO p) g • upLp hO p

private def formQr {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (g : Lp (α := Euc d) ℂ 2 (volume.restrict O)) : ℝ :=
  ∫ p in Metric.ball (0 : Euc d) r, ‖inner ℂ (upLp hO p) g‖ ^ 2

private lemma integrableOn_opAr {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (g : Lp (α := Euc d) ℂ 2 (volume.restrict O)) :
    IntegrableOn (fun p : Euc d => inner ℂ (upLp hO p) g • upLp hO p)
      (Metric.ball (0 : Euc d) r) volume := by
  have hcont : Continuous (fun p : Euc d => inner ℂ (upLp hO p) g • upLp hO p) := by
    have h1 : Continuous (fun p : Euc d => inner ℂ (upLp hO p) g) :=
      (continuous_upLp hO).inner continuous_const
    exact h1.smul (continuous_upLp hO)
  refine (integrableOn_const (C := ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) * ‖g‖)
      measure_ball_lt_top.ne).mono' hcont.aestronglyMeasurable ?_
  refine Eventually.of_forall fun p => ?_
  rw [norm_smul]
  have hn : ‖upLp hO p‖ ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) * vol O := by
    rw [norm_upLp_sq, overlapP_diag_re hO]
  calc ‖inner ℂ (upLp hO p) g‖ * ‖upLp hO p‖
      ≤ (‖upLp hO p‖ * ‖g‖) * ‖upLp hO p‖ :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖upLp hO p‖ ^ 2 * ‖g‖ := by ring
    _ = ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) * ‖g‖ := by rw [hn]

private lemma inner_opAr {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (v g : Lp (α := Euc d) ℂ 2 (volume.restrict O)) :
    inner ℂ v (opAr hO r g) =
      ∫ p in Metric.ball (0 : Euc d) r, inner ℂ v (upLp hO p) * inner ℂ (upLp hO p) g := by
  unfold opAr
  have hcomm := (innerSL ℂ v).integral_comp_comm (integrableOn_opAr hO r g)
  simpa only [innerSL_apply_apply, inner_smul_right, mul_comm] using hcomm.symm

private lemma opAr_selfAdj {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (v g : Lp (α := Euc d) ℂ 2 (volume.restrict O)) :
    inner ℂ v (opAr hO r g) = inner ℂ (opAr hO r v) g := by
  rw [inner_opAr, ← inner_conj_symm (opAr hO r v) g, inner_opAr]
  have hstar : star (∫ p in Metric.ball (0 : Euc d) r,
      inner ℂ g (upLp hO p) * inner ℂ (upLp hO p) v) =
      ∫ p in Metric.ball (0 : Euc d) r,
        star (inner ℂ g (upLp hO p) * inner ℂ (upLp hO p) v) := by
    simpa only [Complex.star_def] using (integral_conj (f := fun p =>
      inner ℂ g (upLp hO p) * inner ℂ (upLp hO p) v)
      (μ := volume.restrict (Metric.ball (0 : Euc d) r))).symm
  rw [← Complex.star_def, hstar]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  simp only [star_mul', Complex.star_def, inner_conj_symm]; ring

private lemma inner_self_opAr {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (g : Lp (α := Euc d) ℂ 2 (volume.restrict O)) :
    inner ℂ g (opAr hO r g) = (formQr hO r g : ℂ) := by
  rw [inner_opAr]
  have hInt : IntegrableOn (fun p : Euc d => ‖inner ℂ (upLp hO p) g‖ ^ 2)
      (Metric.ball (0 : Euc d) r) volume := by
    have hcont : Continuous (fun p : Euc d => ‖inner ℂ (upLp hO p) g‖ ^ 2) :=
      ((continuous_upLp hO).inner continuous_const).norm.pow 2
    refine (integrableOn_const (C := ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) * ‖g‖ ^ 2)
        measure_ball_lt_top.ne).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hn : ‖upLp hO p‖ ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) * vol O := by
      rw [norm_upLp_sq, overlapP_diag_re hO]
    calc ‖inner ℂ (upLp hO p) g‖ ^ 2 ≤ (‖upLp hO p‖ * ‖g‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖upLp hO p‖ ^ 2 * ‖g‖ ^ 2 := by ring
      _ = ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) * ‖g‖ ^ 2 := by rw [hn]
  unfold formQr
  rw [show ((∫ p in Metric.ball (0 : Euc d) r, ‖inner ℂ (upLp hO p) g‖ ^ 2 : ℝ) : ℂ) =
      ∫ p in Metric.ball (0 : Euc d) r, ((‖inner ℂ (upLp hO p) g‖ ^ 2 : ℝ) : ℂ) from
    (Complex.ofRealCLM.integral_comp_comm hInt).symm]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [← inner_conj_symm g (upLp hO p), mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma formQr_bounds {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (g : Lp (α := Euc d) ℂ 2 (volume.restrict O)) :
    0 ≤ formQr hO r g ∧ formQr hO r g ≤ ‖g‖ ^ 2 := by
  unfold formQr
  refine ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩
  obtain ⟨hInt, hPlanch⟩ := plancherel_L2_restrict hO g
  have heq : (fun p : Euc d => ‖inner ℂ (upLp hO p) g‖ ^ 2) =
      fun p => ‖∫ x in O, star (planeWave O p x) * (g : Euc d → ℂ) x‖ ^ 2 := by
    ext p; rw [inner_upLp_eq_planeWave hO p g]
  rw [heq, ← hPlanch]
  exact setIntegral_le_integral hInt (Eventually.of_forall fun _ => sq_nonneg _)

private lemma opAr_add {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (u v : Lp (α := Euc d) ℂ 2 (volume.restrict O)) :
    opAr hO r (u + v) = opAr hO r u + opAr hO r v := by
  unfold opAr
  simp_rw [inner_add_right, add_smul]
  exact integral_add (integrableOn_opAr hO r u) (integrableOn_opAr hO r v)

private lemma opAr_smul {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (c : ℂ) (u : Lp (α := Euc d) ℂ 2 (volume.restrict O)) :
    opAr hO r (c • u) = c • opAr hO r u := by
  unfold opAr
  simp_rw [inner_smul_right, mul_smul]
  exact integral_smul c _

private lemma formQr_smul {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (c : ℂ) (u : Lp (α := Euc d) ℂ 2 (volume.restrict O)) :
    formQr hO r (c • u) = ‖c‖ ^ 2 * formQr hO r u := by
  unfold formQr
  simp_rw [inner_smul_right, norm_mul, mul_pow]
  exact integral_const_mul _ _

private lemma formQr_weak_tendsto {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (u : ℕ → Lp (α := Euc d) ℂ 2 (volume.restrict O))
    (f : Lp (α := Euc d) ℂ 2 (volume.restrict O))
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (hw : ∀ v, Tendsto (fun n => inner ℂ v (u n)) atTop (nhds (inner ℂ v f))) :
    Tendsto (fun n => formQr hO r (u n)) atTop (nhds (formQr hO r f)) := by
  unfold formQr
  refine tendsto_integral_of_dominated_convergence
    (fun _ => (2 * Real.pi) ^ (-(d : ℝ)) * vol O) ?_ ?_ ?_ ?_
  · intro n
    exact (((continuous_upLp hO).inner continuous_const).norm.pow 2).aestronglyMeasurable
  · exact integrableOn_const measure_ball_lt_top.ne
  · intro n
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hn : ‖upLp hO p‖ ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) * vol O := by
      rw [norm_upLp_sq, overlapP_diag_re hO]
    calc ‖inner ℂ (upLp hO p) (u n)‖ ^ 2
        ≤ (‖upLp hO p‖ * ‖u n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ ≤ (‖upLp hO p‖ * 1) ^ 2 := pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hu n) (norm_nonneg _)) 2
      _ = (2 * Real.pi) ^ (-(d : ℝ)) * vol O := by rw [mul_one, hn]
  · refine Eventually.of_forall fun p => ?_
    exact ((hw (upLp hO p)).norm).pow 2

private def rayleighSup {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (W : Submodule ℂ (Lp (α := Euc d) ℂ 2 (volume.restrict O))) : ℝ :=
  sSup { t : ℝ | ∃ g ∈ W, ‖g‖ ≤ 1 ∧ t = formQr hO r g }

/-- Rayleigh-quotient maximizer on any closed `opAr`-invariant subspace `W` of `L²(O)`. -/
private lemma exists_rayleigh_maximizer {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (W : Submodule ℂ (Lp (α := Euc d) ℂ 2 (volume.restrict O)))
    (hW_closed : IsClosed (W : Set (Lp (α := Euc d) ℂ 2 (volume.restrict O))))
    (hW_inv : ∀ g ∈ W, opAr hO r g ∈ W) :
    0 ≤ rayleighSup hO r W ∧ rayleighSup hO r W ≤ 1 ∧
    (∀ g ∈ W, formQr hO r g ≤ rayleighSup hO r W * ‖g‖ ^ 2) ∧
    (0 < rayleighSup hO r W → ∃ e ∈ W, ‖e‖ = 1 ∧ formQr hO r e = rayleighSup hO r W ∧
      opAr hO r e = (rayleighSup hO r W : ℂ) • e) := by
  change 0 ≤ sSup { t : ℝ | ∃ g ∈ W, ‖g‖ ≤ 1 ∧ t = formQr hO r g } ∧ _
  set S : Set ℝ := { t : ℝ | ∃ g ∈ W, ‖g‖ ≤ 1 ∧ t = formQr hO r g }
  set lam : ℝ := sSup S
  have hS_ne : S.Nonempty := ⟨formQr hO r 0, 0, W.zero_mem, by simp, rfl⟩
  have hS_bdd : BddAbove S := ⟨1, by
    rintro t ⟨g, -, hg, rfl⟩
    have h1 := (formQr_bounds hO r g).2
    have h2 : ‖g‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg g]
    linarith⟩
  have hlam_nn : 0 ≤ lam :=
    le_trans (formQr_bounds hO r 0).1 (le_csSup hS_bdd ⟨0, W.zero_mem, by simp, rfl⟩)
  have hlam_le1 : lam ≤ 1 := csSup_le hS_ne (by
    rintro t ⟨g, -, hg, rfl⟩
    have h1 := (formQr_bounds hO r g).2
    have h2 : ‖g‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg g]
    linarith)
  have hbound : ∀ g ∈ W, formQr hO r g ≤ lam * ‖g‖ ^ 2 := by
    intro g hg
    by_cases hg0 : g = 0
    · subst hg0; simp [formQr]
    · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
      set g1 := ((‖g‖⁻¹ : ℝ) : ℂ) • g
      have hg1_W : g1 ∈ W := W.smul_mem _ hg
      have hg1_norm : ‖g1‖ ≤ 1 := by
        simp only [g1, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hgn.le)]
        rw [inv_mul_cancel₀ hgn.ne']
      have hle : formQr hO r g1 ≤ lam := le_csSup hS_bdd ⟨g1, hg1_W, hg1_norm, rfl⟩
      rw [formQr_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hgn.le)] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖g‖)
      have hcancel : ‖g‖ ^ 2 * (‖g‖⁻¹ ^ 2 * formQr hO r g) = formQr hO r g := by
        field_simp [hgn.ne']
      linarith
  refine ⟨hlam_nn, hlam_le1, hbound, fun hlam_pos => ?_⟩
  -- Pick maximizing sequence `u n ∈ W`, `‖u n‖ ≤ 1`, `formQr (u n) → lam`.
  have hex : ∀ n : ℕ, ∃ g ∈ W, ‖g‖ ≤ 1 ∧ lam - 1 / ((n : ℝ) + 1) < formQr hO r g := by
    intro n
    have hlt : lam - 1 / ((n : ℝ) + 1) < sSup S := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨t, ⟨g, hgW, hgn, rfl⟩, ht⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨g, hgW, hgn, ht⟩
  choose u huW hun huQ using hex
  obtain ⟨φ, e, hφ_mono, he_norm_le, he_span, he_weak⟩ := exists_weak_subseq_hilbert u hun
  have heW : e ∈ W := by
    have hle : Submodule.span ℂ (Set.range u) ≤ W :=
      Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact huW n)
    exact closure_minimal (SetLike.coe_subset_coe.mpr hle) hW_closed he_span
  have hQ_sub : Tendsto (fun m => formQr hO r (u (φ m))) atTop (nhds (formQr hO r e)) :=
    formQr_weak_tendsto hO r (u ∘ φ) e (fun m => hun (φ m)) he_weak
  have hQ_lam : Tendsto (fun m => formQr hO r (u (φ m))) atTop (nhds lam) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun m => lam - 1 / ((φ m : ℝ) + 1)) (h := fun _ => lam) ?_ tendsto_const_nhds ?_ ?_
    · have hinv : Tendsto (fun m => 1 / ((φ m : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    · intro m; exact (huQ (φ m)).le
    · intro m; exact le_csSup hS_bdd ⟨u (φ m), huW (φ m), hun (φ m), rfl⟩
  have he_Q : formQr hO r e = lam := tendsto_nhds_unique hQ_sub hQ_lam
  have he_norm : ‖e‖ = 1 := by
    have hlam_pos' : 0 < lam := hlam_pos
    have hge : lam ≤ lam * ‖e‖ ^ 2 := by simpa only [he_Q] using hbound e heW
    have h1 : 1 ≤ ‖e‖ ^ 2 := by nlinarith
    have h2 : ‖e‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg e]
    nlinarith [norm_nonneg e]
  -- Euler-Lagrange: `opAr hO r e = lam • e`.
  have heig : opAr hO r e = (lam : ℂ) • e := by
    set w := opAr hO r e - (lam : ℂ) • e
    have hwW : w ∈ W := W.sub_mem (hW_inv e heW) (W.smul_mem _ heW)
    have hre_zero : ∀ g ∈ W, (inner ℂ g w).re = 0 := by
      intro g hg
      have hquad : ∀ t : ℝ,
          2 * t * (inner ℂ g w).re + t ^ 2 * (formQr hO r g - lam * ‖g‖ ^ 2) ≤ 0 := by
        intro t
        have hmem : e + (t : ℂ) • g ∈ W := W.add_mem heW (W.smul_mem _ hg)
        have hle := hbound (e + (t : ℂ) • g) hmem
        have hLHS : formQr hO r (e + (t : ℂ) • g) =
            formQr hO r e + 2 * t * (inner ℂ g (opAr hO r e)).re + t ^ 2 * formQr hO r g := by
          have h1 := inner_self_opAr hO r (e + (t : ℂ) • g)
          rw [opAr_add, opAr_smul, inner_add_left, inner_add_right, inner_add_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            inner_self_opAr, inner_self_opAr, opAr_selfAdj hO r e g,
            ← inner_conj_symm g (opAr hO r e)] at h1
          have hre := congrArg Complex.re h1
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.conj_re, Complex.conj_im, Complex.conj_ofReal, sub_zero, zero_mul,
            mul_zero] at hre
          have hsymm : (inner ℂ (opAr hO r e) g).re = (inner ℂ g (opAr hO r e)).re := by
            rw [← inner_conj_symm, Complex.conj_re]
          rw [hsymm] at hre
          nlinarith
        have hRHS : ‖e + (t : ℂ) • g‖ ^ 2 =
            ‖e‖ ^ 2 + 2 * t * (inner ℂ g e).re + t ^ 2 * ‖g‖ ^ 2 := by
          have hre_n : ∀ x : Lp (α := Euc d) ℂ 2 (volume.restrict O), (inner ℂ x x).re = ‖x‖ ^ 2 := fun x => by
            rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
              Complex.ofReal_re]
          have h1 : inner ℂ (e + (t : ℂ) • g) (e + (t : ℂ) • g) =
              inner ℂ e e + (t : ℂ) * inner ℂ e g +
                ((starRingEnd ℂ) (t : ℂ) * inner ℂ g e + (starRingEnd ℂ) (t : ℂ) * ((t : ℂ) * inner ℂ g g)) := by
            rw [inner_add_left, inner_add_right, inner_add_right,
              inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
          have hre := congrArg Complex.re h1
          rw [hre_n (e + (t : ℂ) • g)] at hre
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.conj_ofReal, hre_n e, hre_n g, sub_zero, zero_mul] at hre
          have hsymm : (inner ℂ e g).re = (inner ℂ g e).re := by
            rw [← inner_conj_symm, Complex.conj_re]
          rw [hsymm] at hre
          nlinarith
        have hinner_w : (inner ℂ g w).re = (inner ℂ g (opAr hO r e)).re - lam * (inner ℂ g e).re := by
          simp only [w, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hLHS, hRHS, he_Q, he_norm, one_pow] at hle
        have hident : 2 * t * (inner ℂ g w).re + t ^ 2 * (formQr hO r g - lam * ‖g‖ ^ 2) =
            (lam + 2 * t * (inner ℂ g (opAr hO r e)).re + t ^ 2 * formQr hO r g) -
            lam * (1 + 2 * t * (inner ℂ g e).re + t ^ 2 * ‖g‖ ^ 2) := by
          rw [hinner_w]; ring
        linarith
      -- If `a ≠ 0`, taking `t = a / (1 - b)` gives a contradiction!
      set a := (inner ℂ g w).re
      set b := formQr hO r g - lam * ‖g‖ ^ 2
      have hb : b ≤ 0 := by linarith [hbound g hg]
      by_contra ha
      have h := hquad (a / (1 - b))
      have hd_pos : 0 < 1 - b := by linarith
      have : 2 * (a / (1 - b)) * a + (a / (1 - b)) ^ 2 * b =
          a ^ 2 * (2 - b) / (1 - b) ^ 2 := by field_simp [hd_pos.ne']; ring
      rw [this] at h
      have hpos : 0 < a ^ 2 * (2 - b) / (1 - b) ^ 2 :=
        div_pos (mul_pos (sq_pos_of_ne_zero ha) (by linarith)) (sq_pos_of_pos hd_pos)
      linarith
    have hw_zero : ‖w‖ ^ 2 = 0 := by
      have h := hre_zero w hwW
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re] at h
      exact h
    have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw_zero)
    exact sub_eq_zero.mp hw0
  exact ⟨e, heW, he_norm, he_Q, heig⟩

/-- Full spectral decomposition of `opAr hO r` on `L²(O)`: eigenvalues `0 ≤ α j ≤ 1` with
`Summable α`, orthonormal eigenvectors `e j` (with `e j = 0` when `α j = 0`), and every
plane wave `upLp hO p` (`‖p‖ < r`) lies in the closed span of `{e j}`. -/
private lemma exists_spectral_opAr {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ) :
    ∃ (e : ℕ → Lp (α := Euc d) ℂ 2 (volume.restrict O)) (α : ℕ → ℝ),
      (∀ j, 0 ≤ α j ∧ α j ≤ 1) ∧
      Antitone α ∧
      Summable α ∧
      (∀ j, opAr hO r (e j) = (α j : ℂ) • e j) ∧
      (∀ j, α j = 0 → e j = 0) ∧
      (∀ j, α j ≠ 0 → ‖e j‖ = 1) ∧
      (∀ j k, j ≠ k → inner ℂ (e j) (e k) = 0) ∧
      (∀ j, formQr hO r (e j) = α j) ∧
      (∀ p ∈ Metric.ball (0 : Euc d) r,
        upLp hO p ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure) := by
  let H := Lp (α := Euc d) ℂ 2 (volume.restrict O)
  -- Inductive step: given `n` eigenvectors `(e₀, ..., e_{n-1})`, extract `(e_n, α_n)` on their
  -- orthogonal complement `W_n`.
  let W_of : ∀ (n : ℕ), (Fin n → H) → Submodule ℂ H :=
    fun n prev => (Submodule.span ℂ (Set.range prev))ᗮ
  have hW_closed : ∀ n (prev : Fin n → H), IsClosed (W_of n prev : Set H) :=
    fun n prev => Submodule.isClosed_orthogonal _
  have hW_inv : ∀ n (prev : Fin n → H) (vals : Fin n → ℝ),
      (∀ k, opAr hO r (prev k) = (vals k : ℂ) • prev k) →
      ∀ g ∈ W_of n prev, opAr hO r g ∈ W_of n prev := by
    intro n prev vals heig g hg
    rw [Submodule.mem_orthogonal]
    intro y hy
    refine Submodule.span_induction (p := fun y _ => inner ℂ y (opAr hO r g) = 0) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨k, rfl⟩
      rw [opAr_selfAdj, heig k, inner_smul_left]
      have hg0 : inner ℂ (prev k) g = 0 :=
        (Submodule.mem_orthogonal _ _).mp hg (prev k) (Submodule.subset_span ⟨k, rfl⟩)
      rw [hg0, mul_zero]
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro a x _ hx; rw [inner_smul_left, hx, mul_zero]
  -- Define `(prev_e, prev_α)` recursively of length `n` together with all invariants.
  let State (n : ℕ) :=
    { p : (Fin n → H) × (Fin n → ℝ) //
      (∀ k, 0 ≤ p.2 k ∧ p.2 k ≤ 1) ∧
      (∀ k, opAr hO r (p.1 k) = (p.2 k : ℂ) • p.1 k) ∧
      (∀ k, p.2 k = 0 → p.1 k = 0) ∧
      (∀ k, p.2 k ≠ 0 → ‖p.1 k‖ = 1) ∧
      (∀ j k : Fin n, j ≠ k → inner ℂ (p.1 j) (p.1 k) = 0) ∧
      (∀ k, formQr hO r (p.1 k) = p.2 k) ∧
      (∀ k : Fin n, ∀ g ∈ W_of k.1 (fun i : Fin k.1 => p.1 ⟨i.1, Nat.lt_trans i.2 k.2⟩),
        formQr hO r g ≤ p.2 k * ‖g‖ ^ 2) }
  let step : ∀ n : ℕ, State n :=
    Nat.rec
      ⟨(Fin.elim0, Fin.elim0), fun k => k.elim0, fun k => k.elim0,
        fun k => k.elim0, fun k => k.elim0, fun j => j.elim0,
        fun k => k.elim0, fun k => k.elim0⟩
      fun n prev =>
        let pe := prev.1.1
        let pα := prev.1.2
        let W := W_of n pe
        let hmax := exists_rayleigh_maximizer hO r W (hW_closed n pe) (hW_inv n pe pα prev.2.2.1)
        let lam : ℝ := rayleighSup hO r W
        let en : H := if h : 0 < lam then Classical.choose (hmax.2.2.2 h) else 0
        have hen_mem : en ∈ W := by
          dsimp only [en]; split_ifs with h
          · exact (Classical.choose_spec (hmax.2.2.2 h)).1
          · exact W.zero_mem
        have hen_eig : opAr hO r en = (lam : ℂ) • en := by
          dsimp only [en]; split_ifs with h
          · exact (Classical.choose_spec (hmax.2.2.2 h)).2.2.2
          · have h0 : lam = 0 := le_antisymm (not_lt.mp h) hmax.1
            simp [opAr, h0]
        have hen_zero : lam = 0 → en = 0 := by
          intro h0; dsimp only [en]; rw [dite_eq_right_iff.mpr (fun h => absurd h (by linarith))]
        have hen_norm : lam ≠ 0 → ‖en‖ = 1 := by
          intro hne
          have hpos : 0 < lam := lt_of_le_of_ne hmax.1 (Ne.symm hne)
          dsimp only [en]; split_ifs
          exact (Classical.choose_spec (hmax.2.2.2 hpos)).2.1
        have hen_Q : formQr hO r en = lam := by
          dsimp only [en]; split_ifs with h
          · exact (Classical.choose_spec (hmax.2.2.2 h)).2.2.1
          · have h0 : lam = 0 := le_antisymm (not_lt.mp h) hmax.1
            simp [formQr, h0]
        let ne : Fin (n + 1) → H := Fin.snoc (α := fun _ => H) pe en
        let nα : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) pα lam
        ⟨(ne, nα),
          fun k => Fin.lastCases (by simpa [ne, nα] using And.intro hmax.1 hmax.2.1)
            (fun i => by simpa [ne, nα] using prev.2.1 i) k,
          fun k => Fin.lastCases (by simpa [ne, nα] using hen_eig)
            (fun i => by simpa [ne, nα] using prev.2.2.1 i) k,
          fun k => Fin.lastCases (by simpa [ne, nα] using hen_zero)
            (fun i => by simpa [ne, nα] using prev.2.2.2.1 i) k,
          fun k => Fin.lastCases (by simpa [ne, nα] using hen_norm)
            (fun i => by simpa [ne, nα] using prev.2.2.2.2.1 i) k,
          fun j k => by
            refine Fin.lastCases ?_ (fun i => ?_) j
            · refine Fin.lastCases (fun h => absurd rfl h) (fun l _ => ?_) k
              simp only [ne, Fin.snoc_last, Fin.snoc_castSucc]
              rw [← inner_conj_symm]
              have h0 : inner ℂ (pe l) en = 0 :=
                (Submodule.mem_orthogonal _ _).mp hen_mem (pe l) (Submodule.subset_span ⟨l, rfl⟩)
              rw [h0, map_zero]
            · refine Fin.lastCases (fun _ => ?_) (fun l h => ?_) k
              · simp only [ne, Fin.snoc_last, Fin.snoc_castSucc]
                exact (Submodule.mem_orthogonal _ _).mp hen_mem (pe i) (Submodule.subset_span ⟨i, rfl⟩)
              · simp only [ne, Fin.snoc_castSucc]
                exact prev.2.2.2.2.2.1 i l (fun heq => h (congrArg Fin.castSucc heq)),
          fun k => Fin.lastCases (by simpa [ne, nα] using hen_Q)
            (fun i => by simpa [ne, nα] using prev.2.2.2.2.2.2.1 i) k,
          fun k => Fin.lastCases (by
            intro g hg
            have hW_eq : W_of (Fin.last n).1 (fun i : Fin (Fin.last n).1 => ne ⟨i.1, Nat.lt_trans i.2 (Fin.last n).2⟩) = W := by
              congr 1; funext i
              change Fin.snoc (α := fun _ => H) pe en (Fin.castSucc i) = pe i
              rw [Fin.snoc_castSucc]
            rw [hW_eq] at hg
            simpa [nα] using hmax.2.2.1 g hg) (fun i => by
            intro g hg
            have hW_eq : W_of (Fin.castSucc i).1 (fun l : Fin (Fin.castSucc i).1 => ne ⟨l.1, Nat.lt_trans l.2 (Fin.castSucc i).2⟩) =
                W_of i.1 (fun l : Fin i.1 => pe ⟨l.1, Nat.lt_trans l.2 i.2⟩) := by
              congr 1; funext l
              change Fin.snoc (α := fun _ => H) pe en (Fin.castSucc ⟨l.1, Nat.lt_trans l.2 i.2⟩) =
                pe ⟨l.1, Nat.lt_trans l.2 i.2⟩
              rw [Fin.snoc_castSucc]
            rw [hW_eq] at hg
            simpa [nα] using prev.2.2.2.2.2.2.2 i g hg) k⟩
  -- Coherence of `step`: `(step n).1` is a prefix of `(step m).1` for `n ≤ m`.
  have hcoh : ∀ n m (h : n ≤ m) (k : Fin n),
      (step m).1.1 ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩ = (step n).1.1 k ∧
      (step m).1.2 ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩ = (step n).1.2 k := by
    intro n m h
    induction m with
    | zero =>
      intro k
      have : n = 0 := Nat.le_zero.mp h
      subst this; exact k.elim0
    | succ m ih =>
      intro k
      rcases eq_or_lt_of_le h with rfl | hlt
      · exact ⟨rfl, rfl⟩
      · have hle : n ≤ m := Nat.lt_succ_iff.mp hlt
        obtain ⟨h1, h2⟩ := ih hle k
        refine ⟨?_, ?_⟩
        · change Fin.snoc (α := fun _ => H) (step m).1.1 _ (Fin.castSucc ⟨k.1, Nat.lt_of_lt_of_le k.2 hle⟩) = _
          rw [Fin.snoc_castSucc]; exact h1
        · change Fin.snoc (α := fun _ => ℝ) (step m).1.2 _ (Fin.castSucc ⟨k.1, Nat.lt_of_lt_of_le k.2 hle⟩) = _
          rw [Fin.snoc_castSucc]; exact h2
  let e : ℕ → H := fun j => (step (j + 1)).1.1 (Fin.last j)
  let α : ℕ → ℝ := fun j => (step (j + 1)).1.2 (Fin.last j)
  have he_eq : ∀ n (k : Fin n), (step n).1.1 k = e k.1 := fun n k =>
    (hcoh (k.1 + 1) n k.2 (Fin.last k.1)).1
  have hα_eq : ∀ n (k : Fin n), (step n).1.2 k = α k.1 := fun n k =>
    (hcoh (k.1 + 1) n k.2 (Fin.last k.1)).2
  have hα_bounds : ∀ j, 0 ≤ α j ∧ α j ≤ 1 := fun j => (step (j + 1)).2.1 (Fin.last j)
  have he_eig : ∀ j, opAr hO r (e j) = (α j : ℂ) • e j := fun j => (step (j + 1)).2.2.1 (Fin.last j)
  have he_zero : ∀ j, α j = 0 → e j = 0 := fun j => (step (j + 1)).2.2.2.1 (Fin.last j)
  have he_norm : ∀ j, α j ≠ 0 → ‖e j‖ = 1 := fun j => (step (j + 1)).2.2.2.2.1 (Fin.last j)
  have he_orth : ∀ j k, j ≠ k → inner ℂ (e j) (e k) = 0 := by
    intro j k hjk
    let N := max j k + 1
    have hj : j < N := Nat.lt_succ_of_le (le_max_left j k)
    have hk : k < N := Nat.lt_succ_of_le (le_max_right j k)
    rw [← he_eq N ⟨j, hj⟩, ← he_eq N ⟨k, hk⟩]
    exact (step N).2.2.2.2.2.1 ⟨j, hj⟩ ⟨k, hk⟩ (fun h => hjk (congrArg Fin.val h))
  have he_Q : ∀ j, formQr hO r (e j) = α j := fun j => (step (j + 1)).2.2.2.2.2.2.1 (Fin.last j)
  have hW_bound : ∀ n (g : H), (∀ k < n, inner ℂ (e k) g = 0) → formQr hO r g ≤ α n * ‖g‖ ^ 2 := by
    intro n g hg
    have hgW : g ∈ W_of (Fin.last n).1 (fun i : Fin (Fin.last n).1 =>
        (step (n + 1)).1.1 ⟨i.1, Nat.lt_trans i.2 (Fin.last n).2⟩) := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      refine Submodule.span_induction (p := fun y _ => inner ℂ y g = 0) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩
        dsimp only
        rw [he_eq (n + 1) ⟨i.1, Nat.lt_trans i.2 (Fin.last n).2⟩]
        exact hg i.1 i.2
      · rw [inner_zero_left]
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro a x _ hx; rw [inner_smul_left, hx, mul_zero]
    exact (step (n + 1)).2.2.2.2.2.2.2 (Fin.last n) g hgW
  have hα_anti : Antitone α := by
    refine antitone_nat_of_succ_le fun n => ?_
    by_cases h0 : α (n + 1) = 0
    · rw [h0]; exact (hα_bounds n).1
    · have hle := hW_bound n (e (n + 1)) (fun k hk => he_orth k (n + 1) (by omega))
      rw [he_Q (n + 1), he_norm (n + 1) h0, one_pow, mul_one] at hle
      exact hle
  -- Summability of `α` via Bessel's inequality on `upLp hO p`.
  have hunit : ∀ j, e j = 0 ∨ ‖e j‖ = 1 := fun j =>
    (em (α j = 0)).imp (he_zero j) (he_norm j)
  have hα_sum_le : ∀ F : Finset ℕ, ∑ j ∈ F, α j ≤
      ∫ p in Metric.ball (0 : Euc d) r, (overlapP O p p).re := by
    intro F
    have hInt_j : ∀ j ∈ F, IntegrableOn (fun p : Euc d => ‖inner ℂ (upLp hO p) (e j)‖ ^ 2)
        (Metric.ball (0 : Euc d) r) volume := fun j _ => by
      have hcont : Continuous (fun p : Euc d => ‖inner ℂ (upLp hO p) (e j)‖ ^ 2) :=
        ((continuous_upLp hO).inner continuous_const).norm.pow 2
      refine (integrableOn_const (C := ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) * ‖e j‖ ^ 2)
          measure_ball_lt_top.ne).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hn : ‖upLp hO p‖ ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) * vol O := by
        rw [norm_upLp_sq, overlapP_diag_re hO]
      calc ‖inner ℂ (upLp hO p) (e j)‖ ^ 2 ≤ (‖upLp hO p‖ * ‖e j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
        _ = ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) * ‖e j‖ ^ 2 := by rw [mul_pow, hn]
    have hInt_rhs : IntegrableOn (fun p : Euc d => (overlapP O p p).re)
        (Metric.ball (0 : Euc d) r) volume := by
      simp_rw [overlapP_diag_re hO]
      exact integrableOn_const measure_ball_lt_top.ne
    calc ∑ j ∈ F, α j = ∑ j ∈ F, formQr hO r (e j) := Finset.sum_congr rfl fun j _ => (he_Q j).symm
      _ = ∫ p in Metric.ball (0 : Euc d) r, ∑ j ∈ F, ‖inner ℂ (upLp hO p) (e j)‖ ^ 2 :=
          (integral_finsetSum F hInt_j).symm
      _ ≤ ∫ p in Metric.ball (0 : Euc d) r, (overlapP O p p).re := by
          refine integral_mono (integrable_finsetSum F hInt_j) hInt_rhs fun p => ?_
          rw [← norm_upLp_sq hO p]
          have hb := orthonormal_zero_bessel e hunit he_orth (upLp hO p) F
          have hswap : ∀ j, ‖inner ℂ (upLp hO p) (e j)‖ ^ 2 = ‖inner ℂ (e j) (upLp hO p)‖ ^ 2 :=
            fun j => by rw [← inner_conj_symm (e j), Complex.norm_conj]
          simp_rw [hswap]
          linarith [sq_nonneg ‖upLp hO p - ∑ j ∈ F, inner ℂ (e j) (upLp hO p) • e j‖]
  have hα_summable : Summable α :=
    summable_of_sum_le (fun j => (hα_bounds j).1) hα_sum_le
  -- Completeness on `{upLp hO p | p ∈ ball 0 r}`.
  have hup_mem : ∀ p ∈ Metric.ball (0 : Euc d) r,
      upLp hO p ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure := by
    set S := (Submodule.span ℂ (Set.range e)).topologicalClosure
    have hS_closed : IsClosed (S : Set H) := Submodule.isClosed_topologicalClosure _
    have hS_orth : ∀ g ∈ Sᗮ, ∀ p ∈ Metric.ball (0 : Euc d) r, inner ℂ (upLp hO p) g = 0 := by
      intro g hg
      have hg_all : ∀ k, inner ℂ (e k) g = 0 := fun k =>
        (Submodule.mem_orthogonal S g).mp hg (e k)
          (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩))
      have hQ_le : ∀ n, formQr hO r g ≤ α n * ‖g‖ ^ 2 :=
        fun n => hW_bound n g (fun k _ => hg_all k)
      have hQ_zero : formQr hO r g = 0 := by
        have hlim : Tendsto (fun n => α n * ‖g‖ ^ 2) atTop (nhds (0 * ‖g‖ ^ 2)) :=
          hα_summable.tendsto_atTop_zero.mul_const _
        rw [zero_mul] at hlim
        exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hQ_le)
          (formQr_bounds hO r g).1
      have hcont : Continuous (fun p : Euc d => ‖inner ℂ (upLp hO p) g‖ ^ 2) :=
        ((continuous_upLp hO).inner continuous_const).norm.pow 2
      have hInt : IntegrableOn (fun p : Euc d => ‖inner ℂ (upLp hO p) g‖ ^ 2)
          (Metric.ball (0 : Euc d) r) volume := by
        refine (integrableOn_const (C := ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) * ‖g‖ ^ 2)
            measure_ball_lt_top.ne).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hn : ‖upLp hO p‖ ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) * vol O := by
          rw [norm_upLp_sq, overlapP_diag_re hO]
        calc ‖inner ℂ (upLp hO p) g‖ ^ 2 ≤ (‖upLp hO p‖ * ‖g‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
          _ = ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) * ‖g‖ ^ 2 := by rw [mul_pow, hn]
      have hae : (fun p : Euc d => ‖inner ℂ (upLp hO p) g‖ ^ 2) =ᵐ[volume.restrict (Metric.ball (0 : Euc d) r)] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hInt).mp hQ_zero
      intro p hp
      have h0 : ‖inner ℂ (upLp hO p) g‖ ^ 2 = 0 := by
        by_contra hne
        have hpos : 0 < ‖inner ℂ (upLp hO p) g‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
        have hopen : IsOpen ({q : Euc d | 0 < ‖inner ℂ (upLp hO q) g‖ ^ 2} ∩ Metric.ball (0 : Euc d) r) :=
          (isOpen_lt continuous_const hcont).inter Metric.isOpen_ball
        have hne_set : ({q : Euc d | 0 < ‖inner ℂ (upLp hO q) g‖ ^ 2} ∩ Metric.ball (0 : Euc d) r).Nonempty :=
          ⟨p, hpos, hp⟩
        have hm_pos : 0 < volume ({q : Euc d | 0 < ‖inner ℂ (upLp hO q) g‖ ^ 2} ∩ Metric.ball (0 : Euc d) r) :=
          hopen.measure_pos volume hne_set
        have hsub : {q : Euc d | 0 < ‖inner ℂ (upLp hO q) g‖ ^ 2} ∩ Metric.ball (0 : Euc d) r ⊆
            {q : Euc d | ‖inner ℂ (upLp hO q) g‖ ^ 2 ≠ 0} ∩ Metric.ball (0 : Euc d) r :=
          fun q hq => ⟨hq.1.ne', hq.2⟩
        have hm_zero : volume ({q : Euc d | ‖inner ℂ (upLp hO q) g‖ ^ 2 ≠ 0} ∩ Metric.ball (0 : Euc d) r) = 0 := by
          have hae' : volume.restrict (Metric.ball (0 : Euc d) r) {q : Euc d | ‖inner ℂ (upLp hO q) g‖ ^ 2 ≠ 0} = 0 :=
            ae_iff.mp hae
          rwa [Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at hae'
        exact hm_pos.ne' (measure_mono_null hsub hm_zero)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    intro p hp
    have : CompleteSpace S := hS_closed.completeSpace_coe
    rw [← Submodule.orthogonal_orthogonal S]
    rw [Submodule.mem_orthogonal]
    intro g hg
    rw [← inner_conj_symm, hS_orth g hg p hp, map_zero]
  exact ⟨e, α, hα_bounds, hα_anti, hα_summable, he_eig, he_zero, he_norm, he_orth, he_Q, hup_mem⟩

/-! ### 4. Smooth representatives, Fréchet derivatives, and exact trace formulas -/

/-- Differentiating `x ↦ ∫_{p ∈ ball 0 r} ψ(p) * upFn d p x dp` under the integral sign. -/
private lemma hasFDerivAt_planeWave_integral {d : ℕ} (r : ℝ)
    (ψ : Euc d → ℂ)
    (hψ : IntegrableOn ψ (Metric.ball (0 : Euc d) r) volume) (x₀ : Euc d) :
    HasFDerivAt
      (fun x : Euc d => ∫ p in Metric.ball (0 : Euc d) r, ψ p * upFn d p x)
      (∫ p in Metric.ball (0 : Euc d) r,
        (ψ p * upFn d p x₀ * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ p)))
      x₀ := by
  let B := Metric.ball (0 : Euc d) r
  let F : Euc d → Euc d → ℂ := fun x p => ψ p * upFn d p x
  let F' : Euc d → Euc d → (Euc d →L[ℝ] ℂ) := fun x p =>
    (ψ p * upFn d p x * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ p))
  have hderiv_pt : ∀ p : Euc d, ∀ x : Euc d, HasFDerivAt (fun y => F y p) (F' x p) x := by
    intro p x
    have h1 : HasFDerivAt (fun y => inner ℝ p y) (innerSL ℝ p) x := (innerSL ℝ p).hasFDerivAt
    have h2 : HasFDerivAt (fun y => (inner ℝ p y : ℂ))
        (Complex.ofRealCLM.comp (innerSL ℝ p)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x h1
    have h3 : HasFDerivAt (fun y => Complex.I * (inner ℝ p y : ℂ))
        (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ p))) x := h2.const_mul Complex.I
    have h4 : HasFDerivAt (fun y => Complex.exp (Complex.I * (inner ℝ p y : ℂ)))
        (Complex.exp (Complex.I * (inner ℝ p x : ℂ)) •
          (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ p)))) x := h3.cexp
    have h5 := (h4.const_mul (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)).const_mul (ψ p)
    have hEq : (ψ p • ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
        (Complex.exp (Complex.I * (inner ℝ p x : ℂ)) •
          (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ p)))))) = F' x p := by
      ext v
      simp only [F', upFn, smul_apply, smul_eq_mul]
      ring
    exact hEq ▸ h5
  let bound : Euc d → ℝ := fun p => ‖ψ p‖ * (2 * Real.pi) ^ (-(d : ℝ) / 2) * max r 0
  have hbound_int : IntegrableOn bound B volume :=
    (hψ.norm.mul_const _).mul_const _
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict B) :=
    Eventually.of_forall fun x =>
      hψ.aestronglyMeasurable.mul
        ((continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.inner continuous_const))))).aestronglyMeasurable)
  have hF_int : IntegrableOn (F x₀) B volume := by
    refine (hψ.norm.mul_const ((2 * Real.pi) ^ (-(d : ℝ) / 2))).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact hψ.aestronglyMeasurable.mul
        ((continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.inner continuous_const))))).aestronglyMeasurable)
    · rw [norm_mul, norm_upFn]
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict B) := by
    have hc1 : AEStronglyMeasurable (fun p : Euc d => ψ p * upFn d p x₀ * Complex.I) (volume.restrict B) :=
      (hψ.aestronglyMeasurable.mul
        ((continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.inner continuous_const))))).aestronglyMeasurable)).mul_const _
    have hc2 : Continuous (fun p : Euc d => Complex.ofRealCLM.comp (innerSL ℝ p)) :=
      (ContinuousLinearMap.compL ℝ (Euc d) ℝ ℂ Complex.ofRealCLM).continuous.comp (innerSL ℝ).continuous
    exact hc1.smul hc2.aestronglyMeasurable
  have hF'_bound : ∀ᵐ p ∂(volume.restrict B), ∀ x ∈ Metric.ball x₀ 1, ‖F' x p‖ ≤ bound p := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hp x _
    have hp_le : ‖p‖ ≤ max r 0 := le_trans (le_of_lt (by simpa [B, dist_zero_right] using hp)) (le_max_left _ _)
    dsimp only [F', bound]
    rw [norm_smul, norm_mul, norm_mul, norm_upFn, Complex.norm_I, mul_one]
    have hcomp : ‖Complex.ofRealCLM.comp (innerSL ℝ p)‖ ≤ ‖p‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun v => ?_
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
        Complex.norm_real, Real.norm_eq_abs]
      exact abs_real_inner_le_norm p v
    exact mul_le_mul_of_nonneg_left (le_trans hcomp hp_le) (by positivity)
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict B) (hs := Metric.ball_mem_nhds x₀ zero_lt_one)
    hF_meas hF_int hF'_meas hF'_bound
    hbound_int (Eventually.of_forall fun p x _ => hderiv_pt p x)
  exact hres

/-- Smoothness (`C¹`) and partial derivative formula for `x ↦ ∫_{p ∈ ball 0 r} ψ(p) * upFn d p x dp`. -/
private lemma contDiff_and_fderiv_planeWave_integral {d : ℕ} (r : ℝ)
    (ψ : Euc d → ℂ)
    (hψ : IntegrableOn ψ (Metric.ball (0 : Euc d) r) volume) :
    ContDiff ℝ 1 (fun x : Euc d => ∫ p in Metric.ball (0 : Euc d) r, ψ p * upFn d p x) ∧
    ∀ (x : Euc d) (m : Fin d),
      fderiv ℝ (fun y : Euc d => ∫ p in Metric.ball (0 : Euc d) r, ψ p * upFn d p y) x
        (EuclideanSpace.single m 1) =
        ∫ p in Metric.ball (0 : Euc d) r,
          (Complex.I * (p m : ℂ)) * ψ p * upFn d p x := by
  let B := Metric.ball (0 : Euc d) r
  let g : Euc d → ℂ := fun x => ∫ p in B, ψ p * upFn d p x
  let g' : Euc d → (Euc d →L[ℝ] ℂ) := fun x =>
    ∫ p in B, (ψ p * upFn d p x * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ p))
  have hfd : ∀ x, HasFDerivAt g (g' x) x := hasFDerivAt_planeWave_integral r ψ hψ
  have hfderiv_eq : fderiv ℝ g = g' := funext fun x => (hfd x).fderiv
  have hcont_g' : Continuous g' := by
    rw [continuous_iff_seqContinuous]
    intro u x hu
    refine tendsto_integral_of_dominated_convergence
      (fun p => ‖ψ p‖ * (2 * Real.pi) ^ (-(d : ℝ) / 2) * max r 0) ?_ ?_ ?_ ?_
    · intro n
      have hc1 : AEStronglyMeasurable (fun p : Euc d => ψ p * upFn d p (u n) * Complex.I) (volume.restrict B) :=
        (hψ.aestronglyMeasurable.mul
          ((continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_id.inner continuous_const))))).aestronglyMeasurable)).mul_const _
      have hc2 : Continuous (fun p : Euc d => Complex.ofRealCLM.comp (innerSL ℝ p)) :=
        (ContinuousLinearMap.compL ℝ (Euc d) ℝ ℂ Complex.ofRealCLM).continuous.comp (innerSL ℝ).continuous
      exact hc1.smul hc2.aestronglyMeasurable
    · exact (hψ.norm.mul_const _).mul_const _
    · intro n
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hp
      have hp_le : ‖p‖ ≤ max r 0 := le_trans (le_of_lt (by simpa [B, dist_zero_right] using hp)) (le_max_left _ _)
      rw [norm_smul, norm_mul, norm_mul, norm_upFn, Complex.norm_I, mul_one]
      have hcomp : ‖Complex.ofRealCLM.comp (innerSL ℝ p)‖ ≤ ‖p‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun v => ?_
        simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
          Complex.norm_real, Real.norm_eq_abs]
        exact abs_real_inner_le_norm p v
      exact mul_le_mul_of_nonneg_left (le_trans hcomp hp_le) (by positivity)
    · refine Eventually.of_forall fun p => ?_
      have hc : Continuous (fun y : Euc d =>
          (ψ p * upFn d p y * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ p))) :=
        ((continuous_const.mul (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.inner continuous_id)))))).mul continuous_const).smul continuous_const
      exact (hc.tendsto x).comp hu
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hfd x).differentiableAt, hfderiv_eq ▸ hcont_g'⟩, ?_⟩
  intro x m
  rw [hfderiv_eq]
  have hInt : IntegrableOn
      (fun p : Euc d => (ψ p * upFn d p x * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ p)))
      B volume := by
    refine ((hψ.norm.mul_const ((2 * Real.pi) ^ (-(d : ℝ) / 2))).mul_const (max r 0)).mono' ?_ ?_
    · have hc1 : AEStronglyMeasurable (fun p : Euc d => ψ p * upFn d p x * Complex.I) (volume.restrict B) :=
        (hψ.aestronglyMeasurable.mul
          ((continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_id.inner continuous_const))))).aestronglyMeasurable)).mul_const _
      have hc2 : Continuous (fun p : Euc d => Complex.ofRealCLM.comp (innerSL ℝ p)) :=
        (ContinuousLinearMap.compL ℝ (Euc d) ℝ ℂ Complex.ofRealCLM).continuous.comp (innerSL ℝ).continuous
      exact hc1.smul hc2.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hp
      have hp_le : ‖p‖ ≤ max r 0 := le_trans (le_of_lt (by simpa [B, dist_zero_right] using hp)) (le_max_left _ _)
      rw [norm_smul, norm_mul, norm_mul, norm_upFn, Complex.norm_I, mul_one]
      have hcomp : ‖Complex.ofRealCLM.comp (innerSL ℝ p)‖ ≤ ‖p‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun v => ?_
        simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
          Complex.norm_real, Real.norm_eq_abs]
        exact abs_real_inner_le_norm p v
      exact mul_le_mul_of_nonneg_left (le_trans hcomp hp_le) (by positivity)
  have heval := ContinuousLinearMap.integral_apply hInt (EuclideanSpace.single m (1 : ℝ))
  rw [heval]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
  ring

/-! ### 5. Smooth eigenfunction representatives and exact trace formulas -/

private def arCoeff {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    (e : ℕ → Lp (α := Euc d) ℂ 2 (volume.restrict O)) (j : ℕ) (p : Euc d) : ℂ :=
  inner ℂ (upLp hO p) (e j)

private def arFTilde {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (e : ℕ → Lp (α := Euc d) ℂ 2 (volume.restrict O)) (α : ℕ → ℝ) (j : ℕ) (x : Euc d) : ℂ :=
  if α j = 0 then 0 else ((α j : ℂ)⁻¹) * ∫ p in Metric.ball (0 : Euc d) r, arCoeff hO e j p * upFn d p x

private lemma arCoeff_continuous {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    (e : ℕ → Lp (α := Euc d) ℂ 2 (volume.restrict O)) (j : ℕ) :
    Continuous (arCoeff hO e j) :=
  (continuous_upLp hO).inner continuous_const

private lemma arCoeff_integrableOn {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (e : ℕ → Lp (α := Euc d) ℂ 2 (volume.restrict O)) (j : ℕ) :
    IntegrableOn (arCoeff hO e j) (Metric.ball (0 : Euc d) r) volume := by
  refine (integrableOn_const (C := Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) * ‖e j‖)
      measure_ball_lt_top.ne).mono' (arCoeff_continuous hO e j).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
  have hn : ‖upLp hO p‖ = Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_upLp_sq, overlapP_diag_re hO]
  calc ‖inner ℂ (upLp hO p) (e j)‖ ≤ ‖upLp hO p‖ * ‖e j‖ := norm_inner_le_norm _ _
    _ = Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) * ‖e j‖ := by rw [hn]

private lemma arFTilde_props {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (e : ℕ → Lp (α := Euc d) ℂ 2 (volume.restrict O)) (α : ℕ → ℝ)
    (he_eig : ∀ j, opAr hO r (e j) = (α j : ℂ) • e j)
    (he_norm : ∀ j, α j ≠ 0 → ‖e j‖ = 1)
    (he_orth : ∀ j k, j ≠ k → inner ℂ (e j) (e k) = 0) :
    (∀ j, α j ≠ 0 → arFTilde hO r e α j =ᵐ[volume.restrict O] (e j : Euc d → ℂ)) ∧
    (∀ j, α j ≠ 0 → MemLp (arFTilde hO r e α j) 2 (volume.restrict O)) ∧
    (∀ j k, α j ≠ 0 → α k ≠ 0 →
      ∫ x in O, star (arFTilde hO r e α j x) * arFTilde hO r e α k x = if j = k then 1 else 0) ∧
    (∀ j, α j ≠ 0 → ContDiffOn ℝ 1 (arFTilde hO r e α j) O) ∧
    (∀ j, α j ≠ 0 → ∀ (x : Euc d) (m : Fin d),
      fderiv ℝ (arFTilde hO r e α j) x (EuclideanSpace.single m 1) =
        ((α j : ℂ)⁻¹) * ∫ p in Metric.ball (0 : Euc d) r,
          (Complex.I * (p m : ℂ)) * arCoeff hO e j p * upFn d p x) := by
  let B := Metric.ball (0 : Euc d) r
  let μO := volume.restrict O
  let μB := volume.restrict B
  let H := Lp (α := Euc d) ℂ 2 μO
  have : IsFiniteMeasure μO := ⟨by simpa [μO] using hO.2.2⟩
  have : IsFiniteMeasure μB := ⟨by simpa [μB, B] using measure_ball_lt_top⟩
  let coeff := arCoeff hO e
  let fTilde := arFTilde hO r e α
  have hcoeff_cont : ∀ j, Continuous (coeff j) := arCoeff_continuous hO e
  have hcoeff_int : ∀ j, IntegrableOn (coeff j) B volume := arCoeff_integrableOn hO r e
  -- Step A: `fTilde j =ᵐ[μO] e j` whenever `α j ≠ 0`.
  have hfTilde_ae : ∀ j, α j ≠ 0 → fTilde j =ᵐ[μO] (e j : Euc d → ℂ) := by
    intro j hαj
    have hfTilde_eq : ∀ x, fTilde j x = ((α j : ℂ)⁻¹) * ∫ p in B, coeff j p * upFn d p x :=
      fun x => by simp [fTilde, arFTilde, hαj, B, coeff]
    have hf_cont : Continuous (fTilde j) := by
      have hcd := (contDiff_and_fderiv_planeWave_integral r (coeff j) (hcoeff_int j)).1
      have heq : fTilde j = fun x => ((α j : ℂ)⁻¹) * ∫ p in B, coeff j p * upFn d p x :=
        funext hfTilde_eq
      rw [heq]
      exact continuous_const.mul hcd.continuous
    have hf_int : Integrable (fTilde j) μO := by
      -- `fTilde j` is bounded by a constant on all of `ℝ^d`!
      let C : ℝ := ‖(α j : ℂ)⁻¹‖ *
        (∫ p in B, ‖coeff j p‖ * (2 * Real.pi) ^ (-(d : ℝ) / 2))
      refine (integrable_const C).mono' hf_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [hfTilde_eq x, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖∫ p in B, coeff j p * upFn d p x‖
          ≤ ∫ p in B, ‖coeff j p * upFn d p x‖ := norm_integral_le_integral_norm _
        _ = ∫ p in B, ‖coeff j p‖ * (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
            refine integral_congr_ae (Eventually.of_forall fun p => ?_)
            dsimp only; rw [norm_mul, norm_upFn]
    have he_int : Integrable (e j : Euc d → ℂ) μO :=
      (Lp.memLp (e j)).integrable one_le_two
    -- Test on every measurable set `E` with `μO E < ∞`:
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hf_int.integrableOn)
      (fun _ _ _ => he_int.integrableOn) fun E hEm _ => ?_
    -- Compute `∫_{x ∈ E} fTilde j x dμO = ⟨1_E, e_j⟩` via Fubini!
    have hE_ind_L2 : MemLp (E.indicator (fun _ => (1 : ℂ))) 2 μO :=
      memLp_indicator_const 2 hEm.nullMeasurableSet (1 : ℂ) (Or.inr (measure_lt_top μO E).ne)
    let gE : H := hE_ind_L2.toLp (E.indicator (fun _ => (1 : ℂ)))
    have hgE_inner : ∀ v : H, inner ℂ gE v = ∫ x in E, (v : Euc d → ℂ) x ∂μO := by
      intro v
      rw [L2.inner_def]
      simp_rw [complex_inner_eq]
      have h1 : (∫ x, star ((gE : Euc d → ℂ) x) * (v : Euc d → ℂ) x ∂μO) =
          ∫ x, star (E.indicator (fun _ => (1 : ℂ)) x) * (v : Euc d → ℂ) x ∂μO :=
        integral_congr_ae (hE_ind_L2.coeFn_toLp.mono fun x hx => by dsimp only [gE]; rw [hx])
      rw [h1, ← integral_indicator hEm]
      congr 1; ext x; by_cases hx : x ∈ E <;> simp [hx]
    have hRHS : (∫ x in E, (e j : Euc d → ℂ) x ∂μO) =
        ((α j : ℂ)⁻¹) * inner ℂ gE (opAr hO r (e j)) := by
      rw [he_eig j, inner_smul_right, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hαj), one_mul, hgE_inner]
    rw [hRHS, inner_opAr]
    simp_rw [hfTilde_eq, integral_const_mul]
    congr 1
    -- Fubini on `(μO.restrict E) × μB`:
    have hFub : Integrable (Function.uncurry fun x p : Euc d => coeff j p * upFn d p x)
        ((μO.restrict E).prod μB) := by
      have : IsFiniteMeasure (μO.restrict E) := ⟨by simp [measure_lt_top]⟩
      have hcont : Continuous (fun xp : Euc d × Euc d => coeff j xp.2 * upFn d xp.2 xp.1) :=
        ((hcoeff_cont j).comp continuous_snd).mul
          (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_snd.inner continuous_fst)))))
      refine (integrable_const (Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) * ‖e j‖ *
          (2 * Real.pi) ^ (-(d : ℝ) / 2))).mono' hcont.aestronglyMeasurable
          (Eventually.of_forall fun xp => ?_)
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_upFn]
      have hn : ‖upLp hO xp.2‖ = Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_upLp_sq, overlapP_diag_re hO]
      exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans (by rw [hn])) (by positivity)
    rw [integral_integral_swap hFub]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [integral_const_mul, mul_comm, hgE_inner (upLp hO p)]
    congr 1
    exact integral_congr_ae ((ae_restrict_of_ae (upFn_memLp hO p).coeFn_toLp).mono fun x hx => by dsimp only [upLp]; exact hx.symm)
  -- Step B: Smoothness, partial derivatives, `MemLp`, and orthonormality of `fTilde`.
  have hfTilde_memLp : ∀ j, α j ≠ 0 → MemLp (fTilde j) 2 μO := fun j hαj =>
    (Lp.memLp (e j)).ae_eq (hfTilde_ae j hαj).symm
  have hfTilde_ortho : ∀ j k, α j ≠ 0 → α k ≠ 0 →
      ∫ x in O, star (fTilde j x) * fTilde k x = if j = k then 1 else 0 := by
    intro j k hj hk
    have h1 : (∫ x in O, star (fTilde j x) * fTilde k x) = inner ℂ (e j) (e k) := by
      rw [L2.inner_def]
      simp_rw [complex_inner_eq]
      refine integral_congr_ae ((hfTilde_ae j hj).mp ((hfTilde_ae k hk).mono fun x hxk hxj => ?_))
      dsimp only; rw [hxj, hxk]
    rw [h1]
    split_ifs with hjk
    · subst hjk; rw [inner_self_eq_norm_sq_to_K, he_norm j hj]; simp
    · exact he_orth j k hjk
  have hfTilde_C1 : ∀ j, α j ≠ 0 → ContDiffOn ℝ 1 (fTilde j) O := by
    intro j hj
    have hcd := (contDiff_and_fderiv_planeWave_integral r (coeff j) (hcoeff_int j)).1
    have heq : fTilde j = fun x => ((α j : ℂ)⁻¹) * ∫ p in B, coeff j p * upFn d p x :=
      funext fun x => by simp [fTilde, arFTilde, hj, B, coeff]
    have hfull : ContDiff ℝ 1 (fTilde j) := by rw [heq]; exact contDiff_const.mul hcd
    exact hfull.contDiffOn
  have hfTilde_deriv : ∀ j, α j ≠ 0 → ∀ (x : Euc d) (m : Fin d),
      fderiv ℝ (fTilde j) x (EuclideanSpace.single m 1) =
        ((α j : ℂ)⁻¹) * ∫ p in B, (Complex.I * (p m : ℂ)) * coeff j p * upFn d p x := by
    intro j hj x m
    have hpair := contDiff_and_fderiv_planeWave_integral r (coeff j) (hcoeff_int j)
    have hdiff : DifferentiableAt ℝ (fun y => ∫ p in B, coeff j p * upFn d p y) x :=
      (hasFDerivAt_planeWave_integral r (coeff j) (hcoeff_int j) x).differentiableAt
    have heq : fTilde j = fun y => ((α j : ℂ)⁻¹) * ∫ p in B, coeff j p * upFn d p y :=
      funext fun y => by simp [fTilde, arFTilde, hj, B, coeff]
    rw [heq, fderiv_const_mul hdiff, smul_apply, smul_eq_mul, hpair.2 x m]
  exact ⟨hfTilde_ae, hfTilde_memLp, hfTilde_ortho, hfTilde_C1, hfTilde_deriv⟩

private lemma ar_hasSum_alpha {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (e : ℕ → Lp (α := Euc d) ℂ 2 (volume.restrict O)) (α : ℕ → ℝ)
    (hα_bounds : ∀ j, 0 ≤ α j ∧ α j ≤ 1)
    (hα_summable : Summable α)
    (he_zero : ∀ j, α j = 0 → e j = 0)
    (he_norm : ∀ j, α j ≠ 0 → ‖e j‖ = 1)
    (he_orth : ∀ j k, j ≠ k → inner ℂ (e j) (e k) = 0)
    (he_Q : ∀ j, formQr hO r (e j) = α j)
    (hup_mem : ∀ p ∈ Metric.ball (0 : Euc d) r,
      upLp hO p ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure) :
    HasSum α (∫ p in Metric.ball (0 : Euc d) r, (overlapP O p p).re) := by
  let B := Metric.ball (0 : Euc d) r
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hunit : ∀ j, e j = 0 ∨ ‖e j‖ = 1 := fun j => (em (α j = 0)).imp (he_zero j) (he_norm j)
  let coeff := arCoeff hO e
  have hcoeff_cont : ∀ j, Continuous (coeff j) := arCoeff_continuous hO e
  have hSum_alpha : HasSum α (∫ p in B, (overlapP O p p).re) := by
    have hpoint : ∀ p ∈ B, HasSum (fun j => ‖coeff j p‖ ^ 2) ((overlapP O p p).re) := by
      intro p hp
      rw [← norm_upLp_sq hO p]
      have hpv := orthonormal_zero_parseval e hunit he_orth (hup_mem p hp)
      refine hpv.congr_fun fun j => ?_
      dsimp only [coeff, arCoeff]; rw [← inner_conj_symm (e j), Complex.norm_conj]
    -- Use `lintegral_tsum` on `μB`:
    have hlint : ∑' j : ℕ, ∫⁻ p in B, ENNReal.ofReal (‖coeff j p‖ ^ 2) =
        ∫⁻ p in B, ENNReal.ofReal ((overlapP O p p).re) := by
      rw [← lintegral_tsum (f := fun j p => ENNReal.ofReal (‖coeff j p‖ ^ 2))
        (fun j => ((hcoeff_cont j).norm.pow 2).aemeasurable.ennreal_ofReal)]
      refine lintegral_congr_ae ((ae_restrict_mem hBm).mono fun p hp => ?_)
      dsimp only
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hpoint p hp).summable,
        (hpoint p hp).tsum_eq]
    have hInt_j : ∀ j, IntegrableOn (fun p => ‖coeff j p‖ ^ 2) B volume := fun j => by
      refine (integrableOn_const (C := ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) * ‖e j‖ ^ 2)
          measure_ball_lt_top.ne).mono' ((hcoeff_cont j).norm.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hn : ‖upLp hO p‖ ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) * vol O := by
        rw [norm_upLp_sq, overlapP_diag_re hO]
      calc ‖inner ℂ (upLp hO p) (e j)‖ ^ 2 ≤ (‖upLp hO p‖ * ‖e j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
        _ = ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) * ‖e j‖ ^ 2 := by rw [mul_pow, hn]
    have hInt_rhs : IntegrableOn (fun p => (overlapP O p p).re) B volume := by
      simp_rw [overlapP_diag_re hO]; exact integrableOn_const measure_ball_lt_top.ne
    have hofReal_lhs : ∑' j : ℕ, ENNReal.ofReal (α j) =
        ENNReal.ofReal (∫ p in B, (overlapP O p p).re) := by
      have h1 : ∀ j, ∫⁻ p in B, ENNReal.ofReal (‖coeff j p‖ ^ 2) = ENNReal.ofReal (α j) := fun j => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hInt_j j) (Eventually.of_forall fun _ => sq_nonneg _)]
        exact congrArg ENNReal.ofReal (he_Q j)
      simp_rw [h1] at hlint
      rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hInt_rhs (Eventually.of_forall fun p => by
        dsimp only; rw [overlapP_diag_re hO]; exact mul_nonneg (by positivity) ENNReal.toReal_nonneg)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (hα_bounds j).1) hα_summable] at hofReal_lhs
    have htsum_eq : ∑' j, α j = ∫ p in B, (overlapP O p p).re :=
      (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun j => (hα_bounds j).1)
        (integral_nonneg fun p => by
          rw [overlapP_diag_re hO]; exact mul_nonneg (by positivity) ENNReal.toReal_nonneg)).mp hofReal_lhs
    exact htsum_eq ▸ hα_summable.hasSum
  exact hSum_alpha

private lemma ar_hasSum_grad1 {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (e : ℕ → Lp (α := Euc d) ℂ 2 (volume.restrict O)) (α : ℕ → ℝ)
    (hα_bounds : ∀ j, 0 ≤ α j ∧ α j ≤ 1)
    (he_eig : ∀ j, opAr hO r (e j) = (α j : ℂ) • e j)
    (he_zero : ∀ j, α j = 0 → e j = 0)
    (he_norm : ∀ j, α j ≠ 0 → ‖e j‖ = 1)
    (he_orth : ∀ j k, j ≠ k → inner ℂ (e j) (e k) = 0)
    (hup_mem : ∀ p ∈ Metric.ball (0 : Euc d) r,
      upLp hO p ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure) :
    (∀ j, α j ≠ 0 → IntegrableOn (fun x => gradNormSq (arFTilde hO r e α j) x) O volume) ∧
    (∀ j, ContinuousOn (fun x => gradNormSq (arFTilde hO r e α j) x) O) ∧
    IntegrableOn (fun p : Euc d => ‖p‖ ^ 2 * (overlapP O p p).re) (Metric.ball (0 : Euc d) r) volume ∧
    HasSum (fun j => α j * ∫ x in O, gradNormSq (arFTilde hO r e α j) x)
      (∫ p in Metric.ball (0 : Euc d) r, ‖p‖ ^ 2 * (overlapP O p p).re) := by
  let B := Metric.ball (0 : Euc d) r
  let μO := volume.restrict O
  let μB := volume.restrict B
  let H := Lp (α := Euc d) ℂ 2 μO
  let HB := Lp (α := Euc d) ℂ 2 μB
  have hOm : MeasurableSet O := hO.1.measurableSet
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have : IsFiniteMeasure μO := ⟨by simpa [μO] using hO.2.2⟩
  have : IsFiniteMeasure μB := ⟨by simpa [μB, B] using measure_ball_lt_top⟩
  let coeff := arCoeff hO e
  let fTilde := arFTilde hO r e α
  have hcoeff_cont : ∀ j, Continuous (coeff j) := arCoeff_continuous hO e
  have hcoeff_int : ∀ j, IntegrableOn (coeff j) B volume := arCoeff_integrableOn hO r e
  have hfTilde_deriv := (arFTilde_props hO r e α he_eig he_norm he_orth).2.2.2.2
  -- Build orthonormal sequence `φ j ∈ HB = L²(B)` for `α j ≠ 0`.
  let φFn : ℕ → Euc d → ℂ := fun j p =>
    if α j = 0 then 0 else ((Real.sqrt (α j)⁻¹ : ℝ) : ℂ) * coeff j p
  have hφ_memLp : ∀ j, MemLp (φFn j) 2 μB := fun j => by
    by_cases h0 : α j = 0
    · simp [φFn, h0]
    · have hcont : Continuous (φFn j) := by
        have heq : φFn j = fun p => ((Real.sqrt (α j)⁻¹ : ℝ) : ℂ) * coeff j p := by
          ext p; simp [φFn, h0]
        rw [heq]; exact continuous_const.mul (hcoeff_cont j)
      refine MemLp.of_bound hcont.aestronglyMeasurable
        (Real.sqrt (α j)⁻¹ * (Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) * ‖e j‖))
        (Eventually.of_forall fun p => ?_)
      simp only [φFn, ite_eq_right_iff.mpr (fun h => absurd h h0), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hn : ‖upLp hO p‖ = Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_upLp_sq, overlapP_diag_re hO]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (by rw [hn])) (Real.sqrt_nonneg _)
  let φLp : ℕ → HB := fun j => (hφ_memLp j).toLp (φFn j)
  have hφ_inner : ∀ j k, inner ℂ (φLp j) (φLp k) =
      if α j = 0 ∨ α k = 0 then 0 else if j = k then 1 else 0 := by
    intro j k
    rw [L2.inner_def]
    simp_rw [complex_inner_eq]
    have hae : (fun p => star ((φLp j : Euc d → ℂ) p) * (φLp k : Euc d → ℂ) p) =ᵐ[μB]
        fun p => star (φFn j p) * φFn k p := by
      filter_upwards [(hφ_memLp j).coeFn_toLp, (hφ_memLp k).coeFn_toLp] with p h1 h2
      dsimp only [φLp]; rw [h1, h2]
    rw [integral_congr_ae hae]
    by_cases hj : α j = 0
    · simp [φFn, hj]
    · by_cases hk : α k = 0
      · simp [φFn, hk]
      · simp only [φFn, ite_eq_right_iff.mpr (fun h => absurd h hj),
          ite_eq_right_iff.mpr (fun h => absurd h hk)]
        have hpull : (∫ p in B, star (((Real.sqrt (α j)⁻¹ : ℝ) : ℂ) * coeff j p) *
            (((Real.sqrt (α k)⁻¹ : ℝ) : ℂ) * coeff k p)) =
            (((Real.sqrt (α j)⁻¹ * Real.sqrt (α k)⁻¹ : ℝ) : ℂ)) *
              ∫ p in B, inner ℂ (e j) (upLp hO p) * inner ℂ (upLp hO p) (e k) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          simp only [coeff, arCoeff, star_mul', Complex.star_def, Complex.conj_ofReal, inner_conj_symm]
          push_cast; ring
        rw [hpull, ← inner_opAr hO r (e j) (e k), he_eig k, inner_smul_right]
        rw [ite_eq_right_iff.mpr (fun h => absurd h (not_or.mpr ⟨hj, hk⟩))]
        split_ifs with hjk
        · subst hjk
          rw [inner_self_eq_norm_sq_to_K, he_norm j hj]
          have hαpos : 0 < α j := lt_of_le_of_ne (hα_bounds j).1 (Ne.symm hj)
          have hsq : Real.sqrt (α j)⁻¹ * Real.sqrt (α j)⁻¹ = (α j)⁻¹ :=
            Real.mul_self_sqrt (inv_nonneg.mpr hαpos.le)
          rw [hsq]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hj]
        · rw [he_orth j k hjk, mul_zero, mul_zero]
  have hφ_unit : ∀ j, φLp j = 0 ∨ ‖φLp j‖ = 1 := fun j => by
    by_cases hj : α j = 0
    · left
      have h0 := hφ_inner j j
      simp only [hj, or_self, ite_true] at h0
      exact inner_self_eq_zero.mp h0
    · right
      have h1 := hφ_inner j j
      simp only [hj, or_self, ite_false, ite_true] at h1
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at h1
      have hsq : ‖φLp j‖ ^ 2 = 1 := by exact_mod_cast h1
      nlinarith [norm_nonneg (φLp j)]
  have hφ_orth : ∀ j k, j ≠ k → inner ℂ (φLp j) (φLp k) = 0 := fun j k hjk => by
    rw [hφ_inner j k]; split_ifs <;> simp_all
  -- Define `h_{x,m}(p) = star (I * p_m * upFn d p x) ∈ HB` and show it lies in `T_B = cl span {φLp j}`!
  let TB : Submodule ℂ HB := (Submodule.span ℂ (Set.range φLp)).topologicalClosure
  have hTB_closed : IsClosed (TB : Set HB) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace TB := hTB_closed.completeSpace_coe
  let hxmFn : Euc d → Fin d → Euc d → ℂ := fun x m p =>
    star ((Complex.I * (p m : ℂ)) * upFn d p x)
  have hhxm_memLp : ∀ x m, MemLp (hxmFn x m) 2 μB := fun x m => by
    have hcont : Continuous (hxmFn x m) :=
      continuous_star.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
        (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) m))).mul
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.inner continuous_const))))))
    refine MemLp.of_bound hcont.aestronglyMeasurable
      (max r 0 * (2 * Real.pi) ^ (-(d : ℝ) / 2)) ?_
    filter_upwards [ae_restrict_mem hBm] with p hp
    have hp_le : ‖p‖ ≤ max r 0 := le_trans (le_of_lt (by simpa [B, dist_zero_right] using hp)) (le_max_left _ _)
    have hpm : |p m| ≤ ‖p‖ := by
      simpa using PiLp.norm_apply_le p m
    dsimp only [hxmFn]
    rw [norm_star, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_upFn]
    exact mul_le_mul_of_nonneg_right (le_trans hpm hp_le) (by positivity)
  let hxmLp : Euc d → Fin d → HB := fun x m => (hhxm_memLp x m).toLp (hxmFn x m)
  have hhxm_mem_TB : ∀ x ∈ O, ∀ m : Fin d, hxmLp x m ∈ TB := by
    intro x hx m
    rw [← Submodule.orthogonal_orthogonal TB, Submodule.mem_orthogonal]
    intro ψ hψ
    -- `ψ ∈ TBᗮ` implies `∫_B ψ(p) upFn d p y dp = 0` for all `y ∈ O`!
    have hψ_int : IntegrableOn (ψ : Euc d → ℂ) B volume :=
      (Lp.memLp ψ).integrable one_le_two
    have hTψ_mem_S : (∫ p in B, (ψ : Euc d → ℂ) p • upLp hO p) ∈
        (Submodule.span ℂ (Set.range e)).topologicalClosure := by
      set S := (Submodule.span ℂ (Set.range e)).topologicalClosure
      have hS_closed : IsClosed (S : Set H) := Submodule.isClosed_topologicalClosure _
      have : CompleteSpace S := hS_closed.completeSpace_coe
      have hint_S : IntegrableOn (fun p => (ψ : Euc d → ℂ) p • upLp hO p) B volume := by
        refine (hψ_int.norm.mul_const (Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O))).mono' ?_ ?_
        · exact (Lp.memLp ψ).aestronglyMeasurable.smul (continuous_upLp hO).aestronglyMeasurable
        · refine Eventually.of_forall fun p => ?_
          rw [norm_smul]
          have hn : ‖upLp hO p‖ = Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) := by
            rw [← Real.sqrt_sq (norm_nonneg _), norm_upLp_sq, overlapP_diag_re hO]
          rw [hn]
      rw [← Submodule.orthogonal_orthogonal S, Submodule.mem_orthogonal]
      intro g hg
      have hcomm := (innerSL ℂ g).integral_comp_comm hint_S
      rw [show inner ℂ g (∫ p in B, (ψ : Euc d → ℂ) p • upLp hO p) =
          ∫ p in B, inner ℂ g ((ψ : Euc d → ℂ) p • upLp hO p) from hcomm.symm]
      refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
      rw [inner_smul_right]
      have h0 : inner ℂ g (upLp hO p) = 0 := by
        rw [← inner_conj_symm, (Submodule.mem_orthogonal S g).mp hg (upLp hO p) (hup_mem p hp), map_zero]
      rw [h0, mul_zero]
    have hTψ_zero : (∫ p in B, (ψ : Euc d → ℂ) p • upLp hO p) = 0 := by
      set S := (Submodule.span ℂ (Set.range e)).topologicalClosure
      have hS_closed : IsClosed (S : Set H) := Submodule.isClosed_topologicalClosure _
      have hint_S : IntegrableOn (fun p => (ψ : Euc d → ℂ) p • upLp hO p) B volume := by
        refine (hψ_int.norm.mul_const (Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O))).mono' ?_ ?_
        · exact (Lp.memLp ψ).aestronglyMeasurable.smul (continuous_upLp hO).aestronglyMeasurable
        · refine Eventually.of_forall fun p => ?_
          rw [norm_smul]
          have hn : ‖upLp hO p‖ = Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) := by
            rw [← Real.sqrt_sq (norm_nonneg _), norm_upLp_sq, overlapP_diag_re hO]
          rw [hn]
      have horth_e : ∀ j, inner ℂ (e j) (∫ p in B, (ψ : Euc d → ℂ) p • upLp hO p) = 0 := by
        intro j
        have hcomm := (innerSL ℂ (e j)).integral_comp_comm hint_S
        rw [show inner ℂ (e j) (∫ p in B, (ψ : Euc d → ℂ) p • upLp hO p) =
            ∫ p in B, inner ℂ (e j) ((ψ : Euc d → ℂ) p • upLp hO p) from hcomm.symm]
        by_cases hj : α j = 0
        · simp [he_zero j hj]
        · have hψ_j : inner ℂ (φLp j) ψ = 0 :=
            (Submodule.mem_orthogonal TB ψ).mp hψ (φLp j)
              (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩))
          rw [L2.inner_def] at hψ_j
          simp_rw [complex_inner_eq] at hψ_j
          have h1 : (∫ p in B, star ((φLp j : Euc d → ℂ) p) * (ψ : Euc d → ℂ) p) =
              ((Real.sqrt (α j)⁻¹ : ℝ) : ℂ) *
                ∫ p in B, inner ℂ (e j) ((ψ : Euc d → ℂ) p • upLp hO p) := by
            rw [← integral_const_mul]
            refine integral_congr_ae ((hφ_memLp j).coeFn_toLp.mono fun p hp => ?_)
            dsimp only [φLp]
            rw [hp, show φFn j p = ((Real.sqrt (α j)⁻¹ : ℝ) : ℂ) * coeff j p from
                ite_eq_right_iff.mpr (fun h => absurd h hj),
              star_mul', Complex.star_def, Complex.conj_ofReal, inner_smul_right]
            simp only [coeff, arCoeff, inner_conj_symm]; ring
          rw [h1] at hψ_j
          have hne : ((Real.sqrt (α j)⁻¹ : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
              (inv_pos.mpr (lt_of_le_of_ne (hα_bounds j).1 (Ne.symm hj)))).ne'
          exact (mul_eq_zero.mp hψ_j).resolve_left hne
      have horth_S : (∫ p in B, (ψ : Euc d → ℂ) p • upLp hO p) ∈ Sᗮ := by
        rw [Submodule.mem_orthogonal]
        intro v hv
        have hcl : ∀ w ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure,
            inner ℂ w (∫ p in B, (ψ : Euc d → ℂ) p • upLp hO p) = 0 := by
          have hspan : ∀ w ∈ Submodule.span ℂ (Set.range e),
              inner ℂ w (∫ p in B, (ψ : Euc d → ℂ) p • upLp hO p) = 0 := fun w hw => by
            refine Submodule.span_induction (p := fun w _ =>
                inner ℂ w (∫ p in B, (ψ : Euc d → ℂ) p • upLp hO p) = 0) ?_ ?_ ?_ ?_ hw
            · rintro _ ⟨j, rfl⟩; exact horth_e j
            · simp
            · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
            · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
          intro w hw
          have hclosed_ker : IsClosed {w : H | inner ℂ w (∫ p in B, (ψ : Euc d → ℂ) p • upLp hO p) = 0} :=
            isClosed_eq (continuous_id.inner continuous_const) continuous_const
          exact closure_minimal hspan hclosed_ker hw
        exact hcl v hv
      have hnorm0 : inner ℂ (∫ p in B, (ψ : Euc d → ℂ) p • upLp hO p)
          (∫ p in B, (ψ : Euc d → ℂ) p • upLp hO p) = 0 :=
        (Submodule.mem_orthogonal S _).mp horth_S _ hTψ_mem_S
      exact inner_self_eq_zero.mp hnorm0
    -- Therefore `g(y) := ∫_B ψ(p) * upFn d p y dp` vanishes a.e. on `O`, hence everywhere on open `O`!
    let gψ : Euc d → ℂ := fun y => ∫ p in B, (ψ : Euc d → ℂ) p * upFn d p y
    have hgψ_ae : gψ =ᵐ[μO] 0 := by
      have hgψ_cont : Continuous gψ :=
        (contDiff_and_fderiv_planeWave_integral r (ψ : Euc d → ℂ) hψ_int).1.continuous
      have hgψ_int : Integrable gψ μO := by
        refine (integrable_const (∫ p in B, ‖(ψ : Euc d → ℂ) p‖ * (2 * Real.pi) ^ (-(d : ℝ) / 2))).mono'
          hgψ_cont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
        calc ‖gψ y‖ ≤ ∫ p in B, ‖(ψ : Euc d → ℂ) p * upFn d p y‖ := norm_integral_le_integral_norm _
          _ = ∫ p in B, ‖(ψ : Euc d → ℂ) p‖ * (2 * Real.pi) ^ (-(d : ℝ) / 2) :=
              integral_congr_ae (Eventually.of_forall fun p => by dsimp only; rw [norm_mul, norm_upFn])
      refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hgψ_int.integrableOn)
        (fun _ _ _ => (integrable_zero _ _ _).integrableOn) fun E hEm _ => ?_
      change ∫ x in E, gψ x ∂μO = ∫ x in E, (0 : ℂ) ∂μO
      rw [integral_zero]
      have hE_ind_L2 : MemLp (E.indicator (fun _ => (1 : ℂ))) 2 μO :=
        memLp_indicator_const 2 hEm.nullMeasurableSet (1 : ℂ) (Or.inr (measure_lt_top μO E).ne)
      let gE : H := hE_ind_L2.toLp (E.indicator (fun _ => (1 : ℂ)))
      have hgE_inner : ∀ v : H, inner ℂ gE v = ∫ y in E, (v : Euc d → ℂ) y ∂μO := by
        intro v; rw [L2.inner_def]; simp_rw [complex_inner_eq]
        have h1 : (∫ y, star ((gE : Euc d → ℂ) y) * (v : Euc d → ℂ) y ∂μO) =
            ∫ y, star (E.indicator (fun _ => (1 : ℂ)) y) * (v : Euc d → ℂ) y ∂μO :=
          integral_congr_ae (hE_ind_L2.coeFn_toLp.mono fun y hy => by dsimp only [gE]; rw [hy])
        rw [h1, ← integral_indicator hEm]
        congr 1; ext y; by_cases hy : y ∈ E <;> simp [hy]
      have hFub : Integrable (Function.uncurry fun y p : Euc d => (ψ : Euc d → ℂ) p * upFn d p y)
          ((μO.restrict E).prod μB) := by
        have : IsFiniteMeasure (μO.restrict E) := ⟨by simp [measure_lt_top]⟩
        have hm1 : AEStronglyMeasurable (fun yp : Euc d × Euc d => (ψ : Euc d → ℂ) yp.2)
            ((μO.restrict E).prod μB) := (Lp.memLp ψ).aestronglyMeasurable.comp_snd
        have hm2 : Continuous (fun yp : Euc d × Euc d => upFn d yp.2 yp.1) :=
          continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_snd.inner continuous_fst))))
        have hbd : Integrable (fun yp : Euc d × Euc d => ‖(ψ : Euc d → ℂ) yp.2‖ * (2 * Real.pi) ^ (-(d : ℝ) / 2))
            ((μO.restrict E).prod μB) :=
          ((integrable_const (1 : ℝ)).mul_prod (hψ_int.norm.mul_const ((2 * Real.pi) ^ (-(d : ℝ) / 2)))).congr
            (Eventually.of_forall fun _ => by dsimp only; rw [one_mul])
        refine hbd.mono' (hm1.mul hm2.aestronglyMeasurable) (Eventually.of_forall fun yp => ?_)
        dsimp only [Function.uncurry]; rw [norm_mul, norm_upFn]
      have hint_S : IntegrableOn (fun p => (ψ : Euc d → ℂ) p • upLp hO p) B volume := by
        refine (hψ_int.norm.mul_const (Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O))).mono' ?_ ?_
        · exact (Lp.memLp ψ).aestronglyMeasurable.smul (continuous_upLp hO).aestronglyMeasurable
        · refine Eventually.of_forall fun p => ?_
          rw [norm_smul]
          have hn : ‖upLp hO p‖ = Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) := by
            rw [← Real.sqrt_sq (norm_nonneg _), norm_upLp_sq, overlapP_diag_re hO]
          rw [hn]
      rw [integral_integral_swap hFub]
      have hcomm : (∫ p in B, inner ℂ gE ((ψ : Euc d → ℂ) p • upLp hO p)) =
          inner ℂ gE (∫ p in B, (ψ : Euc d → ℂ) p • upLp hO p) :=
        (innerSL ℂ gE).integral_comp_comm hint_S
      have h0 : inner ℂ gE (∫ p in B, (ψ : Euc d → ℂ) p • upLp hO p) = 0 := by rw [hTψ_zero, inner_zero_right]
      rw [← hcomm] at h0
      rw [← h0]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [integral_const_mul, inner_smul_right, hgE_inner (upLp hO p)]
      congr 1
      exact integral_congr_ae ((ae_restrict_of_ae (upFn_memLp hO p).coeFn_toLp).mono fun y hy => hy.symm)
    -- Continuous `gψ` vanishing a.e. on open `O` vanishes everywhere on `O`!
    have hgψ_zero_on : ∀ y ∈ O, gψ y = 0 := by
      have hgψ_cont : Continuous gψ :=
        (contDiff_and_fderiv_planeWave_integral r (ψ : Euc d → ℂ) hψ_int).1.continuous
      intro y hy
      by_contra hne
      have hopen : IsOpen ({z : Euc d | gψ z ≠ 0} ∩ O) :=
        (isOpen_ne_fun hgψ_cont continuous_const).inter hO.1
      have hpos : 0 < volume ({z : Euc d | gψ z ≠ 0} ∩ O) := hopen.measure_pos volume ⟨y, hne, hy⟩
      have hzero : volume ({z : Euc d | gψ z ≠ 0} ∩ O) = 0 := by
        have := ae_iff.mp hgψ_ae
        rwa [Measure.restrict_apply' hOm] at this
      exact hpos.ne' hzero
    -- Differentiate `gψ = 0` at `x ∈ O`!
    have hfd0 : fderiv ℝ gψ x = 0 := by
      have hev : gψ =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := Filter.eventually_of_mem (hO.1.mem_nhds hx) hgψ_zero_on
      rw [hev.fderiv_eq, fderiv_const_apply]
    have hpartial0 : fderiv ℝ gψ x (EuclideanSpace.single m 1) =
        ∫ p in B, (Complex.I * (p m : ℂ)) * (ψ : Euc d → ℂ) p * upFn d p x :=
      (contDiff_and_fderiv_planeWave_integral r (ψ : Euc d → ℂ) hψ_int).2 x m
    simp only [hfd0, zero_apply] at hpartial0
    -- And `inner ℂ (hxmLp x m) ψ = ∫_B (I * p_m) * ψ(p) * upFn d p x dp = 0`!
    rw [← inner_conj_symm, L2.inner_def]
    simp_rw [complex_inner_eq]
    have hEq : (∫ p in B, star ((hxmLp x m : Euc d → ℂ) p) * (ψ : Euc d → ℂ) p) =
        ∫ p in B, (Complex.I * (p m : ℂ)) * (ψ : Euc d → ℂ) p * upFn d p x := by
      refine integral_congr_ae ((hhxm_memLp x m).coeFn_toLp.mono fun p hp => ?_)
      dsimp only [hxmLp]; rw [hp]; simp only [hxmFn, star_star]; ring
    rw [hEq, ← hpartial0, map_zero]
  -- Now Parseval on `TB` for `hxmLp x m` gives pointwise `∑_j α_j |∂_m fTilde_j(x)|^2 = ∫_B p_m^2 |u_p(x)|^2 dp`!
  have hpoint_grad1 : ∀ x ∈ O, ∀ m : Fin d,
      HasSum (fun j => α j * ‖fderiv ℝ (fTilde j) x (EuclideanSpace.single m 1)‖ ^ 2)
        (∫ p in B, (p m) ^ 2 * ‖upFn d p x‖ ^ 2) := by
    intro x hx m
    have hpv := orthonormal_zero_parseval φLp hφ_unit hφ_orth (hhxm_mem_TB x hx m)
    have hrhs : ‖hxmLp x m‖ ^ 2 = ∫ p in B, (p m) ^ 2 * ‖upFn d p x‖ ^ 2 := by
      have hsq_int : IntegrableOn (fun p : Euc d => ‖hxmFn x m p‖ ^ 2) B volume :=
        (hhxm_memLp x m).integrable_norm_pow (by norm_num)
      have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hxmLp x m)
      rw [L2.inner_def] at h1
      have h2 : (∫ p in B, @inner ℂ ℂ _ ((hxmLp x m : Euc d → ℂ) p) ((hxmLp x m : Euc d → ℂ) p)) =
          ((∫ p in B, ‖hxmFn x m p‖ ^ 2 : ℝ) : ℂ) := by
        rw [show ((∫ p in B, ‖hxmFn x m p‖ ^ 2 : ℝ) : ℂ) = ∫ p in B, ((‖hxmFn x m p‖ ^ 2 : ℝ) : ℂ) from
          (Complex.ofRealCLM.integral_comp_comm hsq_int).symm]
        refine integral_congr_ae ((hhxm_memLp x m).coeFn_toLp.mono fun p hp => ?_)
        dsimp only; rw [hp]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).trans (by simp)
      have hreal : ‖hxmLp x m‖ ^ 2 = ∫ p in B, ‖hxmFn x m p‖ ^ 2 :=
        Complex.ofReal_injective (by rw [← h2, h1]; simp)
      rw [hreal]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only [hxmFn]
      rw [norm_star, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hrhs] at hpv
    refine hpv.congr_fun fun j => ?_
    by_cases hj : α j = 0
    · have hφ0 : φLp j = 0 := by
        have h0 := hφ_inner j j
        simp only [hj, or_self, ite_true] at h0
        exact inner_self_eq_zero.mp h0
      simp [hj, hφ0]
    · have hαpos : 0 < α j := lt_of_le_of_ne (hα_bounds j).1 (Ne.symm hj)
      rw [← inner_conj_symm (φLp j), Complex.norm_conj, L2.inner_def]
      simp_rw [complex_inner_eq]
      have hinner_eq : (∫ p in B, star ((hxmLp x m : Euc d → ℂ) p) * (φLp j : Euc d → ℂ) p) =
          ((Real.sqrt (α j) : ℝ) : ℂ) * fderiv ℝ (fTilde j) x (EuclideanSpace.single m 1) := by
        rw [hfTilde_deriv j hj x m, ← mul_assoc, ← integral_const_mul]
        refine integral_congr_ae ((hhxm_memLp x m).coeFn_toLp.mp ((hφ_memLp j).coeFn_toLp.mono fun p hφp hhp => ?_))
        dsimp only [hxmLp, φLp]
        rw [hφp, hhp, show φFn j p = ((Real.sqrt (α j)⁻¹ : ℝ) : ℂ) * coeff j p from
          ite_eq_right_iff.mpr (fun h => absurd h hj)]
        simp only [hxmFn, star_star]
        have hcoef : ((Real.sqrt (α j) : ℝ) : ℂ) * ((α j : ℂ)⁻¹) = ((Real.sqrt (α j)⁻¹ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Real.sqrt_inv]
          congr 1
          have hsne : Real.sqrt (α j) ≠ 0 := (Real.sqrt_pos.mpr hαpos).ne'
          field_simp [hsne, hαpos.ne']
          rw [Real.sq_sqrt hαpos.le]
        rw [hcoef]; ring
      rw [hinner_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hαpos.le]
  -- Sum over `m : Fin d` and integrate over `x ∈ O` via `lintegral_tsum`!
  have hpoint_grad1_sum : ∀ x ∈ O,
      HasSum (fun j => α j * gradNormSq (fTilde j) x)
        (∫ p in B, ‖p‖ ^ 2 * ‖upFn d p x‖ ^ 2) := by
    intro x hx
    have hsum_m := hasSum_sum (s := Finset.univ) fun m (_ : m ∈ Finset.univ) => hpoint_grad1 x hx m
    have hInt_m : ∀ m : Fin d, IntegrableOn (fun p : Euc d => (p m) ^ 2 * ‖upFn d p x‖ ^ 2) B volume := fun m => by
      have hcont : Continuous (fun p : Euc d => (p m) ^ 2 * ‖upFn d p x‖ ^ 2) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) m).pow 2).mul
          (by simp_rw [norm_upFn]; exact continuous_const)
      refine (integrableOn_const (C := (max r 0) ^ 2 * ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ 2)
          measure_ball_lt_top.ne).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hBm] with p hp
      have hp_le : ‖p‖ ≤ max r 0 := le_trans (le_of_lt (by simpa [B, dist_zero_right] using hp)) (le_max_left _ _)
      have hpm : |p m| ≤ ‖p‖ := by simpa using PiLp.norm_apply_le p m
      rw [Real.norm_of_nonneg (by positivity), norm_upFn]
      have hsq : (p m) ^ 2 ≤ (max r 0) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_trans hpm hp_le) 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    rw [← integral_finsetSum _ (fun m _ => hInt_m m)] at hsum_m
    have hrhs_eq : (∫ p in B, ∑ m : Fin d, (p m) ^ 2 * ‖upFn d p x‖ ^ 2) =
        ∫ p in B, ‖p‖ ^ 2 * ‖upFn d p x‖ ^ 2 := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
    rw [hrhs_eq] at hsum_m
    refine hsum_m.congr_fun fun j => ?_
    unfold gradNormSq; rw [Finset.mul_sum]
  -- Continuity of `gradNormSq (fTilde j)` on `O`, integrability, and `HasSum` over `j`:
  have hgrad_cont : ∀ j, ContinuousOn (fun x => gradNormSq (fTilde j) x) O := fun j => by
    by_cases hj : α j = 0
    · have hf0 : fTilde j = 0 := funext fun x => by simp [fTilde, arFTilde, hj]
      simp [hf0, gradNormSq, continuousOn_const]
    · have hcd := (contDiff_and_fderiv_planeWave_integral r (coeff j) (hcoeff_int j)).1
      have heq : fTilde j = fun x => ((α j : ℂ)⁻¹) * ∫ p in B, coeff j p * upFn d p x :=
        funext fun x => by simp [fTilde, arFTilde, hj, B, coeff]
      have hfull : ContDiff ℝ 1 (fTilde j) := by rw [heq]; exact contDiff_const.mul hcd
      have hfcont : Continuous (fderiv ℝ (fTilde j)) := (contDiff_one_iff_fderiv.mp hfull).2
      refine (continuous_finsetSum Finset.univ fun m _ =>
        ((hfcont.clm_apply continuous_const).norm.pow 2)).continuousOn
  have hpow_2pi : ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  have hgrad_int_O : ∀ j, α j ≠ 0 → IntegrableOn (fun x => gradNormSq (fTilde j) x) O volume := by
    intro j hj
    have hαpos : 0 < α j := lt_of_le_of_ne (hα_bounds j).1 (Ne.symm hj)
    have hbound_x : ∀ x ∈ O, gradNormSq (fTilde j) x ≤
        (α j)⁻¹ * ∫ p in B, ‖p‖ ^ 2 * (2 * Real.pi) ^ (-(d : ℝ)) := by
      intro x hx
      have hle := le_hasSum (hpoint_grad1_sum x hx) j (fun k _ =>
        mul_nonneg (hα_bounds k).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have heq_rhs : (∫ p in B, ‖p‖ ^ 2 * ‖upFn d p x‖ ^ 2) =
          ∫ p in B, ‖p‖ ^ 2 * (2 * Real.pi) ^ (-(d : ℝ)) := by
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp only; rw [norm_upFn, hpow_2pi]
      rw [heq_rhs] at hle
      exact (le_inv_mul_iff₀ hαpos).mpr hle
    refine (integrableOn_const (C := (α j)⁻¹ * ∫ p in B, ‖p‖ ^ 2 * (2 * Real.pi) ^ (-(d : ℝ)))
        hO.2.2.ne).mono' ((hgrad_cont j).aestronglyMeasurable hOm) ?_
    filter_upwards [ae_restrict_mem hOm] with x hx
    rw [Real.norm_of_nonneg (gradNormSq_nonneg _ _)]
    exact hbound_x x hx
  have hvol_nn : 0 ≤ vol O := ENNReal.toReal_nonneg
  have hInt_p2_rhs : IntegrableOn (fun p : Euc d => ‖p‖ ^ 2 * (overlapP O p p).re) B volume := by
    simp_rw [overlapP_diag_re hO]
    refine (integrableOn_const (C := (max r 0) ^ 2 * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O))
        measure_ball_lt_top.ne).mono'
      ((continuous_norm.pow 2).mul continuous_const).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hBm] with p hp
    have hp_le : ‖p‖ ≤ max r 0 := le_trans (le_of_lt (by simpa [B, dist_zero_right] using hp)) (le_max_left _ _)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hp_le 2) (by positivity)
  have hSum_grad1 : HasSum (fun j => α j * ∫ x in O, gradNormSq (fTilde j) x)
      (∫ p in B, ‖p‖ ^ 2 * (overlapP O p p).re) := by
    have hlint : ∑' j : ℕ, ∫⁻ x in O, ENNReal.ofReal (α j * gradNormSq (fTilde j) x) =
        ∫⁻ x in O, ENNReal.ofReal (∫ p in B, ‖p‖ ^ 2 * ‖upFn d p x‖ ^ 2) := by
      rw [← lintegral_tsum (f := fun j x => ENNReal.ofReal (α j * gradNormSq (fTilde j) x))
        (fun j => ((continuousOn_const.mul (hgrad_cont j)).aemeasurable hOm).ennreal_ofReal)]
      refine lintegral_congr_ae ((ae_restrict_mem hOm).mono fun x hx => ?_)
      dsimp only
      have hp := hpoint_grad1_sum x hx
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun j => mul_nonneg (hα_bounds j).1 (gradNormSq_nonneg _ _)) hp.summable,
        hp.tsum_eq]
    have hlhs_j : ∀ j, ∫⁻ x in O, ENNReal.ofReal (α j * gradNormSq (fTilde j) x) =
        ENNReal.ofReal (α j * ∫ x in O, gradNormSq (fTilde j) x) := fun j => by
      by_cases hj : α j = 0
      · simp [hj]
      · rw [← ofReal_integral_eq_lintegral_ofReal ((hgrad_int_O j hj).const_mul (α j))
          (Eventually.of_forall fun _ => mul_nonneg (hα_bounds j).1
            (gradNormSq_nonneg _ _)), integral_const_mul]
    simp_rw [hlhs_j] at hlint
    -- Evaluate RHS integral: `∫_{x ∈ O} ∫_{p ∈ B} ‖p‖² |u_p(x)|² dp dx = ∫_{p ∈ B} ‖p‖² (overlapP O p p).re dp`.
    have hrhs_eq : (∫ x in O, ∫ p in B, ‖p‖ ^ 2 * ‖upFn d p x‖ ^ 2) =
        ∫ p in B, ‖p‖ ^ 2 * (overlapP O p p).re := by
      have hinner : ∀ x : Euc d, (∫ p in B, ‖p‖ ^ 2 * ‖upFn d p x‖ ^ 2) =
          ∫ p in B, ‖p‖ ^ 2 * (2 * Real.pi) ^ (-(d : ℝ)) := fun x =>
        integral_congr_ae (Eventually.of_forall fun p => by dsimp only; rw [norm_upFn, hpow_2pi])
      simp_rw [hinner, setIntegral_const, Measure.real, smul_eq_mul, overlapP_diag_re hO]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only; unfold vol; ring
    have hrhs_int : IntegrableOn (fun x => ∫ p in B, ‖p‖ ^ 2 * ‖upFn d p x‖ ^ 2) O volume := by
      have hinner : (fun x : Euc d => ∫ p in B, ‖p‖ ^ 2 * ‖upFn d p x‖ ^ 2) =
          fun _ => ∫ p in B, ‖p‖ ^ 2 * (2 * Real.pi) ^ (-(d : ℝ)) := funext fun x =>
        integral_congr_ae (Eventually.of_forall fun p => by dsimp only; rw [norm_upFn, hpow_2pi])
      rw [hinner]; exact integrableOn_const hO.2.2.ne
    rw [← ofReal_integral_eq_lintegral_ofReal hrhs_int
      (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity), hrhs_eq] at hlint
    have hnn : ∀ j, 0 ≤ α j * ∫ x in O, gradNormSq (fTilde j) x := fun j =>
      mul_nonneg (hα_bounds j).1 (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsum_ble : Summable (fun j => α j * ∫ x in O, gradNormSq (fTilde j) x) := by
      refine summable_of_sum_le (c := ∫ p in B, ‖p‖ ^ 2 * (overlapP O p p).re) hnn fun F => ?_
      have hle_enn : ENNReal.ofReal (∑ j ∈ F, α j * ∫ x in O, gradNormSq (fTilde j) x) ≤
          ENNReal.ofReal (∫ p in B, ‖p‖ ^ 2 * (overlapP O p p).re) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn j), ← hlint]
        exact ENNReal.sum_le_tsum F
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun p => by
        rw [overlapP_diag_re hO]; exact mul_nonneg (sq_nonneg _) (by positivity))).mp hle_enn
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum_ble] at hlint
    have htsum_eq := (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn)
      (integral_nonneg fun p => by
        rw [overlapP_diag_re hO]; exact mul_nonneg (sq_nonneg _) (by positivity))).mp hlint
    exact htsum_eq ▸ hsum_ble.hasSum
  exact ⟨hgrad_int_O, hgrad_cont, hInt_p2_rhs, hSum_grad1⟩

private lemma integrable_prod_ball_of_continuous {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ} {f : Euc d × Euc d → E} (hf : Continuous f) :
    Integrable f ((volume.restrict (Metric.ball (0 : Euc d) r)).prod
      (volume.restrict (Metric.ball (0 : Euc d) r))) := by
  have hK : IsCompact (Metric.closedBall (0 : Euc d) r ×ˢ Metric.closedBall (0 : Euc d) r) :=
    (isCompact_closedBall (0 : Euc d) r).prod (isCompact_closedBall (0 : Euc d) r)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Euc d) r)) :=
    ⟨by simpa using measure_ball_lt_top⟩
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
  have h1 : ∀ᵐ pq ∂((volume.restrict (Metric.ball (0 : Euc d) r)).prod
      (volume.restrict (Metric.ball (0 : Euc d) r))), pq.1 ∈ Metric.ball (0 : Euc d) r :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem Metric.isOpen_ball.measurableSet)
  have h2 : ∀ᵐ pq ∂((volume.restrict (Metric.ball (0 : Euc d) r)).prod
      (volume.restrict (Metric.ball (0 : Euc d) r))), pq.2 ∈ Metric.ball (0 : Euc d) r :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Metric.isOpen_ball.measurableSet)
  filter_upwards [h1, h2] with pq hp hq
  exact hC pq ⟨Metric.ball_subset_closedBall hp, Metric.ball_subset_closedBall hq⟩

private lemma ar_bochner_mem_S {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (e : ℕ → Lp (α := Euc d) ℂ 2 (volume.restrict O))
    (hup_mem : ∀ p ∈ Metric.ball (0 : Euc d) r,
      upLp hO p ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure)
    (w : Euc d → ℂ) (hw : Continuous w) :
    IntegrableOn (fun p => w p • upLp hO p) (Metric.ball (0 : Euc d) r) volume ∧
    (∫ p in Metric.ball (0 : Euc d) r, w p • upLp hO p) ∈
      (Submodule.span ℂ (Set.range e)).topologicalClosure := by
  let B := Metric.ball (0 : Euc d) r
  let H := Lp (α := Euc d) ℂ 2 (volume.restrict O)
  let S : Submodule ℂ H := (Submodule.span ℂ (Set.range e)).topologicalClosure
  have hS_closed : IsClosed (S : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have hint : IntegrableOn (fun p => w p • upLp hO p) B volume := by
    have hcont : Continuous (fun p => w p • upLp hO p) := hw.smul (continuous_upLp hO)
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Euc d) r)).mono_set
      Metric.ball_subset_closedBall
  refine ⟨hint, ?_⟩
  change (∫ p in B, w p • upLp hO p) ∈ S
  rw [← Submodule.orthogonal_orthogonal S, Submodule.mem_orthogonal]
  intro g hg
  have hcomm := (innerSL ℂ g).integral_comp_comm hint
  rw [show inner ℂ g (∫ p in B, w p • upLp hO p) =
      ∫ p in B, inner ℂ g (w p • upLp hO p) from hcomm.symm]
  refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
  rw [inner_smul_right, ← inner_conj_symm g (upLp hO p),
    (Submodule.mem_orthogonal S g).mp hg (upLp hO p) (hup_mem p hp), map_zero, mul_zero]

private lemma ar_bochner_norm_sq {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (w : Euc d → ℂ) (hw : Continuous w) :
    ‖∫ p in Metric.ball (0 : Euc d) r, w p • upLp hO p‖ ^ 2 =
      (∫ p in Metric.ball (0 : Euc d) r, ∫ q in Metric.ball (0 : Euc d) r,
        star (w p) * w q * overlapP O p q).re := by
  let B := Metric.ball (0 : Euc d) r
  let μB := volume.restrict B
  have : IsFiniteMeasure μB := ⟨by simpa [μB, B] using measure_ball_lt_top⟩
  have hint : IntegrableOn (fun p => w p • upLp hO p) B volume :=
    ((hw.smul (continuous_upLp hO)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Euc d) r)).mono_set Metric.ball_subset_closedBall
  set v := ∫ p in B, w p • upLp hO p
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
  have hcomm1 := (innerSL ℂ v).integral_comp_comm hint
  have hstep1 : inner ℂ v v = ∫ q in B, w q * inner ℂ v (upLp hO q) := by
    simpa only [innerSL_apply_apply, inner_smul_right] using hcomm1.symm
  have hstep2 : ∀ q, inner ℂ v (upLp hO q) = ∫ p in B, star (w p) * overlapP O p q := by
    intro q
    rw [← inner_conj_symm v (upLp hO q)]
    have hcomm2 := (innerSL ℂ (upLp hO q)).integral_comp_comm hint
    have hq : inner ℂ (upLp hO q) v = ∫ p in B, w p * overlapP O q p := by
      simpa only [innerSL_apply_apply, inner_smul_right, inner_upLp_upLp hO] using hcomm2.symm
    rw [hq]
    have hstar : star (∫ p in B, w p * overlapP O q p) = ∫ p in B, star (w p * overlapP O q p) := by
      simpa only [Complex.star_def] using (integral_conj (f := fun p => w p * overlapP O q p)
        (μ := μB)).symm
    rw [← Complex.star_def, hstar]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [star_mul', ← inner_upLp_upLp hO q p, Complex.star_def, inner_conj_symm, inner_upLp_upLp hO p q, mul_comm]
  simp_rw [hstep2, ← integral_const_mul] at hstep1
  have hFub : Integrable (Function.uncurry fun q p : Euc d => w q * (star (w p) * overlapP O p q))
      (μB.prod μB) := by
    have hcont : Continuous (fun qp : Euc d × Euc d =>
        w qp.1 * (star (w qp.2) * overlapP O qp.2 qp.1)) := by
      have hover : Continuous (fun qp : Euc d × Euc d => overlapP O qp.2 qp.1) := by
        simp_rw [← inner_upLp_upLp hO]
        exact ((continuous_upLp hO).comp continuous_snd).inner ((continuous_upLp hO).comp continuous_fst)
      exact (hw.comp continuous_fst).mul ((continuous_star.comp (hw.comp continuous_snd)).mul hover)
    exact integrable_prod_ball_of_continuous hcont
  rw [integral_integral_swap hFub] at hstep1
  have hrew : (∫ p in B, ∫ q in B, w q * (star (w p) * overlapP O p q)) =
      ∫ p in B, ∫ q in B, star (w p) * w q * overlapP O p q := by
    refine integral_congr_ae (Eventually.of_forall fun p =>
      integral_congr_ae (Eventually.of_forall fun q => by dsimp only; ring))
  rw [hrew] at hstep1
  have hre := congrArg Complex.re (h1.symm.trans hstep1)
  rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact hre

private lemma ar_hasSum_alpha2 {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (e : ℕ → Lp (α := Euc d) ℂ 2 (volume.restrict O)) (α : ℕ → ℝ)
    (hα_bounds : ∀ j, 0 ≤ α j ∧ α j ≤ 1)
    (hα_summable : Summable α)
    (he_eig : ∀ j, opAr hO r (e j) = (α j : ℂ) • e j)
    (he_zero : ∀ j, α j = 0 → e j = 0)
    (he_norm : ∀ j, α j ≠ 0 → ‖e j‖ = 1)
    (he_orth : ∀ j k, j ≠ k → inner ℂ (e j) (e k) = 0)
    (hup_mem : ∀ p ∈ Metric.ball (0 : Euc d) r,
      upLp hO p ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure) :
    HasSum (fun j => (α j) ^ 2)
      (∫ p in Metric.ball (0 : Euc d) r, ∫ q in Metric.ball (0 : Euc d) r, ‖overlapP O p q‖ ^ 2) := by
  let B := Metric.ball (0 : Euc d) r
  let μO := volume.restrict O
  let μB := volume.restrict B
  have : IsFiniteMeasure μO := ⟨by simpa [μO] using hO.2.2⟩
  have : IsFiniteMeasure μB := ⟨by simpa [μB, B] using measure_ball_lt_top⟩
  have hvol_nn : 0 ≤ vol O := ENNReal.toReal_nonneg
  have hunit : ∀ j, e j = 0 ∨ ‖e j‖ = 1 := fun j => (em (α j = 0)).imp (he_zero j) (he_norm j)
  let coeff := arCoeff hO e
  let fTilde := arFTilde hO r e α
  have hprops := arFTilde_props hO r e α he_eig he_norm he_orth
  have hfTilde_memLp := hprops.2.1
  have hfTilde_ortho := hprops.2.2.1
  have hbochner_mem_S := ar_bochner_mem_S hO r e hup_mem
  have hbochner_norm_sq := ar_bochner_norm_sq hO r
  have hSum_alpha2 : HasSum (fun j => (α j) ^ 2)
      (∫ p in B, ∫ q in B, ‖overlapP O p q‖ ^ 2) := by
    have hpoint : ∀ x : Euc d,
        HasSum (fun j => (α j) ^ 2 * ‖fTilde j x‖ ^ 2)
          (∫ p in B, ∫ q in B, upFn d p x * star (upFn d q x) * overlapP O p q).re := by
      intro x
      let wx : Euc d → ℂ := fun p => star (upFn d p x)
      have hwx : Continuous wx := continuous_star.comp (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)))))
      obtain ⟨hint_wx, hvx_S⟩ := hbochner_mem_S wx hwx
      have hpv := orthonormal_zero_parseval e hunit he_orth hvx_S
      rw [hbochner_norm_sq wx hwx] at hpv
      have hrew_rhs : (∫ p in B, ∫ q in B, star (wx p) * wx q * overlapP O p q) =
          ∫ p in B, ∫ q in B, upFn d p x * star (upFn d q x) * overlapP O p q := by
        simp [wx]
      rw [hrew_rhs] at hpv
      refine hpv.congr_fun fun j => ?_
      rw [← inner_conj_symm (e j), Complex.norm_conj]
      have hcomm := (innerSL ℂ (e j)).integral_comp_comm hint_wx
      have hinner_j : inner ℂ (∫ p in B, wx p • upLp hO p) (e j) =
          ((α j : ℂ)) * fTilde j x := by
        rw [← inner_conj_symm (∫ p in B, wx p • upLp hO p) (e j)]
        have h1 : inner ℂ (e j) (∫ p in B, wx p • upLp hO p) =
            ∫ p in B, wx p * inner ℂ (e j) (upLp hO p) := by
          simpa only [innerSL_apply_apply, inner_smul_right] using hcomm.symm
        rw [h1]
        have hstar : star (∫ p in B, wx p * inner ℂ (e j) (upLp hO p)) =
            ∫ p in B, star (wx p * inner ℂ (e j) (upLp hO p)) := by
          simpa only [Complex.star_def] using (integral_conj (f := fun p =>
            wx p * inner ℂ (e j) (upLp hO p)) (μ := μB)).symm
        rw [← Complex.star_def, hstar]
        have h2 : (∫ p in B, star (wx p * inner ℂ (e j) (upLp hO p))) =
            ∫ p in B, coeff j p * upFn d p x := by
          refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          dsimp only [wx, coeff, arCoeff]
          rw [star_mul', star_star, Complex.star_def, inner_conj_symm, mul_comm]
        rw [h2]
        by_cases hj : α j = 0
        · simp [hj, coeff, arCoeff, he_zero j hj]
        · simp only [fTilde, arFTilde, ite_eq_right_iff.mpr (fun h => absurd h hj), ← mul_assoc,
            mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hj), one_mul]
          rfl
      rw [hinner_j, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (hα_bounds j).1]
    -- Integrate over `x ∈ O` via `lintegral_tsum`!
    have hlint : ∑' j : ℕ, ∫⁻ x in O, ENNReal.ofReal ((α j) ^ 2 * ‖fTilde j x‖ ^ 2) =
        ∫⁻ x in O, ENNReal.ofReal
          (∫ p in B, ∫ q in B, upFn d p x * star (upFn d q x) * overlapP O p q).re := by
      have hmeas_j : ∀ j, AEMeasurable (fun x => (α j) ^ 2 * ‖fTilde j x‖ ^ 2) μO := fun j => by
        by_cases hj : α j = 0
        · simp [hj]
        · exact ((hfTilde_memLp j hj).integrable_norm_pow (by norm_num)).aestronglyMeasurable.aemeasurable.const_mul _
      rw [← lintegral_tsum (f := fun j x => ENNReal.ofReal ((α j) ^ 2 * ‖fTilde j x‖ ^ 2))
        (fun j => (hmeas_j j).ennreal_ofReal)]
      refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      have hp := hpoint x
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hp.summable, hp.tsum_eq]
    have hlhs_j : ∀ j, ∫⁻ x in O, ENNReal.ofReal ((α j) ^ 2 * ‖fTilde j x‖ ^ 2) =
        ENNReal.ofReal ((α j) ^ 2) := fun j => by
      by_cases hj : α j = 0
      · simp [hj]
      · have hint_sq : Integrable (fun x => ‖fTilde j x‖ ^ 2) μO :=
          (hfTilde_memLp j hj).integrable_norm_pow (by norm_num)
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_sq.const_mul _)
          (Eventually.of_forall fun _ => by positivity), integral_const_mul]
        have hnorm1 : (∫ x in O, ‖fTilde j x‖ ^ 2) = 1 := by
          have ho := hfTilde_ortho j j hj hj
          simp only [ite_true] at ho
          have hcast : ((∫ x in O, ‖fTilde j x‖ ^ 2 : ℝ) : ℂ) = 1 := by
            rw [show ((∫ x in O, ‖fTilde j x‖ ^ 2 : ℝ) : ℂ) =
                ∫ x in O, ((‖fTilde j x‖ ^ 2 : ℝ) : ℂ) from
              (Complex.ofRealCLM.integral_comp_comm hint_sq).symm, ← ho]
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            dsimp only
            rw [mul_comm (star (fTilde j x)), Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          exact Complex.ofReal_injective (by simpa using hcast)
        rw [hnorm1, mul_one]
    simp_rw [hlhs_j] at hlint
    -- Evaluate RHS integral by Fubini over `O × (B × B)`!
    have hInt_rhs_x : IntegrableOn (fun x =>
        (∫ p in B, ∫ q in B, upFn d p x * star (upFn d q x) * overlapP O p q).re) O volume := by
      have hcont_re : Continuous (fun x : Euc d =>
          (∫ p in B, ∫ q in B, upFn d p x * star (upFn d q x) * overlapP O p q).re) := by
        refine Complex.continuous_re.comp ?_
        rw [continuous_iff_seqContinuous]
        intro u x hu
        have hFub_u : ∀ n, Integrable (fun pq : Euc d × Euc d =>
            upFn d pq.1 (u n) * star (upFn d pq.2 (u n)) * overlapP O pq.1 pq.2) (μB.prod μB) := fun n => by
          have hover : Continuous (fun pq : Euc d × Euc d => overlapP O pq.1 pq.2) := by
            simp_rw [← inner_upLp_upLp hO]
            exact ((continuous_upLp hO).comp continuous_fst).inner ((continuous_upLp hO).comp continuous_snd)
          have h1 : Continuous (fun pq : Euc d × Euc d => upFn d pq.1 (u n)) :=
            continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const))))
          have h2 : Continuous (fun pq : Euc d × Euc d => star (upFn d pq.2 (u n))) :=
            continuous_star.comp (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_const)))))
          exact integrable_prod_ball_of_continuous ((h1.mul h2).mul hover)
        have hFub_x : Integrable (fun pq : Euc d × Euc d =>
            upFn d pq.1 x * star (upFn d pq.2 x) * overlapP O pq.1 pq.2) (μB.prod μB) := by
          have hover : Continuous (fun pq : Euc d × Euc d => overlapP O pq.1 pq.2) := by
            simp_rw [← inner_upLp_upLp hO]
            exact ((continuous_upLp hO).comp continuous_fst).inner ((continuous_upLp hO).comp continuous_snd)
          have h1 : Continuous (fun pq : Euc d × Euc d => upFn d pq.1 x) :=
            continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const))))
          have h2 : Continuous (fun pq : Euc d × Euc d => star (upFn d pq.2 x)) :=
            continuous_star.comp (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_const)))))
          exact integrable_prod_ball_of_continuous ((h1.mul h2).mul hover)
        have hL_u : ∀ n, (∫ p in B, ∫ q in B, upFn d p (u n) * star (upFn d q (u n)) * overlapP O p q) =
            ∫ pq, upFn d pq.1 (u n) * star (upFn d pq.2 (u n)) * overlapP O pq.1 pq.2 ∂(μB.prod μB) :=
          fun n => (integral_prod _ (hFub_u n)).symm
        have hR_x : (∫ p in B, ∫ q in B, upFn d p x * star (upFn d q x) * overlapP O p q) =
            ∫ pq, upFn d pq.1 x * star (upFn d pq.2 x) * overlapP O pq.1 pq.2 ∂(μB.prod μB) :=
          (integral_prod _ hFub_x).symm
        change Tendsto (fun n => ∫ p in B, ∫ q in B, upFn d p (u n) * star (upFn d q (u n)) * overlapP O p q)
          atTop (𝓝 (∫ p in B, ∫ q in B, upFn d p x * star (upFn d q x) * overlapP O p q))
        simp_rw [hL_u]; rw [hR_x]
        refine tendsto_integral_of_dominated_convergence
          (fun _ => (2 * Real.pi) ^ (-(d : ℝ)) * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O)) ?_ ?_ ?_ ?_
        · intro n; exact (hFub_u n).aestronglyMeasurable
        · exact integrable_const _
        · intro n
          refine Eventually.of_forall fun pq => ?_
          rw [norm_mul, norm_mul, norm_star, norm_upFn, norm_upFn]
          have hpow : (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) =
              (2 * Real.pi) ^ (-(d : ℝ)) := by
            rw [← Real.rpow_add (by positivity)]; congr 1; ring
          have hover_le : ‖overlapP O pq.1 pq.2‖ ≤ (2 * Real.pi) ^ (-(d : ℝ)) * vol O := by
            rw [← inner_upLp_upLp hO]
            calc ‖inner ℂ (upLp hO pq.1) (upLp hO pq.2)‖
                ≤ ‖upLp hO pq.1‖ * ‖upLp hO pq.2‖ := norm_inner_le_norm _ _
              _ = Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) *
                    Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) := by
                  have hn : ∀ p, ‖upLp hO p‖ = Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) := fun p => by
                    rw [← Real.sqrt_sq (norm_nonneg _), norm_upLp_sq, overlapP_diag_re hO]
                  rw [hn, hn]
              _ = (2 * Real.pi) ^ (-(d : ℝ)) * vol O := Real.mul_self_sqrt (by positivity)
          rw [hpow]; exact mul_le_mul_of_nonneg_left hover_le (by positivity)
        · refine Eventually.of_forall fun pq => ?_
          have hc : Continuous (fun y : Euc d =>
              upFn d pq.1 y * star (upFn d pq.2 y) * overlapP O pq.1 pq.2) :=
            ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))).mul
              (continuous_star.comp (continuous_const.mul (Complex.continuous_exp.comp
                (continuous_const.mul (Complex.continuous_ofReal.comp
                  (continuous_const.inner continuous_id))))))).mul continuous_const
          exact (hc.tendsto x).comp hu
      -- Uniform bound on `x`:
      let C : ℝ := ((2 * Real.pi) ^ (-(d : ℝ)) * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O)) *
        ((volume B).toReal * (volume B).toReal)
      refine (integrableOn_const (C := C) hO.2.2.ne).mono' hcont_re.aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      have hre_le : |(∫ p in B, ∫ q in B, upFn d p x * star (upFn d q x) * overlapP O p q).re| ≤
          ‖∫ p in B, ∫ q in B, upFn d p x * star (upFn d q x) * overlapP O p q‖ :=
        Complex.abs_re_le_norm _
      rw [Real.norm_eq_abs]
      refine hre_le.trans ?_
      have hbound_pq : ∀ p q : Euc d,
          ‖upFn d p x * star (upFn d q x) * overlapP O p q‖ ≤
            (2 * Real.pi) ^ (-(d : ℝ)) * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) := fun p q => by
        rw [norm_mul, norm_mul, norm_star, norm_upFn, norm_upFn]
        have hpow : (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) =
            (2 * Real.pi) ^ (-(d : ℝ)) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        have hover_le : ‖overlapP O p q‖ ≤ (2 * Real.pi) ^ (-(d : ℝ)) * vol O := by
          rw [← inner_upLp_upLp hO]
          calc ‖inner ℂ (upLp hO p) (upLp hO q)‖ ≤ ‖upLp hO p‖ * ‖upLp hO q‖ := norm_inner_le_norm _ _
            _ = (2 * Real.pi) ^ (-(d : ℝ)) * vol O := by
                have hn : ∀ p', ‖upLp hO p'‖ = Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) := fun p' => by
                  rw [← Real.sqrt_sq (norm_nonneg _), norm_upLp_sq, overlapP_diag_re hO]
                rw [hn, hn, Real.mul_self_sqrt (by positivity)]
        rw [hpow]; exact mul_le_mul_of_nonneg_left hover_le (by positivity)
      calc ‖∫ p in B, ∫ q in B, upFn d p x * star (upFn d q x) * overlapP O p q‖
          ≤ ∫ p in B, ‖∫ q in B, upFn d p x * star (upFn d q x) * overlapP O p q‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ p in B, ∫ q in B, ‖upFn d p x * star (upFn d q x) * overlapP O p q‖ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (by
                have hInt_in : ∀ p, IntegrableOn (fun q => ‖upFn d p x * star (upFn d q x) * overlapP O p q‖) B volume := fun p =>
                  (integrableOn_const (C := (2 * Real.pi) ^ (-(d : ℝ)) * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O))
                    measure_ball_lt_top.ne).mono'
                    (by
                      have hover : Continuous (fun q => overlapP O p q) := by
                        simp_rw [← inner_upLp_upLp hO]
                        exact continuous_const.inner (continuous_upLp hO)
                      exact ((continuous_const.mul (continuous_star.comp (continuous_const.mul
                        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                          (continuous_id.inner continuous_const))))))).mul hover).norm.aestronglyMeasurable)
                    (Eventually.of_forall fun q => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbound_pq p q)
                exact (integrableOn_const (C := ((2 * Real.pi) ^ (-(d : ℝ)) * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O)) *
                    (volume B).toReal) measure_ball_lt_top.ne).mono'
                  (by
                    have hFub_n : Integrable (fun pq : Euc d × Euc d =>
                        ‖upFn d pq.1 x * star (upFn d pq.2 x) * overlapP O pq.1 pq.2‖) (μB.prod μB) := by
                      have hover : Continuous (fun pq : Euc d × Euc d => overlapP O pq.1 pq.2) := by
                        simp_rw [← inner_upLp_upLp hO]
                        exact ((continuous_upLp hO).comp continuous_fst).inner ((continuous_upLp hO).comp continuous_snd)
                      exact integrable_prod_ball_of_continuous
                        ((((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
                          (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const))))).mul
                          (continuous_star.comp (continuous_const.mul (Complex.continuous_exp.comp
                            (continuous_const.mul (Complex.continuous_ofReal.comp
                              (continuous_snd.inner continuous_const))))))).mul hover).norm)
                    exact hFub_n.integral_prod_left.aestronglyMeasurable)
                  (Eventually.of_forall fun p => by
                    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
                    calc ∫ q in B, ‖upFn d p x * star (upFn d q x) * overlapP O p q‖
                        ≤ ∫ _ in B, ((2 * Real.pi) ^ (-(d : ℝ)) * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O)) :=
                          integral_mono (hInt_in p) (integrableOn_const measure_ball_lt_top.ne) (fun q => hbound_pq p q)
                      _ = _ := by rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]))
              (Eventually.of_forall fun p => norm_integral_le_integral_norm _)
        _ ≤ ∫ _ in B, ∫ _ in B, ((2 * Real.pi) ^ (-(d : ℝ)) * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O)) := by
            have h1 : ∀ p, (∫ q in B, ‖upFn d p x * star (upFn d q x) * overlapP O p q‖) ≤
                ∫ _ in B, ((2 * Real.pi) ^ (-(d : ℝ)) * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O)) := fun p =>
              integral_mono
                ((integrableOn_const (C := (2 * Real.pi) ^ (-(d : ℝ)) * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O))
                    measure_ball_lt_top.ne).mono'
                  (by
                    have hover : Continuous (fun q => overlapP O p q) := by
                      simp_rw [← inner_upLp_upLp hO]; exact continuous_const.inner (continuous_upLp hO)
                    exact ((continuous_const.mul (continuous_star.comp (continuous_const.mul
                      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                        (continuous_id.inner continuous_const))))))).mul hover).norm.aestronglyMeasurable)
                  (Eventually.of_forall fun q => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbound_pq p q))
                (integrableOn_const measure_ball_lt_top.ne) (fun q => hbound_pq p q)
            exact integral_mono_of_nonneg (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
              (integrableOn_const measure_ball_lt_top.ne) (Eventually.of_forall h1)
        _ = C := by simp only [C, setIntegral_const, Measure.real, smul_eq_mul]; ring
    have hrhs_eval : (∫ x in O, (∫ p in B, ∫ q in B, upFn d p x * star (upFn d q x) * overlapP O p q).re) =
        ∫ p in B, ∫ q in B, ‖overlapP O p q‖ ^ 2 := by
      -- Swap `O` with `B × B` on the complex integral, then take `.re`!
      have hFub3 : Integrable (Function.uncurry fun (x : Euc d) (pq : Euc d × Euc d) =>
          upFn d pq.1 x * star (upFn d pq.2 x) * overlapP O pq.1 pq.2)
          (μO.prod (μB.prod μB)) := by
        have hover : Continuous (fun xpq : Euc d × (Euc d × Euc d) => overlapP O xpq.2.1 xpq.2.2) := by
          simp_rw [← inner_upLp_upLp hO]
          exact ((continuous_upLp hO).comp (continuous_fst.comp continuous_snd)).inner
            ((continuous_upLp hO).comp (continuous_snd.comp continuous_snd))
        have hcont : Continuous (fun xpq : Euc d × (Euc d × Euc d) =>
            upFn d xpq.2.1 xpq.1 * star (upFn d xpq.2.2 xpq.1) * overlapP O xpq.2.1 xpq.2.2) :=
          ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp ((continuous_fst.comp continuous_snd).inner continuous_fst))))).mul
            (continuous_star.comp (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                ((continuous_snd.comp continuous_snd).inner continuous_fst))))))).mul hover
        refine (integrable_const ((2 * Real.pi) ^ (-(d : ℝ)) * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O))).mono'
          hcont.aestronglyMeasurable (Eventually.of_forall fun xpq => ?_)
        dsimp only [Function.uncurry]
        rw [norm_mul, norm_mul, norm_star, norm_upFn, norm_upFn]
        have hpow : (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) =
            (2 * Real.pi) ^ (-(d : ℝ)) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        have hover_le : ‖overlapP O xpq.2.1 xpq.2.2‖ ≤ (2 * Real.pi) ^ (-(d : ℝ)) * vol O := by
          rw [← inner_upLp_upLp hO]
          calc ‖inner ℂ (upLp hO xpq.2.1) (upLp hO xpq.2.2)‖
              ≤ ‖upLp hO xpq.2.1‖ * ‖upLp hO xpq.2.2‖ := norm_inner_le_norm _ _
            _ = (2 * Real.pi) ^ (-(d : ℝ)) * vol O := by
                have hn : ∀ p', ‖upLp hO p'‖ = Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) := fun p' => by
                  rw [← Real.sqrt_sq (norm_nonneg _), norm_upLp_sq, overlapP_diag_re hO]
                rw [hn, hn, Real.mul_self_sqrt (by positivity)]
        rw [hpow]; exact mul_le_mul_of_nonneg_left hover_le (by positivity)
      have hswap := integral_integral_swap hFub3
      -- Rewrite LHS of `hswap` using `integral_prod` on `μB.prod μB`:
      have hL_eq : (∫ x in O, ∫ pq,
          upFn d pq.1 x * star (upFn d pq.2 x) * overlapP O pq.1 pq.2 ∂(μB.prod μB)) =
          ∫ x in O, ∫ p in B, ∫ q in B, upFn d p x * star (upFn d q x) * overlapP O p q := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have hFub_x : Integrable (fun pq : Euc d × Euc d =>
            upFn d pq.1 x * star (upFn d pq.2 x) * overlapP O pq.1 pq.2) (μB.prod μB) := by
          have hover : Continuous (fun pq : Euc d × Euc d => overlapP O pq.1 pq.2) := by
            simp_rw [← inner_upLp_upLp hO]
            exact ((continuous_upLp hO).comp continuous_fst).inner ((continuous_upLp hO).comp continuous_snd)
          exact integrable_prod_ball_of_continuous
            (((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const))))).mul
              (continuous_star.comp (continuous_const.mul (Complex.continuous_exp.comp
                (continuous_const.mul (Complex.continuous_ofReal.comp
                  (continuous_snd.inner continuous_const))))))).mul hover)
        exact integral_prod _ hFub_x
      have hR_eq : (∫ pq, (∫ x in O,
          upFn d pq.1 x * star (upFn d pq.2 x) * overlapP O pq.1 pq.2) ∂(μB.prod μB)) =
          ∫ pq, ((‖overlapP O pq.1 pq.2‖ ^ 2 : ℝ) : ℂ) ∂(μB.prod μB) := by
        refine integral_congr_ae (Eventually.of_forall fun pq => ?_)
        dsimp only
        rw [integral_mul_const]
        have hinner_qp : (∫ x in O, upFn d pq.1 x * star (upFn d pq.2 x)) = overlapP O pq.2 pq.1 := by
          rw [← inner_upLp_upLp hO pq.2 pq.1, inner_upLp_eq]
          refine integral_congr_ae ((upFn_memLp hO pq.1).coeFn_toLp.mono fun x hx => ?_)
          dsimp only [upLp]; rw [hx, mul_comm]
        rw [hinner_qp, ← inner_upLp_upLp hO pq.2 pq.1, ← inner_conj_symm (upLp hO pq.2) (upLp hO pq.1),
          inner_upLp_upLp hO pq.1 pq.2, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hInt_norm_pq : Integrable (fun pq : Euc d × Euc d => ‖overlapP O pq.1 pq.2‖ ^ 2) (μB.prod μB) := by
        have hover : Continuous (fun pq : Euc d × Euc d => ‖overlapP O pq.1 pq.2‖ ^ 2) := by
          simp_rw [← inner_upLp_upLp hO]
          exact (((continuous_upLp hO).comp continuous_fst).inner
            ((continuous_upLp hO).comp continuous_snd)).norm.pow 2
        exact integrable_prod_ball_of_continuous hover
      have hInt_cpx_x : IntegrableOn (fun x =>
          ∫ p in B, ∫ q in B, upFn d p x * star (upFn d q x) * overlapP O p q) O volume := by
        have := hFub3.integral_prod_left
        refine this.congr (Eventually.of_forall fun x => ?_)
        have hFub_x : Integrable (fun pq : Euc d × Euc d =>
            upFn d pq.1 x * star (upFn d pq.2 x) * overlapP O pq.1 pq.2) (μB.prod μB) := by
          have hover : Continuous (fun pq : Euc d × Euc d => overlapP O pq.1 pq.2) := by
            simp_rw [← inner_upLp_upLp hO]
            exact ((continuous_upLp hO).comp continuous_fst).inner ((continuous_upLp hO).comp continuous_snd)
          exact integrable_prod_ball_of_continuous
            (((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const))))).mul
              (continuous_star.comp (continuous_const.mul (Complex.continuous_exp.comp
                (continuous_const.mul (Complex.continuous_ofReal.comp
                  (continuous_snd.inner continuous_const))))))).mul hover)
        exact integral_prod _ hFub_x
      have hre_eq := congrArg Complex.re (hL_eq.symm.trans (hswap.trans hR_eq))
      have hre_comm : (∫ x in O, (∫ p in B, ∫ q in B, upFn d p x * star (upFn d q x) * overlapP O p q).re) =
          (∫ x in O, ∫ p in B, ∫ q in B, upFn d p x * star (upFn d q x) * overlapP O p q).re :=
        Complex.reCLM.integral_comp_comm hInt_cpx_x
      rw [← hre_comm] at hre_eq
      rw [show (∫ pq, ((‖overlapP O pq.1 pq.2‖ ^ 2 : ℝ) : ℂ) ∂(μB.prod μB)) =
          ((∫ pq, ‖overlapP O pq.1 pq.2‖ ^ 2 ∂(μB.prod μB) : ℝ) : ℂ) from
        Complex.ofRealCLM.integral_comp_comm hInt_norm_pq] at hre_eq
      rw [Complex.ofReal_re, integral_prod _ hInt_norm_pq] at hre_eq
      exact hre_eq
    have hnn_re : ∀ x, 0 ≤ (∫ p in B, ∫ q in B, upFn d p x * star (upFn d q x) * overlapP O p q).re :=
      fun x => (hpoint x).nonneg fun _ => by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hInt_rhs_x (Eventually.of_forall hnn_re), hrhs_eval] at hlint
    have hα2_sum : Summable (fun j => (α j) ^ 2) :=
      hα_summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => by nlinarith [hα_bounds j])
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) hα2_sum] at hlint
    have htsum_eq := (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)).mp hlint
    exact htsum_eq ▸ hα2_sum.hasSum
  exact hSum_alpha2

private lemma ar_hasSum_grad2 {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (r : ℝ)
    (e : ℕ → Lp (α := Euc d) ℂ 2 (volume.restrict O)) (α : ℕ → ℝ)
    (hα_bounds : ∀ j, 0 ≤ α j ∧ α j ≤ 1)
    (he_eig : ∀ j, opAr hO r (e j) = (α j : ℂ) • e j)
    (he_zero : ∀ j, α j = 0 → e j = 0)
    (he_norm : ∀ j, α j ≠ 0 → ‖e j‖ = 1)
    (he_orth : ∀ j k, j ≠ k → inner ℂ (e j) (e k) = 0)
    (hup_mem : ∀ p ∈ Metric.ball (0 : Euc d) r,
      upLp hO p ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure) :
    HasSum (fun j => (α j) ^ 2 * ∫ x in O, gradNormSq (arFTilde hO r e α j) x)
      (∫ p in Metric.ball (0 : Euc d) r, ∫ q in Metric.ball (0 : Euc d) r,
        inner ℝ p q * ‖overlapP O p q‖ ^ 2) := by
  let B := Metric.ball (0 : Euc d) r
  let μO := volume.restrict O
  let μB := volume.restrict B
  have hOm : MeasurableSet O := hO.1.measurableSet
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have : IsFiniteMeasure μO := ⟨by simpa [μO] using hO.2.2⟩
  have : IsFiniteMeasure μB := ⟨by simpa [μB, B] using measure_ball_lt_top⟩
  have hvol_nn : 0 ≤ vol O := ENNReal.toReal_nonneg
  have hunit : ∀ j, e j = 0 ∨ ‖e j‖ = 1 := fun j => (em (α j = 0)).imp (he_zero j) (he_norm j)
  let coeff := arCoeff hO e
  let fTilde := arFTilde hO r e α
  have hfTilde_deriv := (arFTilde_props hO r e α he_eig he_norm he_orth).2.2.2.2
  obtain ⟨hgrad_int_O, hgrad_cont, _, hSum_grad1⟩ :=
    ar_hasSum_grad1 hO r e α hα_bounds he_eig he_zero he_norm he_orth hup_mem
  have hbochner_mem_S := ar_bochner_mem_S hO r e hup_mem
  have hbochner_norm_sq := ar_bochner_norm_sq hO r
  have hSum_grad2 : HasSum (fun j => (α j) ^ 2 * ∫ x in O, gradNormSq (fTilde j) x)
      (∫ p in B, ∫ q in B, inner ℝ p q * ‖overlapP O p q‖ ^ 2) := by
    have hpoint_m : ∀ (x : Euc d) (m : Fin d),
        HasSum (fun j => (α j) ^ 2 * ‖fderiv ℝ (fTilde j) x (EuclideanSpace.single m 1)‖ ^ 2)
          (∫ p in B, ∫ q in B, ((p m * q m : ℝ) : ℂ) *
            (upFn d p x * star (upFn d q x) * overlapP O p q)).re := by
      intro x m
      let wxm : Euc d → ℂ := fun p => star ((Complex.I * (p m : ℂ)) * upFn d p x)
      have hwxm : Continuous wxm :=
        continuous_star.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
          (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) m))).mul
          (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_id.inner continuous_const))))))
      obtain ⟨hint_wxm, hvxm_S⟩ := hbochner_mem_S wxm hwxm
      have hpv := orthonormal_zero_parseval e hunit he_orth hvxm_S
      rw [hbochner_norm_sq wxm hwxm] at hpv
      have hrew_rhs : (∫ p in B, ∫ q in B, star (wxm p) * wxm q * overlapP O p q) =
          ∫ p in B, ∫ q in B, ((p m * q m : ℝ) : ℂ) *
            (upFn d p x * star (upFn d q x) * overlapP O p q) := by
        refine integral_congr_ae (Eventually.of_forall fun p =>
          integral_congr_ae (Eventually.of_forall fun q => ?_))
        dsimp only [wxm]
        rw [star_star]
        simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
        have hII : Complex.I * (-Complex.I) = 1 := by simp
        calc Complex.I * (p m : ℂ) * upFn d p x *
              (-Complex.I * (q m : ℂ) * (starRingEnd ℂ) (upFn d q x)) * overlapP O p q
            = (Complex.I * -Complex.I) * ((p m : ℂ) * (q m : ℂ)) *
                (upFn d p x * (starRingEnd ℂ) (upFn d q x) * overlapP O p q) := by ring
          _ = ((p m * q m : ℝ) : ℂ) * (upFn d p x * star (upFn d q x) * overlapP O p q) := by
              rw [hII, one_mul]; push_cast; rfl
      rw [hrew_rhs] at hpv
      refine hpv.congr_fun fun j => ?_
      rw [← inner_conj_symm (e j), Complex.norm_conj]
      have hcomm := (innerSL ℂ (e j)).integral_comp_comm hint_wxm
      have hinner_j : inner ℂ (∫ p in B, wxm p • upLp hO p) (e j) =
          ((α j : ℂ)) * fderiv ℝ (fTilde j) x (EuclideanSpace.single m 1) := by
        rw [← inner_conj_symm (∫ p in B, wxm p • upLp hO p) (e j)]
        have h1 : inner ℂ (e j) (∫ p in B, wxm p • upLp hO p) =
            ∫ p in B, wxm p * inner ℂ (e j) (upLp hO p) := by
          simpa only [innerSL_apply_apply, inner_smul_right] using hcomm.symm
        rw [h1]
        have hstar : star (∫ p in B, wxm p * inner ℂ (e j) (upLp hO p)) =
            ∫ p in B, star (wxm p * inner ℂ (e j) (upLp hO p)) := by
          simpa only [Complex.star_def] using (integral_conj (f := fun p =>
            wxm p * inner ℂ (e j) (upLp hO p)) (μ := μB)).symm
        rw [← Complex.star_def, hstar]
        have h2 : (∫ p in B, star (wxm p * inner ℂ (e j) (upLp hO p))) =
            ∫ p in B, (Complex.I * (p m : ℂ)) * coeff j p * upFn d p x := by
          refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          dsimp only [wxm, coeff, arCoeff]
          rw [star_mul', star_star, Complex.star_def, inner_conj_symm]; ring
        rw [h2]
        by_cases hj : α j = 0
        · simp [hj, coeff, arCoeff, he_zero j hj]
        · rw [hfTilde_deriv j hj x m, ← mul_assoc,
            mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hj), one_mul]
      rw [hinner_j, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (hα_bounds j).1]
    have hpoint_sum : ∀ x : Euc d,
        HasSum (fun j => (α j) ^ 2 * gradNormSq (fTilde j) x)
          (∫ p in B, ∫ q in B, ((inner ℝ p q : ℝ) : ℂ) *
            (upFn d p x * star (upFn d q x) * overlapP O p q)).re := by
      intro x
      have hsum_m := hasSum_sum (s := Finset.univ) fun m (_ : m ∈ Finset.univ) => hpoint_m x m
      have hInt_m : ∀ m : Fin d, Integrable (fun pq : Euc d × Euc d =>
          ((pq.1 m * pq.2 m : ℝ) : ℂ) *
            (upFn d pq.1 x * star (upFn d pq.2 x) * overlapP O pq.1 pq.2)) (μB.prod μB) := fun m => by
        have hover : Continuous (fun pq : Euc d × Euc d => overlapP O pq.1 pq.2) := by
          simp_rw [← inner_upLp_upLp hO]
          exact ((continuous_upLp hO).comp continuous_fst).inner ((continuous_upLp hO).comp continuous_snd)
        have hpm : Continuous (fun pq : Euc d × Euc d => ((pq.1 m * pq.2 m : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) m).comp continuous_fst).mul
              ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) m).comp continuous_snd))
        exact integrable_prod_ball_of_continuous
          (hpm.mul (((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const))))).mul
            (continuous_star.comp (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_snd.inner continuous_const))))))).mul hover))
      have hrhs_m : (∑ m : Fin d,
          (∫ p in B, ∫ q in B, ((p m * q m : ℝ) : ℂ) *
            (upFn d p x * star (upFn d q x) * overlapP O p q)).re) =
          (∫ p in B, ∫ q in B, ((inner ℝ p q : ℝ) : ℂ) *
            (upFn d p x * star (upFn d q x) * overlapP O p q)).re := by
        rw [← Complex.re_sum]
        congr 1
        have h1 : ∀ m : Fin d, (∫ p in B, ∫ q in B, ((p m * q m : ℝ) : ℂ) *
            (upFn d p x * star (upFn d q x) * overlapP O p q)) =
            ∫ pq, ((pq.1 m * pq.2 m : ℝ) : ℂ) *
              (upFn d pq.1 x * star (upFn d pq.2 x) * overlapP O pq.1 pq.2) ∂(μB.prod μB) :=
          fun m => (integral_prod _ (hInt_m m)).symm
        simp_rw [h1, ← integral_finsetSum _ (fun m _ => hInt_m m)]
        have hFub_ip : Integrable (fun pq : Euc d × Euc d =>
            ((inner ℝ pq.1 pq.2 : ℝ) : ℂ) *
              (upFn d pq.1 x * star (upFn d pq.2 x) * overlapP O pq.1 pq.2)) (μB.prod μB) := by
          have hover : Continuous (fun pq : Euc d × Euc d => overlapP O pq.1 pq.2) := by
            simp_rw [← inner_upLp_upLp hO]
            exact ((continuous_upLp hO).comp continuous_fst).inner ((continuous_upLp hO).comp continuous_snd)
          exact integrable_prod_ball_of_continuous
            ((Complex.continuous_ofReal.comp (continuous_fst.inner continuous_snd)).mul
              (((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
                (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const))))).mul
                (continuous_star.comp (continuous_const.mul (Complex.continuous_exp.comp
                  (continuous_const.mul (Complex.continuous_ofReal.comp
                    (continuous_snd.inner continuous_const))))))).mul hover))
        rw [← integral_prod _ hFub_ip]
        refine integral_congr_ae (Eventually.of_forall fun pq => ?_)
        dsimp only
        rw [← Finset.sum_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp [mul_comm, Complex.ofReal_sum]
      rw [hrhs_m] at hsum_m
      refine hsum_m.congr_fun fun j => ?_
      unfold gradNormSq; rw [Finset.mul_sum]
    -- Integrate over `x ∈ O` via `lintegral_tsum` and Fubini on `O × (B × B)`!
    have hlint : ∑' j : ℕ, ∫⁻ x in O, ENNReal.ofReal ((α j) ^ 2 * gradNormSq (fTilde j) x) =
        ∫⁻ x in O, ENNReal.ofReal
          (∫ p in B, ∫ q in B, ((inner ℝ p q : ℝ) : ℂ) *
            (upFn d p x * star (upFn d q x) * overlapP O p q)).re := by
      rw [← lintegral_tsum (f := fun j x => ENNReal.ofReal ((α j) ^ 2 * gradNormSq (fTilde j) x))
        (fun j => ((continuousOn_const.mul (hgrad_cont j)).aemeasurable hOm).ennreal_ofReal)]
      refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      have hp := hpoint_sum x
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun j => mul_nonneg (sq_nonneg _) (gradNormSq_nonneg _ _)) hp.summable,
        hp.tsum_eq]
    have hlhs_j : ∀ j, ∫⁻ x in O, ENNReal.ofReal ((α j) ^ 2 * gradNormSq (fTilde j) x) =
        ENNReal.ofReal ((α j) ^ 2 * ∫ x in O, gradNormSq (fTilde j) x) := fun j => by
      by_cases hj : α j = 0
      · simp [hj]
      · rw [← ofReal_integral_eq_lintegral_ofReal ((hgrad_int_O j hj).const_mul ((α j) ^ 2))
          (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _)
            (gradNormSq_nonneg _ _)), integral_const_mul]
    simp_rw [hlhs_j] at hlint
    -- Fubini on `μO.prod (μB.prod μB)` for `inner ℝ p q * upFn d p x * star (upFn d q x) * overlapP O p q`:
    have hFub3 : Integrable (Function.uncurry fun (x : Euc d) (pq : Euc d × Euc d) =>
        ((inner ℝ pq.1 pq.2 : ℝ) : ℂ) *
          (upFn d pq.1 x * star (upFn d pq.2 x) * overlapP O pq.1 pq.2))
        (μO.prod (μB.prod μB)) := by
      have hover : Continuous (fun xpq : Euc d × (Euc d × Euc d) => overlapP O xpq.2.1 xpq.2.2) := by
        simp_rw [← inner_upLp_upLp hO]
        exact ((continuous_upLp hO).comp (continuous_fst.comp continuous_snd)).inner
          ((continuous_upLp hO).comp (continuous_snd.comp continuous_snd))
      have hcont : Continuous (fun xpq : Euc d × (Euc d × Euc d) =>
          ((inner ℝ xpq.2.1 xpq.2.2 : ℝ) : ℂ) *
            (upFn d xpq.2.1 xpq.1 * star (upFn d xpq.2.2 xpq.1) * overlapP O xpq.2.1 xpq.2.2)) :=
        (Complex.continuous_ofReal.comp ((continuous_fst.comp continuous_snd).inner
          (continuous_snd.comp continuous_snd))).mul
          (((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp ((continuous_fst.comp continuous_snd).inner continuous_fst))))).mul
            (continuous_star.comp (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                ((continuous_snd.comp continuous_snd).inner continuous_fst))))))).mul hover)
      refine (integrable_const ((max r 0) ^ 2 *
          ((2 * Real.pi) ^ (-(d : ℝ)) * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O)))).mono'
        hcont.aestronglyMeasurable ?_
      have hmem_prod : ∀ᵐ xpq ∂(μO.prod (μB.prod μB)), xpq.2.1 ∈ B ∧ xpq.2.2 ∈ B := by
        have h1 : ∀ᵐ pq ∂(μB.prod μB), pq.1 ∈ B :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hBm)
        have h2 : ∀ᵐ pq ∂(μB.prod μB), pq.2 ∈ B :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hBm)
        exact Measure.quasiMeasurePreserving_snd.ae (h1.and h2)
      filter_upwards [hmem_prod] with xpq ⟨hp, hq⟩
      dsimp only [Function.uncurry]
      have hp_le : ‖xpq.2.1‖ ≤ max r 0 := le_trans (le_of_lt (by simpa [B, dist_zero_right] using hp)) (le_max_left _ _)
      have hq_le : ‖xpq.2.2‖ ≤ max r 0 := le_trans (le_of_lt (by simpa [B, dist_zero_right] using hq)) (le_max_left _ _)
      have hip : ‖((inner ℝ xpq.2.1 xpq.2.2 : ℝ) : ℂ)‖ ≤ (max r 0) ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hp_le hq_le (norm_nonneg _) (le_max_right _ _))
      rw [norm_mul, norm_mul, norm_mul, norm_star, norm_upFn, norm_upFn]
      have hpow : (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) =
          (2 * Real.pi) ^ (-(d : ℝ)) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      have hover_le : ‖overlapP O xpq.2.1 xpq.2.2‖ ≤ (2 * Real.pi) ^ (-(d : ℝ)) * vol O := by
        rw [← inner_upLp_upLp hO]
        calc ‖inner ℂ (upLp hO xpq.2.1) (upLp hO xpq.2.2)‖
            ≤ ‖upLp hO xpq.2.1‖ * ‖upLp hO xpq.2.2‖ := norm_inner_le_norm _ _
          _ = (2 * Real.pi) ^ (-(d : ℝ)) * vol O := by
              have hn : ∀ p', ‖upLp hO p'‖ = Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * vol O) := fun p' => by
                rw [← Real.sqrt_sq (norm_nonneg _), norm_upLp_sq, overlapP_diag_re hO]
              rw [hn, hn, Real.mul_self_sqrt (by positivity)]
      rw [hpow]
      exact mul_le_mul hip (mul_le_mul_of_nonneg_left hover_le (by positivity)) (by positivity) (sq_nonneg _)
    have hInt_cpx_x : IntegrableOn (fun x =>
        ∫ p in B, ∫ q in B, ((inner ℝ p q : ℝ) : ℂ) *
          (upFn d p x * star (upFn d q x) * overlapP O p q)) O volume := by
      refine hFub3.integral_prod_left.congr (Eventually.of_forall fun x => ?_)
      have hFub_x : Integrable (fun pq : Euc d × Euc d =>
          ((inner ℝ pq.1 pq.2 : ℝ) : ℂ) *
            (upFn d pq.1 x * star (upFn d pq.2 x) * overlapP O pq.1 pq.2)) (μB.prod μB) := by
        have hover : Continuous (fun pq : Euc d × Euc d => overlapP O pq.1 pq.2) := by
          simp_rw [← inner_upLp_upLp hO]
          exact ((continuous_upLp hO).comp continuous_fst).inner ((continuous_upLp hO).comp continuous_snd)
        exact integrable_prod_ball_of_continuous
          ((Complex.continuous_ofReal.comp (continuous_fst.inner continuous_snd)).mul
            (((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const))))).mul
              (continuous_star.comp (continuous_const.mul (Complex.continuous_exp.comp
                (continuous_const.mul (Complex.continuous_ofReal.comp
                  (continuous_snd.inner continuous_const))))))).mul hover))
      exact integral_prod _ hFub_x
    have hInt_rhs_x : IntegrableOn (fun x =>
        (∫ p in B, ∫ q in B, ((inner ℝ p q : ℝ) : ℂ) *
          (upFn d p x * star (upFn d q x) * overlapP O p q)).re) O volume :=
      Complex.reCLM.integrable_comp hInt_cpx_x
    have hrhs_eval : (∫ x in O, (∫ p in B, ∫ q in B, ((inner ℝ p q : ℝ) : ℂ) *
          (upFn d p x * star (upFn d q x) * overlapP O p q)).re) =
        ∫ p in B, ∫ q in B, inner ℝ p q * ‖overlapP O p q‖ ^ 2 := by
      have hswap := integral_integral_swap hFub3
      have hL_eq : (∫ x in O, ∫ pq, ((inner ℝ pq.1 pq.2 : ℝ) : ℂ) *
          (upFn d pq.1 x * star (upFn d pq.2 x) * overlapP O pq.1 pq.2) ∂(μB.prod μB)) =
          ∫ x in O, ∫ p in B, ∫ q in B, ((inner ℝ p q : ℝ) : ℂ) *
            (upFn d p x * star (upFn d q x) * overlapP O p q) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have hFub_x : Integrable (fun pq : Euc d × Euc d =>
            ((inner ℝ pq.1 pq.2 : ℝ) : ℂ) *
              (upFn d pq.1 x * star (upFn d pq.2 x) * overlapP O pq.1 pq.2)) (μB.prod μB) := by
          have hover : Continuous (fun pq : Euc d × Euc d => overlapP O pq.1 pq.2) := by
            simp_rw [← inner_upLp_upLp hO]
            exact ((continuous_upLp hO).comp continuous_fst).inner ((continuous_upLp hO).comp continuous_snd)
          exact integrable_prod_ball_of_continuous
            ((Complex.continuous_ofReal.comp (continuous_fst.inner continuous_snd)).mul
              (((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
                (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const))))).mul
                (continuous_star.comp (continuous_const.mul (Complex.continuous_exp.comp
                  (continuous_const.mul (Complex.continuous_ofReal.comp
                    (continuous_snd.inner continuous_const))))))).mul hover))
        exact integral_prod _ hFub_x
      have hR_eq : (∫ pq, (∫ x in O, ((inner ℝ pq.1 pq.2 : ℝ) : ℂ) *
          (upFn d pq.1 x * star (upFn d pq.2 x) * overlapP O pq.1 pq.2)) ∂(μB.prod μB)) =
          ∫ pq, ((inner ℝ pq.1 pq.2 * ‖overlapP O pq.1 pq.2‖ ^ 2 : ℝ) : ℂ) ∂(μB.prod μB) := by
        refine integral_congr_ae (Eventually.of_forall fun pq => ?_)
        dsimp only
        rw [integral_const_mul, integral_mul_const]
        have hinner_qp : (∫ x in O, upFn d pq.1 x * star (upFn d pq.2 x)) = overlapP O pq.2 pq.1 := by
          rw [← inner_upLp_upLp hO pq.2 pq.1, inner_upLp_eq]
          refine integral_congr_ae ((upFn_memLp hO pq.1).coeFn_toLp.mono fun x hx => ?_)
          dsimp only [upLp]; rw [hx, mul_comm]
        rw [hinner_qp, ← inner_upLp_upLp hO pq.2 pq.1, ← inner_conj_symm (upLp hO pq.2) (upLp hO pq.1),
          inner_upLp_upLp hO pq.1 pq.2, mul_comm ((starRingEnd ℂ) (overlapP O pq.1 pq.2)),
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      have hInt_real_pq : Integrable (fun pq : Euc d × Euc d =>
          inner ℝ pq.1 pq.2 * ‖overlapP O pq.1 pq.2‖ ^ 2) (μB.prod μB) := by
        have hover : Continuous (fun pq : Euc d × Euc d =>
            inner ℝ pq.1 pq.2 * ‖overlapP O pq.1 pq.2‖ ^ 2) := by
          simp_rw [← inner_upLp_upLp hO]
          exact (continuous_fst.inner continuous_snd).mul
            ((((continuous_upLp hO).comp continuous_fst).inner
              ((continuous_upLp hO).comp continuous_snd)).norm.pow 2)
        exact integrable_prod_ball_of_continuous hover
      have hre_eq := congrArg Complex.re (hL_eq.symm.trans (hswap.trans hR_eq))
      have hre_comm : (∫ x in O, (∫ p in B, ∫ q in B, ((inner ℝ p q : ℝ) : ℂ) *
            (upFn d p x * star (upFn d q x) * overlapP O p q)).re) =
          (∫ x in O, ∫ p in B, ∫ q in B, ((inner ℝ p q : ℝ) : ℂ) *
            (upFn d p x * star (upFn d q x) * overlapP O p q)).re :=
        Complex.reCLM.integral_comp_comm hInt_cpx_x
      rw [← hre_comm] at hre_eq
      rw [show (∫ pq, ((inner ℝ pq.1 pq.2 * ‖overlapP O pq.1 pq.2‖ ^ 2 : ℝ) : ℂ) ∂(μB.prod μB)) =
          ((∫ pq, inner ℝ pq.1 pq.2 * ‖overlapP O pq.1 pq.2‖ ^ 2 ∂(μB.prod μB) : ℝ) : ℂ) from
        Complex.ofRealCLM.integral_comp_comm hInt_real_pq] at hre_eq
      rw [Complex.ofReal_re, integral_prod _ hInt_real_pq] at hre_eq
      exact hre_eq
    have hnn_re : ∀ x, 0 ≤ (∫ p in B, ∫ q in B, ((inner ℝ p q : ℝ) : ℂ) *
        (upFn d p x * star (upFn d q x) * overlapP O p q)).re :=
      fun x => (hpoint_sum x).nonneg fun _ => mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hrhs_nn : 0 ≤ ∫ p in B, ∫ q in B, inner ℝ p q * ‖overlapP O p q‖ ^ 2 := by
      rw [← hrhs_eval]; exact integral_nonneg hnn_re
    rw [← ofReal_integral_eq_lintegral_ofReal hInt_rhs_x (Eventually.of_forall hnn_re), hrhs_eval] at hlint
    have hnn : ∀ j, 0 ≤ (α j) ^ 2 * ∫ x in O, gradNormSq (fTilde j) x := fun j =>
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsum_ble : Summable (fun j => (α j) ^ 2 * ∫ x in O, gradNormSq (fTilde j) x) :=
      hSum_grad1.summable.of_nonneg_of_le hnn fun j => by
        have hle : (α j) ^ 2 ≤ α j := by nlinarith [hα_bounds j]
        exact mul_le_mul_of_nonneg_right hle (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum_ble] at hlint
    have htsum_eq := (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn) hrhs_nn).mp hlint
    exact htsum_eq ▸ hsum_ble.hasSum
  exact hSum_grad2

/-- **Quadratic trial-operator variational bound (`c₁ A_r + c₂ A_r²`)** proved directly in Lean
from the spectral decomposition of `A_r = ∫_{‖p‖<r} |u_p⟩⟨u_p| dp`, Plancherel (`0 ≤ A_r ≤ 1`),
exact momentum-integral evaluations of `Tr((Λ - H) A_r)` and `Tr((Λ - H) A_r²)`, and the
classical Berezin–Lieb variational principle (`N.berezin_lieb_var`). -/
theorem neumann_variational_poly_of_spectral {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    (N : NeumannRieszData d O)
    (Λ r c₁ c₂ : ℝ) (hΛ : 0 < Λ) (_hr : 0 < r)
    (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ c₁ * t + c₂ * t ^ 2 ∧ c₁ * t + c₂ * t ^ 2 ≤ 1) :
    ENNReal.ofReal
      (c₁ * (∫ p in Metric.ball (0 : Euc d) r, (Λ - ‖p‖ ^ 2) * (overlapP O p p).re) +
       c₂ * (∫ p in Metric.ball (0 : Euc d) r, ∫ q in Metric.ball (0 : Euc d) r,
         (Λ - inner ℝ p q) * ‖overlapP O p q‖ ^ 2)) ≤ N.rieszTrace 1 Λ := by
  let B := Metric.ball (0 : Euc d) r
  let μB := volume.restrict B
  have : IsFiniteMeasure μB := ⟨by simpa [μB, B] using measure_ball_lt_top⟩
  obtain ⟨e, α, hα_bounds, -, hα_summable, he_eig, he_zero, he_norm, he_orth, he_Q, hup_mem⟩ :=
    exists_spectral_opAr hO r
  let fTilde := arFTilde hO r e α
  obtain ⟨_, hfTilde_memLp, hfTilde_ortho, hfTilde_C1, _⟩ :=
    arFTilde_props hO r e α he_eig he_norm he_orth
  have hSum_alpha := ar_hasSum_alpha hO r e α hα_bounds hα_summable he_zero he_norm he_orth he_Q hup_mem
  obtain ⟨hgrad_int_O, _, hInt_p2_rhs, hSum_grad1⟩ :=
    ar_hasSum_grad1 hO r e α hα_bounds he_eig he_zero he_norm he_orth hup_mem
  have hSum_alpha2 := ar_hasSum_alpha2 hO r e α hα_bounds hα_summable he_eig he_zero he_norm he_orth hup_mem
  have hSum_grad2 := ar_hasSum_grad2 hO r e α hα_bounds he_eig he_zero he_norm he_orth hup_mem
  -- Assemble `β j = c₁ * α j + c₂ * (α j)^2` and apply `N.berezin_lieb_var`!
  let β : ℕ → ℝ := fun j => c₁ * α j + c₂ * (α j) ^ 2
  have hβ_bounds : ∀ j, 0 ≤ β j ∧ β j ≤ 1 := fun j => hpoly (α j) (hα_bounds j).1 (hα_bounds j).2
  have hβ_ne : ∀ j, β j ≠ 0 → α j ≠ 0 := fun j hβj hαj => hβj (by simp [β, hαj])
  have hβ_sum : Summable β :=
    (hSum_alpha.summable.mul_left c₁).add (hSum_alpha2.summable.mul_left c₂)
  have hβ_grad_sum : Summable (fun j => β j * ∫ x in O, gradNormSq (fTilde j) x) := by
    have h1 := (hSum_grad1.summable.mul_left c₁).add (hSum_grad2.summable.mul_left c₂)
    exact h1.congr fun j => by dsimp only [β]; ring
  have hvar := N.berezin_lieb_var Λ hΛ fTilde β hβ_bounds hβ_sum
    (fun j h => hfTilde_memLp j (hβ_ne j h))
    (fun j k hj hk => hfTilde_ortho j k (hβ_ne j hj) (hβ_ne k hk))
    (fun j h => hfTilde_C1 j (hβ_ne j h))
    (fun j h => hgrad_int_O j (hβ_ne j h))
    hβ_grad_sum
  -- Show the `tsum` equals the linear combination of the two momentum integrals!
  have hInt1_split :
      (∫ p in B, (Λ - ‖p‖ ^ 2) * (overlapP O p p).re) =
        Λ * (∫ p in B, (overlapP O p p).re) - ∫ p in B, ‖p‖ ^ 2 * (overlapP O p p).re := by
    have hInt_p0 : IntegrableOn (fun p => (overlapP O p p).re) B volume := by
      simp_rw [overlapP_diag_re hO]; exact integrableOn_const measure_ball_lt_top.ne
    have hrew : (fun p : Euc d => (Λ - ‖p‖ ^ 2) * (overlapP O p p).re) =
        fun p => Λ * (overlapP O p p).re - ‖p‖ ^ 2 * (overlapP O p p).re := by ext p; ring
    rw [hrew, integral_sub (hInt_p0.const_mul Λ) hInt_p2_rhs, integral_const_mul]
  have hInt2_split :
      (∫ p in B, ∫ q in B, (Λ - inner ℝ p q) * ‖overlapP O p q‖ ^ 2) =
        Λ * (∫ p in B, ∫ q in B, ‖overlapP O p q‖ ^ 2) -
          ∫ p in B, ∫ q in B, inner ℝ p q * ‖overlapP O p q‖ ^ 2 := by
    have hInt_A : Integrable (fun pq : Euc d × Euc d => ‖overlapP O pq.1 pq.2‖ ^ 2) (μB.prod μB) := by
      have hover : Continuous (fun pq : Euc d × Euc d => ‖overlapP O pq.1 pq.2‖ ^ 2) := by
        simp_rw [← inner_upLp_upLp hO]
        exact (((continuous_upLp hO).comp continuous_fst).inner
          ((continuous_upLp hO).comp continuous_snd)).norm.pow 2
      exact integrable_prod_ball_of_continuous hover
    have hInt_B : Integrable (fun pq : Euc d × Euc d =>
        inner ℝ pq.1 pq.2 * ‖overlapP O pq.1 pq.2‖ ^ 2) (μB.prod μB) := by
      have hover : Continuous (fun pq : Euc d × Euc d =>
          inner ℝ pq.1 pq.2 * ‖overlapP O pq.1 pq.2‖ ^ 2) := by
        simp_rw [← inner_upLp_upLp hO]
        exact (continuous_fst.inner continuous_snd).mul
          ((((continuous_upLp hO).comp continuous_fst).inner
            ((continuous_upLp hO).comp continuous_snd)).norm.pow 2)
      exact integrable_prod_ball_of_continuous hover
    have hrew : (fun pq : Euc d × Euc d => (Λ - inner ℝ pq.1 pq.2) * ‖overlapP O pq.1 pq.2‖ ^ 2) =
        fun pq => Λ * ‖overlapP O pq.1 pq.2‖ ^ 2 - inner ℝ pq.1 pq.2 * ‖overlapP O pq.1 pq.2‖ ^ 2 := by
      ext pq; ring
    have hInt_sub : Integrable (fun pq : Euc d × Euc d =>
        (Λ - inner ℝ pq.1 pq.2) * ‖overlapP O pq.1 pq.2‖ ^ 2) (μB.prod μB) := by
      rw [hrew]; exact (hInt_A.const_mul Λ).sub hInt_B
    rw [← integral_prod _ hInt_sub, hrew, integral_sub (hInt_A.const_mul Λ) hInt_B,
      integral_const_mul, integral_prod _ hInt_A, integral_prod _ hInt_B]
  have hSum1 : HasSum (fun j => α j * (Λ - ∫ x in O, gradNormSq (fTilde j) x))
      (∫ p in B, (Λ - ‖p‖ ^ 2) * (overlapP O p p).re) := by
    rw [hInt1_split]
    exact ((hSum_alpha.mul_left Λ).sub hSum_grad1).congr_fun fun j => by ring
  have hSum2 : HasSum (fun j => (α j) ^ 2 * (Λ - ∫ x in O, gradNormSq (fTilde j) x))
      (∫ p in B, ∫ q in B, (Λ - inner ℝ p q) * ‖overlapP O p q‖ ^ 2) := by
    rw [hInt2_split]
    exact ((hSum_alpha2.mul_left Λ).sub hSum_grad2).congr_fun fun j => by ring
  have hSum_comb : HasSum (fun j => β j * (Λ - ∫ x in O, gradNormSq (fTilde j) x))
      (c₁ * (∫ p in B, (Λ - ‖p‖ ^ 2) * (overlapP O p p).re) +
       c₂ * (∫ p in B, ∫ q in B, (Λ - inner ℝ p q) * ‖overlapP O p q‖ ^ 2)) :=
    ((hSum1.mul_left c₁).add (hSum2.mul_left c₂)).congr_fun fun j => by dsimp only [β]; ring
  rwa [hSum_comb.tsum_eq] at hvar

end PolyaSums

end
