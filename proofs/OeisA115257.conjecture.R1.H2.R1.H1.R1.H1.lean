import OMAReductions.R_OeisA115257_conjecture_R1_H2_R1_H1_R1
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H2.R1.H1.R1
-- Credit: @aghilliotti; integer-factor and root-bound preparation copied with attribution from @neurofoo #267462 and @Progren #43275
-- Source: https://oeis.org/A115257
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/28270

namespace CatalanQuadraticPrep

open Polynomial OeisA115257
open OMA.R_OeisA115257_conjecture_R1

/-!
# Even-degree factors of the Catalan-weighted truncation

For degree 2k take D = k·16^(2k). Once n ≥ 2 D (20k+18), the
Abel estimates give 16(1−1/D) < ‖w‖ < 16 at every reciprocal root.
The product of 2k such roots has norm strictly between 16^(2k)−2
and 16^(2k). The integer factor of the original polynomial reduces
to a unit modulo two, so this norm must be an even integer.

The theorem divisor_index establishes this cutoff without hypotheses
on other proof steps. H1 is the quadratic range ending at 19455.
H2 is a finite range of indices at each higher even factor degree.
-/

-- Credit: @Progren
-- The following coefficient, root, growth, and factorization lemmas come from #43275.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/OeisA115257.conjecture.R1.H2.R1.H2.R1.lean#L38-L39
private lemma cQ_pos (k : ℕ) : 0 < (Nat.centralBinom k) ^ 2 / (k + 1) := by
  simpa using A115257Power.aN_pos true k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/OeisA115257.conjecture.R1.H2.R1.H2.R1.lean#L44-L54
private lemma cQ_cast_rat (k : ℕ) :
    (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℚ) =
      (Nat.centralBinom k : ℚ) ^ 2 / ((k : ℚ) + 1) := by
  simpa using A115257Power.aN_cast true k

private lemma cQ_cast_real (k : ℕ) :
    (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) =
      (Nat.centralBinom k : ℝ) ^ 2 / ((k : ℝ) + 1) := by
  have hq := cQ_cast_rat k
  have hr := congrArg (Rat.cast (K := ℝ)) hq
  simpa using hr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/OeisA115257.conjecture.R1.H2.R1.H2.R1.lean#L1164-L1286
private lemma tQ_succ (k : ℕ) :
    (((Nat.centralBinom (k + 1)) ^ 2 / (k + 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (k + 1) =
      (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
        ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k) := by
  have h : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have h' : (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) / ((k : ℝ) + 1) :=
    (eq_div_iff hk).2 (by linarith only [h])
  rw [cQ_cast_real (k + 1), cQ_cast_real k, h', pow_succ]
  push_cast
  field_simp
  ring

private lemma tQ_le_inv_two_sq {k : ℕ} (hk : 1 ≤ k) :
    (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k ≤ 1 / (2 * ((k : ℝ) + 1) ^ 2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : (Nat.centralBinom 1) ^ 2 / (1 + 1) = 2 := by decide
    rw [h1]; norm_num
  | succ k hk ih =>
    rw [tQ_succ]
    have hpos : 0 ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by positivity
    calc
      (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
          ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k)
        ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
            (1 / (2 * ((k : ℝ) + 1) ^ 2)) := mul_le_mul_of_nonneg_left ih hpos
      _ ≤ 1 / (2 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          have hk0 : (0 : ℝ) ≤ k := by positivity
          nlinarith [sq_nonneg ((k : ℝ) + 1), pow_nonneg hk0 3]

private lemma tQ_ge_inv_four_mul {k : ℕ} (hk : 1 ≤ k) :
    1 / (4 * (k : ℝ) * ((k : ℝ) + 1)) ≤
      (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : (Nat.centralBinom 1) ^ 2 / (1 + 1) = 2 := by decide
    rw [h1]; norm_num
  | succ k hk ih =>
    rw [tQ_succ]
    have hpos : 0 ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by positivity
    calc
      1 / (4 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))
        ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
            (1 / (4 * (k : ℝ) * ((k : ℝ) + 1))) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          nlinarith [sq_nonneg ((k : ℝ) + 1), pow_nonneg (show (0 : ℝ) ≤ k by linarith) 3]
      _ ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
            ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left ih hpos

private lemma tQ_sub_pos (k : ℕ) :
    0 < (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k -
        (((Nat.centralBinom (k + 1)) ^ 2 / (k + 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (k + 1) := by
  rw [tQ_succ]
  have hlt : (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) < 1 := by
    rw [div_lt_one (by positivity)]
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith
  have htk : 0 < (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k := by
    have : (0 : ℝ) < ((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) := by exact_mod_cast cQ_pos k
    positivity
  have := mul_lt_mul_of_pos_right hlt htk
  linarith

private lemma tQ_diff_le_inv_cube {k : ℕ} (hk : 2 ≤ k) :
    (((Nat.centralBinom (k - 1)) ^ 2 / (k - 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (k - 1) -
      (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k ≤ 1 / (k : ℝ) ^ 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsub : 2 + m - 1 = m + 1 := by omega
  have hadd : 2 + m = (m + 1) + 1 := by omega
  rw [hsub, hadd]
  let tm : ℝ := (((Nat.centralBinom (m + 1)) ^ 2 / (m + 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (m + 1)
  have htk : tm ≤ 1 / (2 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2) := tQ_le_inv_two_sq (by omega)
  have hfact : tm -
      (((Nat.centralBinom (m + 1 + 1)) ^ 2 / (m + 1 + 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (m + 1 + 1) =
      (8 * ((m + 1 : ℕ) : ℝ) + 7) /
        (4 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)) * tm := by
    dsimp [tm]
    rw [tQ_succ (m + 1)]
    field_simp
    ring
  change tm - _ ≤ _
  rw [hfact]
  have hpos : 0 ≤ (8 * ((m + 1 : ℕ) : ℝ) + 7) /
      (4 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)) := by positivity
  calc
    (8 * ((m + 1 : ℕ) : ℝ) + 7) /
        (4 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)) * tm
      ≤ (8 * ((m + 1 : ℕ) : ℝ) + 7) /
          (4 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)) *
          (1 / (2 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2)) := mul_le_mul_of_nonneg_left htk hpos
    _ ≤ 1 / (((m + 1 + 1 : ℕ) : ℝ)) ^ 3 := by
        push_cast
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have hm0 : (0 : ℝ) ≤ m := by positivity
        nlinarith [sq_nonneg ((m : ℝ) + 2), pow_nonneg hm0 3]

private lemma polyQ_eval_complex (n : ℕ) (z : ℂ) :
    ((polyQ n).map (algebraMap ℚ ℂ)).eval z =
      ∑ k ∈ Finset.range (n + 1),
        (((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k : ℝ) : ℂ) * (16 * z) ^ k := by
  rw [polyQ, Polynomial.map_sum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    eq_ratCast]
  have h1 : (((Nat.centralBinom k : ℚ) ^ 2 / ((k : ℚ) + 1) : ℚ) : ℂ) =
      (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℂ) := by
    rw [← cQ_cast_rat k]
    norm_cast
  rw [h1]
  push_cast
  rw [mul_pow]
  field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/OeisA115257.conjecture.R1.H2.R1.H2.R1.lean#L1288-L1347 (via LTS Wiki)
private lemma polyQ_root_norm_gt (n : ℕ) {z : ℂ}
    (hz : ((polyQ n).map (algebraMap ℚ ℂ)).eval z = 0) :
    1 / 16 < ‖z‖ := by
  let tQ (k : ℕ) : ℝ := (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k
  have ht0 : tQ 0 = 1 := by dsimp [tQ]; norm_num [Nat.centralBinom]
  have ht_pos : ∀ k, 0 < tQ k := fun k => by
    dsimp [tQ]
    have : (0 : ℝ) < ((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) := by exact_mod_cast cQ_pos k
    positivity
  have hsum_lt : ∑ k ∈ Finset.Icc 1 n, tQ k < 1 / 2 := by
    have htele : ∀ j : ℕ, ∑ k ∈ Finset.Icc 1 j, (1 / (2 * (k : ℝ) * ((k : ℝ) + 1))) =
        1 / 2 - 1 / (2 * ((j : ℝ) + 1)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
          ext x; simp [Finset.mem_Icc]; omega]
        rw [Finset.sum_insert (by simp), ih]
        push_cast; field_simp; ring
    calc
      ∑ k ∈ Finset.Icc 1 n, tQ k
        ≤ ∑ k ∈ Finset.Icc 1 n, (1 / (2 * (k : ℝ) * ((k : ℝ) + 1))) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          calc
            tQ k ≤ 1 / (2 * ((k : ℝ) + 1) ^ 2) := tQ_le_inv_two_sq hk1
            _ ≤ 1 / (2 * (k : ℝ) * ((k : ℝ) + 1)) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hk0 : (0 : ℝ) ≤ k := by positivity
                nlinarith
      _ = 1 / 2 - 1 / (2 * ((n : ℝ) + 1)) := htele n
      _ < 1 / 2 := by
        have hpos : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
        linarith
  by_contra! hle
  have hw : ‖16 * z‖ ≤ 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
  rw [polyQ_eval_complex, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)] at hz
  change (tQ 0 : ℂ) * (16 * z) ^ 0 + ∑ k ∈ Finset.Ico 1 (n + 1), (tQ k : ℂ) * (16 * z) ^ k = 0 at hz
  rw [ht0] at hz
  have hsum_eq : ∑ k ∈ Finset.Ico 1 (n + 1), (tQ k : ℂ) * (16 * z) ^ k = -1 := by
    simp only [Complex.ofReal_one, pow_zero, mul_one] at hz
    linear_combination hz
  have hnorm1 : 1 = ‖∑ k ∈ Finset.Ico 1 (n + 1), (tQ k : ℂ) * (16 * z) ^ k‖ := by
    rw [hsum_eq, norm_neg, norm_one]
  have hico : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hico] at hnorm1
  have hle_sum : ‖∑ k ∈ Finset.Icc 1 n, (tQ k : ℂ) * (16 * z) ^ k‖ ≤ ∑ k ∈ Finset.Icc 1 n, tQ k := by
    calc
      ‖∑ k ∈ Finset.Icc 1 n, (tQ k : ℂ) * (16 * z) ^ k‖
        ≤ ∑ k ∈ Finset.Icc 1 n, ‖(tQ k : ℂ) * (16 * z) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 n, tQ k := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht_pos k).le, norm_pow]
        have hpow : ‖16 * z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
        nlinarith [ht_pos k]
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/OeisA115257.conjecture.R1.H2.R1.H2.R1.lean#L1349-L1521 (via LTS Wiki)
private lemma abel_root_norm_lt {D n : ℕ} (hD : 0 < D) (hn : 4 ≤ n)
    (h1 : 64 * D * n < (n + 1) ^ 2)
    (h2 : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ (1 + 1 / (D : ℝ)) ^ (n + 1 - n / 2))
    {z : ℂ} (hz : ((polyQ n).map (algebraMap ℚ ℂ)).eval z = 0) :
    ‖16 * z‖ < 1 + 1 / (D : ℝ) := by
  let tQ (k : ℕ) : ℝ := (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k
  have ht0 : tQ 0 = 1 := by dsimp [tQ]; norm_num [Nat.centralBinom]
  have ht_pos : ∀ k, 0 < tQ k := fun k => by
    dsimp [tQ]
    have : (0 : ℝ) < ((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) := by exact_mod_cast cQ_pos k
    positivity
  have habel_id : ∀ j : ℕ, ∀ w : ℂ,
      (1 - w) * (∑ k ∈ Finset.range (j + 1), (tQ k : ℂ) * w ^ k) =
        1 - (∑ k ∈ Finset.Icc 1 j, (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k)) -
          (tQ j : ℂ) * w ^ (j + 1) := by
    intro j w
    induction j with
    | zero => simp [ht0]
    | succ j ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
        ext x; simp [Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel, Complex.ofReal_sub]
      ring
  by_contra! hge
  set w : ℂ := 16 * z
  set s : ℝ := ‖w‖
  have hs_ge : 1 + 1 / (D : ℝ) ≤ s := hge
  have hs1 : 1 < s := by
    have : (0 : ℝ) < 1 / (D : ℝ) := by positivity
    linarith
  have hs0 : 0 < s := by linarith
  have habel := habel_id n w
  have heval : ∑ k ∈ Finset.range (n + 1), (tQ k : ℂ) * w ^ k = 0 := by
    simpa [tQ, w] using (polyQ_eval_complex n z).symm.trans hz
  rw [heval, mul_zero] at habel
  have htn_eq : (tQ n : ℂ) * w ^ (n + 1) =
      1 - ∑ k ∈ Finset.Icc 1 n, (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k) :=
    (sub_eq_zero.mp habel.symm).symm
  have htn_le : tQ n * s ^ (n + 1) ≤ 1 + ∑ k ∈ Finset.Icc 1 n, (tQ (k - 1) - tQ k) * s ^ k := by
    have hnorm := congrArg norm htn_eq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht_pos n).le, norm_pow] at hnorm
    rw [hnorm]
    calc
      ‖(1 : ℂ) - ∑ k ∈ Finset.Icc 1 n, (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k)‖
        ≤ ‖(1 : ℂ)‖ + ‖∑ k ∈ Finset.Icc 1 n, (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k)‖ :=
          norm_sub_le _ _
      _ ≤ 1 + ∑ k ∈ Finset.Icc 1 n, ‖(((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k)‖ := by
          rw [norm_one]
          linarith [norm_sum_le (Finset.Icc 1 n) (fun k => (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k))]
      _ = 1 + ∑ k ∈ Finset.Icc 1 n, (tQ (k - 1) - tQ k) * s ^ k := by
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hpos : 0 ≤ tQ (k - 1) - tQ k := by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            exact (tQ_sub_pos j).le
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, norm_pow]
  set m : ℕ := n / 2
  have hmn : m ≤ n := by omega
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n := by
    ext x; simp [Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) n) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj] at htn_le
  have hpart1 : ∑ k ∈ Finset.Icc 1 m, (tQ (k - 1) - tQ k) * s ^ k < s ^ m := by
    have htele : ∀ j : ℕ, ∑ k ∈ Finset.Icc 1 j, (tQ (k - 1) - tQ k) = 1 - tQ j := by
      intro j
      induction j with
      | zero => simp [ht0]
      | succ j ih =>
        rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
          ext x; simp [Finset.mem_Icc]; omega]
        rw [Finset.sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]; ring
    calc
      ∑ k ∈ Finset.Icc 1 m, (tQ (k - 1) - tQ k) * s ^ k
        ≤ ∑ k ∈ Finset.Icc 1 m, (tQ (k - 1) - tQ k) * s ^ m := by
          apply Finset.sum_le_sum
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
          have hpos : 0 ≤ tQ (k - 1) - tQ k := by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            exact (tQ_sub_pos j).le
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1.le hkm) hpos
      _ = (1 - tQ m) * s ^ m := by rw [← Finset.sum_mul, htele m]
      _ < 1 * s ^ m := mul_lt_mul_of_pos_right (by linarith [ht_pos m]) (pow_pos hs0 m)
      _ = s ^ m := one_mul _
  have hgeom_all : ∀ j : ℕ, m ≤ j →
      (s - 1) * ∑ k ∈ Finset.Icc (m + 1) j, s ^ k = s ^ (j + 1) - s ^ (m + 1) := by
    intro j hmj
    induction j, hmj using Nat.le_induction with
    | base =>
      have : Finset.Icc (m + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty, mul_zero, sub_self]
    | succ k hmk ih =>
      rw [show Finset.Icc (m + 1) (k + 1) = insert (k + 1) (Finset.Icc (m + 1) k) by
        ext x; simp [Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp), mul_add, ih]
      ring
  have hgeom := hgeom_all n hmn
  have hpart2 : ∑ k ∈ Finset.Icc (m + 1) n, (tQ (k - 1) - tQ k) * s ^ k <
      ((D : ℝ) / ((m : ℝ) + 1) ^ 3) * s ^ (n + 1) := by
    have hsum_le : ∑ k ∈ Finset.Icc (m + 1) n, (tQ (k - 1) - tQ k) * s ^ k ≤
        (1 / ((m : ℝ) + 1) ^ 3) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have hkm : m + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : 2 ≤ k := by omega
      have hdiff : tQ (k - 1) - tQ k ≤ 1 / (k : ℝ) ^ 3 := tQ_diff_le_inv_cube hk2
      have hinv : 1 / (k : ℝ) ^ 3 ≤ 1 / ((m : ℝ) + 1) ^ 3 := by
        apply one_div_le_one_div_of_le (by positivity)
        have hmkR : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkm
        gcongr
      exact mul_le_mul_of_nonneg_right (hdiff.trans hinv) (pow_nonneg hs0.le k)
    have hsum_lt : ∑ k ∈ Finset.Icc (m + 1) n, s ^ k < (D : ℝ) * s ^ (n + 1) := by
      have hsm : 0 < s ^ (m + 1) := pow_pos hs0 (m + 1)
      have hs1_ge : 1 / (D : ℝ) ≤ s - 1 := by linarith
      have hmul : (1 / (D : ℝ)) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k ≤
          (s - 1) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k :=
        mul_le_mul_of_nonneg_right hs1_ge (Finset.sum_nonneg fun _ _ => pow_nonneg hs0.le _)
      rw [hgeom] at hmul
      have hlt' : (1 / (D : ℝ)) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k < s ^ (n + 1) := by linarith
      have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
      rwa [one_div, inv_mul_lt_iff₀ hDpos] at hlt'
    calc
      ∑ k ∈ Finset.Icc (m + 1) n, (tQ (k - 1) - tQ k) * s ^ k
        ≤ (1 / ((m : ℝ) + 1) ^ 3) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k := hsum_le
      _ < (1 / ((m : ℝ) + 1) ^ 3) * ((D : ℝ) * s ^ (n + 1)) :=
          mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = ((D : ℝ) / ((m : ℝ) + 1) ^ 3) * s ^ (n + 1) := by ring
  have htn_lb : 1 / (4 * (n : ℝ) * ((n : ℝ) + 1)) ≤ tQ n := tQ_ge_inv_four_mul (by omega)
  have h1_le_sm : (1 : ℝ) ≤ s ^ m := one_le_pow₀ hs1.le
  have hpow_ge : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ s ^ (n + 1 - m) :=
    h2.trans (pow_le_pow_left₀ (by positivity) hs_ge _)
  have hpart1_total : 1 + s ^ m ≤ (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) := by
    have hsplit_pow : s ^ (n + 1) = s ^ m * s ^ (n + 1 - m) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hsplit_pow]
    have h2' : 2 ≤ (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1 - m) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    have hmul : 2 * s ^ m ≤ (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * (s ^ m * s ^ (n + 1 - m)) := by
      rw [← mul_assoc, mul_comm (1 / _), mul_assoc]
      nlinarith [pow_pos hs0 m]
    linarith
  have hpart2_coeff : (D : ℝ) / ((m : ℝ) + 1) ^ 3 < 1 / (8 * (n : ℝ) * ((n : ℝ) + 1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h2m : (n : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast (show n + 1 ≤ 2 * (m + 1) by omega)
    have hcube : ((n : ℝ) + 1) ^ 3 ≤ 8 * ((m : ℝ) + 1) ^ 3 := by
      have : ((n : ℝ) + 1) ^ 3 ≤ (2 * ((m : ℝ) + 1)) ^ 3 := by gcongr
      linarith
    have h1R : 64 * (D : ℝ) * (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by exact_mod_cast h1
    have h1R' : 64 * (D : ℝ) * (n : ℝ) * ((n : ℝ) + 1) < ((n : ℝ) + 1) ^ 3 := by
      nlinarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]
    nlinarith
  have hpart2_total : ((D : ℝ) / ((m : ℝ) + 1) ^ 3) * s ^ (n + 1) <
      (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) :=
    mul_lt_mul_of_pos_right hpart2_coeff (pow_pos hs0 (n + 1))
  have htn_total : (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) ≤ tQ n * s ^ (n + 1) :=
    mul_le_mul_of_nonneg_right htn_lb (pow_nonneg hs0.le (n + 1))
  have hsum_half : (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) +
      (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) =
      (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) := by
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/OeisA115257.conjecture.R1.H2.R1.H2.R1.lean#L1523-L1575
private lemma bernoulli_exp_bound (D q₀ : ℕ) (hD : 0 < D) (hq0 : 3 ≤ q₀)
    (hbase : 16 * (2 * (D : ℝ) * ((q₀ : ℝ) + 1)) ^ 2 ≤ (2 : ℝ) ^ q₀) :
    ∀ n : ℕ, 2 * D * q₀ ≤ n →
      16 * (n : ℝ) * ((n : ℝ) + 1) ≤ (1 + 1 / (D : ℝ)) ^ (n + 1 - n / 2) := by
  have htwo : (2 : ℝ) ≤ (1 + 1 / (D : ℝ)) ^ D := by
    have hge2 : (-2 : ℝ) ≤ 1 / (D : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
      linarith
    have h := one_add_mul_le_pow hge2 D
    have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [mul_one_div_cancel hDne] at h
    linarith
  have hstep : ∀ q : ℕ, q₀ ≤ q → 16 * (2 * (D : ℝ) * ((q : ℝ) + 1)) ^ 2 ≤ (2 : ℝ) ^ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => exact hbase
    | succ q hq ih =>
      rw [pow_succ' (2 : ℝ) q]
      have hsq : ((q : ℝ) + 1 + 1) ^ 2 ≤ 2 * ((q : ℝ) + 1) ^ 2 := by
        have : (3 : ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
        nlinarith
      calc
        16 * (2 * (D : ℝ) * (((q + 1 : ℕ) : ℝ) + 1)) ^ 2
          = 16 * (2 * (D : ℝ)) ^ 2 * ((q : ℝ) + 1 + 1) ^ 2 := by push_cast; ring
        _ ≤ 16 * (2 * (D : ℝ)) ^ 2 * (2 * ((q : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 2 * (16 * (2 * (D : ℝ) * ((q : ℝ) + 1)) ^ 2) := by ring
        _ ≤ 2 * (2 : ℝ) ^ q := by linarith
  intro n hn
  set K := n + 1 - n / 2
  set q := K / D
  have hK_ge : D * q₀ ≤ K := by
    have h2K : n ≤ 2 * K := by omega
    have : 2 * (D * q₀) ≤ 2 * K := by linarith
    omega
  have hq_ge : q₀ ≤ q := (Nat.le_div_iff_mul_le hD).2 (by rw [mul_comm]; exact hK_ge)
  have hn_lt : n + 1 ≤ 2 * D * (q + 1) := by
    have hK_lt : K < D * (q + 1) := Nat.lt_mul_div_succ K hD
    have h2K : n + 1 ≤ 2 * K := by omega
    nlinarith
  have h1 : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ 16 * (2 * (D : ℝ) * ((q : ℝ) + 1)) ^ 2 := by
    have hnR : (n : ℝ) + 1 ≤ 2 * (D : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hn_lt
    have hnR' : (n : ℝ) ≤ 2 * (D : ℝ) * ((q : ℝ) + 1) := by linarith
    nlinarith [show (0 : ℝ) ≤ n by positivity]
  have h2 : (2 : ℝ) ^ q ≤ (1 + 1 / (D : ℝ)) ^ K := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo q
    rw [← pow_mul] at hpow
    have hDq_le : D * q ≤ K := Nat.mul_div_le K D
    have h1le : (1 : ℝ) ≤ 1 + 1 / (D : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
      linarith
    exact hpow.trans (pow_le_pow_right₀ h1le hDq_le)
  exact h1.trans ((hstep q hq_ge).trans h2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/OeisA115257.conjecture.R1.H2.R1.H2.R1.lean#L41-L42
private lemma cQ_ne_zero (k : ℕ) : (Nat.centralBinom k) ^ 2 / (k + 1) ≠ 0 :=
  (cQ_pos k).ne'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/OeisA115257.conjecture.R1.H2.R1.H2.R1.lean#L56-L106
private lemma polyQZ_coeff (n i : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k).coeff i =
      if i ≤ n then (((Nat.centralBinom i) ^ 2 / (i + 1) : ℕ) : ℤ) else 0 := by
  classical
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

private lemma polyQZ_natDegree (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [polyQZ_coeff, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [polyQZ_coeff, if_pos le_rfl]
    exact_mod_cast cQ_ne_zero n

private lemma polyQ_natDegree (n : ℕ) : (polyQ n).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    have hq := coeff_family true n i
    simp only [↓reduceIte] at hq
    rw [hq, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    exact coeff_top true n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/OeisA115257.conjecture.R1.H2.R1.H2.R1.lean#L585-L771
private lemma reverse_reverse_of_coeff_zero_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {f : R[X]} (h0 : f.coeff 0 ≠ 0) : f.reverse.reverse = f := by
  have htd : f.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h0)
  have hdeg : f.reverse.natDegree = f.natDegree := by
    rw [Polynomial.reverse_natDegree, htd, Nat.sub_zero]
  ext i
  rw [Polynomial.coeff_reverse, hdeg, Polynomial.coeff_reverse]
  by_cases hi : i ≤ f.natDegree
  · rw [revAt_le hi, revAt_le (by omega), show f.natDegree - (f.natDegree - i) = i by omega]
  · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hi), revAt_eq_self_of_lt (Nat.lt_of_not_ge hi)]

private lemma rat_to_int_prim (p : ℚ[X]) (hp : p ≠ 0) :
    ∃ (P : ℤ[X]) (c : ℚ), P.IsPrimitive ∧ c ≠ 0 ∧ P.map (Int.castRingHom ℚ) = C c * p := by
  classical
  let d : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (p.coeff i).pos
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  let P₀ : ℤ[X] := ∑ i ∈ p.support,
    C ((p.coeff i).num * ((d / (p.coeff i).den : ℕ) : ℤ)) * X ^ i
  have hP₀_map : P₀.map (Int.castRingHom ℚ) = C (d : ℚ) * p := by
    ext i
    rw [coeff_map, coeff_C_mul]
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases hi : i ∈ p.support
    · rw [if_pos hi]
      have hdvd : (p.coeff i).den ∣ d := Finset.dvd_prod_of_mem _ hi
      have hmul : (d / (p.coeff i).den : ℕ) * (p.coeff i).den = d := Nat.div_mul_cancel hdvd
      have hden_ne : ((p.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (p.coeff i).pos.ne'
      have hrat : p.coeff i = ((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ) :=
        (Rat.num_div_den (p.coeff i)).symm
      have hmulQ : ((d / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ) = (d : ℚ) := by
        exact_mod_cast hmul
      change (((p.coeff i).num * ((d / (p.coeff i).den : ℕ) : ℤ) : ℤ) : ℚ) = (d : ℚ) * p.coeff i
      rw [Int.cast_mul, Int.cast_natCast]
      conv_rhs => rw [hrat, ← hmulQ]
      field_simp
    · rw [if_neg hi, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hP₀_map
    exact mul_ne_zero (C_ne_zero.mpr hd_ne) hp hP₀_map.symm
  have hcont_ne : P₀.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hP₀_ne
  refine ⟨P₀.primPart, (d : ℚ) / (P₀.content : ℚ), P₀.isPrimitive_primPart,
    div_ne_zero hd_ne (by exact_mod_cast hcont_ne), ?_⟩
  have hprim_eq : P₀ = C P₀.content * P₀.primPart := P₀.eq_C_content_mul_primPart
  have hmap_eq := congrArg (Polynomial.map (Int.castRingHom ℚ)) hprim_eq
  rw [Polynomial.map_mul, Polynomial.map_C, hP₀_map] at hmap_eq
  have hcQ : ((P₀.content : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hcont_ne
  have hmul : C ((P₀.content : ℤ) : ℚ) * (P₀.primPart.map (Int.castRingHom ℚ)) =
      C ((P₀.content : ℤ) : ℚ) * (C ((d : ℚ) / (P₀.content : ℚ)) * p) := by
    rw [← mul_assoc, ← C_mul, mul_div_cancel₀ _ hcQ]
    exact hmap_eq.symm
  exact mul_left_cancel₀ (C_ne_zero.mpr hcQ) hmul

private lemma exists_int_factors_of_rat_dvd (n : ℕ) {g : ℚ[X]} (_hg : g.Monic) (hdiv : g ∣ polyQ n) :
    ∃ A B : ℤ[X],
      A * B = ∑ k ∈ Finset.range (n + 1),
        C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k ∧
      A.coeff 0 = 1 ∧
      B.coeff 0 = 1 ∧
      A.natDegree = g.natDegree ∧
      B.natDegree = n - g.natDegree ∧
      A.reverse.Monic ∧
      A.reverse.natDegree = g.natDegree ∧
      A.reverse.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse := by
  set F : ℤ[X] := ∑ k ∈ Finset.range (n + 1),
    C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k
  have hF0 : F.coeff 0 = 1 := by
    rw [polyQZ_coeff, if_pos (Nat.zero_le n)]; norm_num [Nat.centralBinom]
  have hF0_ne : F.coeff 0 ≠ 0 := by rw [hF0]; norm_num
  have hFdeg : F.natDegree = n := polyQZ_natDegree n
  have hFrev_monic : F.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff]
    have htd : F.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hF0_ne)
    rw [Polynomial.trailingCoeff, htd, hF0]
  have hFrev_deg : F.reverse.natDegree = n := by
    have htd : F.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hF0_ne)
    rw [Polynomial.reverse_natDegree, htd, Nat.sub_zero, hFdeg]
  have hFrev_map : F.reverse.map (Int.castRingHom ℚ) = (polyQ n).reverse := by
    ext i
    rw [coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse, hFdeg, polyQ_natDegree,
      polyQZ_coeff]
    have hq := coeff_family true n (revAt n i)
    simp only [↓reduceIte] at hq
    rw [hq]
    split_ifs
    · exact (Int.cast_natCast _).trans (cQ_cast_rat (revAt n i))
    · simp
  obtain ⟨h, hh⟩ := hdiv
  have hp0 : (polyQ n).coeff 0 = 1 := by
    have hq := coeff_family true n 0
    simp only [↓reduceIte, Nat.zero_le, Nat.cast_zero, zero_add, div_one] at hq
    rw [hq]; norm_num [Nat.centralBinom]
  have hgh0 : g.coeff 0 * h.coeff 0 = 1 := by
    rw [← Polynomial.mul_coeff_zero, ← hh, hp0]
  have hg0 : g.coeff 0 ≠ 0 := left_ne_zero_of_mul (by rw [hgh0]; norm_num)
  have hrev_eq : (polyQ n).reverse = g.reverse * h.reverse := by
    rw [hh, Polynomial.reverse_mul_of_domain]
  have hgrev_ne : g.reverse ≠ 0 := by
    intro hz
    have h0 := congrArg (fun p : ℚ[X] => p.coeff g.natDegree) hz
    rw [Polynomial.coeff_reverse, revAt_le le_rfl, Nat.sub_self, coeff_zero] at h0
    exact hg0 h0
  obtain ⟨P, c, hPprim, hcne, hPmap⟩ := rat_to_int_prim g.reverse hgrev_ne
  have hP_dvd_map : P.map (Int.castRingHom ℚ) ∣ F.reverse.map (Int.castRingHom ℚ) := by
    rw [hPmap, hFrev_map, hrev_eq]
    refine ⟨C c⁻¹ * h.reverse, ?_⟩
    rw [mul_left_comm (C c * g.reverse) (C c⁻¹), ← mul_assoc (C c⁻¹), ← mul_assoc (C c⁻¹),
      ← C_mul, inv_mul_cancel₀ hcne, map_one, one_mul]
  have hP_dvd : P ∣ F.reverse :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P F.reverse hPprim).2 hP_dvd_map
  obtain ⟨Q, hPQ⟩ := hP_dvd
  have hlead_mul : P.leadingCoeff * Q.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hPQ, hFrev_monic.leadingCoeff]
  have hPu : IsUnit P.leadingCoeff := isUnit_of_dvd_one ⟨Q.leadingCoeff, hlead_mul.symm⟩
  have hPlc_sq : P.leadingCoeff * P.leadingCoeff = 1 := by
    rcases Int.isUnit_iff.mp hPu with h1 | h1 <;> rw [h1] <;> norm_num
  let A_rev : ℤ[X] := C P.leadingCoeff * P
  let B_rev : ℤ[X] := C P.leadingCoeff * Q
  have hA_rev_mul_B_rev : A_rev * B_rev = F.reverse := by
    dsimp [A_rev, B_rev]
    rw [mul_mul_mul_comm, ← C_mul, hPlc_sq, map_one, one_mul, ← hPQ]
  have hA_rev_monic : A_rev.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact hPlc_sq
  have hB_rev_monic : B_rev.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact hlead_mul
  have hrev0 : F.reverse.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_reverse, revAt_zero, hFdeg, polyQZ_coeff, if_pos le_rfl]
    exact_mod_cast cQ_ne_zero n
  have hAB0 : A_rev.coeff 0 * B_rev.coeff 0 ≠ 0 := by
    rwa [← Polynomial.mul_coeff_zero, hA_rev_mul_B_rev]
  have hA_rev0 : A_rev.coeff 0 ≠ 0 := left_ne_zero_of_mul hAB0
  have hB_rev0 : B_rev.coeff 0 ≠ 0 := right_ne_zero_of_mul hAB0
  have hg_td : g.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hg0)
  have hgrev_deg : g.reverse.natDegree = g.natDegree := by
    rw [Polynomial.reverse_natDegree, hg_td, Nat.sub_zero]
  have hgrev_lc : g.reverse.leadingCoeff = g.coeff 0 := by
    rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, hg_td]
  have hA_rev_map : A_rev.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse := by
    have h1 : A_rev.map (Int.castRingHom ℚ) = C ((P.leadingCoeff : ℚ) * c) * g.reverse := by
      dsimp [A_rev]
      rw [Polynomial.map_mul, Polynomial.map_C, hPmap, ← mul_assoc, ← C_mul]
      rfl
    have hlc1 : (A_rev.map (Int.castRingHom ℚ)).leadingCoeff = 1 :=
      (hA_rev_monic.map (Int.castRingHom ℚ)).leadingCoeff
    rw [h1, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hgrev_lc] at hlc1
    have hc_eq : (P.leadingCoeff : ℚ) * c = (g.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_left hlc1
    rw [h1, hc_eq]
  have hA_rev_deg : A_rev.natDegree = g.natDegree := by
    have h1 := hA_rev_monic.natDegree_map (Int.castRingHom ℚ)
    rw [hA_rev_map, Polynomial.natDegree_C_mul (inv_ne_zero hg0), hgrev_deg] at h1
    exact h1.symm
  have hB_rev_deg : B_rev.natDegree = n - g.natDegree := by
    have hsum : A_rev.natDegree + B_rev.natDegree = n := by
      rw [← hA_rev_monic.natDegree_mul hB_rev_monic, hA_rev_mul_B_rev, hFrev_deg]
    omega
  let A : ℤ[X] := A_rev.reverse
  let B : ℤ[X] := B_rev.reverse
  have hA_rev_td : A_rev.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hA_rev0)
  have hB_rev_td : B_rev.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hB_rev0)
  have hAB : A * B = F := by
    dsimp [A, B]
    rw [← Polynomial.reverse_mul_of_domain, hA_rev_mul_B_rev,
      reverse_reverse_of_coeff_zero_ne_zero hF0_ne]
  have hA_rev_rev : A.reverse = A_rev := reverse_reverse_of_coeff_zero_ne_zero hA_rev0
  have hA0 : A.coeff 0 = 1 := by
    dsimp [A]
    rw [Polynomial.coeff_zero_reverse]
    exact hA_rev_monic.leadingCoeff
  have hB0 : B.coeff 0 = 1 := by
    dsimp [B]
    rw [Polynomial.coeff_zero_reverse]
    exact hB_rev_monic.leadingCoeff
  have hA_deg : A.natDegree = g.natDegree := by
    dsimp [A]
    rw [Polynomial.reverse_natDegree, hA_rev_td, Nat.sub_zero, hA_rev_deg]
  have hB_deg : B.natDegree = n - g.natDegree := by
    dsimp [B]
    rw [Polynomial.reverse_natDegree, hB_rev_td, Nat.sub_zero, hB_rev_deg]
  exact ⟨A, B, hAB, hA0, hB0, hA_deg, hB_deg, hA_rev_rev ▸ hA_rev_monic,
    hA_rev_rev ▸ hA_rev_deg, hA_rev_rev ▸ hA_rev_map⟩


end CatalanQuadraticPrep

-- Source: @shayan621993, Left to Solve team note #2438551 on OeisA115257.conjecture.R1.H1.R1.H1.R1.H1.

/-
Catalan-weighted reciprocal quadratic factors. Adapted from the authors of PR #267579 / main blob 5d0e2e2a4b2b2a55bc4aef1eca82a3deab0fae88 (first polynomial). New Q recurrence and stricter seeds.
The certificate uses an analytic exclusion disk plus two Horner residues
for the finite prefixes. All computations below use kernel reduction.
-/
open Polynomial

namespace CatalanQuadraticPrep
namespace CatalanDisk

noncomputable def F (n : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (n+1), C ((Nat.centralBinom (n-i)^2 / (n-i+1) : ℕ) : ℤ) * X^i

def bin (n : ℕ) : ℕ :=
  Nat.rec 1 (fun i b => 4 * (2*i+1)^2 * b / ((i+1)*(i+2))) n

-- Scaling by 16^n keeps the disk certificate integral.
def mass (n : ℕ) : ℕ := 16^n * bin n

-- Upper bound for 16 times the norm of the scaled error on |z| ≤ t / 16.
def nextMass (n m : ℕ) : ℕ := 64 * (2*n+1)^2 * m / ((n+1)*(n+2))

def errAux (t n : ℕ) : ℕ × ℕ := Nat.rec (1,t) (fun k s =>
  let m := nextMass k s.1
  (m, t * (s.2 + (256*s.1 - m)))) n

def err (t n : ℕ) : ℕ := (errAux t n).2

-- Choose t with 256*c ≤ t² and a starting degree for the corresponding disk.
def radius (c : ℕ) : ℕ :=
  if c ≤ 64 then 128 else if c ≤ 144 then 192 else if c ≤ 196 then 224
  else if c ≤ 225 then 240 else if c ≤ 240 then 248
  else if c ≤ 248 then 252 else if c ≤ 252 then 254 else 255

def cutoff (c : ℕ) : ℕ :=
  if c ≤ 64 then 10 else if c ≤ 144 then 32 else if c ≤ 196 then 82
  else if c ≤ 225 then 196 else if c ≤ 240 then 449
  else if c ≤ 248 then 1006 else if c ≤ 252 then 2219 else 4840

-- Primality of this modulus is unnecessary. The factor is monic.
def modulus : ℕ := 1000033

def residue (b : ℤ) : ℕ := ((-b) % modulus).toNat

-- Remainder u + v X modulo X² - a X - c, and a flag accumulating nonvanishing
-- from degree three onward. Both u and v are reduced after every update.
def scanAux (a c n : ℕ) : ℕ × (ℕ × ℕ × Bool) :=
  Nat.rec (1, (1, 0, true)) (fun k s =>
    let B := 4 * (2*k+1)^2 * s.1 / ((k+1)*(k+2))
    let u := (B % modulus + c*s.2.2.1) % modulus
    let v := (s.2.1 + a*s.2.2.1) % modulus
    (B, (u,v,s.2.2.2 && (decide (k < 2) || u != 0 || v != 0)))) n

def scan (a c n : ℕ) : ℕ × ℕ × Bool := (scanAux a c n).2

lemma scanAux_bin (a c n : ℕ) : (scanAux a c n).1 = bin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 4 * (2*n+1)^2 * (scanAux a c n).1 / ((n+1)*(n+2)) = bin (n+1)
    rw [ih]
    rfl

-- The rectangular grid parametrizes the two even coefficients.
def test (i j : ℕ) : Bool :=
  let b := (i:ℤ) * 2 - 30
  let c := (j:ℤ) * 2 - 254
  (scan (residue b) (residue c) (cutoff c.natAbs)).2.2

def segment (i j cnt : ℕ) : Bool :=
  Nat.rec true (fun k ok => ok && test i (j+k)) cnt

lemma bin_step (n : ℕ) : bin (n+1) = 4 * (2*n+1)^2 * bin n / ((n+1)*(n+2)) := rfl

lemma a_step (n : ℕ) :
    ((n+1)*(n+2)) * (Nat.centralBinom (n+1)^2 / (n+2)) =
      4 * (2*n+1)^2 * (Nat.centralBinom n ^ 2 / (n+1)) := by
  have h : ((n:ℚ)+1) * (Nat.centralBinom (n+1):ℚ) =
      2*(2*(n:ℚ)+1)*(Nat.centralBinom n:ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have h' : (Nat.centralBinom (n+1):ℚ) =
      2*(2*(n:ℚ)+1)*(Nat.centralBinom n:ℚ)/((n:ℚ)+1) :=
    (eq_div_iff (by positivity)).2 (by linarith only [h])
  have eq : ((n:ℚ)+1)*((n:ℚ)+2)*(((Nat.centralBinom (n+1)^2 / (n+2) : ℕ):ℚ)) =
      4*(2*(n:ℚ)+1)^2*(((Nat.centralBinom n ^ 2 / (n+1) : ℕ):ℚ)) := by
    rw [show n+2 = n+1+1 by omega, cQ_cast_rat (n+1), cQ_cast_rat n]
    push_cast
    rw [h']
    field_simp <;> ring
  exact_mod_cast eq

lemma bin_eq (n : ℕ) : bin n = n.centralBinom ^ 2 / (n+1) := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [bin_step, h]
    symm
    apply Nat.eq_div_of_mul_eq_left (by positivity)
    rw [mul_comm]
    exact a_step n

lemma mass_step (n : ℕ) :
    ((n+1)*(n+2)) * mass (n+1) = 64 * (2*n+1)^2 * mass n := by
  unfold mass
  rw [bin_eq, bin_eq, pow_succ]
  calc
    _ = 16^n * 16 * (((n+1)*(n+2)) * (Nat.centralBinom (n+1)^2 / (n+2))) := by ring
    _ = _ := by rw [a_step]; ring

lemma mass_pos (n : ℕ) : 0 < mass n := by
  rw [mass, bin_eq]
  exact Nat.mul_pos (by positivity) (cQ_pos n)

lemma mass_le (n : ℕ) : mass (n+1) ≤ 256 * mass n := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (n+1)*(n+2) by positivity)
  rw [mass_step]
  have h : 64*(2*n+1)^2 ≤ ((n+1)*(n+2))*256 := by nlinarith [Nat.zero_le n]
  calc
    _ ≤ (((n+1)*(n+2))*256)*mass n := Nat.mul_le_mul_right _ h
    _ = _ := by ring

lemma mass_div (n : ℕ) : nextMass n (mass n) = mass (n+1) := by
  symm
  apply Nat.eq_div_of_mul_eq_left (by positivity)
  nlinarith only [mass_step n]

lemma errAux_mass (t n : ℕ) : (errAux t n).1 = mass n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change nextMass n (errAux t n).1 = mass (n+1)
    rw [ih,mass_div]

lemma err_step (t n : ℕ) :
    err t (n+1) = t * (err t n + (256 * mass n - mass (n+1))) := by
  change t * ((errAux t n).2 + (256 * (errAux t n).1 - nextMass n (errAux t n).1)) = _
  rw [errAux_mass,mass_div]
  rfl

-- Once the error is smaller than the main term, the coefficient ratio
-- keeps the bound strict at all subsequent degrees.
set_option maxHeartbeats 2000000 in
lemma propagate (t n : ℕ) (ht : t < 256) (h : 4*t ≤ (256-t)*n)
    (he : err t n < 256 * mass n) : err t (n+1) < 256 * mass (n+1) := by
  have h1 : t*n+4*t ≤ 256*n := by
    have h' := Nat.sub_add_cancel ht.le
    nlinarith [congrArg (fun x : ℕ => x*n) h']
  have hpoly : 8*t*(n+1)*(n+2) < (256+t)*(2*n+1)^2 := by
    nlinarith only [Nat.mul_le_mul_right (4*n) h1, Nat.mul_le_mul_left 4 h1, Nat.zero_le t]
  have hmul : 512 * t * mass n < (256+t)*mass (n+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := (n+1)*(n+2))
    calc
      ((n+1)*(n+2)) * (512*t*mass n) = 64*(8*t*(n+1)*(n+2))*mass n := by ring
      _ < 64*((256+t)*(2*n+1)^2)*mass n :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hpoly (by decide)) (mass_pos n)
      _ = (256+t)*(((n+1)*(n+2))*mass (n+1)) := by rw [mass_step]; ring
      _ = _ := by ring
  rw [err_step]
  have e := Nat.sub_add_cancel (mass_le n)
  nlinarith only [hmul, Nat.mul_le_mul_left t he.le, congrArg (fun x : ℕ => t*x) e]

lemma beyond (t N n : ℕ) (ht : t < 256) (h : 4*t ≤ (256-t)*N)
    (he : err t N < 256 * mass N) (hn : N ≤ n) :
    err t n < 256 * mass n := by
  induction n, hn using Nat.le_induction with
  | base => exact he
  | succ n hi ih => exact propagate t n ht (h.trans (Nat.mul_le_mul_left _ hi)) ih

lemma F_step (i : ℕ) : F (i+1) = X * F i + C ((bin (i+1) : ℤ)) := by
  unfold F
  rw [Finset.sum_range_succ', Finset.mul_sum, bin_eq]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [Nat.succ_sub_succ_eq_sub, pow_succ]
    ring
  · simp

-- The weight difference 256 * mass n - mass (n+1) is nonnegative.
-- Passing from n to n+1 thus costs a single triangle inequality.
noncomputable def errorAt (n : ℕ) (z : ℂ) : ℂ :=
  (16-z) * 16^n * aeval z (F n) - 16 * mass n

set_option maxHeartbeats 2000000 in
lemma error_step (n : ℕ) (z : ℂ) :
    errorAt (n+1) z =
      z * (16 * errorAt n z + ((256 * mass n - mass (n+1) : ℕ) : ℂ)) := by
  rw [Nat.cast_sub (mass_le n)]
  simp only [errorAt, F_step, map_add, map_mul, aeval_X, map_natCast, mass, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_pow, pow_succ]
  ring

set_option maxHeartbeats 2000000 in
lemma error_norm (n t : ℕ) (z : ℂ) (hz : 16 * ‖z‖ ≤ t) :
    16 * ‖errorAt n z‖ ≤ err t n := by
  induction n with
  | zero =>
    have h : errorAt 0 z = -z := by
      simp [errorAt, F, show mass 0 = 1 by rfl]
    rw [h, norm_neg]
    exact hz
  | succ n ih =>
    let d := 256 * mass n - mass (n+1)
    have h : ‖16 * errorAt n z + (d:ℂ)‖ ≤ (err t n:ℝ) + d := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, show ‖(16:ℂ)‖ = 16 by norm_num]
      exact add_le_add_left ih _
    rw [error_step, norm_mul, ← mul_assoc, err_step, Nat.cast_mul, Nat.cast_add]
    exact mul_le_mul hz h (norm_nonneg _) (Nat.cast_nonneg _)

set_option maxHeartbeats 2000000 in
lemma escape (n c : ℕ) (hc : c ≤ 254) (hn : cutoff c ≤ n) (z : ℂ)
    (hz : ‖z‖ ^ 2 ≤ (c:ℝ)) (hseed : err (radius c) (cutoff c) < 256 * mass (cutoff c)) :
    aeval z (F n) ≠ 0 := by
  have limits : radius c < 256 ∧ 4 * radius c ≤ (256 - radius c) * cutoff c ∧
      256 * c ≤ (radius c)^2 := by
    unfold radius cutoff
    split_ifs <;> norm_num <;> omega
  have hsize : 16 * ‖z‖ ≤ (radius c:ℝ) := by
    have hr : 256 * (c:ℝ) ≤ (radius c:ℝ) ^ 2 := by exact_mod_cast limits.2.2
    nlinarith [Nat.cast_nonneg (α := ℝ) (radius c)]
  have he : (err (radius c) n : ℝ) < 256 * (mass n:ℝ) := by
    exact_mod_cast beyond (radius c) (cutoff c) n limits.1 limits.2.1 hseed hn
  have bad := (error_norm n _ z hsize).trans_lt he
  intro h
  rw [errorAt, h, mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_natCast] at bad
  norm_num at bad
  linarith

lemma segment_ok (i j l : ℕ) (h : segment i 0 l = true) (hj : j < l) : test i j = true := by
  induction l with
  | zero => omega
  | succ l ih =>
    change (segment i 0 l && test i (0+l)) = true at h
    rw [Bool.and_eq_true, zero_add] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
    · exact h.2
    · exact ih h.1 hlt

lemma scan_step (a c k : ℕ) :
    scan a c (k+1) =
    let s := scan a c k
    let u := (bin (k+1) % modulus + c*s.2.1) % modulus
    let v := (s.1 + a*s.2.1) % modulus
    (u,v,s.2.2 && (decide (k < 2) || u != 0 || v != 0))  := by
  change (let s := scanAux a c k
    let B := 4 * (2*k+1)^2 * s.1 / ((k+1)*(k+2))
    let u := (B % modulus + c*s.2.2.1) % modulus
    let v := (s.2.1 + a*s.2.2.1) % modulus
    (u,v,s.2.2.2 && (decide (k < 2) || u != 0 || v != 0))) = _
  simp only [scanAux_bin, ← bin_step, scan]


lemma scan_ok (a c n l : ℕ) (h : (scan a c l).2.2 = true) (hn : 3 ≤ n) (hl : n ≤ l) :
    (scan a c n).1 ≠ 0 ∨ (scan a c n).2.1 ≠ 0 := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [scan_step] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    rcases Nat.eq_or_lt_of_le hl with he | hlt
    · subst n
      rw [scan_step]
      rcases h.2 with (ha | ha) | ha
      · omega
      · exact .inl ha
      · exact .inr ha
    · exact ih h.1 (by omega)

lemma scan_range (a c n : ℕ) :
    (scan a c n).1 < modulus ∧ (scan a c n).2.1 < modulus := by
  cases n with
  | zero => exact ⟨by change 1 < modulus; decide, by change 0 < modulus; decide⟩
  | succ n =>
    rw [scan_step]
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

lemma residue_cast (a : ℤ) : (residue a : ZMod modulus) = -(a : ZMod modulus) := by
  have h : (0:ℤ) ≤ -a % (modulus:ℤ) := Int.emod_nonneg _ (by decide)
  unfold residue
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h, ZMod.intCast_mod, Int.cast_neg]

set_option maxHeartbeats 2000000 in
lemma shape {A : ℤ[X]} (ha : A.Monic) (hd : A.natDegree = 2) :
    A = X^2 + C (A.coeff 1) * X + C (A.coeff 0) := by
  have h2 := ha.coeff_natDegree
  rw [hd] at h2
  have e := A.as_sum_range_C_mul_X_pow
  rw [hd] at e
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h2, pow_zero, pow_one,
    map_one, one_mul, mul_one, zero_add] at e
  exact e.trans (by ring)

abbrev Z := ZMod modulus

set_option maxHeartbeats 2000000 in
lemma horner_residue (A : ℤ[X]) (ha : A.Monic) (hd : A.natDegree = 2)
    (a c : ℕ) (ha' : a = residue (A.coeff 1)) (hc' : c = residue (A.coeff 0)) (n : ℕ) :
    A.map (Int.castRingHom Z) ∣ (F n).map (Int.castRingHom Z) -
      (C ((scan a c n).1 : Z) + C ((scan a c n).2.1 : Z) * X) := by
  let f := Int.castRingHom Z
  have he : A.map f = X^2 - C (a:Z)*X - C (c:Z) := by
    have e := congrArg (fun p : ℤ[X] => p.map f) (shape ha hd)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C] at e
    rw [ha', hc', residue_cast, residue_cast]
    simpa [sub_eq_add_neg, f, neg_mul] using e
  induction n with
  | zero =>
    change A.map f ∣ (F 0).map f - (C (↑(1:ℕ) : Z) + C (↑(0:ℕ) : Z) * X)
    simp [F]
  | succ n ih =>
    obtain ⟨Q,hQ⟩ := ih
    let u := (scan a c n).1
    let v := (scan a c n).2.1
    refine ⟨X*Q+C (v:Z), ?_⟩
    have hh : (F n).map f = A.map f * Q + (C (u : Z) + C (v : Z)*X) :=
      sub_eq_iff_eq_add.mp hQ
    rw [scan_step, F_step]
    change (X*F n + C (bin (n+1):ℤ)).map f -
      (C (↑((bin (n+1) % modulus + c*v) % modulus) : Z) +
        C (↑((u+a*v) % modulus) : Z)*X) = A.map f * _
    rw [Polynomial.map_add, Polynomial.map_mul, map_X, map_C, hh, he]
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, map_natCast, map_add, map_mul]
    ring

set_option maxHeartbeats 2000000 in
lemma scan_excludes (A : ℤ[X]) (ha : A.Monic) (hd : A.natDegree = 2)
    (n : ℕ) (h : A ∣ F n) :
    let s := scan (residue (A.coeff 1)) (residue (A.coeff 0)) n
    s.1 = 0 ∧ s.2.1 = 0 := by
  let _ : Fact (1 < modulus) := ⟨by decide⟩
  let a := residue (A.coeff 1)
  let c := residue (A.coeff 0)
  let u := (scan a c n).1
  let v := (scan a c n).2.1
  let f := Int.castRingHom Z
  have h1 : A.map f ∣ (F n).map f := by
    obtain ⟨Q,hQ⟩ := h
    exact ⟨Q.map f, by rw [hQ, Polynomial.map_mul]⟩
  have h2 : A.map f ∣ C (u:Z) + C (v:Z)*X := by
    simpa only [f, sub_sub_cancel] using dvd_sub h1 (horner_residue A ha hd a c rfl rfl n)
  let P : Z[X] := C (u:Z) + C (v:Z)*X
  have deg : P.natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  have hz : P = 0 := by
    obtain ⟨Q,hQ⟩ := h2
    change P = A.map f * Q at hQ
    by_cases hq : Q = 0
    · rw [hQ, hq, mul_zero]
    rw [hQ, (ha.map f).natDegree_mul' hq, ha.natDegree_map, hd] at deg
    omega
  have cast0 : (u:Z) = 0 := by
    simpa [P] using congrArg (fun p : Z[X] => p.coeff 0) hz
  have cast1 : (v:Z) = 0 := by
    simpa [P, coeff_C_mul] using congrArg (fun p : Z[X] => p.coeff 1) hz
  have lt := scan_range a c n
  have eqzero (i : ℕ) (hi : i < modulus) (e : (i:Z) = 0) : i = 0 := by
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hi, ZMod.val_zero] using
      congrArg ZMod.val e
  exact ⟨eqzero u lt.1 cast0, eqzero v lt.2 cast1⟩

-- uses note #2438551
theorem exists_prime_not_map_dvd_of_not_dvd {A F : ℤ[X]} (hA : A.Monic)
    (hn : ¬ A ∣ F) :
    ∃ p : ℕ, p.Prime ∧
      ¬ A.map (Int.castRingHom (ZMod p)) ∣ F.map (Int.castRingHom (ZMod p)) := by
  have hrem : F %ₘ A ≠ 0 := fun h => hn ((modByMonic_eq_zero_iff_dvd hA).mp h)
  obtain ⟨i, hi⟩ : ∃ i, (F %ₘ A).coeff i ≠ 0 := by
    by_contra! hz
    exact hrem (Polynomial.ext fun i => by simp [hz i])
  obtain ⟨p, hbig, hp⟩ := Nat.exists_infinite_primes ((F %ₘ A).coeff i).natAbs.succ
  let f := Int.castRingHom (ZMod p)
  refine ⟨p, hp, ?_⟩
  change ¬ A.map f ∣ F.map f
  intro hd
  have zero : (F %ₘ A).map f = 0 := by
    rw [map_modByMonic f hA, modByMonic_eq_zero_iff_dvd (hA.map f)]
    exact hd
  have castZero : (((F %ₘ A).coeff i : ℤ) : ZMod p) = 0 := by
    simpa [f] using congrArg (fun P : (ZMod p)[X] => P.coeff i) zero
  have dvdInt := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp castZero
  have dvdNat := Int.natAbs_dvd_natAbs.mpr dvdInt
  simp only [Int.natAbs_natCast] at dvdNat
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hi) dvdNat
  omega


-- The product identity includes the case of a repeated complex root.
set_option maxHeartbeats 2000000 in
lemma small_root (A : ℤ[X]) (ha : A.Monic) (hd : A.natDegree = 2) :
    ∃ z : ℂ, aeval z A = 0 ∧ ‖z‖^2 ≤ ((A.coeff 0).natAbs : ℝ) := by
  let P := A.map (algebraMap ℤ ℂ)
  have hs := IsAlgClosed.splits P
  have hc : P.roots.card = 2 := hs.natDegree_eq_card_roots.symm.trans
    ((ha.natDegree_map _).trans hd)
  obtain ⟨u,v,huv⟩ := Multiset.card_eq_two.mp hc
  have hp : P = (X - C u) * (X - C v) := by
    simpa [huv] using hs.eq_prod_roots_of_monic (ha.map (algebraMap ℤ ℂ))
  have hz (z : ℂ) (h : z = u ∨ z = v) : aeval z A = 0 := by
    rw [← eval_map_algebraMap]
    change P.eval z = 0
    rw [hp]
    rcases h with rfl | rfl <;> simp
  have h0 : (A.coeff 0 : ℂ) = u * v := by
    simpa [P] using congrArg (fun p : ℂ[X] => p.coeff 0) hp
  have hprod : ((A.coeff 0).natAbs : ℝ) = ‖u‖ * ‖v‖ := by
    rw [← norm_mul, ← h0, Complex.norm_intCast]
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hprod]
  rcases le_total ‖u‖ ‖v‖ with h|h
  · exact ⟨u,hz u (.inl rfl), by rw [sq]; exact mul_le_mul_of_nonneg_left h (norm_nonneg _)⟩
  · exact ⟨v,hz v (.inr rfl), by rw [sq]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)⟩

lemma both_even (A : ℤ[X]) (h : A.map (Int.castRingHom (ZMod 2)) = X ^ 2) :
    (2 : ℤ) ∣ A.coeff 1 ∧ (2 : ℤ) ∣ A.coeff 0 := by
  have aux (k : ℕ) (hk : k ≠ 2) : (2 : ℤ) ∣ A.coeff k := by
    have hcast : (A.coeff k : ZMod 2) = 0 := by
      simpa [coeff_map, coeff_X_pow, hk] using congrArg (fun p : (ZMod 2)[X] => p.coeff k) h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcast
  exact ⟨aux 1 (by decide), aux 0 (by decide)⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem rectangular (i : ℕ) (hi : i < 31) : segment i 0 255 = true := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem region128 : err 128 10 < 256 * mass 10 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem region192 : err 192 32 < 256 * mass 32 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem region224 : err 224 82 < 256 * mass 82 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem region240 : err 240 196 < 256 * mass 196 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem region248 : err 248 449 < 256 * mass 449 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem region252 : err 252 1006 < 256 * mass 1006 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem region254 : err 254 2219 < 256 * mass 2219 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem region255 : err 255 4840 < 256 * mass 4840 := by decide +kernel

theorem start (c : ℕ) : err (radius c) (cutoff c) < 256 * mass (cutoff c) := by
  unfold radius cutoff
  split_ifs
  · exact region128
  · exact region192
  · exact region224
  · exact region240
  · exact region248
  · exact region252
  · exact region254
  · exact region255

end CatalanDisk
end CatalanQuadraticPrep


namespace CatalanQuadraticPrep
open Polynomial OeisA115257
open CatalanDisk

lemma reverse_family (n : ℕ) :
    (∑ k ∈ Finset.range (n+1),
      C (((Nat.centralBinom k)^2/(k+1) : ℕ) : ℤ) * X^k : ℤ[X]).reverse = F n := by
  let Q : ℤ[X] := ∑ k ∈ Finset.range (n+1),
      C (((Nat.centralBinom k)^2/(k+1) : ℕ) : ℤ) * X^k
  have deg : Q.natDegree = n := polyQZ_natDegree n
  ext i
  change Q.reverse.coeff i = (F n).coeff i
  rw [Polynomial.coeff_reverse, deg, polyQZ_coeff]
  by_cases hi : i ≤ n
  · rw [revAt_le hi, if_pos (by omega)]
    simp [F, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      show i < n+1 by omega]
  · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hi), if_neg hi]
    simp [F, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      show ¬ i < n+1 by omega]

lemma reciprocal_bounds (n : ℕ) (g : ℚ[X]) (hg : g.Monic)
    (hd : g.natDegree = 2) (hdiv : g ∣ polyQ n) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = 2 ∧ P ∣ F n ∧
      (2 : ℤ) ∣ P.coeff 1 ∧ (2 : ℤ) ∣ P.coeff 0 ∧
      |P.coeff 1| < 32 ∧ |P.coeff 0| < 256 := by
  obtain ⟨A,B,hAB,hA0,hB0,hAd,hBd,hAm,hArd,hAmap⟩ :=
    exists_int_factors_of_rat_dvd n hg hdiv
  let P := A.reverse
  have hPd : P.natDegree = 2 := hArd.trans hd
  have hPm : P.Monic := hAm
  have hdivP : P ∣ F n := by
    refine ⟨B.reverse, ?_⟩
    rw [← reverse_family, ← hAB, Polynomial.reverse_mul_of_domain]
  have hab : A*B = ∑ i ∈ Finset.range (n+1),
      C ((Nat.centralBinom i:ℤ)*(catalan i:ℤ))*X^i := by
    rw [hAB]
    apply Finset.sum_congr rfl
    intro i _
    have hc := (cQ_cast_rat i).trans
      (OMA.R_OeisA115257_conjecture_R1_H2_R1_H1_R1.euclid_catalan_coefficient i)
    have he : (((Nat.centralBinom i)^2/(i+1):ℕ):ℤ) =
        (Nat.centralBinom i:ℤ)*(catalan i:ℤ) := by exact_mod_cast hc
    rw [he]
  let f := Int.castRingHom (ZMod 2)
  have hred : A.map f * B.map f = 1 := by
    rw [← Polynomial.map_mul, hab]
    simpa [f, Polynomial.map_sum] using
      OMA.R_OeisA115257_conjecture_R1_H2_R1_H1_R1.euclid_catalan_polynomial_mod_two n
  have hu : IsUnit (A.map f) := by
    refine ⟨⟨A.map f,B.map f,hred,?_⟩,rfl⟩
    rw [mul_comm,hred]
  have deg0 := natDegree_eq_zero_of_isUnit hu
  have ev (k : ℕ) (hk : 0 < k) : (2:ℤ) ∣ A.coeff k := by
    have hz := coeff_eq_zero_of_natDegree_lt (show (A.map f).natDegree < k by omega)
    rw [coeff_map] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
  have ev1 : (2:ℤ) ∣ P.coeff 1 := by
    change (2:ℤ) ∣ A.reverse.coeff 1
    rw [Polynomial.coeff_reverse,hAd,hd,revAt_le (by decide : 1≤2)]
    exact ev 1 (by decide)
  have ev0 : (2:ℤ) ∣ P.coeff 0 := by
    change (2:ℤ) ∣ A.reverse.coeff 0
    rw [Polynomial.coeff_reverse,hAd,hd,revAt_zero]
    exact ev 2 (by decide)
  let Cpoly := P.map (Int.castRingHom ℂ)
  have hs := IsAlgClosed.splits Cpoly
  have hc : Cpoly.roots.card = 2 := hs.natDegree_eq_card_roots.symm.trans
    ((hPm.natDegree_map _).trans hPd)
  obtain ⟨u,v,huv⟩ := Multiset.card_eq_two.mp hc
  have hp : Cpoly = (X-C u)*(X-C v) := by
    simpa [huv] using hs.eq_prod_roots_of_monic (hPm.map (Int.castRingHom ℂ))
  have hr (z : ℂ) (hz : z=u ∨ z=v) : ‖z‖ < 16 := by
    have hroot : (P.map (Int.castRingHom ℂ)).eval z = 0 := by
      change Cpoly.eval z = 0
      rw [hp]
      rcases hz with rfl|rfl <;> simp
    have h := polyQ_root_norm_gt n
      (OMA.R_OeisA115257_conjecture_R1_H2_R1_H1_R1.reciprocal_eval hdiv hPm hAmap z hroot)
    rw [norm_inv] at h
    have hzpos : 0 < ‖z‖ := by
      by_contra! hz'
      rw [le_antisymm hz' (norm_nonneg z), inv_zero] at h
      norm_num at h
    have h' : (1:ℝ)/16 < 1 / ‖z‖ := by simpa only [one_div] using h
    have hlt := (lt_div_iff₀ hzpos).mp h'
    linarith
  have hu' := hr u (.inl rfl)
  have hv' := hr v (.inr rfl)
  have h0 : (P.coeff 0:ℂ) = u*v := by
    simpa [Cpoly] using congrArg (fun p : ℂ[X] => p.coeff 0) hp
  have h1 : (P.coeff 1:ℂ) = -(u+v) := by
    have hp' : Cpoly = X^2 + C (-(u+v))*X + C (u*v) := by
      rw [hp]
      simp only [map_neg, map_add, map_mul]
      ring
    simpa [Cpoly, coeff_C_mul, coeff_X_pow] using congrArg (fun p : ℂ[X] => p.coeff 1) hp'
  have hb : ‖(P.coeff 1:ℂ)‖ < 32 := by
    rw [h1,norm_neg]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hc' : ‖(P.coeff 0:ℂ)‖ < 256 := by
    rw [h0,norm_mul]
    nlinarith [norm_nonneg u,norm_nonneg v,
      mul_le_mul_of_nonneg_right hu'.le (norm_nonneg v)]
  rw [Complex.norm_intCast] at hb hc'
  refine ⟨P,hPm,hPd,hdivP,ev1,ev0,?_,?_⟩
  · exact_mod_cast hb
  · exact_mod_cast hc'

end CatalanQuadraticPrep

open Polynomial OeisA115257 CatalanQuadraticPrep.CatalanDisk in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_OeisA115257_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro n hn _ _ g hgm hgd hsize hdiv
  obtain ⟨A,ha,hd,hdivA,he,he',hb,hc⟩ :=
    CatalanQuadraticPrep.reciprocal_bounds n g hgm hgd hdiv
  have hn' : 3 ≤ n := by rw [CatalanQuadraticPrep.polyQ_natDegree, hgd] at hsize; omega
  rw [abs_lt] at hb hc
  have bound : (A.coeff 0).natAbs ≤ 254 := by omega
  by_cases h : cutoff (A.coeff 0).natAbs ≤ n
  · obtain ⟨z,hz,hle⟩ := small_root A ha hd
    have hv := aeval_dvd z hdivA
    rw [hz, zero_dvd_iff] at hv
    exact escape n _ bound h z hle (start _) hv
  · obtain ⟨i,hi,hb'⟩ : ∃ i : ℕ, i < 31 ∧ (i:ℤ)*2 - 30 = A.coeff 1 := by
      refine ⟨((A.coeff 1 + 30)/2).toNat, ?_, ?_⟩ <;> omega
    obtain ⟨j,hj,hc'⟩ : ∃ j : ℕ, j < 255 ∧ (j:ℤ)*2 - 254 = A.coeff 0 := by
      refine ⟨((A.coeff 0 + 254)/2).toNat, ?_, ?_⟩ <;> omega
    have ht := segment_ok i j 255 (rectangular i hi) hj
    simp only [test, hb', hc'] at ht
    have heq := scan_excludes A ha hd n hdivA
    exact (scan_ok _ _ n _ ht hn' (le_of_not_ge h)).elim
      (fun e => e heq.1) (fun e => e heq.2)

