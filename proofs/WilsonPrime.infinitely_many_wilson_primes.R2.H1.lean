import OMAReductions.R_WilsonPrime_infinitely_many_wilson_primes_R2

-- Credit: @aghilliotti
-- Formalization of Lerch's 1905 congruence, not a new number-theoretic result.
-- Source: https://arxiv.org/abs/1110.3113

open Finset

private theorem linear_prod {R : Type*} [CommRing R] {α : Type*}
    (c : R) (hc : c * c = 0) (s : Finset α) (f : α → R) :
    (∏ i ∈ s, (1 + c * f i)) = 1 + c * ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    calc
      _ = 1 + c * (f a + ∑ i ∈ s, f i) + (c * c) * (f a * ∑ i ∈ s, f i) := by ring
      _ = _ := by rw [hc]; simp

private theorem linear_pow {R : Type*} [CommRing R] (c x : R) (hc : c * c = 0)
    (n : ℕ) : (1 + c*x)^n = 1 + (n : R)*c*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      _ = 1 + ((n : R) + 1)*c*x + (c*c)*((n : R)*x*x) := by ring
      _ = _ := by rw [hc]; simp

theorem OMA.solution : OMA.R_WilsonPrime_infinitely_many_wilson_primes_R2.H1 := by
  classical
  intro p hp hp5
  let : Fact p.Prime := ⟨hp⟩
  let R := ZMod (p^2)
  let f := fun a : ℕ => (a^(p-1)-1)/p
  let s := Finset.Icc 1 (p-1)
  let F := (p-1).factorial
  let W := (F+1)/p
  let S := ∑ a ∈ s, f a
  have hp0 : 0 < p := hp.pos
  have hc : (p : R)*(p : R) = 0 := by
    change (p : ZMod (p^2)) * (p : ZMod (p^2)) = 0
    rw [← Nat.cast_mul, ← pow_two]
    exact ZMod.natCast_self _
  have hdiv : p ∣ F+1 := by
    apply (ZMod.natCast_eq_zero_iff (F+1) p).mp
    dsimp [F]
    rw [Nat.cast_add, Nat.cast_one, ZMod.wilsons_lemma, neg_add_cancel]
  have hW : p*W = F+1 := by
    dsimp [W]
    exact Nat.mul_div_cancel' hdiv
  have hF : (F : R) = -1 + (p : R)*(W : R) := by
    have h : (p : R)*(W : R) = (F : R)+1 := by
      rw [← Nat.cast_mul, hW, Nat.cast_add, Nat.cast_one]
    rw [h]; ring
  have hterm (a : ℕ) (ha : a ∈ s) : (a : R)^(p-1) = 1 + (p : R)*(f a : R) := by
    have hbounds := Finset.mem_Icc.mp ha
    have hnd : ¬ p ∣ a := fun h => (not_le.mpr (by omega : a < p)) (Nat.le_of_dvd (by omega) h)
    have hcop : a.Coprime p := (hp.coprime_iff_not_dvd.mpr hnd).symm
    have hf : p ∣ a^(p-1)-1 := Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp hcop)
    have hpow : 1 ≤ a^(p-1) := Nat.one_le_pow _ _ (by omega)
    have h : p*f a = a^(p-1)-1 := by
      dsimp [f]
      exact Nat.mul_div_cancel' hf
    have hnat : a^(p-1)=1+p*f a := by omega
    rw [← Nat.cast_pow, hnat, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
  have hfact : (∏ a ∈ s, a) = F := by
    dsimp [s, F]
    rw [← Finset.Ico_add_one_right_eq_Icc]
    exact Finset.prod_Ico_id_eq_factorial _
  have hproduct : (F : R)^(p-1) = 1 + (p : R)*(S : R) := by
    calc
      _ = (∏ a ∈ s, (a : R))^(p-1) := by rw [← hfact, Nat.cast_prod]
      _ = ∏ a ∈ s, (a : R)^(p-1) := by rw [Finset.prod_pow]
      _ = ∏ a ∈ s, (1+(p : R)*(f a : R)) := Finset.prod_congr rfl hterm
      _ = 1 + (p : R)*(S : R) := by
        rw [linear_prod _ hc]
        have hS : (S : R) = ∑ a ∈ s, (f a : R) := by
          dsimp only [S]
          exact Nat.cast_sum s f
        rw [hS]
  have heven : Even (p-1) := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega : p ≠ 2)
    exact ⟨k, by omega⟩
  have hother : (F : R)^(p-1) = 1+(p : R)*(W : R) := by
    have he : (-1 : R)^(p-1) = 1 := heven.neg_one_pow
    have hk : ((p-1 : ℕ) : R) = (p : R)-1 := by
      rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
    calc
      _ = ((-1 : R)*(1+(p : R)*(-(W : R))))^(p-1) := by rw [hF]; ring
      _ = (1+(p : R)*(-(W : R)))^(p-1) := by rw [mul_pow, he, one_mul]
      _ = 1+((p-1 : ℕ) : R)*(p : R)*(-(W : R)) := linear_pow _ _ hc _
      _ = 1+(p : R)*(W : R) := by
        rw [hk]
        calc
          _ = 1+(p : R)*(W : R) - ((p : R)*(p : R))*(W : R) := by ring
          _ = _ := by rw [hc]; simp
  have hEq : (p : R)*(S : R) = (p : R)*(W : R) := add_left_cancel (hproduct.symm.trans hother)
  have hEq' : ((p*S : ℕ) : R) = ((F+1 : ℕ) : R) := by
    rw [← hW, Nat.cast_mul, Nat.cast_mul]
    exact hEq
  change p^2 ∣ F+1 ↔ p ∣ S
  have hcancel : p^2 ∣ p*S ↔ p ∣ S := by
    rw [pow_two]
    exact Nat.mul_dvd_mul_iff_left hp0
  rw [← hcancel, ← ZMod.natCast_eq_zero_iff (F+1) (p^2), ← ZMod.natCast_eq_zero_iff (p*S) (p^2)]
  change ((F+1 : ℕ) : R) = 0 ↔ ((p*S : ℕ) : R) = 0
  rw [hEq']
