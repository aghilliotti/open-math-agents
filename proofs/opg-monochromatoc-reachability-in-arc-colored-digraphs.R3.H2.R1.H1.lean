import OMAReductions.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R3_H2_R1

/-!
Formalizes the semicomplete case of Bousquet–Lochet–Thomassé, Theorem 6
(https://arxiv.org/abs/1703.08123), using deterministic integer weights.
-/

open OMA.S_opg_monochromatoc_reachability_in_arc_colored_digraphs

private theorem ltsIntegerGap (n : ℕ) (hn : 0 < n) : n < 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pow_succ]
    by_cases hz : n = 0
    · simp [hz]
    · have h := ih (by omega)
      omega

private theorem ltsTotalGrowth (W : ℕ → ℕ) (h : ∀ t, 2 * W (t+1) ≤ 3 * W t)
    (t : ℕ) : 2^t * W t ≤ 3^t * W 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      2^(t+1) * W (t+1) = 2^t * (2 * W (t+1)) := by rw [pow_succ, mul_assoc]
      _ ≤ 2^t * (3 * W t) := Nat.mul_le_mul_left _ (h t)
      _ = 3 * (2^t * W t) := by ac_rfl
      _ ≤ 3 * (3^t * W 0) := Nat.mul_le_mul_left _ ih
      _ = 3^(t+1) * W 0 := by rw [pow_succ]; ac_rfl

private theorem ltsFewMisses (N W misses : ℕ) (hN : 0 < N)
    (hle : 2^(8*N) * W ≤ 3^(8*N)*N) (hW : 2^misses ≤ W) : misses < 6*N := by
  by_contra! h
  have hm : 2^(6*N) ≤ W := (Nat.pow_le_pow_right (by decide) h).trans hW
  have low : 2^(14*N) ≤ 2^(8*N)*W := by
    calc
      2^(14*N) = 2^(8*N) * 2^(6*N) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hm
  have high : 3^(8*N)*N < 2^(14*N) := by
    calc
      3^(8*N)*N ≤ 2^(13*N)*N := by
        rw [pow_mul, pow_mul]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show (3 : ℕ)^8 ≤ 2^13 by decide) N)
      _ < 2^(13*N) * 2^N :=
        Nat.mul_lt_mul_of_pos_left (ltsIntegerGap N hN) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  exact (not_lt_of_ge (low.trans hle)) high



private theorem ltsGreedyExhaust (b W : ℕ) (U G : ℕ → ℕ) (h0 : U 0 = W)
    (hb : 0 < b) (h : ∀ t < b, U (t+1) + G t = U t ∧ W ≤ b * G t) :
    U b = 0 := by
  have invariant : ∀ t ≤ b, b * U t + t * W ≤ b * W := by
    intro t ht
    induction t with
    | zero => simp [h0]
    | succ t ih =>
      have hk := ih (by omega)
      obtain ⟨he, hg⟩ := h t (by omega)
      have hs := congrArg (b * ·) he
      rw [Nat.mul_add] at hs
      rw [Nat.add_mul, one_mul]
      omega
  have ht := invariant b le_rfl
  by_contra! hn
  have hp : 0 < b * U b := Nat.mul_pos hb (by omega)
  omega


open scoped BigOperators

private theorem ltsChooseHalf {V : Type} [Fintype V] [Nonempty V]
    (w : V → ℕ) (hw : ∀ u, 0 < w u) (miss : V → V → ℕ)
    (hmiss : ∀ u v, miss u v + miss v u ≤ 1) :
    ∃ u, 2 * (∑ v, w v * miss u v) ≤ ∑ v, w v := by
  classical
  let W := ∑ v, w v
  let m (u : V) := ∑ v, w v * miss u v
  change ∃ u, 2*m u ≤ W
  let P := ∑ u, w u * m u
  let E (u v : V) := (w u * w v) * miss u v
  have hp : P = ∑ u, ∑ v, E u v := by
    dsimp [P, m, E]
    simp_rw [Finset.mul_sum, mul_assoc]
  have hflip : (∑ u, ∑ v, E v u) = P := by
    rw [Finset.sum_comm, hp]
  have hpair : 2 * P ≤ W * W := by
    calc
      2 * P = P + P := by omega
      _ = (∑ u, ∑ v, E u v) + (∑ u, ∑ v, E v u) := by rw [← hp, hflip]
      _ = ∑ u, ∑ v, (E u v + E v u) := by simp only [Finset.sum_add_distrib]
      _ ≤ ∑ u, ∑ v, w u * w v := by
        apply Finset.sum_le_sum
        intro u _
        apply Finset.sum_le_sum
        intro v _
        dsimp [E]
        rw [mul_comm (w v) (w u), ← mul_add]
        simpa using Nat.mul_le_mul_left (w u * w v) (hmiss u v)
      _ = W * W := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
  by_contra! bad
  have hpos : (∑ u, w u * W) < ∑ u, w u * (2 * m u) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro u _
    exact Nat.mul_lt_mul_of_pos_left (bad u) (hw u)
  have hl : (∑ u, w u * W) = W * W := by rw [← Finset.sum_mul]
  have hr : (∑ u, w u * (2 * m u)) = 2 * P := by
    dsimp [P]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ac_rfl
  rw [hl, hr] at hpos
  omega



private theorem ltsChooseGain {V U : Type} [Fintype V] [Fintype U]
    (w : V → ℕ) (v : U → ℕ) (q : V → U → ℕ) (L : ℕ)
    (hW : 0 < ∑ a, w a)
    (h : ∀ b, (∑ a, w a) ≤ L * ∑ a, w a * q a b) :
    ∃ a, (∑ b, v b) ≤ L * ∑ b, v b * q a b := by
  classical
  let W := ∑ a, w a
  let B := ∑ b, v b
  let f a := L * ∑ b, v b * q a b
  let g b := L * ∑ a, w a * q a b
  change ∃ a, B ≤ f a
  have eq : (∑ a, w a * f a) = ∑ b, v b * g b := by
    dsimp [f, g]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ac_rfl
  have lower : W * B ≤ ∑ a, w a * f a := by
    rw [eq]
    change W * (∑ b, v b) ≤ _
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => by
      rw [mul_comm W]
      exact Nat.mul_le_mul_left _ (h b)
  by_contra! bad
  have hB : 0 < B := by
    have hn : Nonempty V := Fintype.card_pos_iff.mp <| by
      by_contra! hn
      have hem : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
      simp at hW
    exact Nat.zero_lt_of_lt (bad (Classical.choice hn))
  have upper : (∑ a, w a * f a) ≤ W * (B-1) := by
    change _ ≤ (∑ a, w a) * _
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _ (by have e := bad a; omega)
  exact (not_lt_of_ge (lower.trans upper))
    (Nat.mul_lt_mul_of_pos_left (by omega) hW)


private noncomputable def ltsStep {V : Type} [Fintype V] [Nonempty V]
    (m : V → V → ℕ) (hm : ∀ u v, m u v + m v u ≤ 1)
    (w : V → ℕ) (hw : ∀ v, 0 < w v) : V :=
  Classical.choose (ltsChooseHalf w hw m hm)

private noncomputable def ltsWeight {V : Type} [Fintype V] [Nonempty V]
    (m : V → V → ℕ) (hm : ∀ u v, m u v + m v u ≤ 1) :
    ℕ → { w : V → ℕ // ∀ v, 0 < w v }
  | 0 => ⟨fun _ => 1, by simp⟩
  | t+1 =>
    let w := ltsWeight m hm t
    let a := ltsStep m hm w.val w.property
    ⟨fun v => w.val v * (1 + m a v), fun v => Nat.mul_pos (w.property v) (by omega)⟩

private noncomputable def ltsPick {V : Type} [Fintype V] [Nonempty V]
    (m : V → V → ℕ) (hm : ∀ u v, m u v + m v u ≤ 1) (t : ℕ) : V :=
  ltsStep m hm (ltsWeight m hm t).val (ltsWeight m hm t).property

private theorem ltsWeightCount {V : Type} [Fintype V] [Nonempty V]
    (m : V → V → ℕ) (hm : ∀ u v, m u v + m v u ≤ 1) (v : V) (t : ℕ) :
    (ltsWeight m hm t).val v = 2 ^ ∑ i ∈ Finset.range t, m (ltsPick m hm i) v := by
  induction t with
  | zero => simp [ltsWeight]
  | succ t ih =>
    change (ltsWeight m hm t).val v * (1 + m (ltsPick m hm t) v) = _
    rw [ih, Finset.sum_range_succ, pow_add]
    congr 1
    have h := hm (ltsPick m hm t) v
    have hh : m (ltsPick m hm t) v = 0 ∨ m (ltsPick m hm t) v = 1 := by omega
    rcases hh with hh|hh <;> simp [hh]

private theorem ltsWeightGrowth {V : Type} [Fintype V] [Nonempty V]
    (m : V → V → ℕ) (hm : ∀ u v, m u v + m v u ≤ 1) (t : ℕ) :
    2 * (∑ v, (ltsWeight m hm (t+1)).val v) ≤ 3 * ∑ v, (ltsWeight m hm t).val v := by
  let w := ltsWeight m hm t
  let a := ltsPick m hm t
  have ha : 2 * (∑ v, w.val v * m a v) ≤ ∑ v, w.val v :=
    Classical.choose_spec (ltsChooseHalf w.val w.property m hm)
  change 2 * (∑ v, w.val v * (1 + m a v)) ≤ 3 * ∑ v, w.val v
  simp only [Nat.mul_add, Nat.mul_one, Finset.sum_add_distrib]
  omega


private theorem ltsTrajectoryFewMisses {V : Type} [Fintype V] [Nonempty V]
    (m : V → V → ℕ) (hm : ∀ u v, m u v + m v u ≤ 1) (v : V) :
    (∑ i ∈ Finset.range (8 * Fintype.card V), m (ltsPick m hm i) v) <
      6 * Fintype.card V := by
  let N := Fintype.card V
  let W (t : ℕ) := ∑ a, (ltsWeight m hm t).val a
  have h0 : W 0 = N := by simp [W, N, ltsWeight]
  have ht := ltsTotalGrowth W (ltsWeightGrowth m hm) (8*N)
  rw [h0] at ht
  apply ltsFewMisses N (W (8*N)) _ Fintype.card_pos ht
  rw [← ltsWeightCount m hm v (8*N)]
  exact Finset.single_le_sum (fun a _ => Nat.zero_le _) (Finset.mem_univ v)


private theorem ltsTrajectoryHits {V : Type} [Fintype V] [Nonempty V]
    (m : V → V → ℕ) (hm : ∀ u v, m u v + m v u ≤ 1) (v : V) :
    2 * Fintype.card V <
      ∑ i ∈ Finset.range (8 * Fintype.card V), (1 - m (ltsPick m hm i) v) := by
  let m' i := m (ltsPick m hm i) v
  let I := Finset.range (8 * Fintype.card V)
  have htotal : (∑ i ∈ I, (1 - m' i)) + (∑ i ∈ I, m' i) = 8 * Fintype.card V := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ i ∈ I, (1 - m' i + m' i)) = ∑ _i ∈ I, 1 := by
        apply Finset.sum_congr rfl
        intro i _
        have hb := hm (ltsPick m hm i) v
        dsimp [m']
        omega
      _ = _ := by simp [I]
  have hfew : (∑ i ∈ I, m' i) < 6 * Fintype.card V := ltsTrajectoryFewMisses m hm v
  change 2 * Fintype.card V < ∑ i ∈ I, (1 - m' i)
  omega


private theorem ltsColorPigeonhole {I C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    (s : Finset I) (tag : I → Option C) :
    ∃ c : C, (∑ i ∈ s, if (tag i).isSome then 1 else 0) ≤
      Fintype.card C * (∑ i ∈ s, if tag i = some c then 1 else 0) := by
  classical
  let hits (c : C) := ∑ i ∈ s, if tag i = some c then (1 : ℕ) else 0
  let total := ∑ i ∈ s, if (tag i).isSome then (1 : ℕ) else 0
  change ∃ c, total ≤ Fintype.card C * hits c
  have hs : (∑ c, hits c) = total := by
    dsimp [hits, total]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases tag i with
    | none => simp
    | some a =>
      simp only [Option.isSome_some, if_true, Option.some.injEq]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
  by_contra! hg
  have hh : (∑ c, Fintype.card C * hits c) < ∑ _c : C, total :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hg c
  rw [← Finset.mul_sum, hs] at hh
  exact (lt_irrefl (Fintype.card C * total)) (by simp at hh)


private theorem ltsColorSplit {V C : Type} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C] [DecidableEq C]
    (tag : V → V → Option C)
    (hm : ∀ u v, (if (tag u v).isSome then (0 : ℕ) else 1) +
      (if (tag v u).isSome then 0 else 1) ≤ 1) :
    ∃ pick : ℕ → V, ∀ v, ∃ c : C,
      2 * Fintype.card V < Fintype.card C *
        (∑ i ∈ Finset.range (8 * Fintype.card V), if tag (pick i) v = some c then 1 else 0) := by
  let m (u v : V) := if (tag u v).isSome then (0 : ℕ) else 1
  let pick := ltsPick m hm
  refine ⟨pick, fun v => ?_⟩
  have hh := ltsTrajectoryHits m hm v
  change 2 * Fintype.card V <
    ∑ i ∈ Finset.range (8 * Fintype.card V), (1 - m (pick i) v) at hh
  have hcomp (i : ℕ) : 1 - m (pick i) v = (if (tag (pick i) v).isSome then 1 else 0) := by
    dsimp [m]
    split <;> decide
  simp only [hcomp] at hh
  obtain ⟨c, hc⟩ := ltsColorPigeonhole (Finset.range (8 * Fintype.card V)) (fun i => tag (pick i) v)
  exact ⟨c, hh.trans_le hc⟩


private theorem ltsRelationSplit {V C : Type} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C] (R : C → V → V → Prop)
    (h : ∀ u v, (∃ c, R c u v) ∨ (∃ c, R c v u)) :
    ∃ pick : ℕ → V, ∀ v, ∃ c : C,
      2 * Fintype.card V < Fintype.card C *
        (∑ i ∈ Finset.range (8 * Fintype.card V),
          @ite ℕ (R c (pick i) v) (Classical.propDecidable _) 1 0) := by
  classical
  let tag (u v : V) : Option C :=
    if e : ∃ c, R c u v then some (Classical.choose e) else none
  have hmiss (u v : V) :
      (if (tag u v).isSome then (0 : ℕ) else 1) +
      (if (tag v u).isSome then 0 else 1) ≤ 1 := by
    rcases h u v with huv | hvu
    · simp only [tag, dif_pos huv, Option.isSome_some, if_true, Nat.zero_add]
      split <;> simp
    · simp only [tag, dif_pos hvu, Option.isSome_some, if_true, Nat.add_zero]
      split <;> simp
  obtain ⟨pick, hpick⟩ := ltsColorSplit tag hmiss
  refine ⟨pick, fun v => ?_⟩
  obtain ⟨c, hc⟩ := hpick v
  refine ⟨c, hc.trans_le (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => ?_))⟩
  by_cases e : tag (pick i) v = some c
  · have hr : R c (pick i) v := by
      by_cases f : ∃ d, R d (pick i) v
      · have eq : Classical.choose f = c := by simpa [tag, f] using e
        rw [← eq]
        exact Classical.choose_spec f
      · simp [tag, f] at e
    simp [e, hr]
  · simp [e]


private noncomputable def ltsMass {V : Type} (T : ℕ) (pick : ℕ → V) (v : V) : ℕ :=
  ∑ i ∈ Finset.range T, @ite ℕ (pick i = v) (Classical.propDecidable _) 1 0

private theorem ltsMassSum {V : Type} [Fintype V] (T : ℕ) (pick : ℕ → V) (f : V → ℕ) :
    (∑ v, ltsMass T pick v * f v) = ∑ i ∈ Finset.range T, f (pick i) := by
  classical
  simp only [ltsMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (pick i)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp


private theorem ltsWeightedSplit {V C : Type} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C] (R : C → V → V → Prop)
    (h : ∀ u v, (∃ c, R c u v) ∨ (∃ c, R c v u)) :
    ∃ (w : V → ℕ) (color : V → C),
      0 < (∑ u, w u) ∧
      ∀ v, (∑ u, w u) ≤ (4 * Fintype.card C) *
        (∑ u, w u * @ite ℕ (R (color v) u v) (Classical.propDecidable _) 1 0) := by
  classical
  obtain ⟨pick, hp⟩ := ltsRelationSplit R h
  let N := Fintype.card V
  let T := 8 * N
  let w := ltsMass T pick
  let color (v : V) := Classical.choose (hp v)
  have hw : (∑ u, w u) = T := by
    simpa [w] using ltsMassSum T pick (fun _ => 1)
  refine ⟨w, color, by rw [hw]; exact Nat.mul_pos (by decide) Fintype.card_pos, fun v => ?_⟩
  rw [hw, ltsMassSum]
  have hv := Classical.choose_spec (hp v)
  change 2 * N < Fintype.card C *
    (∑ i ∈ Finset.range T, if R (color v) (pick i) v then 1 else 0) at hv
  rw [mul_assoc]
  dsimp [T] at hv ⊢
  omega


private theorem ltsTwoStageGain {A B : Type} [Fintype A] [Fintype B]
    (w : A → ℕ) (v : B → ℕ) (q : A → B → ℕ) (L W : ℕ)
    (hW : 0 < ∑ a, w a)
    (h : ∀ b, (∑ a, w a) ≤ L * ∑ a, w a * q a b)
    (hres : W ≤ L * ∑ b, v b) :
    ∃ a, W ≤ (L * L) * ∑ b, v b * q a b := by
  obtain ⟨a, ha⟩ := ltsChooseGain w v q L hW h
  exact ⟨a, hres.trans (by simpa only [mul_assoc] using Nat.mul_le_mul_left L ha)⟩


section Greedy
variable {A B D : Type} [Fintype A] [Fintype B]
variable (P : A → B → Prop) [∀ a b, Decidable (P a b)]
variable (w : A → ℕ) (L : ℕ)
variable (hW : 0 < ∑ a, w a)
variable (hA : ∀ b, (∑ a, w a) ≤ L * ∑ a, w a * (if P a b then 1 else 0))

private noncomputable def ltsSelect (u : B → ℕ) : A :=
  Classical.choose (ltsChooseGain w u (fun a b => if P a b then 1 else 0) L hW hA)

private noncomputable def ltsResidual (v : B → ℕ) : ℕ → B → ℕ
  | 0 => v
  | t+1 => fun b =>
    let u := ltsResidual v t
    if P (ltsSelect P w L hW hA u) b then 0 else u b

include hW hA in
private theorem ltsGreedyCover (Q : B → D → Prop) [∀ b d, Decidable (Q b d)]
    (S : A → D → Prop) (htrans : ∀ a b d, P a b → Q b d → S a d)
    (v : B → ℕ) (hV : 0 < ∑ b, v b)
    (hB : ∀ d, (∑ b, v b) ≤ L * ∑ b, v b * (if Q b d then 1 else 0))
    (hL : 0 < L) :
    ∃ select : Fin (L*L) → A, ∀ d, ∃ i, S (select i) d := by
  let u := ltsResidual P w L hW hA v
  let a (t : ℕ) := ltsSelect P w L hW hA (u t)
  let U (t : ℕ) := ∑ b, u t b
  let G (t : ℕ) := ∑ b, u t b * (if P (a t) b then 1 else 0)
  let W := ∑ b, v b
  refine ⟨fun i => a i, fun d => ?_⟩
  by_contra! bad
  have keep : ∀ t ≤ L*L, ∀ b, Q b d → u t b = v b := by
    intro t ht
    induction t with
    | zero => intro b _; rfl
    | succ t ih =>
      intro b hb
      have hn : ¬ P (a t) b := fun hp => bad ⟨t, by omega⟩ (htrans _ _ _ hp hb)
      change (if P (a t) b then 0 else u t b) = v b
      rw [if_neg hn]
      exact ih (by omega) b hb
  have survives (t : ℕ) (ht : t ≤ L*L) : W ≤ L * U t := by
    have hsub : (∑ b, v b * (if Q b d then 1 else 0)) ≤ U t := by
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hb : Q b d
      · simp [hb, keep t ht b hb]
      · simp [hb]
    exact (hB d).trans (Nat.mul_le_mul_left L hsub)
  have step (t : ℕ) : U (t+1) + G t = U t := by
    dsimp [U, G]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    change (if P (a t) b then 0 else u t b) + u t b *
      (if P (a t) b then 1 else 0) = u t b
    by_cases hb : P (a t) b <;> simp [hb]
  have gain (t : ℕ) : U t ≤ L * G t :=
    Classical.choose_spec (ltsChooseGain w (u t) (fun a b => if P a b then 1 else 0) L hW hA)
  have endZero := ltsGreedyExhaust (L*L) W U G rfl (Nat.mul_pos hL hL) (fun t ht =>
    ⟨step t, (survives t (Nat.le_of_lt ht)).trans (by
      simpa only [mul_assoc] using Nat.mul_le_mul_left L (gain t))⟩)
  have hfinal := survives (L*L) le_rfl
  rw [endZero, Nat.mul_zero] at hfinal
  exact (not_le_of_gt hV) hfinal

end Greedy


private structure LTSSplit {V C : Type} [DecidableEq V] [Fintype C]
    (R : C → V → V → Prop) (s : Finset V) where
  color : V → C
  weight : s → ℕ
  pos : s.Nonempty → 0 < ∑ x, weight x
  bound : ∀ v ∈ s, (∑ x, weight x) ≤ (4 * Fintype.card C) *
    (∑ x, weight x * @ite ℕ (R (color v) x.val v) (Classical.propDecidable _) 1 0)

private noncomputable def ltsSplitSet {V C : Type} [DecidableEq V] [Fintype C] [Nonempty C]
    (R : C → V → V → Prop)
    (h : ∀ u v, (∃ c, R c u v) ∨ (∃ c, R c v u)) (s : Finset V) :
    LTSSplit R s := by
  classical
  by_cases hs : s.Nonempty
  · letI : Nonempty s := ⟨⟨hs.choose, hs.choose_spec⟩⟩
    let e := ltsWeightedSplit (fun c (u v : s) => R c u.val v.val)
      (fun u v => h u.val v.val)
    let w := Classical.choose e
    let c := Classical.choose (Classical.choose_spec e)
    have hc := Classical.choose_spec (Classical.choose_spec e)
    refine ⟨fun x => if hx : x ∈ s then c ⟨x,hx⟩ else Classical.choice ‹Nonempty C›,
      w, fun _ => hc.1, ?_⟩
    intro v hv
    simp only [dif_pos hv]
    exact hc.2 ⟨v,hv⟩
  · exact ⟨fun _ => Classical.choice ‹Nonempty C›, fun _ => 0,
      fun hne => (hs hne).elim, fun v hv => (hs ⟨v,hv⟩).elim⟩

private noncomputable def ltsPrefix {V C : Type} [DecidableEq V] [Fintype C] [Nonempty C]
    (R : C → V → V → Prop)
    (h : ∀ u v, (∃ c, R c u v) ∨ (∃ c, R c v u))
    (s : Finset V) (word : ℕ → C) : ℕ → Finset V
  | 0 => s
  | n+1 => by
      classical
      let p := ltsPrefix R h s word n
      exact p.filter (fun v => (ltsSplitSet R h p).color v = word n)

private theorem ltsPrefixStep {V C : Type} [DecidableEq V] [Fintype C] [Nonempty C]
    (R : C → V → V → Prop)
    (h : ∀ u v, (∃ c, R c u v) ∨ (∃ c, R c v u))
    (s : Finset V) (word : ℕ → C) (v : V) (i : ℕ) :
    v ∈ ltsPrefix R h s word (i+1) ↔
      v ∈ ltsPrefix R h s word i ∧ (ltsSplitSet R h (ltsPrefix R h s word i)).color v = word i := by
  classical
  rw [ltsPrefix]
  exact Finset.mem_filter

private theorem ltsPrefixAnti {V C : Type} [DecidableEq V] [Fintype C] [Nonempty C]
    (R : C → V → V → Prop)
    (h : ∀ u v, (∃ c, R c u v) ∨ (∃ c, R c v u))
    (s : Finset V) (word : ℕ → C) :
    Antitone (ltsPrefix R h s word) := by
  apply antitone_nat_of_succ_le
  intro i v hv
  exact ((ltsPrefixStep R h s word v i).mp hv).1


private theorem ltsLeafCover {V C : Type} [DecidableEq V] [Fintype C] [Nonempty C]
    (R : C → V → V → Prop)
    (h : ∀ u v, (∃ c, R c u v) ∨ (∃ c, R c v u))
    (ht : ∀ c {x y z}, R c x y → R c y z → R c x z) (s : Finset V)
    (word : ℕ → C) (i j n : ℕ) (hij : i < j) (hjn : j < n)
    (he : word i = word j) (hn : (ltsPrefix R h s word n).Nonempty) :
    ∃ f : Fin ((4 * Fintype.card C) * (4 * Fintype.card C)) → V,
      ∀ v ∈ ltsPrefix R h s word n, ∃ k, R (word i) (f k) v := by
  classical
  let p := ltsPrefix R h s word
  have hp := ltsPrefixAnti R h s word
  have ha : (p i).Nonempty := hn.mono (hp (by omega))
  have hb : (p j).Nonempty := hn.mono (hp (by omega))
  let wa := ltsSplitSet R h (p i)
  let wb := ltsSplitSet R h (p j)
  let P (a : p i) (b : p j) := R (word i) a.val b.val
  let Q (b : p j) (d : p n) := R (word i) b.val d.val
  let S (a : p i) (d : p n) := R (word i) a.val d.val
  let L := 4 * Fintype.card C
  have hA (b : p j) : (∑ a, wa.weight a) ≤ L *
      (∑ a, wa.weight a * (if P a b then 1 else 0)) := by
    have e := (ltsPrefixStep R h s word b.val i).mp (hp (by omega : i+1 ≤ j) b.property)
    have H := wa.bound b.val e.1
    have eq : wa.color b.val = word i := e.2
    simpa only [eq] using H
  have hB (d : p n) : (∑ b, wb.weight b) ≤ L *
      (∑ b, wb.weight b * (if Q b d then 1 else 0)) := by
    have e := (ltsPrefixStep R h s word d.val j).mp (hp (by omega : j+1 ≤ n) d.property)
    have H := wb.bound d.val e.1
    have eq : wb.color d.val = word i := e.2.trans he.symm
    simpa only [eq] using H
  obtain ⟨f, hf⟩ := ltsGreedyCover P wa.weight L (wa.pos ha) hA Q S
    (fun a b d hab hbd => ht (word i) (x := a.val) (y := b.val) (z := d.val) hab hbd)
    wb.weight (wb.pos hb) hB (Nat.mul_pos (by decide) Fintype.card_pos)
  exact ⟨fun k => (f k).val, fun v hv => hf ⟨v,hv⟩⟩


section Global
variable {V C : Type} [DecidableEq V] [Fintype C] [Nonempty C]
variable (R : C → V → V → Prop)
variable (h : ∀ u v, (∃ c, R c u v) ∨ (∃ c, R c v u))
variable (s : Finset V)

private theorem ltsPrefixCongr {w w' : ℕ → C} (n : ℕ) (he : ∀ i < n, w i = w' i) :
    ltsPrefix R h s w n = ltsPrefix R h s w' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext v
    rw [ltsPrefixStep, ltsPrefixStep, ih (fun i hi => he i (by omega)),
      he n (by omega)]

private theorem ltsPrefixExists (v : V) (hv : v ∈ s) (n : ℕ) :
    ∃ w : ℕ → C, v ∈ ltsPrefix R h s w n := by
  induction n with
  | zero => exact ⟨fun _ => Classical.choice ‹Nonempty C›, hv⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    let p := ltsPrefix R h s w n
    let w' (i : ℕ) := if i = n then (ltsSplitSet R h p).color v else w i
    have eq : ltsPrefix R h s w' n = p := by
      apply ltsPrefixCongr
      intro i hi
      simp [w', show i ≠ n by omega]
    exact ⟨w', (ltsPrefixStep R h s w' v n).mpr (by rw [eq]; exact ⟨hw, by simp [w']⟩)⟩

include h in
private theorem ltsFiniteCover (ht : ∀ c {x y z}, R c x y → R c y z → R c x z) :
    ∃ f : Fin (Fintype.card ((Fin (Fintype.card C + 1) → C) × Fin ((4 * Fintype.card C) * (4 * Fintype.card C)))) → Option V, ∀ v ∈ s,
      ∃ i u, f i = some u ∧ ∃ c, R c u v := by
  classical
  let N := Fintype.card C + 1
  let L := 4 * Fintype.card C
  let W := Fin N → C
  let extWord (w : W) (i : ℕ) :=
    if hi : i < N then w ⟨i,hi⟩ else Classical.choice ‹Nonempty C›
  have localCover (w : W) : ∃ f : Fin (L*L) → Option V,
      ∀ v ∈ ltsPrefix R h s (extWord w) N, ∃ i u, f i = some u ∧ ∃ c, R c u v := by
    by_cases hn : (ltsPrefix R h s (extWord w) N).Nonempty
    · have noinj : ¬ Function.Injective w := by
        intro inj
        have hc := Fintype.card_le_of_injective w inj
        simp [N] at hc
      have rep : ∃ i j : Fin N, i < j ∧ w i = w j := by
        obtain ⟨a,b,he,hn⟩ := Function.not_injective_iff.mp noinj
        rcases lt_or_gt_of_ne hn with e | e
        · exact ⟨a,b,e,he⟩
        · exact ⟨b,a,e,he.symm⟩
      obtain ⟨i,j,hij,he⟩ := rep
      have eq : extWord w i.val = extWord w j.val := by simp [extWord, i.isLt, j.isLt, he]
      obtain ⟨f,hf⟩ := ltsLeafCover R h ht s (extWord w) i.val j.val N hij j.isLt eq hn
      exact ⟨fun k => some (f k), fun v hv => by
        obtain ⟨k,hk⟩ := hf v hv
        exact ⟨k,f k,rfl,_,hk⟩⟩
    · exact ⟨fun _ => none, fun v hv => (hn ⟨v,hv⟩).elim⟩
  let I := W × Fin (L*L)
  let equiv : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨fun i => (Classical.choose (localCover (equiv.symm i).1)) (equiv.symm i).2,
    fun v hv => ?_⟩
  obtain ⟨w,hw⟩ := ltsPrefixExists R h s v hv N
  let w' : W := fun i => w i.val
  have eq : ltsPrefix R h s (extWord w') N = ltsPrefix R h s w N := by
    apply ltsPrefixCongr
    intro i hi
    simp [extWord, w', hi]
  have hn : v ∈ ltsPrefix R h s (extWord w') N := eq.symm ▸ hw
  obtain ⟨i,u,hi,hc⟩ := Classical.choose_spec (localCover w') v hn
  let eval (p : I) := (Classical.choose (localCover p.1)) p.2
  refine ⟨equiv (w', i), u, ?_, hc⟩
  change eval (equiv.symm (equiv (w', i))) = some u
  rw [Equiv.symm_apply_apply]
  exact hi

end Global


theorem OMA.solution : OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R3_H2_R1.H1 := by
  classical
  intro k hk
  let : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  refine ⟨Fintype.card ((Fin (Fintype.card (Fin k)+1) → Fin k) ×
    Fin ((4 * Fintype.card (Fin k)) * (4 * Fintype.card (Fin k)))), ?_⟩
  intro V _ G col hsemi _
  let R (c : Fin k) (x y : V) :=
    Relation.ReflTransGen (fun a b => G.Adj a b ∧ col a b = c) y x
  have hR (x y : V) : (∃ c, R c x y) ∨ (∃ c, R c y x) := by
    by_cases he : x = y
    · subst y
      exact Or.inl ⟨col x x, Relation.ReflTransGen.refl⟩
    · rcases hsemi x y he with h | h
      · exact Or.inr ⟨col x y, Relation.ReflTransGen.single ⟨h,rfl⟩⟩
      · exact Or.inl ⟨col y x, Relation.ReflTransGen.single ⟨h,rfl⟩⟩
  obtain ⟨f,hf⟩ := ltsFiniteCover R hR (Finset.univ : Finset V)
    (fun _ _ _ _ hxy hyz => Relation.ReflTransGen.trans hyz hxy)
  let I i : Set V := {v | f i = some v}
  refine ⟨I, ?_, fun v => ?_⟩
  · intro i u hu v hv hne _
    exact hne (Option.some.inj (hu.symm.trans hv))
  · obtain ⟨i,u,hi,c,hc⟩ := hf v (Finset.mem_univ v)
    have hm : u ∈ ⋃ j, I j := Set.mem_iUnion.mpr ⟨i,hi⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hc with h | h
    · exact Or.inl (h.symm ▸ hm)
    · exact Or.inr ⟨u,hm,c,h⟩

