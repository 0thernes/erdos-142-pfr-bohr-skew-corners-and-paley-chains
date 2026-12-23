/-
Copyright (c) 2026 Alexander Stephen Donahue.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PFRFrontier.Core

/-!
# Pillar 3: World-First Zero-Mathlib Formalization of Dmitry Krachun (`arXiv:2608.01325`, Aug 2026)
# Breaking Ruzsa's 42-Year-Old `3/4` Furstenberg–Sárközy Barrier
(`PFRFrontier/KrachunPaleyChains.lean`)

Zero-Mathlib, zero-`Real`, zero-`native_decide`, pure-`Nat`/pure-`Int` formalization of:
1. Pure-`Nat` Bézout identity (`int_bezout`), Euclid's lemma (`prime_dvd_mul`), Fermat's Little
   Theorem (`fermat_little_theorem`), and Paley tournament anti-symmetry for ALL primes `p ≡ 3 (mod 4)`
   (`neg_one_not_square_mod_prime_3mod4`, `paley_tournament_antisymmetry`).
2. Paley chains (`IsPaleyChain`) and the `$p$-adic` ranked-block lifting lemma in `ℤ/p^{2e}ℤ`
   (`padic_ranked_block_lemma`) with exact cardinality `(t * p)^e` (`padic_block_card`).
3. Universal `k`-prime CRT bijection (`crt_block_card_eq`) + Archimedean top-digit rank-sum gluing
   (`krachun_glued_set_square_diff_free`).
4. Machine-checked certification of all 10 Krachun Paley chains
   `[(3,2),(7,3),(11,4),(19,5),(23,5),(31,7),(43,7),(59,9),(71,9),(103,11)]`
   (`α_* = 0.752796455874514 > 3/4`) and the pure-`Nat` infinite-family theorem
   **`krachun_breaks_ruzsa_three_quarters_infinitely_often`**:
   `∀ K, ∃ N ≥ K, ∃ A, SquareDiffFree N A ∧ N ^ 752 < (countRange A N) ^ 1000`
   (and corollary `N ^ 3 < (countRange A N) ^ 4`).
-/

namespace PFRFrontier

/-! ## 1. Pure-`Nat` Bézout, Primality, Euclid's Lemma & Paley Anti-Symmetry (`p ≡ 3 mod 4`) -/

private theorem sumRangeNat_add_split (G : Nat → Nat) (m n : Nat) :
    sumRangeNat G (m + n) = sumRangeNat G m + sumRangeNat (fun r => G (m + r)) n := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ r ih =>
      change sumRangeNat G ((m + r) + 1) = _
      simp only [sumRangeNat, ih]; omega

private theorem sumRangeNat_mul_split (G : Nat → Nat) (a b : Nat) :
    sumRangeNat G (a * b) = sumRangeNat (fun q => sumRangeNat (fun r => G (q * b + r)) b) a := by
  induction a with
  | zero => simp [sumRangeNat]
  | succ k ih =>
      rw [Nat.succ_mul, sumRangeNat_add_split, ih]; rfl

private theorem mul_mod_left_eq (a b p : Nat) : (a % p * b) % p = (a * b) % p := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mul_mod_right_eq (a b p : Nat) : (a * (b % p)) % p = (a * b) % p := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Exact Bézout identity in `Int` via strong induction on `b`. -/
theorem int_bezout (a b : Nat) :
    ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int) := by
  suffices h : ∀ b a : Nat, ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int) from h b a
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
      intro a
      by_cases h0 : b = 0
      · subst h0
        refine ⟨1, 0, ?_⟩
        simp [Nat.gcd_zero_right]
      · have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h0)
        obtain ⟨x1, y1, hxy⟩ := ih (a % b) hlt b
        have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
          rw [Nat.gcd_comm, Nat.gcd_rec]; rw [Nat.gcd_comm]
        have hdiv : ((a % b : Nat) : Int) = (a : Int) - ((a / b : Nat) : Int) * (b : Int) := by
          have h := Nat.div_add_mod a b
          have hint : ((b * (a / b) + a % b : Nat) : Int) = (a : Int) := by rw [h]
          rw [Int.natCast_add, Int.natCast_mul] at hint
          have hc : (b : Int) * ((a / b : Nat) : Int) = ((a / b : Nat) : Int) * (b : Int) := Int.mul_comm _ _
          omega
        refine ⟨y1, x1 - y1 * ((a / b : Nat) : Int), ?_⟩
        rw [hgcd, hxy, hdiv]
        rw [Int.mul_sub, Int.sub_mul]
        have e1 : y1 * (((a / b : Nat) : Int) * (b : Int)) = y1 * ((a / b : Nat) : Int) * (b : Int) := by ac_rfl
        omega

/-- Primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 1 < d → d < p → p % d ≠ 0

theorem isPrimeNat_of_check (p : Nat) (hp : 2 ≤ p)
    (hchk : (List.range p).all (fun d => decide (d ≤ 1 ∨ p % d ≠ 0)) = true) :
    IsPrimeNat p := by
  refine ⟨hp, fun d hd1 hdp => ?_⟩
  have hmem := List.all_eq_true.mp hchk d (List.mem_range.mpr hdp)
  rcases of_decide_eq_true hmem with hle | hne
  · omega
  · exact hne

theorem gcd_eq_one_or_dvd_of_prime {p a : Nat} (hp : IsPrimeNat p) :
    Nat.gcd p a = 1 ∨ p ∣ a := by
  have hdvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  have hdvd_a : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
  have hle : Nat.gcd p a ≤ p := Nat.le_of_dvd (by have := hp.1; omega) hdvd_p
  have hpos : 0 < Nat.gcd p a := Nat.gcd_pos_of_pos_left a (by have := hp.1; omega)
  by_cases h1 : Nat.gcd p a = 1
  · exact Or.inl h1
  · by_cases hp_eq : Nat.gcd p a = p
    · exact Or.inr (by rwa [← hp_eq])
    · exfalso
      have hmod : p % Nat.gcd p a = 0 := Nat.mod_eq_zero_of_dvd hdvd_p
      exact hp.2 (Nat.gcd p a) (by omega) (by omega) hmod

/-- Coprime multiplication divisibility via Bézout. -/
theorem dvd_of_gcd_one_dvd_mul {m a b : Nat} (hg : Nat.gcd m a = 1) (hd : m ∣ a * b) :
    m ∣ b := by
  obtain ⟨x, y, hxy⟩ := int_bezout m a
  rw [hg, Int.natCast_one] at hxy
  obtain ⟨k, hk⟩ := hd
  have hbk : (b : Int) = (m : Int) * (x * (b : Int) + y * (k : Int)) := by
    have hk' : (a : Int) * (b : Int) = (m : Int) * (k : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) hk
      simpa only [Int.natCast_mul] using this
    calc (b : Int) = 1 * (b : Int) := (Int.one_mul _).symm
      _ = (x * (m : Int) + y * (a : Int)) * (b : Int) := by rw [← hxy]
      _ = x * (m : Int) * (b : Int) + y * ((a : Int) * (b : Int)) := by
          rw [Int.add_mul, Int.mul_assoc y (a : Int) (b : Int)]
      _ = x * (m : Int) * (b : Int) + y * ((m : Int) * (k : Int)) := by rw [hk']
      _ = (m : Int) * (x * (b : Int) + y * (k : Int)) := by
          rw [Int.mul_add]; congr 1 <;> ac_rfl
  have hdiv_int : (m : Int) ∣ (b : Int) := ⟨x * (b : Int) + y * (k : Int), hbk⟩
  exact Int.ofNat_dvd.mp hdiv_int

/-- Euclid's Lemma: if `IsPrimeNat p` and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases gcd_eq_one_or_dvd_of_prime (a := a) hp with hg | hda
  · exact Or.inr (dvd_of_gcd_one_dvd_mul hg hd)
  · exact Or.inl hda

theorem prime_dvd_of_dvd_sq {p s : Nat} (hp : IsPrimeNat p) (hd : p ∣ s * s) : p ∣ s := by
  rcases prime_dvd_mul hp hd with h | h <;> exact h

theorem coprime_mul_of_coprime {a b c : Nat} (hab : Nat.gcd a b = 1) (hac : Nat.gcd a c = 1) :
    Nat.gcd a (b * c) = 1 := by
  obtain ⟨x1, y1, h1⟩ := int_bezout a b
  obtain ⟨x2, y2, h2⟩ := int_bezout a c
  rw [hab, Int.natCast_one] at h1; rw [hac, Int.natCast_one] at h2
  let d := Nat.gcd a (b * c)
  have hda : (d : Int) ∣ (a : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hdbc : (d : Int) ∣ ((b * c : Nat) : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
  obtain ⟨ka, hka⟩ := hda
  obtain ⟨kbc, hkbc⟩ := hdbc
  rw [Int.natCast_mul] at hkbc
  have h1mul : (1 : Int) = (x1 * (a : Int) + y1 * (b : Int)) * (x2 * (a : Int) + y2 * (c : Int)) := by
    rw [← h1, ← h2]; rfl
  have hd1 : (d : Int) ∣ (1 : Int) := by
    refine ⟨(x1 * (x2 * (a : Int)) + x1 * (y2 * (c : Int)) + y1 * (b : Int) * x2) * ka + y1 * y2 * kbc, ?_⟩
    rw [h1mul]
    have hexp : (x1 * (a : Int) + y1 * (b : Int)) * (x2 * (a : Int) + y2 * (c : Int)) =
        (x1 * (x2 * (a : Int)) + x1 * (y2 * (c : Int)) + y1 * (b : Int) * x2) * (a : Int) +
        y1 * y2 * ((b : Int) * (c : Int)) := by
      simp only [Int.add_mul, Int.mul_add]
      have t1 : x1 * (a : Int) * (x2 * (a : Int)) = x1 * (x2 * (a : Int)) * (a : Int) := by ac_rfl
      have t2 : x1 * (a : Int) * (y2 * (c : Int)) = x1 * (y2 * (c : Int)) * (a : Int) := by ac_rfl
      have t3 : y1 * (b : Int) * (x2 * (a : Int)) = y1 * (b : Int) * x2 * (a : Int) := by ac_rfl
      have t4 : y1 * (b : Int) * (y2 * (c : Int)) = y1 * y2 * ((b : Int) * (c : Int)) := by ac_rfl
      omega
    rw [hexp, hka, hkbc]
    rw [Int.mul_add]; congr 1 <;> ac_rfl
  have hd_nat : d ∣ 1 := Int.ofNat_dvd.mp hd1
  exact Nat.eq_one_of_dvd_one hd_nat

theorem coprime_pow_left {a b : Nat} (k : Nat) (hab : Nat.gcd a b = 1) :
    Nat.gcd (a ^ k) b = 1 := by
  induction k with
  | zero => simp
  | succ r ih =>
      rw [Nat.pow_succ, Nat.gcd_comm]
      exact coprime_mul_of_coprime (by rwa [Nat.gcd_comm]) (by rwa [Nat.gcd_comm])

theorem coprime_pow_both {a b : Nat} (k1 k2 : Nat) (hab : Nat.gcd a b = 1) :
    Nat.gcd (a ^ k1) (b ^ k2) = 1 := by
  rw [Nat.gcd_comm]
  exact coprime_pow_left k2 (by rw [Nat.gcd_comm]; exact coprime_pow_left k1 hab)

/-- Pure-`Nat` Fermat's Little Theorem: for prime `p` and `a % p ≠ 0`, `a ^ (p - 1) % p = 1`. -/
theorem fermat_little_theorem {p a : Nat} (hp : IsPrimeNat p) (ha : a % p ≠ 0) :
    a ^ (p - 1) % p = 1 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hga : Nat.gcd p a = 1 := by
    rcases gcd_eq_one_or_dvd_of_prime (a := a) hp with h | hd
    · exact h
    · exfalso; exact ha (Nat.mod_eq_zero_of_dvd hd)
  obtain ⟨u, v, huv⟩ := int_bezout p a
  rw [hga] at huv
  -- Construct positive inverse `ainv < p` with `(a * ainv) % p = 1`
  let ainv : Nat := Int.toNat (v % (p : Int))
  have hv_mod_nn : 0 ≤ v % (p : Int) := Int.emod_nonneg v (by omega)
  have hv_mod_lt : v % (p : Int) < (p : Int) := Int.emod_lt_of_pos v (by omega)
  have hainv_lt : ainv < p := by omega
  have hainv_int : (ainv : Int) = v % (p : Int) := Int.toNat_of_nonneg hv_mod_nn
  have hainv_mul : (a * ainv) % p = 1 := by
    have h1 : ((a * ainv : Nat) : Int) % (p : Int) = 1 % (p : Int) := by
      rw [Int.natCast_mul, hainv_int, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have h2 : (a : Int) * v = 1 - u * (p : Int) := by
        have : v * (a : Int) = (a : Int) * v := Int.mul_comm _ _
        omega
      rw [h2, Int.sub_emod, Int.mul_emod_left, Int.sub_zero, Int.emod_emod]
    have h2 : (1 : Int) % (p : Int) = (1 : Int) := Int.emod_eq_of_lt (by omega) (by have := hp.1; omega)
    rw [h2, ← Int.natCast_emod] at h1
    exact Int.ofNat.inj h1
  -- Bijection `x ↦ (a * (x + 1)) % p - 1` on `[0, p - 1)` preserves `∏_{i < p-1} (i + 1) mod p`!
  let F : Nat := prodRangeNat (fun i => i + 1) (p - 1)
  have hprod_mod : ∀ (f g : Nat → Nat) (n : Nat),
      (∀ i, i < n → f i % p = g i % p) → prodRangeNat f n % p = prodRangeNat g n % p := by
    intro f g n; induction n with
    | zero => intro _; rfl
    | succ k ih =>
        intro h
        simp only [prodRangeNat]
        rw [Nat.mul_mod, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k), ← Nat.mul_mod]
  -- Bijection on `[0, p-1)` preserves product mod `p` (proved via product = product of bijection on `[0, m)`)
  have hbij_prod : ∀ (n : Nat) (f : Nat → Nat) (σ σinv : Nat → Nat),
      (∀ i, i < n → σ i < n) → (∀ j, j < n → σinv j < n) →
      (∀ i, i < n → σinv (σ i) = i) → (∀ j, j < n → σ (σinv j) = j) →
      prodRangeNat (fun i => f (σ i)) n = prodRangeNat f n := by
    intro n f σ σinv hσ hσi hLR hRL
    -- Prove by strong induction on `n`? Even simpler: swap two indices or prove `prodRangeNat (fun i => if σ i = j then f j else 1) n = f j`!
    have h1 : prodRangeNat (fun i => f (σ i)) n =
        prodRangeNat (fun i => prodRangeNat (fun j => if σ i = j then f j else 1) n) n := by
      apply prodRangeNat_congr; intro i hi
      have hδ : ∀ m, (σ i < m → prodRangeNat (fun j => if σ i = j then f j else 1) m = f (σ i)) ∧
                     (m ≤ σ i → prodRangeNat (fun j => if σ i = j then f j else 1) m = 1) := by
        intro m; induction m with
        | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
        | succ k ih =>
            constructor
            · intro hlt; simp only [prodRangeNat]
              by_cases heq : σ i = k
              · rw [ih.2 (by omega), Nat.one_mul]; simp [heq]
              · rw [ih.1 (by omega)]; simp [heq]
            · intro hle; simp only [prodRangeNat]
              have hne : σ i ≠ k := by omega
              rw [ih.2 (by omega)]; simp [hne]
      exact ((hδ n).1 (hσ i hi)).symm
    have hswap : ∀ (g : Nat → Nat → Nat) (r s : Nat),
        prodRangeNat (fun i => prodRangeNat (fun j => g i j) s) r =
        prodRangeNat (fun j => prodRangeNat (fun i => g i j) r) s := by
      intro g r s; induction r with
      | zero =>
          simp only [prodRangeNat]
          have h1s : ∀ t, prodRangeNat (fun _ => 1) t = 1 := by
            intro t; induction t with
            | zero => rfl
            | succ u ihu => simp [prodRangeNat, ihu]
          rw [h1s]
      | succ k ih =>
          simp only [prodRangeNat, ih]
          have hmul : ∀ (u v : Nat → Nat) (t : Nat),
              prodRangeNat (fun j => u j * v j) t = prodRangeNat u t * prodRangeNat v t := by
            intro u v t; induction t with
            | zero => simp [prodRangeNat]
            | succ w ihw => simp only [prodRangeNat, ihw]; ac_rfl
          exact (hmul _ _ s).symm
    rw [h1, hswap]
    apply prodRangeNat_congr; intro j hj
    have hδ3 : ∀ m, m ≤ n →
        (σinv j < m → prodRangeNat (fun i => if σ i = j then f j else 1) m = f j) ∧
        (m ≤ σinv j → prodRangeNat (fun i => if σ i = j then f j else 1) m = 1) := by
      intro m hm; induction m with
      | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
      | succ k ih =>
          have hkn : k < n := by omega
          have hk_iff : σ k = j ↔ k = σinv j :=
            ⟨fun heq => by rw [← heq, hLR k hkn], fun heq => by rw [heq, hRL j hj]⟩
          constructor
          · intro hlt; simp only [prodRangeNat]
            by_cases heq : k = σinv j
            · have hpos : σ k = j := hk_iff.mpr heq
              rw [(ih (by omega)).2 (by omega), Nat.one_mul]; simp [hpos]
            · have hneg : σ k ≠ j := fun h => heq (hk_iff.mp h)
              rw [(ih (by omega)).1 (by omega)]; simp [hneg]
          · intro hle; simp only [prodRangeNat]
            have hneg : σ k ≠ j := fun h => by have := hk_iff.mp h; omega
            rw [(ih (by omega)).2 (by omega)]; simp [hneg]
    exact (hδ3 n (Nat.le_refl n)).1 (hσi j hj)
  -- Apply bijection `σ i = (a * (i + 1)) % p - 1`, `σinv j = (ainv * (j + 1)) % p - 1`
  have hmul_nz : ∀ c x, c % p ≠ 0 → 0 < x → x < p → 0 < (c * x) % p := by
    intro c x hc hx1 hxp
    apply Classical.byContradiction; intro hz
    have hd : p ∣ c * x := Nat.dvd_of_mod_eq_zero (by omega)
    rcases prime_dvd_mul hp hd with hdc | hdx
    · exact hc (Nat.mod_eq_zero_of_dvd hdc)
    · have := Nat.le_of_dvd hx1 hdx; omega
  have hainv_nz : ainv % p ≠ 0 := by
    intro hz
    have : (a * ainv) % p = 0 := by rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
    omega
  let σ : Nat → Nat := fun i => (a * (i + 1)) % p - 1
  let σinv : Nat → Nat := fun j => (ainv * (j + 1)) % p - 1
  have hσ_lt : ∀ i, i < p - 1 → σ i < p - 1 := by
    intro i hi
    have hlt := Nat.mod_lt (a * (i + 1)) hp_pos
    have hpos := hmul_nz a (i + 1) ha (by omega) (by omega)
    simp only [σ]; omega
  have hσi_lt : ∀ j, j < p - 1 → σinv j < p - 1 := by
    intro j hj
    have hlt := Nat.mod_lt (ainv * (j + 1)) hp_pos
    have hpos := hmul_nz ainv (j + 1) hainv_nz (by omega) (by omega)
    simp only [σinv]; omega
  have hLR : ∀ i, i < p - 1 → σinv (σ i) = i := by
    intro i hi
    have hpos := hmul_nz a (i + 1) ha (by omega) (by omega)
    have hadd : σ i + 1 = (a * (i + 1)) % p := by simp only [σ]; omega
    simp only [σinv, hadd]
    have hmod : (ainv * ((a * (i + 1)) % p)) % p = i + 1 := by
      calc (ainv * ((a * (i + 1)) % p)) % p
          = (ainv * (a * (i + 1))) % p := mul_mod_right_eq _ _ _
        _ = ((a * ainv) * (i + 1)) % p := by congr 1; ac_rfl
        _ = ((a * ainv) % p * (i + 1)) % p := (mul_mod_left_eq _ _ _).symm
        _ = (1 * (i + 1)) % p := by rw [hainv_mul]
        _ = (i + 1) % p := by rw [Nat.one_mul]
        _ = i + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]; omega
  have hRL : ∀ j, j < p - 1 → σ (σinv j) = j := by
    intro j hj
    have hpos := hmul_nz ainv (j + 1) hainv_nz (by omega) (by omega)
    have hadd : σinv j + 1 = (ainv * (j + 1)) % p := by simp only [σinv]; omega
    simp only [σ, hadd]
    have hmod : (a * ((ainv * (j + 1)) % p)) % p = j + 1 := by
      calc (a * ((ainv * (j + 1)) % p)) % p
          = (a * (ainv * (j + 1))) % p := mul_mod_right_eq _ _ _
        _ = ((a * ainv) * (j + 1)) % p := by congr 1; ac_rfl
        _ = ((a * ainv) % p * (j + 1)) % p := (mul_mod_left_eq _ _ _).symm
        _ = (1 * (j + 1)) % p := by rw [hainv_mul]
        _ = (j + 1) % p := by rw [Nat.one_mul]
        _ = j + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]; omega
  have hF_eq : (a ^ (p - 1) * F) % p = F % p := by
    rw [← prodRangeNat_mul_left a (fun i => i + 1) (p - 1)]
    have h1 := hprod_mod (fun i => a * (i + 1)) (fun i => σ i + 1) (p - 1) (fun i hi => by
      have hpos := hmul_nz a (i + 1) ha (by omega) (by omega)
      have hlt := Nat.mod_lt (a * (i + 1)) hp_pos
      have hadd : σ i + 1 = (a * (i + 1)) % p := by simp only [σ]; omega
      rw [hadd, Nat.mod_mod])
    rw [h1, hbij_prod (p - 1) (fun i => i + 1) σ σinv hσ_lt hσi_lt hLR hRL]
  -- Cancel `F` (`gcd p F = 1`)!
  have hF_coprime : Nat.gcd p F = 1 := by
    have haux : ∀ m, m ≤ p - 1 → Nat.gcd p (prodRangeNat (fun i => i + 1) m) = 1 := by
      intro m; induction m with
      | zero => intro _; simp [prodRangeNat]
      | succ k ih =>
          intro hk
          simp only [prodRangeNat]
          apply coprime_mul_of_coprime (ih (by omega))
          rcases gcd_eq_one_or_dvd_of_prime (a := k + 1) hp with h | hd
          · exact h
          · exfalso; have := Nat.le_of_dvd (by omega) hd; omega
    exact haux (p - 1) (Nat.le_refl _)
  -- Since `p ∣ F * (a^(p-1) - 1)` (Wait: `a^(p-1) ≥ 1`), `p ∣ a^(p-1) - 1`!
  have hapos : 1 ≤ a ^ (p - 1) := by
    have ha1 : 0 < a := by
      apply Classical.byContradiction; intro h0
      have hz : a = 0 := by omega
      subst hz; exact ha (Nat.zero_mod p)
    exact Nat.pow_pos ha1
  have hdvd : p ∣ F * (a ^ (p - 1) - 1) := by
    apply Nat.dvd_of_mod_eq_zero
    have h1 : F * (a ^ (p - 1) - 1) + F = a ^ (p - 1) * F := by
      calc F * (a ^ (p - 1) - 1) + F = F * (a ^ (p - 1) - 1) + F * 1 := by rw [Nat.mul_one]
        _ = F * ((a ^ (p - 1) - 1) + 1) := (Nat.mul_add _ _ _).symm
        _ = F * a ^ (p - 1) := by congr 1; omega
        _ = a ^ (p - 1) * F := Nat.mul_comm _ _
    have h2 : (F * (a ^ (p - 1) - 1) + F) % p = (0 + F) % p := by
      rw [h1, Nat.zero_add]; exact hF_eq
    have h3 : (F * (a ^ (p - 1) - 1)) % p = 0 % p := by
      have hm1 := congrArg (fun u => (u + (p - F % p)) % p) h2
      have hFlt := Nat.mod_lt F hp_pos
      have hL : ((F * (a ^ (p - 1) - 1) + F) % p + (p - F % p)) % p = (F * (a ^ (p - 1) - 1)) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
            Nat.add_mod (F * (a ^ (p - 1) - 1)) (F + (p - F % p)),
            Nat.add_mod F (p - F % p)]
        have hsum : F % p + (p - F % p) % p = p ∨ F % p = 0 := by
          by_cases hz : F % p = 0
          · exact Or.inr hz
          · exact Or.inl (by rw [Nat.mod_eq_of_lt (by omega : p - F % p < p)]; omega)
        rcases hsum with hsum | hz
        · rw [hsum, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
        · rw [hz, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
      have hR : ((0 + F) % p + (p - F % p)) % p = 0 := by
        rw [Nat.zero_add]
        have hsum : F % p + (p - F % p) = p := by omega
        rw [hsum, Nat.mod_self]
      rw [hL, hR] at hm1; exact hm1
    simpa using h3
  have hdvd1 : p ∣ a ^ (p - 1) - 1 := dvd_of_gcd_one_dvd_mul hF_coprime hdvd
  obtain ⟨q, hq⟩ := hdvd1
  have haeq : a ^ (p - 1) = 1 + p * q := by omega
  rw [haeq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := hp.1; omega)]

/-- **Non-Square `(-1)` for Every Prime `p ≡ 3 (mod 4)` (`neg_one_not_square_mod_prime_3mod4`):**
    If `IsPrimeNat p` and `p % 4 = 3`, there is NO `x : Nat` with `x * x % p = p - 1`. -/
theorem neg_one_not_square_mod_prime_3mod4 {p : Nat} (hp : IsPrimeNat p) (hp3 : p % 4 = 3) :
    ∀ x : Nat, x * x % p ≠ p - 1 := by
  intro x hsq
  have hp_ge3 : 3 ≤ p := by have := hp.1; omega
  have hx_nz : x % p ≠ 0 := by
    intro hz
    have : x * x % p = 0 := by rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
    omega
  have hflt := fermat_little_theorem hp hx_nz
  let k := (p - 1) / 2
  have hk_odd : k % 2 = 1 := by omega
  have hp1 : p - 1 = 2 * k := by omega
  have hpow_eq : x ^ (p - 1) % p = (p - 1) ^ k % p := by
    have haux : ∀ m, (x * x) ^ m % p = (p - 1) ^ m % p := by
      intro m; induction m with
      | zero => rfl
      | succ r ih =>
          rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, hsq, ← mul_mod_right_eq, ← Nat.mul_mod]
    calc x ^ (p - 1) % p = x ^ (2 * k) % p := by rw [hp1]
      _ = (x * x) ^ k % p := by rw [Nat.pow_mul, Nat.pow_two]
      _ = (p - 1) ^ k % p := haux k
  have hneg_pow : (p - 1) ^ k % p = p - 1 := by
    have h2 : (p - 1) ^ 2 % p = 1 := by
      have hmul : (p - 1) * (p - 1) = (p - 2) * p + 1 := by
        have h1 : (p - 1) * (p - 1) + 2 * p = p * p + 1 := by
          have e1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := Int.natCast_sub (by omega)
          have hI : (((p - 1) * (p - 1) + 2 * p : Nat) : Int) = ((p * p + 1 : Nat) : Int) := by
            rw [Int.natCast_add, Int.natCast_mul, Int.natCast_add, Int.natCast_mul, e1, Int.sub_mul, Int.mul_sub]
            omega
          exact Int.ofNat.inj hI
        have h2' : (p - 2) * p + 2 * p = p * p := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      rw [Nat.pow_two, hmul, Nat.mul_comm (p - 2) p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hodd : ∀ m, (p - 1) ^ (2 * m + 1) % p = p - 1 := by
      intro m; induction m with
      | zero => simp [Nat.mod_eq_of_lt (by omega : p - 1 < p)]
      | succ r ih =>
          have heq : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
          rw [heq, Nat.pow_add, Nat.mul_mod, ih, h2, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]
    have hk_eq : k = 2 * (k / 2) + 1 := by omega
    rw [hk_eq]; exact hodd (k / 2)
  rw [hpow_eq, hneg_pow] at hflt
  omega

/-- **Paley Tournament Anti-Symmetry (`paley_tournament_antisymmetry`):**
    For EVERY prime `p ≡ 3 (mod 4)` and EVERY `a` with `a % p ≠ 0`,
    `a` and `-a (mod p)` CANNOT both be quadratic residues mod `p`. -/
theorem paley_tournament_antisymmetry {p a : Nat} (hp : IsPrimeNat p) (hp3 : p % 4 = 3)
    (ha : a % p ≠ 0) :
    ¬((∃ x, x * x % p = a % p) ∧ (∃ y, y * y % p = (p - a % p) % p)) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  have hp_pos : 0 < p := by have := hp.1; omega
  have hx_nz : x % p ≠ 0 := by
    intro hz; have : x * x % p = 0 := by rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
    omega
  have hgx : Nat.gcd p x = 1 := by
    rcases gcd_eq_one_or_dvd_of_prime (a := x) hp with h | hd
    · exact h
    · exfalso; exact hx_nz (Nat.mod_eq_zero_of_dvd hd)
  obtain ⟨u, v, huv⟩ := int_bezout p x
  rw [hgx] at huv
  let xinv : Nat := Int.toNat (v % (p : Int))
  have hxinv_int : (xinv : Int) = v % (p : Int) := Int.toNat_of_nonneg (Int.emod_nonneg v (by omega))
  have hxinv_mul : (x * xinv) % p = 1 := by
    have h1 : ((x * xinv : Nat) : Int) % (p : Int) = 1 % (p : Int) := by
      rw [Int.natCast_mul, hxinv_int, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have h2 : (x : Int) * v = 1 - u * (p : Int) := by
        have : v * (x : Int) = (x : Int) * v := Int.mul_comm _ _; omega
      rw [h2, Int.sub_emod, Int.mul_emod_left, Int.sub_zero, Int.emod_emod]
    have h2 : (1 : Int) % (p : Int) = (1 : Int) := Int.emod_eq_of_lt (by omega) (by have := hp.1; omega)
    rw [h2, ← Int.natCast_emod] at h1
    exact Int.ofNat.inj h1
  -- `(y * xinv)^2 ≡ (p - a) * a^{-1} ≡ p - 1 (mod p)`!
  have hsq_neg1 : ((y * xinv) * (y * xinv)) % p = p - 1 := by
    have h1 : ((y * xinv) * (y * xinv)) % p = ((p - a % p) * (xinv * xinv)) % p := by
      calc ((y * xinv) * (y * xinv)) % p
          = ((y * y) * (xinv * xinv)) % p := by congr 1; ac_rfl
        _ = ((y * y) % p * (xinv * xinv)) % p := (mul_mod_left_eq _ _ _).symm
        _ = ((p - a % p) % p * (xinv * xinv)) % p := by rw [hy]
        _ = ((p - a % p) * (xinv * xinv)) % p := mul_mod_left_eq _ _ _
    have h2 : ((a % p) * (xinv * xinv)) % p = 1 := by
      calc ((a % p) * (xinv * xinv)) % p
          = ((x * x) % p * (xinv * xinv)) % p := by rw [← hx]
        _ = ((x * x) * (xinv * xinv)) % p := mul_mod_left_eq _ _ _
        _ = ((x * xinv) * (x * xinv)) % p := by congr 1; ac_rfl
        _ = (((x * xinv) % p) * ((x * xinv) % p)) % p := Nat.mul_mod _ _ _
        _ = (1 * 1) % p := by rw [hxinv_mul]
        _ = 1 := Nat.mod_eq_of_lt (by have := hp.1; omega)
    have h3 : ((p - a % p) * (xinv * xinv) + (a % p) * (xinv * xinv)) % p = 0 := by
      rw [← Nat.add_mul]
      have halt : a % p < p := Nat.mod_lt a hp_pos
      have hsum : p - a % p + a % p = p := by omega
      rw [hsum, Nat.mul_mod_right]
    rw [h1]
    have hmod : (((p - a % p) * (xinv * xinv)) % p + ((a % p) * (xinv * xinv)) % p) % p = 0 := by
      rwa [← Nat.add_mod]
    rw [h2] at hmod
    have hlt := Nat.mod_lt ((p - a % p) * (xinv * xinv)) hp_pos
    by_cases htop : ((p - a % p) * (xinv * xinv)) % p + 1 < p
    · rw [Nat.mod_eq_of_lt htop] at hmod; omega
    · omega
  exact neg_one_not_square_mod_prime_3mod4 hp hp3 (y * xinv) hsq_neg1

/-! ## 2. Paley Chains & `$p$-adic` Ranked-Block Lifting in `ℤ/p^{2e}ℤ` -/

/-- A Paley chain `C` mod `p`: every forward difference `C[j] - C[i]` (`i < j`) is a quadratic
    non-residue (and in particular nonzero) mod `p`. -/
def IsPaleyChain (p : Nat) (C : List Nat) : Prop :=
  2 ≤ p ∧
  (∀ x ∈ C, x < p) ∧
  (∀ i j, i < j → j < C.length → ∀ y, y < p → (C.getD i 0 + y * y) % p ≠ C.getD j 0)

def checkPaleyChain (p : Nat) (C : List Nat) : Bool :=
  decide (2 ≤ p) &&
  C.all (fun x => decide (x < p)) &&
  (List.range C.length).all (fun i =>
    (List.range C.length).all (fun j =>
      if i < j then
        (List.range p).all (fun y => decide ((C.getD i 0 + y * y) % p != C.getD j 0))
      else true))

theorem checkPaleyChain_sound (p : Nat) (C : List Nat) (h : checkPaleyChain p C = true) :
    IsPaleyChain p C := by
  unfold checkPaleyChain at h
  have h12 := (Bool.and_eq_true _ _).mp h
  have h1 := (Bool.and_eq_true _ _).mp h12.1
  refine ⟨of_decide_eq_true h1.1, ?_, ?_⟩
  · intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp h1.2 x hx)
  · intro i j hij hj y hy
    have hi_rng := List.all_eq_true.mp h12.2 i (List.mem_range.mpr (by omega))
    have hj_rng := List.all_eq_true.mp hi_rng j (List.mem_range.mpr hj)
    simp only [hij, ↓reduceIte] at hj_rng
    have hy_rng := List.all_eq_true.mp hj_rng y (List.mem_range.mpr hy)
    have hne := of_decide_eq_true hy_rng
    exact fun heq => by rw [heq] at hne; simp at hne

def chainIdx (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if y == x then 0 else chainIdx x ys + 1

theorem chainIdx_spec {x : Nat} {C : List Nat} (hx : x ∈ C) :
    chainIdx x C < C.length ∧ C.getD (chainIdx x C) 0 = x := by
  induction C with
  | nil => cases hx
  | cons y ys ih =>
      simp only [chainIdx, List.length_cons]
      by_cases heq : y = x
      · subst heq; simp
      · have hne : (y == x) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hx with rfl | htail
        · exact (heq rfl).elim
        · obtain ⟨h1, h2⟩ := ih htail
          exact ⟨by omega, h2⟩

theorem paley_chain_rank_drop {p : Nat} {C : List Nat} (hC : IsPaleyChain p C)
    {a b s : Nat} (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b)
    (hsq : (a + s * s) % p = b) :
    chainIdx b C < chainIdx a C := by
  obtain ⟨hia_lt, hia_get⟩ := chainIdx_spec ha
  obtain ⟨hib_lt, hib_get⟩ := chainIdx_spec hb
  apply Classical.byContradiction; intro hge
  by_cases heq : chainIdx a C = chainIdx b C
  · rw [← hia_get, ← hib_get, heq] at hne; exact hne rfl
  · have hlt : chainIdx a C < chainIdx b C := by omega
    have hp_pos : 0 < p := by have := hC.1; omega
    have hy := hC.2.2 (chainIdx a C) (chainIdx b C) hlt hib_lt (s % p) (Nat.mod_lt s hp_pos)
    rw [hia_get, hib_get] at hy
    have hmod : (a + s % p * (s % p)) % p = (a + s * s) % p := by
      rw [Nat.add_mod, Nat.mul_mod (s % p), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [hmod] at hy
    exact hy hsq

/-- `$p$-adic` ranked-block membership: `x < p^(2*e)` with every even base-`p` digit in `C`. -/
def inPadicBlock (p : Nat) (C : List Nat) : Nat → Nat → Bool
  | 0, x => decide (x = 0)
  | e + 1, x => decide (x < p ^ (2 * (e + 1))) && C.contains (x % p) && inPadicBlock p C e (x / (p * p))

/-- Reverse-lexicographic base-`t` `$p$-adic` rank `∈ [0, |C|^e)`. -/
def padicRank (p : Nat) (C : List Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | e + 1, x => chainIdx (x % p) C * C.length ^ e + padicRank p C e (x / (p * p))

theorem padicRank_lt (p : Nat) (C : List Nat) (_hC : 0 < C.length) (e x : Nat)
    (hx : inPadicBlock p C e x = true) :
    padicRank p C e x < C.length ^ e := by
  induction e generalizing x with
  | zero => simp [padicRank]
  | succ k ih =>
      simp only [inPadicBlock] at hx
      have h12 := (Bool.and_eq_true _ _).mp hx
      have h1 := (Bool.and_eq_true _ _).mp h12.1
      have hmem : x % p ∈ C := List.contains_iff_mem.mp h1.2
      have hidx := (chainIdx_spec hmem).1
      have hrec := ih (x / (p * p)) h12.2
      simp only [padicRank, Nat.pow_succ, Nat.mul_comm (C.length ^ k) C.length]
      have hmul : (chainIdx (x % p) C + 1) * C.length ^ k ≤ C.length * C.length ^ k :=
        Nat.mul_le_mul_right _ hidx
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega

/-- **Krachun `$p$-adic` Ranked-Block Lifting Lemma (`padic_ranked_block_lemma`):**
    If `x, y ∈ S_{p, e}` (`inPadicBlock p C e`) satisfy `(x + s^2) ≡ y (mod p^{2e})`
    and `x ≠ y`, then strictly `padicRank p C e y < padicRank p C e x`! -/
theorem padic_ranked_block_lemma {p : Nat} {C : List Nat}
    (hp : IsPrimeNat p) (hC : IsPaleyChain p C) (e : Nat) :
    ∀ x y s, inPadicBlock p C e x = true → inPadicBlock p C e y = true →
      (x + s * s) % p ^ (2 * e) = y % p ^ (2 * e) →
      x ≠ y →
      padicRank p C e y < padicRank p C e x := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hp2_pos : 0 < p * p := Nat.mul_pos hp_pos hp_pos
  induction e with
  | zero =>
      intro x y _ hx hy _ hne
      simp only [inPadicBlock, decide_eq_true_eq] at hx hy
      omega
  | succ k ih =>
      intro x y s hx hy hcong hne
      simp only [inPadicBlock] at hx hy
      have hx12 := (Bool.and_eq_true _ _).mp hx
      have hx1 := (Bool.and_eq_true _ _).mp hx12.1
      have hy12 := (Bool.and_eq_true _ _).mp hy
      have hy1 := (Bool.and_eq_true _ _).mp hy12.1
      have hx_mem : x % p ∈ C := List.contains_iff_mem.mp hx1.2
      have hy_mem : y % p ∈ C := List.contains_iff_mem.mp hy1.2
      have hC_pos : 0 < C.length := by
        cases hCl : C with
        | nil => rw [hCl] at hx_mem; cases hx_mem
        | cons _ _ => simp
      have hpow_split : p ^ (2 * (k + 1)) = (p * p) * p ^ (2 * k) := by
        have : 2 * (k + 1) = 2 + 2 * k := by omega
        rw [this, Nat.pow_add, Nat.pow_two]
      have hpow_p : p ∣ p ^ (2 * (k + 1)) := ⟨p * p ^ (2 * k), by rw [hpow_split]; ac_rfl⟩
      have hpow_p2 : (p * p) ∣ p ^ (2 * (k + 1)) := ⟨p ^ (2 * k), hpow_split⟩
      have hmod_p : (x + s * s) % p = y % p := by
        have h1 := congrArg (· % p) hcong
        rwa [Nat.mod_mod_of_dvd _ hpow_p, Nat.mod_mod_of_dvd _ hpow_p] at h1
      by_cases hmod_eq : x % p = y % p
      · -- Case 1: Same even digit mod `p` ⇒ `p ∣ s` ⇒ `p^2 ∣ s^2` ⇒ same digit mod `p^2`, drop to `k`!
        have hs_dvd_sq : p ∣ s * s := by
          apply Nat.dvd_of_mod_eq_zero
          have h1 : (x % p + (s * s) % p) % p = y % p := by rwa [← Nat.add_mod]
          rw [hmod_eq] at h1
          have hylt := Nat.mod_lt y hp_pos
          have hslt := Nat.mod_lt (s * s) hp_pos
          by_cases hsum : y % p + (s * s) % p < p
          · rw [Nat.mod_eq_of_lt hsum] at h1; omega
          · have hsub : (y % p + (s * s) % p) % p = y % p + (s * s) % p - p := by
              have e1 : y % p + (s * s) % p = (y % p + (s * s) % p - p) + p := by omega
              calc (y % p + (s * s) % p) % p
                  = ((y % p + (s * s) % p - p) + p) % p := by rw [← e1]
                _ = (y % p + (s * s) % p - p) % p := Nat.add_mod_right _ _
                _ = y % p + (s * s) % p - p := Nat.mod_eq_of_lt (by omega)
            rw [hsub] at h1; omega
        have hs_dvd : p ∣ s := prime_dvd_of_dvd_sq hp hs_dvd_sq
        obtain ⟨s', rfl⟩ := hs_dvd
        have hmod_p2 : x % (p * p) = y % (p * p) := by
          have h1 := congrArg (· % (p * p)) hcong
          rw [Nat.mod_mod_of_dvd _ hpow_p2, Nat.mod_mod_of_dvd _ hpow_p2] at h1
          have hsq_p2 : p * s' * (p * s') = (p * p) * (s' * s') := by ac_rfl
          rw [hsq_p2, Nat.add_mul_mod_self_left] at h1
          exact h1
        have hdiv_ne : x / (p * p) ≠ y / (p * p) := by
          intro heq
          have ex := Nat.div_add_mod x (p * p)
          have ey := Nat.div_add_mod y (p * p)
          rw [heq, hmod_p2] at ex; omega
        have hdiv_cong : (x / (p * p) + s' * s') % p ^ (2 * k) = (y / (p * p)) % p ^ (2 * k) := by
          have h1 : (x + p * s' * (p * s')) / (p * p) % p ^ (2 * k) =
                    (y / (p * p)) % p ^ (2 * k) := by
            have hd := congrArg (· / (p * p)) hcong
            rw [hpow_split, Nat.mul_comm (p * p), Nat.mod_mul_left_div_self, Nat.mod_mul_left_div_self] at hd
            exact hd
          have hsq_p2 : p * s' * (p * s') = (p * p) * (s' * s') := by ac_rfl
          rw [hsq_p2, Nat.add_mul_div_left _ _ hp2_pos] at h1
          exact h1
        have hdrop := ih (x / (p * p)) (y / (p * p)) s' hx12.2 hy12.2 hdiv_cong hdiv_ne
        simp only [padicRank, hmod_eq]; omega
      · -- Case 2: Different even digits mod `p` ⇒ Paley chain forces strict drop at top rank digit!
        have hmod_p' : (x % p + s * s) % p = y % p := by
          rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hidx_drop := paley_chain_rank_drop hC hx_mem hy_mem hmod_eq hmod_p'
        have hrec_lt := padicRank_lt p C hC_pos k (y / (p * p)) hy12.2
        simp only [padicRank]
        have hmul : (chainIdx (y % p) C + 1) * C.length ^ k ≤ chainIdx (x % p) C * C.length ^ k :=
          Nat.mul_le_mul_right _ hidx_drop
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega

/-- Exact cardinality `|S_{p,e}| = (|C| * p) ^ e`. -/
theorem padic_block_card (p : Nat) (C : List Nat) (hC : IsPaleyChain p C) (e : Nat) :
    countRange (inPadicBlock p C e) (p ^ (2 * e)) = (C.length * p) ^ e := by
  have hp_pos : 0 < p := by have := hC.1; omega
  have hp2_pos : 0 < p * p := Nat.mul_pos hp_pos hp_pos
  have hC_count : countRange (fun u => C.contains u) p = C.length := by
    have hnodup : ∀ i j, i < j → j < C.length → C.getD i 0 ≠ C.getD j 0 := by
      intro i j hij hj heq
      have h0 := hC.2.2 i j hij hj 0 hp_pos
      rw [Nat.mul_zero, Nat.add_zero, heq, Nat.mod_eq_of_lt (hC.2.1 _ (by
        have hmem : ∀ (L : List Nat) (idx : Nat), idx < L.length → L.getD idx 0 ∈ L := by
          intro L; induction L with
          | nil => intro _ h; simp at h
          | cons a as ihl =>
              intro idx hidx; cases idx with
              | zero => exact List.mem_cons_self ..
              | succ r => exact List.mem_cons_of_mem a (ihl r (by simp at hidx; omega))
        exact hmem C j hj))] at h0
      exact h0 rfl
    -- Induction on `C`: every element is `< p` and distinct from tail!
    have haux : ∀ (L : List Nat), (∀ x ∈ L, x < p) →
        (∀ i j, i < j → j < L.length → L.getD i 0 ≠ L.getD j 0) →
        countRange (fun u => L.contains u) p = L.length := by
      intro L; induction L with
      | nil => intro _ _; rw [countRange_eq_sumRangeNat]; simp [sumRangeNat_zero]
      | cons a as ih =>
          intro hlt hnd
          have ha_lt : a < p := hlt a (List.mem_cons_self ..)
          have ha_not : a ∉ as := by
            intro hmem
            have hidx := chainIdx_spec hmem
            have hne := hnd 0 (chainIdx a as + 1) (by omega) (by simp; omega)
            have h0 : (a :: as).getD 0 0 = a := rfl
            have h1 : (a :: as).getD (chainIdx a as + 1) 0 = as.getD (chainIdx a as) 0 := rfl
            rw [h0, h1, hidx.2] at hne; exact hne rfl
          have hsplit : ∀ m, countRange (fun u => (a :: as).contains u) m =
              countRange (fun u => as.contains u) m + (if a < m then 1 else 0) := by
            intro m; induction m with
            | zero => simp [countRange]
            | succ k ihk =>
                simp only [countRange, ihk]
                by_cases hka : k = a
                · subst hka
                  have hc1 : (k :: as).contains k = true := List.contains_iff_mem.mpr (List.mem_cons_self ..)
                  have hc2 : as.contains k = false := by
                    cases h : as.contains k with
                    | false => rfl
                    | true => exact (ha_not (List.contains_iff_mem.mp h)).elim
                  simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl k, Nat.lt_succ_self k]
                · have hiff : (a :: as).contains k = as.contains k := by
                    cases h1 : (a :: as).contains k with
                    | true =>
                        rcases List.mem_cons.mp (List.contains_iff_mem.mp h1) with rfl | hm
                        · exact (hka rfl).elim
                        · exact (List.contains_iff_mem.mpr hm).symm
                    | false =>
                        cases h2 : as.contains k with
                        | false => rfl
                        | true =>
                            have := List.contains_iff_mem.mpr (List.mem_cons_of_mem a (List.contains_iff_mem.mp h2))
                            rw [this] at h1; cases h1
                  have hlt_iff : (a < k + 1) ↔ (a < k) := by omega
                  simp only [hiff]
                  by_cases hlt' : a < k
                  · simp only [hlt', hlt_iff.mpr hlt', ↓reduceIte]; omega
                  · simp only [hlt', show ¬(a < k + 1) by omega, ↓reduceIte]; omega
          rw [hsplit p, ite_eq_left_of_eq_true _ _ (eq_true ha_lt),
              ih (fun x hx => hlt x (List.mem_cons_of_mem a hx))
                 (fun i j hij hj => hnd (i + 1) (j + 1) (by omega) (by simp at hj ⊢; omega))]
          rfl
    exact haux C hC.2.1 hnodup
  induction e with
  | zero => simp [countRange, inPadicBlock]
  | succ k ih =>
      have hpow : p ^ (2 * (k + 1)) = p ^ (2 * k) * (p * p) := by
        have : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [this, Nat.pow_add, Nat.pow_two]
      rw [hpow, countRange_eq_sumRangeNat, sumRangeNat_mul_split]
      have hinner : ∀ q, q < p ^ (2 * k) →
          sumRangeNat (fun r => if inPadicBlock p C (k + 1) (q * (p * p) + r) = true then 1 else 0) (p * p) =
          (if inPadicBlock p C k q = true then 1 else 0) * (C.length * p) := by
        intro q hq
        have hstep : ∀ r, r < p * p →
            inPadicBlock p C (k + 1) (q * (p * p) + r) = (C.contains (r % p) && inPadicBlock p C k q) := by
          intro r hr
          have hlt : q * (p * p) + r < p ^ (2 * (k + 1)) := by
            rw [hpow]
            have hm : (q + 1) * (p * p) ≤ p ^ (2 * k) * (p * p) := Nat.mul_le_mul_right _ hq
            rw [Nat.add_mul, Nat.one_mul] at hm; omega
          have hdiv : (q * (p * p) + r) / (p * p) = q := by
            rw [Nat.mul_comm q (p * p), Nat.mul_add_div hp2_pos, Nat.div_eq_of_lt hr, Nat.add_zero]
          have hmod : (q * (p * p) + r) % p = r % p := by
            have : q * (p * p) = (q * p) * p := by ac_rfl
            rw [this, Nat.mul_comm (q * p) p, Nat.mul_add_mod]
          simp only [inPadicBlock, hlt, decide_true, Bool.true_and, hdiv, hmod]
        have hcongr : sumRangeNat (fun r => if inPadicBlock p C (k + 1) (q * (p * p) + r) = true then 1 else 0) (p * p) =
            sumRangeNat (fun r => if (C.contains (r % p) && inPadicBlock p C k q) = true then 1 else 0) (p * p) :=
          sumRangeNat_congr (fun r hr => by rw [hstep r hr])
        rw [hcongr]
        cases hbk : inPadicBlock p C k q with
        | false => simp [sumRangeNat_zero]
        | true =>
            simp only [Bool.and_true, ↓reduceIte, Nat.one_mul]
            rw [sumRangeNat_mul_split]
            have hrow : ∀ v, v < p →
                sumRangeNat (fun u => if C.contains ((v * p + u) % p) = true then 1 else 0) p = C.length := by
              intro v _
              have hc : sumRangeNat (fun u => if C.contains ((v * p + u) % p) = true then 1 else 0) p =
                        sumRangeNat (fun u => if C.contains u = true then 1 else 0) p :=
                sumRangeNat_congr (fun u hu => by
                  rw [Nat.mul_comm v p, Nat.mul_add_mod, Nat.mod_eq_of_lt hu])
              rw [hc, ← countRange_eq_sumRangeNat, hC_count]
            rw [sumRangeNat_congr hrow, sumRangeNat_const, Nat.mul_comm]
      rw [sumRangeNat_congr hinner, sumRangeNat_mul_right,
          ← countRange_eq_sumRangeNat, ih, Nat.pow_succ]

/-! ## 3. Universal `k`-Prime CRT Bijection & Archimedean Top-Digit Rank-Sum Gluing -/

/-- Exact 2-modulus CRT count theorem (`crt_pair_count`): for coprime `m1, m2 > 0`,
    `countRange (fun x => P1 (x % m1) && P2 (x % m2)) (m1 * m2) = countRange P1 m1 * countRange P2 m2`. -/
theorem crt_pair_count {m1 m2 : Nat} (hm1 : 0 < m1) (hm2 : 0 < m2) (hcop : Nat.gcd m1 m2 = 1)
    (P1 P2 : Nat → Bool) :
    countRange (fun x => P1 (x % m1) && P2 (x % m2)) (m1 * m2) =
    countRange P1 m1 * countRange P2 m2 := by
  obtain ⟨u, v, huv⟩ := int_bezout m1 m2
  rw [hcop, Int.natCast_one] at huv
  let M := m1 * m2
  have hM_pos : 0 < M := Nat.mul_pos hm1 hm2
  -- Bijection `fwd x = (x % m1) * m2 + (x % m2)` on `[0, m1 * m2)` with explicit Bézout inverse!
  let fwd : Nat → Nat := fun x => (x % m1) * m2 + (x % m2)
  let inv : Nat → Nat := fun p =>
    let a := p / m2
    let b := p % m2
    Int.toNat (((a : Int) * (v * (m2 : Int)) + (b : Int) * (u * (m1 : Int))) % (M : Int))
  have hfwd_lt : ∀ x, x < M → fwd x < M := by
    intro x _
    have h1 := Nat.mod_lt x hm1
    have h2 := Nat.mod_lt x hm2
    have hm : (x % m1 + 1) * m2 ≤ m1 * m2 := Nat.mul_le_mul_right m2 h1
    rw [Nat.add_mul, Nat.one_mul] at hm; simp only [fwd]; omega
  have hinv_lt : ∀ p, p < M → inv p < M := by
    intro p _
    have hlt := Int.emod_lt_of_pos ((p / m2 : Nat) * (v * (m2 : Int)) + (p % m2 : Nat) * (u * (m1 : Int))) (by omega : (0 : Int) < (M : Int))
    simp only [inv]; omega
  have hinv_mods : ∀ p, p < M → inv p % m1 = p / m2 ∧ inv p % m2 = p % m2 := by
    intro p hp
    have ha_lt : p / m2 < m1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
    have hb_lt : p % m2 < m2 := Nat.mod_lt p hm2
    let raw : Int := ((p / m2 : Nat) : Int) * (v * (m2 : Int)) + ((p % m2 : Nat) : Int) * (u * (m1 : Int))
    have hinv_int : (inv p : Int) = raw % (M : Int) :=
      Int.toNat_of_nonneg (Int.emod_nonneg raw (by omega))
    have hm1_dvd : (m1 : Int) ∣ (M : Int) := ⟨(m2 : Int), by simp only [M, Int.natCast_mul]⟩
    have hm2_dvd : (m2 : Int) ∣ (M : Int) := ⟨(m1 : Int), by simp only [M, Int.natCast_mul, Int.mul_comm]⟩
    constructor
    · have h1 : ((inv p % m1 : Nat) : Int) = ((p / m2 : Nat) : Int) := by
        rw [Int.natCast_emod, hinv_int, Int.emod_emod_of_dvd _ hm1_dvd]
        have hraw1 : raw = ((p / m2 : Nat) : Int) + (m1 : Int) * (((p % m2 : Nat) : Int) * u - ((p / m2 : Nat) : Int) * u) := by
          have hv1 : v * (m2 : Int) = 1 - u * (m1 : Int) := by omega
          have e1 : ((p / m2 : Nat) : Int) * (u * (m1 : Int)) = (m1 : Int) * (((p / m2 : Nat) : Int) * u) := by ac_rfl
          have e2 : ((p % m2 : Nat) : Int) * (u * (m1 : Int)) = (m1 : Int) * (((p % m2 : Nat) : Int) * u) := by ac_rfl
          simp only [raw]
          rw [hv1, Int.mul_sub, Int.mul_one, Int.mul_sub (m1 : Int), e1, e2]; omega
        rw [hraw1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr ha_lt)]
      exact Int.ofNat.inj h1
    · have h2 : ((inv p % m2 : Nat) : Int) = ((p % m2 : Nat) : Int) := by
        rw [Int.natCast_emod, hinv_int, Int.emod_emod_of_dvd _ hm2_dvd]
        have hraw2 : raw = ((p % m2 : Nat) : Int) + (m2 : Int) * (((p / m2 : Nat) : Int) * v - ((p % m2 : Nat) : Int) * v) := by
          have hu1 : u * (m1 : Int) = 1 - v * (m2 : Int) := by omega
          have e1 : ((p % m2 : Nat) : Int) * (v * (m2 : Int)) = (m2 : Int) * (((p % m2 : Nat) : Int) * v) := by ac_rfl
          have e2 : ((p / m2 : Nat) : Int) * (v * (m2 : Int)) = (m2 : Int) * (((p / m2 : Nat) : Int) * v) := by ac_rfl
          simp only [raw]
          rw [hu1, Int.mul_sub, Int.mul_one, Int.mul_sub (m2 : Int), e1, e2]; omega
        rw [hraw2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hb_lt)]
      exact Int.ofNat.inj h2
  have hRL : ∀ p, p < M → fwd (inv p) = p := by
    intro p hp
    obtain ⟨h1, h2⟩ := hinv_mods p hp
    simp only [fwd, h1, h2, Nat.mul_comm _ m2]
    exact Nat.div_add_mod p m2
  have hLR : ∀ x, x < M → inv (fwd x) = x := by
    intro x hx
    have hlt := hfwd_lt x hx
    obtain ⟨h1, h2⟩ := hinv_mods (fwd x) hlt
    have hfd : fwd x / m2 = x % m1 := by
      simp only [fwd]; rw [Nat.mul_comm _ m2, Nat.mul_add_div hm2, Nat.div_eq_of_lt (Nat.mod_lt x hm2), Nat.add_zero]
    have hfm : fwd x % m2 = x % m2 := by
      simp only [fwd]; rw [Nat.mul_comm _ m2, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt x hm2)]
    rw [hfd] at h1; rw [hfm] at h2
    -- Two numbers `< m1 * m2` congruent mod `m1` and mod `m2` (coprime) are equal!
    have h1_int : (m1 : Int) ∣ ((inv (fwd x) : Int) - (x : Int)) := by
      have hm : (inv (fwd x) : Int) % (m1 : Int) = (x : Int) % (m1 : Int) := by
        rw [← Int.natCast_emod, ← Int.natCast_emod, h1]
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hm, Int.sub_self, Int.zero_emod])
    have h2_int : (m2 : Int) ∣ ((inv (fwd x) : Int) - (x : Int)) := by
      have hm : (inv (fwd x) : Int) % (m2 : Int) = (x : Int) % (m2 : Int) := by
        rw [← Int.natCast_emod, ← Int.natCast_emod, h2]
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hm, Int.sub_self, Int.zero_emod])
    have hd_abs : M ∣ Int.natAbs ((inv (fwd x) : Int) - (x : Int)) := by
      have hd1 : m1 ∣ Int.natAbs ((inv (fwd x) : Int) - (x : Int)) := Int.ofNat_dvd_left.mp h1_int
      have hd2 : m2 ∣ Int.natAbs ((inv (fwd x) : Int) - (x : Int)) := Int.ofNat_dvd_left.mp h2_int
      obtain ⟨k1, hk1⟩ := hd1
      rw [hk1] at hd2
      have hk2 : m2 ∣ k1 := dvd_of_gcd_one_dvd_mul (by rwa [Nat.gcd_comm]) hd2
      obtain ⟨k, rfl⟩ := hk2
      exact ⟨k, by rw [hk1]; simp only [M]; ac_rfl⟩
    have hlt_abs : Int.natAbs ((inv (fwd x) : Int) - (x : Int)) < M := by
      have hi := hinv_lt (fwd x) hlt; omega
    have hz : Int.natAbs ((inv (fwd x) : Int) - (x : Int)) = 0 := by
      apply Classical.byContradiction; intro hnz
      have := Nat.le_of_dvd (by omega) hd_abs; omega
    omega
  rw [countRange_eq_sumRangeNat]
  have hbij := sumRangeNat_eq_of_bij (n := M)
    (fun x => if (P1 (x % m1) && P2 (x % m2)) = true then 1 else 0)
    (fun p => if (P1 (p / m2) && P2 (p % m2)) = true then 1 else 0)
    fwd inv hfwd_lt hinv_lt hLR hRL
    (fun x _ => by
      have hfd : fwd x / m2 = x % m1 := by
        simp only [fwd]; rw [Nat.mul_comm _ m2, Nat.mul_add_div hm2, Nat.div_eq_of_lt (Nat.mod_lt x hm2), Nat.add_zero]
      have hfm : fwd x % m2 = x % m2 := by
        simp only [fwd]; rw [Nat.mul_comm _ m2, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt x hm2)]
      rw [hfd, hfm])
  rw [hbij]
  change sumRangeNat (fun p => if (P1 (p / m2) && P2 (p % m2)) = true then 1 else 0) (m1 * m2) = _
  rw [sumRangeNat_mul_split]
  have hcongr_p : sumRangeNat (fun a => sumRangeNat (fun b => if (P1 ((a * m2 + b) / m2) && P2 ((a * m2 + b) % m2)) = true then 1 else 0) m2) m1 =
      sumRangeNat (fun a => sumRangeNat (fun b => if (P1 a && P2 b) = true then 1 else 0) m2) m1 := by
    apply sumRangeNat_congr; intro a _; apply sumRangeNat_congr; intro b hb
    have hd : (a * m2 + b) / m2 = a := by
      rw [Nat.mul_comm a m2, Nat.mul_add_div hm2, Nat.div_eq_of_lt hb, Nat.add_zero]
    have hm : (a * m2 + b) % m2 = b := by
      rw [Nat.mul_comm a m2, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    rw [hd, hm]
  rw [hcongr_p]
  have hrow : ∀ a, a < m1 →
      sumRangeNat (fun b => if (P1 a && P2 b) = true then 1 else 0) m2 =
      (if P1 a = true then 1 else 0) * countRange P2 m2 := by
    intro a _; cases P1 a
    · simp [sumRangeNat_zero]
    · simp [countRange_eq_sumRangeNat]
  rw [sumRangeNat_congr hrow, sumRangeNat_mul_right, ← countRange_eq_sumRangeNat]

/-- Configuration for one prime factor in Krachun's multi-prime gluing. -/
structure PrimeBlockCfg where
  p : Nat
  C : List Nat
  e : Nat

def cfgsMod : List PrimeBlockCfg → Nat
  | [] => 1
  | c :: cs => c.p ^ (2 * c.e) * cfgsMod cs

def cfgsCard : List PrimeBlockCfg → Nat
  | [] => 1
  | c :: cs => (c.C.length * c.p) ^ c.e * cfgsCard cs

def cfgsRankBound : List PrimeBlockCfg → Nat
  | [] => 1
  | c :: cs => c.C.length ^ c.e + cfgsRankBound cs

def cfgsInCRT : List PrimeBlockCfg → Nat → Bool
  | [], _ => true
  | c :: cs, x => inPadicBlock c.p c.C c.e (x % c.p ^ (2 * c.e)) && cfgsInCRT cs x

def cfgsTotalRank : List PrimeBlockCfg → Nat → Nat
  | [], _ => 0
  | c :: cs, x => padicRank c.p c.C c.e (x % c.p ^ (2 * c.e)) + cfgsTotalRank cs x

def ValidCfgs : List PrimeBlockCfg → Prop
  | [] => True
  | c :: cs =>
      IsPrimeNat c.p ∧ IsPaleyChain c.p c.C ∧ 0 < c.C.length ∧
      (∀ c' ∈ cs, c.p ≠ c'.p) ∧ ValidCfgs cs

theorem cfgsMod_pos {cs : List PrimeBlockCfg} (hv : ValidCfgs cs) : 0 < cfgsMod cs := by
  induction cs with
  | nil => simp [cfgsMod]
  | cons c cs ih =>
      simp only [cfgsMod]
      exact Nat.mul_pos (Nat.pow_pos (by have := hv.1.1; omega)) (ih hv.2.2.2.2)

theorem cfgsMod_coprime_head {c : PrimeBlockCfg} {cs : List PrimeBlockCfg}
    (hv : ValidCfgs (c :: cs)) :
    Nat.gcd (c.p ^ (2 * c.e)) (cfgsMod cs) = 1 := by
  have haux : ∀ (L : List PrimeBlockCfg), ValidCfgs L → (∀ c' ∈ L, c.p ≠ c'.p) →
      Nat.gcd (c.p ^ (2 * c.e)) (cfgsMod L) = 1 := by
    intro L; induction L with
    | nil => intro _ _; simp [cfgsMod]
    | cons d ds ih =>
        intro hvL hne
        simp only [cfgsMod]
        apply coprime_mul_of_coprime
        · apply coprime_pow_both
          rcases gcd_eq_one_or_dvd_of_prime (a := d.p) hv.1 with h | hd
          · exact h
          · exfalso
            have hne' := hne d (List.mem_cons_self ..)
            have hle : c.p ≤ d.p := Nat.le_of_dvd (by have := hvL.1.1; omega) hd
            have hlt : c.p < d.p := by omega
            exact hvL.1.2 c.p (by have := hv.1.1; omega) hlt (Nat.mod_eq_zero_of_dvd hd)
        · exact ih hvL.2.2.2.2 (fun x hx => hne x (List.mem_cons_of_mem d hx))
  exact haux cs hv.2.2.2.2 hv.2.2.2.1

theorem cfgsInCRT_mod {cs : List PrimeBlockCfg} (x : Nat) :
    cfgsInCRT cs (x % cfgsMod cs) = cfgsInCRT cs x := by
  have haux : ∀ (L : List PrimeBlockCfg) (m : Nat), cfgsMod L ∣ m →
      cfgsInCRT L (x % m) = cfgsInCRT L x := by
    intro L; induction L with
    | nil => intro _ _; rfl
    | cons c cs ih =>
        intro m hd
        simp only [cfgsMod] at hd
        have hd1 : c.p ^ (2 * c.e) ∣ m := Nat.dvd_trans ⟨cfgsMod cs, rfl⟩ hd
        have hd2 : cfgsMod cs ∣ m := Nat.dvd_trans ⟨c.p ^ (2 * c.e), Nat.mul_comm _ _⟩ hd
        simp only [cfgsInCRT, Nat.mod_mod_of_dvd _ hd1, ih m hd2]
  exact haux cs (cfgsMod cs) (Nat.dvd_refl _)

/-- **Exact Multi-Prime CRT Block Cardinality (`crt_block_card_eq`):**
    `countRange (cfgsInCRT cs) (cfgsMod cs) = cfgsCard cs = ∏ (|C_i| * p_i)^{e_i}`. -/
theorem crt_block_card_eq (cs : List PrimeBlockCfg) (hv : ValidCfgs cs) :
    countRange (cfgsInCRT cs) (cfgsMod cs) = cfgsCard cs := by
  induction cs with
  | nil => simp [cfgsMod, cfgsCard, cfgsInCRT, countRange]
  | cons c cs ih =>
      simp only [cfgsMod, cfgsCard]
      have hm1 : 0 < c.p ^ (2 * c.e) := Nat.pow_pos (by have := hv.1.1; omega)
      have hm2 : 0 < cfgsMod cs := cfgsMod_pos hv.2.2.2.2
      have hcop := cfgsMod_coprime_head hv
      have hcongr : countRange (cfgsInCRT (c :: cs)) (c.p ^ (2 * c.e) * cfgsMod cs) =
          countRange (fun x => inPadicBlock c.p c.C c.e (x % c.p ^ (2 * c.e)) &&
            cfgsInCRT cs (x % cfgsMod cs)) (c.p ^ (2 * c.e) * cfgsMod cs) :=
        countRange_congr (fun x _ => by simp only [cfgsInCRT, cfgsInCRT_mod])
      rw [hcongr, crt_pair_count hm1 hm2 hcop, padic_block_card c.p c.C hv.2.1 c.e, ih hv.2.2.2.2]

theorem cfgsTotalRank_lt (cs : List PrimeBlockCfg) (hv : ValidCfgs cs) (x : Nat)
    (hx : cfgsInCRT cs x = true) :
    cfgsTotalRank cs x < cfgsRankBound cs := by
  induction cs with
  | nil => simp [cfgsTotalRank, cfgsRankBound]
  | cons c cs ih =>
      simp only [cfgsInCRT] at hx
      have h12 := (Bool.and_eq_true _ _).mp hx
      have h1 := padicRank_lt c.p c.C hv.2.2.1 c.e (x % c.p ^ (2 * c.e)) h12.1
      have h2 := ih hv.2.2.2.2 h12.2
      simp only [cfgsTotalRank, cfgsRankBound]; omega

theorem cfgsTotalRank_strict_drop (cs : List PrimeBlockCfg) (hv : ValidCfgs cs)
    (x y s : Nat) (hx_lt : x < cfgsMod cs) (hy_lt : y < cfgsMod cs)
    (hx : cfgsInCRT cs x = true) (hy : cfgsInCRT cs y = true)
    (hcong : (x + s * s) % cfgsMod cs = y % cfgsMod cs) (hne : x ≠ y) :
    cfgsTotalRank cs y < cfgsTotalRank cs x := by
  -- Prove both weak monotonicity (`≤`) and strict drop (`<`) when `x % M ≠ y % M`!
  have hgen : ∀ (L : List PrimeBlockCfg), ValidCfgs L →
      ∀ a b, cfgsInCRT L a = true → cfgsInCRT L b = true →
      (a + s * s) % cfgsMod L = b % cfgsMod L →
      cfgsTotalRank L b ≤ cfgsTotalRank L a ∧
      (a % cfgsMod L ≠ b % cfgsMod L → cfgsTotalRank L b < cfgsTotalRank L a) := by
    intro L; induction L with
    | nil =>
        intro _ a b _ _ _
        refine ⟨Nat.le_refl 0, fun hne' => ?_⟩
        exfalso; exact hne' (by simp [cfgsMod, Nat.mod_one])
    | cons c cs ih =>
        intro hvL a b ha hb hcg
        simp only [cfgsInCRT] at ha hb
        have ha12 := (Bool.and_eq_true _ _).mp ha
        have hb12 := (Bool.and_eq_true _ _).mp hb
        simp only [cfgsMod] at hcg
        have hd1 : c.p ^ (2 * c.e) ∣ c.p ^ (2 * c.e) * cfgsMod cs := ⟨cfgsMod cs, rfl⟩
        have hd2 : cfgsMod cs ∣ c.p ^ (2 * c.e) * cfgsMod cs := ⟨c.p ^ (2 * c.e), Nat.mul_comm _ _⟩
        have hcg1 : (a % c.p ^ (2 * c.e) + s * s) % c.p ^ (2 * c.e) = (b % c.p ^ (2 * c.e)) % c.p ^ (2 * c.e) := by
          have h1 := congrArg (· % c.p ^ (2 * c.e)) hcg
          rw [Nat.mod_mod_of_dvd _ hd1, Nat.mod_mod_of_dvd _ hd1] at h1
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mod_mod]; exact h1
        have hcg2 : (a + s * s) % cfgsMod cs = b % cfgsMod cs := by
          have h2 := congrArg (· % cfgsMod cs) hcg
          rwa [Nat.mod_mod_of_dvd _ hd2, Nat.mod_mod_of_dvd _ hd2] at h2
        obtain ⟨hrec_le, hrec_lt⟩ := ih hvL.2.2.2.2 a b ha12.2 hb12.2 hcg2
        have hhead_le : padicRank c.p c.C c.e (b % c.p ^ (2 * c.e)) ≤
                        padicRank c.p c.C c.e (a % c.p ^ (2 * c.e)) := by
          by_cases heq : a % c.p ^ (2 * c.e) = b % c.p ^ (2 * c.e)
          · rw [heq]; exact Nat.le_refl _
          · exact Nat.le_of_lt (padic_ranked_block_lemma hvL.1 hvL.2.1 c.e _ _ s ha12.1 hb12.1 hcg1 heq)
        simp only [cfgsTotalRank]
        refine ⟨Nat.add_le_add hhead_le hrec_le, fun hne_mod => ?_⟩
        by_cases heq1 : a % c.p ^ (2 * c.e) = b % c.p ^ (2 * c.e)
        · have hne2 : a % cfgsMod cs ≠ b % cfgsMod cs := by
            intro heq2
            apply hne_mod
            -- Coprime CRT uniqueness: `a ≡ b mod m1` and `a ≡ b mod m2` ⇒ `a ≡ b mod (m1 * m2)`!
            have hcop := cfgsMod_coprime_head hvL
            have hd_a : ((c.p ^ (2 * c.e) : Nat) : Int) ∣ ((a : Int) - (b : Int)) :=
              Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, heq1, Int.sub_self, Int.zero_emod])
            have hd_b : ((cfgsMod cs : Nat) : Int) ∣ ((a : Int) - (b : Int)) :=
              Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, heq2, Int.sub_self, Int.zero_emod])
            have h1 : c.p ^ (2 * c.e) ∣ Int.natAbs ((a : Int) - (b : Int)) := Int.ofNat_dvd_left.mp hd_a
            have h2 : cfgsMod cs ∣ Int.natAbs ((a : Int) - (b : Int)) := Int.ofNat_dvd_left.mp hd_b
            obtain ⟨k1, hk1⟩ := h1
            rw [hk1] at h2
            obtain ⟨k, rfl⟩ := dvd_of_gcd_one_dvd_mul (by rwa [Nat.gcd_comm]) h2
            let Mcur := c.p ^ (2 * c.e) * cfgsMod cs
            have hdM : (Mcur : Int) ∣ ((a : Int) - (b : Int)) := by
              have hnat : Mcur ∣ Int.natAbs ((a : Int) - (b : Int)) :=
                ⟨k, by rw [hk1]; simp only [Mcur]; ac_rfl⟩
              exact Int.ofNat_dvd_left.mpr hnat
            have hmodI : ((a : Int) - (b : Int)) % (Mcur : Int) = 0 :=
              Int.emod_eq_zero_of_dvd hdM
            have hmodEq : (a : Int) % (Mcur : Int) = (b : Int) % (Mcur : Int) := by
              have hposM_nat : 0 < Mcur := cfgsMod_pos hvL
              have hposM : (0 : Int) < (Mcur : Int) := Int.ofNat_lt.mpr hposM_nat
              have hlt1 := Int.emod_lt_of_pos (a : Int) hposM
              have hlt2 := Int.emod_lt_of_pos (b : Int) hposM
              have hnn1 := Int.emod_nonneg (a : Int) (Int.ne_of_gt hposM)
              have hnn2 := Int.emod_nonneg (b : Int) (Int.ne_of_gt hposM)
              rw [Int.sub_emod] at hmodI
              obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmodI
              have hq0 : q = 0 := by
                by_cases hqp : 1 ≤ q
                · have h1q : (Mcur : Int) * 1 ≤ (Mcur : Int) * q :=
                    Int.mul_le_mul_of_nonneg_left hqp (Int.le_of_lt hposM)
                  rw [Int.mul_one] at h1q; omega
                · by_cases hqn : q ≤ -1
                  · have h2q : (Mcur : Int) * q ≤ (Mcur : Int) * (-1) :=
                      Int.mul_le_mul_of_nonneg_left hqn (Int.le_of_lt hposM)
                    have hneg1 : (Mcur : Int) * (-1) = -(Mcur : Int) := Int.mul_neg_one _
                    rw [hneg1] at h2q; omega
                  · omega
              rw [hq0, Int.mul_zero] at hq; omega
            rw [← Int.natCast_emod, ← Int.natCast_emod] at hmodEq
            exact Int.ofNat.inj hmodEq
          have hlt2 := hrec_lt hne2; omega
        · have hlt1 := padic_ranked_block_lemma hvL.1 hvL.2.1 c.e _ _ s ha12.1 hb12.1 hcg1 heq1
          omega
  exact (hgen cs hv x y hx hy hcong).2 (by rwa [Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hy_lt])

/-- Square-difference-free predicate on `[0, N)`. -/
def SquareDiffFree (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y, x < y → y < N → A x = true → A y = true → ∀ s : Nat, x + s * s ≠ y

/-- **Universal Krachun Multi-Prime CRT + Archimedean Gluing Theorem (`krachun_glued_set_square_diff_free`):**
    Given ANY valid `k`-prime Paley chain configuration `cs`:
    Setting `N := cfgsMod cs * cfgsRankBound cs` and `A z := cfgsInCRT cs (z % M) ∧ z / M = cfgsTotalRank cs (z % M)`,
    1. `A` is **square-difference-free** on `[0, N)`, AND
    2. `countRange A N = cfgsCard cs = ∏ (|C_i| * p_i)^{e_i}` (ZERO pigeonhole loss!). -/
theorem krachun_glued_set_square_diff_free (cs : List PrimeBlockCfg) (hv : ValidCfgs cs) :
    let M := cfgsMod cs
    let N := M * cfgsRankBound cs
    let A : Nat → Bool := fun z => cfgsInCRT cs (z % M) && decide (z / M = cfgsTotalRank cs (z % M))
    SquareDiffFree N A ∧ countRange A N = cfgsCard cs := by
  intro M N A
  have hM_pos : 0 < M := cfgsMod_pos hv
  constructor
  · intro z1 z2 hz12 hz2 hA1 hA2 s hsq
    have h1 := (Bool.and_eq_true _ _).mp hA1
    have h2 := (Bool.and_eq_true _ _).mp hA2
    have hq1 : z1 / M = cfgsTotalRank cs (z1 % M) := of_decide_eq_true h1.2
    have hq2 : z2 / M = cfgsTotalRank cs (z2 % M) := of_decide_eq_true h2.2
    have hr1_lt : z1 % M < M := Nat.mod_lt z1 hM_pos
    have hr2_lt : z2 % M < M := Nat.mod_lt z2 hM_pos
    by_cases hrem : z1 % M = z2 % M
    · have hqeq : z1 / M = z2 / M := by rw [hq1, hq2, hrem]
      have e1 := Nat.div_add_mod z1 M
      have e2 := Nat.div_add_mod z2 M
      rw [hqeq, hrem] at e1; omega
    · have hcong : (z1 % M + s * s) % M = (z2 % M) % M := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsq, Nat.mod_mod]
      have hdrop := cfgsTotalRank_strict_drop cs hv (z1 % M) (z2 % M) s hr1_lt hr2_lt h1.1 h2.1 hcong hrem
      have e1 := Nat.div_add_mod z1 M
      have e2 := Nat.div_add_mod z2 M
      have hmul : M * (z2 / M + 1) ≤ M * (z1 / M) := Nat.mul_le_mul_left M (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
  · -- Exact cardinality via `sumRangeNat_mul_split` over `(q, r) ∈ [0, cfgsRankBound cs) × [0, M)`!
    rw [countRange_eq_sumRangeNat]
    have hcomm : N = cfgsRankBound cs * M := Nat.mul_comm _ _
    rw [hcomm, sumRangeNat_mul_split, sumRangeNat_swap]
    have hinner : ∀ r, r < M →
        sumRangeNat (fun q => if A (q * M + r) = true then 1 else 0) (cfgsRankBound cs) =
        if cfgsInCRT cs r = true then 1 else 0 := by
      intro r hr
      have hstep : ∀ q, q < cfgsRankBound cs →
          A (q * M + r) = (cfgsInCRT cs r && decide (q = cfgsTotalRank cs r)) := by
        intro q _
        have hd : (q * M + r) / M = q := by
          rw [Nat.mul_comm q M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr, Nat.add_zero]
        have hm : (q * M + r) % M = r := by
          rw [Nat.mul_comm q M, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        simp only [A, hd, hm]
      have hc : sumRangeNat (fun q => if A (q * M + r) = true then 1 else 0) (cfgsRankBound cs) =
                sumRangeNat (fun q => if (cfgsInCRT cs r && decide (q = cfgsTotalRank cs r)) = true then 1 else 0) (cfgsRankBound cs) :=
        sumRangeNat_congr (fun q hq => by rw [hstep q hq])
      rw [hc]
      cases hcrt : cfgsInCRT cs r with
      | false => simp [sumRangeNat_zero]
      | true =>
          simp only [Bool.true_and, ↓reduceIte]
          have hrk_lt := cfgsTotalRank_lt cs hv r hcrt
          have hdel : ∀ n, (cfgsTotalRank cs r < n → sumRangeNat (fun q => if decide (q = cfgsTotalRank cs r) = true then 1 else 0) n = 1) ∧
                           (n ≤ cfgsTotalRank cs r → sumRangeNat (fun q => if decide (q = cfgsTotalRank cs r) = true then 1 else 0) n = 0) := by
            intro n; induction n with
            | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
            | succ k ih =>
                constructor
                · intro h; simp only [sumRangeNat]
                  by_cases heq : k = cfgsTotalRank cs r
                  · rw [ih.2 (by omega)]; simp [heq]
                  · rw [ih.1 (by omega)]; simp [heq]
                · intro h; simp only [sumRangeNat]
                  have hne : k ≠ cfgsTotalRank cs r := by omega
                  rw [ih.2 (by omega)]; simp [hne]
          exact (hdel (cfgsRankBound cs)).1 hrk_lt
    rw [sumRangeNat_congr hinner, ← countRange_eq_sumRangeNat]
    exact crt_block_card_eq cs hv

/-! ## 4. Machine-Checked Certification of All 10 Krachun Paley Chains & Breaking Ruzsa's `3/4` Barrier -/

/-- Exact 10 Krachun Paley chains (`arXiv:2608.01325`, `α_* = 0.752796455874514 > 3/4`),
    oriented so every forward difference `C[j] - C[i]` (`i < j`) is a quadratic non-residue mod `p`. -/
def krachunChain3   : List Nat := [1, 0]
def krachunChain7   : List Nat := [2, 1, 0]
def krachunChain11  : List Nat := [5, 4, 1, 0]
def krachunChain19  : List Nat := [5, 7, 17, 1, 0]
def krachunChain23  : List Nat := [2, 13, 9, 1, 0]
def krachunChain31  : List Nat := [10, 9, 2, 5, 8, 1, 0]
def krachunChain43  : List Nat := [11, 14, 41, 16, 10, 1, 0]
def krachunChain59  : List Nat := [29, 20, 26, 4, 22, 17, 28, 1, 0]
def krachunChain71  : List Nat := [38, 49, 9, 30, 6, 20, 37, 1, 0]
def krachunChain103 : List Nat := [19, 93, 17, 61, 2, 92, 59, 29, 64, 1, 0]

def krachunCfgs (m : Nat) : List PrimeBlockCfg :=
  [ ⟨3,   krachunChain3,   1020 * m⟩,
    ⟨7,   krachunChain7,    645 * m⟩,
    ⟨11,  krachunChain11,   511 * m⟩,
    ⟨19,  krachunChain19,   440 * m⟩,
    ⟨23,  krachunChain23,   440 * m⟩,
    ⟨31,  krachunChain31,   364 * m⟩,
    ⟨43,  krachunChain43,   364 * m⟩,
    ⟨59,  krachunChain59,   322 * m⟩,
    ⟨71,  krachunChain71,   322 * m⟩,
    ⟨103, krachunChain103,  295 * m⟩ ]

/-- Certified primality and Paley-chain validity for all 10 Krachun primes (`0 native_decide`). -/
theorem krachunCfgs_valid (m : Nat) : ValidCfgs (krachunCfgs m) := by
  have hp3   : IsPrimeNat 3   := isPrimeNat_of_check 3   (by omega) (by decide)
  have hp7   : IsPrimeNat 7   := isPrimeNat_of_check 7   (by omega) (by decide)
  have hp11  : IsPrimeNat 11  := isPrimeNat_of_check 11  (by omega) (by decide)
  have hp19  : IsPrimeNat 19  := isPrimeNat_of_check 19  (by omega) (by decide)
  have hp23  : IsPrimeNat 23  := isPrimeNat_of_check 23  (by omega) (by decide)
  have hp31  : IsPrimeNat 31  := isPrimeNat_of_check 31  (by omega) (by decide)
  have hp43  : IsPrimeNat 43  := isPrimeNat_of_check 43  (by omega) (by decide)
  have hp59  : IsPrimeNat 59  := isPrimeNat_of_check 59  (by omega) (by decide)
  have hp71  : IsPrimeNat 71  := isPrimeNat_of_check 71  (by omega) (by decide)
  have hp103 : IsPrimeNat 103 := isPrimeNat_of_check 103 (by omega) (by decide)
  have hc3   : IsPaleyChain 3   krachunChain3   := checkPaleyChain_sound 3   krachunChain3   (by decide)
  have hc7   : IsPaleyChain 7   krachunChain7   := checkPaleyChain_sound 7   krachunChain7   (by decide)
  have hc11  : IsPaleyChain 11  krachunChain11  := checkPaleyChain_sound 11  krachunChain11  (by decide)
  have hc19  : IsPaleyChain 19  krachunChain19  := checkPaleyChain_sound 19  krachunChain19  (by decide)
  have hc23  : IsPaleyChain 23  krachunChain23  := checkPaleyChain_sound 23  krachunChain23  (by decide)
  have hc31  : IsPaleyChain 31  krachunChain31  := checkPaleyChain_sound 31  krachunChain31  (by decide)
  have hc43  : IsPaleyChain 43  krachunChain43  := checkPaleyChain_sound 43  krachunChain43  (by decide)
  have hc59  : IsPaleyChain 59  krachunChain59  := checkPaleyChain_sound 59  krachunChain59  (by decide)
  have hc71  : IsPaleyChain 71  krachunChain71  := checkPaleyChain_sound 71  krachunChain71  (by decide)
  have hc103 : IsPaleyChain 103 krachunChain103 := checkPaleyChain_sound 103 krachunChain103 (by decide)
  simp only [krachunCfgs, ValidCfgs]
  refine ⟨hp3, hc3, by decide, by intro c' hc'; simp at hc'; rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp,
          hp7, hc7, by decide, by intro c' hc'; simp at hc'; rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp,
          hp11, hc11, by decide, by intro c' hc'; simp at hc'; rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp,
          hp19, hc19, by decide, by intro c' hc'; simp at hc'; rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl <;> simp,
          hp23, hc23, by decide, by intro c' hc'; simp at hc'; rcases hc' with rfl|rfl|rfl|rfl|rfl <;> simp,
          hp31, hc31, by decide, by intro c' hc'; simp at hc'; rcases hc' with rfl|rfl|rfl|rfl <;> simp,
          hp43, hc43, by decide, by intro c' hc'; simp at hc'; rcases hc' with rfl|rfl|rfl <;> simp,
          hp59, hc59, by decide, by intro c' hc'; simp at hc'; rcases hc' with rfl|rfl <;> simp,
          hp71, hc71, by decide, by intro c' hc'; simp at hc'; rcases hc' with rfl; simp,
          hp103, hc103, by decide, (by intro c' hc'; cases hc'), trivial⟩

/-! ### Pure-`Nat` 20-Bit Interval Squaring Engine (Certifying `x^256` with `< 2^42` Ints!) -/

private def normLo (val exp : Nat) : Nat → Nat × Nat
  | 0 => (val, exp)
  | fuel + 1 => if val ≥ 2 ^ 21 then normLo (val / 2) (exp + 1) fuel else (val, exp)

private theorem normLo_sound (val exp fuel : Nat) :
    (normLo val exp fuel).1 * 2 ^ (normLo val exp fuel).2 ≤ val * 2 ^ exp := by
  induction fuel generalizing val exp with
  | zero => exact Nat.le_refl _
  | succ f ih =>
      simp only [normLo]
      split
      · refine Nat.le_trans (ih (val / 2) (exp + 1)) ?_
        rw [Nat.pow_succ]
        have hdiv : val / 2 * 2 ≤ val := Nat.div_mul_le_self val 2
        calc val / 2 * (2 ^ exp * 2) = (val / 2 * 2) * 2 ^ exp := by ac_rfl
          _ ≤ val * 2 ^ exp := Nat.mul_le_mul_right _ hdiv
      · exact Nat.le_refl _

private def normHi (val exp : Nat) : Nat → Nat × Nat
  | 0 => (val, exp)
  | fuel + 1 => if val ≥ 2 ^ 21 then normHi ((val + 1) / 2) (exp + 1) fuel else (val, exp)

private theorem normHi_sound (val exp fuel : Nat) :
    val * 2 ^ exp ≤ (normHi val exp fuel).1 * 2 ^ (normHi val exp fuel).2 := by
  induction fuel generalizing val exp with
  | zero => exact Nat.le_refl _
  | succ f ih =>
      simp only [normHi]
      split
      · refine Nat.le_trans ?_ (ih ((val + 1) / 2) (exp + 1))
        rw [Nat.pow_succ]
        have hdiv : val ≤ (val + 1) / 2 * 2 := by omega
        calc val * 2 ^ exp ≤ ((val + 1) / 2 * 2) * 2 ^ exp := Nat.mul_le_mul_right _ hdiv
          _ = (val + 1) / 2 * (2 ^ exp * 2) := by ac_rfl
      · exact Nat.le_refl _

private def sqLo : Nat → Nat → Nat → Nat × Nat
  | 0, val, exp => (val, exp)
  | r + 1, val, exp =>
      let p := normLo (val * val) (2 * exp) 30
      sqLo r p.1 p.2

private theorem sqLo_sound (r val exp : Nat) :
    (sqLo r val exp).1 * 2 ^ (sqLo r val exp).2 ≤ (val * 2 ^ exp) ^ (2 ^ r) := by
  induction r generalizing val exp with
  | zero => simp [sqLo]
  | succ r ih =>
      simp only [sqLo]
      let p := normLo (val * val) (2 * exp) 30
      have h1 : p.1 * 2 ^ p.2 ≤ (val * val) * 2 ^ (2 * exp) := normLo_sound _ _ _
      have h2 : (val * val) * 2 ^ (2 * exp) = (val * 2 ^ exp) ^ 2 := by
        rw [Nat.mul_pow, Nat.pow_two, ← Nat.pow_mul, Nat.mul_comm exp 2]
      have h3 : (p.1 * 2 ^ p.2) ^ (2 ^ r) ≤ ((val * 2 ^ exp) ^ 2) ^ (2 ^ r) :=
        Nat.pow_le_pow_left (by rw [← h2]; exact h1) (2 ^ r)
      rw [← Nat.pow_mul, Nat.mul_comm 2 (2 ^ r), ← Nat.pow_succ] at h3
      exact Nat.le_trans (ih p.1 p.2) h3

private def sqHi : Nat → Nat → Nat → Nat × Nat
  | 0, val, exp => (val, exp)
  | r + 1, val, exp =>
      let p := normHi (val * val) (2 * exp) 30
      sqHi r p.1 p.2

private theorem sqHi_sound (r val exp : Nat) :
    (val * 2 ^ exp) ^ (2 ^ r) ≤ (sqHi r val exp).1 * 2 ^ (sqHi r val exp).2 := by
  induction r generalizing val exp with
  | zero => simp [sqHi]
  | succ r ih =>
      simp only [sqHi]
      let p := normHi (val * val) (2 * exp) 30
      have h1 : (val * val) * 2 ^ (2 * exp) ≤ p.1 * 2 ^ p.2 := normHi_sound _ _ _
      have h2 : (val * val) * 2 ^ (2 * exp) = (val * 2 ^ exp) ^ 2 := by
        rw [Nat.mul_pow, Nat.pow_two, ← Nat.pow_mul, Nat.mul_comm exp 2]
      have h3 : ((val * 2 ^ exp) ^ 2) ^ (2 ^ r) ≤ (p.1 * 2 ^ p.2) ^ (2 ^ r) :=
        Nat.pow_le_pow_left (by rw [← h2]; exact h1) (2 ^ r)
      rw [← Nat.pow_mul, Nat.mul_comm 2 (2 ^ r), ← Nat.pow_succ] at h3
      exact Nat.le_trans h3 (ih p.1 p.2)

private theorem pow256_lower_of_cert (x L : Nat)
    (hchk : decide (2 ^ (L - (sqLo 8 x 0).2) ≤ (sqLo 8 x 0).1) = true)
    (hle : (sqLo 8 x 0).2 ≤ L) :
    2 ^ L ≤ x ^ 256 := by
  have hs := sqLo_sound 8 x 0
  generalize sqLo 8 x 0 = p at hchk hle hs
  have h1 : 2 ^ (L - p.2) ≤ p.1 := of_decide_eq_true hchk
  have h2 : 2 ^ L = 2 ^ (L - p.2) * 2 ^ p.2 := by
    rw [← Nat.pow_add]; congr 1; omega
  have h3 : (x * 2 ^ 0) ^ (2 ^ 8) = x ^ 256 := by
    rw [Nat.pow_zero, Nat.mul_one]
  rw [h3] at hs
  calc 2 ^ L = 2 ^ (L - p.2) * 2 ^ p.2 := h2
    _ ≤ p.1 * 2 ^ p.2 := Nat.mul_le_mul_right _ h1
    _ ≤ x ^ 256 := hs

private theorem pow256_upper_of_cert (x U : Nat)
    (hchk : decide ((sqHi 8 x 0).1 ≤ 2 ^ (U - (sqHi 8 x 0).2)) = true)
    (hle : (sqHi 8 x 0).2 ≤ U) :
    x ^ 256 ≤ 2 ^ U := by
  have hs := sqHi_sound 8 x 0
  generalize sqHi 8 x 0 = p at hchk hle hs
  have h1 : p.1 ≤ 2 ^ (U - p.2) := of_decide_eq_true hchk
  have h2 : 2 ^ U = 2 ^ (U - p.2) * 2 ^ p.2 := by
    rw [← Nat.pow_add]; congr 1; omega
  have h3 : (x * 2 ^ 0) ^ (2 ^ 8) = x ^ 256 := by
    rw [Nat.pow_zero, Nat.mul_one]
  rw [h3] at hs
  calc x ^ 256 ≤ p.1 * 2 ^ p.2 := hs
    _ ≤ 2 ^ (U - p.2) * 2 ^ p.2 := Nat.mul_le_mul_right _ h1
    _ = 2 ^ U := h2.symm

private theorem pow_lt_of_scaled {N C a b k d A B : Nat} (hN : 1 ≤ N)
    (hA : a * k + d = A) (hB : b * k = B)
    (h : N ^ A < C ^ B) : N ^ a < C ^ b := by
  subst hA; subst hB
  have h1 : N ^ (a * k) ≤ N ^ (a * k + d) := by
    rw [Nat.pow_add]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hN)
  have h2 : (N ^ a) ^ k < (C ^ b) ^ k := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    exact Nat.lt_of_le_of_lt h1 h
  apply Classical.byContradiction; intro hge
  exact Nat.not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) k) h2

/-- **Breaking Ruzsa's 42-Year-Old `3/4` Furstenberg–Sárközy Barrier Infinitely Often
    (`krachun_breaks_ruzsa_three_quarters_infinitely_often`):**
    For EVERY lower threshold `K : Nat`, there exists `N ≥ K` and a square-difference-free
    set `A ⊆ [0, N)` satisfying BOTH:
      1. `N ^ 752 < (countRange A N) ^ 1000` (exponent `> 0.752`), AND
      2. `N ^ 3 < (countRange A N) ^ 4` (beating Ruzsa's `3/4 = 0.75` barrier!).
    Proved completely in pure `Nat` with ZERO Mathlib, ZERO `Real`, ZERO `native_decide`! -/
theorem krachun_breaks_ruzsa_three_quarters_infinitely_often (K : Nat) :
    ∃ (N : Nat) (A : Nat → Bool),
      K ≤ N ∧
      SquareDiffFree N A ∧
      N ^ 752 < (countRange A N) ^ 1000 ∧
      N ^ 3 < (countRange A N) ^ 4 := by
  let m := K + 10
  have hm_ge : 10 ≤ m := by omega
  let cs := krachunCfgs m
  have hv : ValidCfgs cs := krachunCfgs_valid m
  obtain ⟨hsdf, hcard⟩ := krachun_glued_set_square_diff_free cs hv
  let M := cfgsMod cs
  let R := cfgsRankBound cs
  let N := M * R
  let A : Nat → Bool := fun z => cfgsInCRT cs (z % M) && decide (z / M = cfgsTotalRank cs (z % M))
  have h752_card : N ^ 752 < (cfgsCard cs) ^ 1000 := by
    -- Certify all 10 lower bounds `2^L_i ≤ (t_i * p_i)^256`
    have hL1  : 2 ^ 661  ≤ (2 * 3) ^ 256    := pow256_lower_of_cert 6    661  (by decide) (by decide)
    have hL2  : 2 ^ 1124 ≤ (3 * 7) ^ 256    := pow256_lower_of_cert 21   1124 (by decide) (by decide)
    have hL3  : 2 ^ 1397 ≤ (4 * 11) ^ 256   := pow256_lower_of_cert 44   1397 (by decide) (by decide)
    have hL4  : 2 ^ 1681 ≤ (5 * 19) ^ 256   := pow256_lower_of_cert 95   1681 (by decide) (by decide)
    have hL5  : 2 ^ 1752 ≤ (5 * 23) ^ 256   := pow256_lower_of_cert 115  1752 (by decide) (by decide)
    have hL6  : 2 ^ 1986 ≤ (7 * 31) ^ 256   := pow256_lower_of_cert 217  1986 (by decide) (by decide)
    have hL7  : 2 ^ 2107 ≤ (7 * 43) ^ 256   := pow256_lower_of_cert 301  2107 (by decide) (by decide)
    have hL8  : 2 ^ 2317 ≤ (9 * 59) ^ 256   := pow256_lower_of_cert 531  2317 (by decide) (by decide)
    have hL9  : 2 ^ 2385 ≤ (9 * 71) ^ 256   := pow256_lower_of_cert 639  2385 (by decide) (by decide)
    have hL10 : 2 ^ 2597 ≤ (11 * 103) ^ 256 := pow256_lower_of_cert 1133 2597 (by decide) (by decide)
    -- Certify all 10 prime upper bounds `p_i^256 ≤ 2^U_i`
    have hU1  : 3 ^ 256   ≤ 2 ^ 406  := pow256_upper_of_cert 3   406  (by decide) (by decide)
    have hU2  : 7 ^ 256   ≤ 2 ^ 719  := pow256_upper_of_cert 7   719  (by decide) (by decide)
    have hU3  : 11 ^ 256  ≤ 2 ^ 886  := pow256_upper_of_cert 11  886  (by decide) (by decide)
    have hU4  : 19 ^ 256  ≤ 2 ^ 1088 := pow256_upper_of_cert 19  1088 (by decide) (by decide)
    have hU5  : 23 ^ 256  ≤ 2 ^ 1159 := pow256_upper_of_cert 23  1159 (by decide) (by decide)
    have hU6  : 31 ^ 256  ≤ 2 ^ 1269 := pow256_upper_of_cert 31  1269 (by decide) (by decide)
    have hU7  : 43 ^ 256  ≤ 2 ^ 1390 := pow256_upper_of_cert 43  1390 (by decide) (by decide)
    have hU8  : 59 ^ 256  ≤ 2 ^ 1506 := pow256_upper_of_cert 59  1506 (by decide) (by decide)
    have hU9  : 71 ^ 256  ≤ 2 ^ 1575 := pow256_upper_of_cert 71  1575 (by decide) (by decide)
    have hU10 : 103 ^ 256 ≤ 2 ^ 1712 := pow256_upper_of_cert 103 1712 (by decide) (by decide)
    -- Certify all 10 rank-base upper bounds `t_i^256 ≤ 2^Ut_i`
    have hT1  : 2 ^ 256  ≤ 2 ^ 257 := pow256_upper_of_cert 2  257 (by decide) (by decide)
    have hT2  : 3 ^ 256  ≤ 2 ^ 406 := hU1
    have hT3  : 4 ^ 256  ≤ 2 ^ 513 := pow256_upper_of_cert 4  513 (by decide) (by decide)
    have hT4  : 5 ^ 256  ≤ 2 ^ 595 := pow256_upper_of_cert 5  595 (by decide) (by decide)
    have hT6  : 7 ^ 256  ≤ 2 ^ 719 := hU2
    have hT8  : 9 ^ 256  ≤ 2 ^ 812 := pow256_upper_of_cert 9  812 (by decide) (by decide)
    have hT10 : 11 ^ 256 ≤ 2 ^ 886 := hU3
    -- Helper: lift `a^256 ≤ 2^u` to `(a^(c*m))^256 ≤ 2^(c*u*m)` and symmetrically `2^l ≤ a^256`!
    have liftL : ∀ {a l c : Nat}, 2 ^ l ≤ a ^ 256 → 2 ^ (c * l * m) ≤ (a ^ (c * m)) ^ 256 := by
      intro a l c h
      have h1 := Nat.pow_le_pow_left h (c * m)
      rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
      rw [← Nat.pow_mul]
      have e1 : l * (c * m) = c * l * m := by ac_rfl
      have e2 : 256 * (c * m) = c * m * 256 := by ac_rfl
      rwa [e1, e2] at h1
    have liftU : ∀ {a u c : Nat}, a ^ 256 ≤ 2 ^ u → (a ^ (c * m)) ^ 256 ≤ 2 ^ (c * u * m) := by
      intro a u c h
      have h1 := Nat.pow_le_pow_left h (c * m)
      rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
      rw [← Nat.pow_mul]
      have e1 : 256 * (c * m) = c * m * 256 := by ac_rfl
      have e2 : u * (c * m) = c * u * m := by ac_rfl
      rwa [e1, e2] at h1
    have liftU2 : ∀ {a u c : Nat}, a ^ 256 ≤ 2 ^ u → (a ^ (2 * (c * m))) ^ 256 ≤ 2 ^ (2 * c * u * m) := by
      intro a u c h
      have h1 := Nat.pow_le_pow_left h (2 * (c * m))
      rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
      rw [← Nat.pow_mul]
      have e1 : 256 * (2 * (c * m)) = 2 * (c * m) * 256 := by ac_rfl
      have e2 : u * (2 * (c * m)) = 2 * c * u * m := by ac_rfl
      rwa [e1, e2] at h1
    -- Combine all 10 primes for `cfgsCard cs ^ 256 ≥ 2 ^ (L_tot * m)` where `L_tot = 7393598`!
    have hCard_lb : 2 ^ (7393598 * m) ≤ (cfgsCard cs) ^ 256 := by
      have p1  := liftL (c := 1020) hL1
      have p2  := liftL (c := 645)  hL2
      have p3  := liftL (c := 511)  hL3
      have p4  := liftL (c := 440)  hL4
      have p5  := liftL (c := 440)  hL5
      have p6  := liftL (c := 364)  hL6
      have p7  := liftL (c := 364)  hL7
      have p8  := liftL (c := 322)  hL8
      have p9  := liftL (c := 322)  hL9
      have p10 := liftL (c := 295)  hL10
      have hmul := Nat.mul_le_mul p1 (Nat.mul_le_mul p2 (Nat.mul_le_mul p3 (Nat.mul_le_mul p4
        (Nat.mul_le_mul p5 (Nat.mul_le_mul p6 (Nat.mul_le_mul p7 (Nat.mul_le_mul p8 (Nat.mul_le_mul p9 p10))))))))
      simp only [← Nat.pow_add, ← Nat.mul_pow] at hmul
      have hsum : 1020 * 661 * m + (645 * 1124 * m + (511 * 1397 * m + (440 * 1681 * m +
          (440 * 1752 * m + (364 * 1986 * m + (364 * 2107 * m + (322 * 2317 * m +
          (322 * 2385 * m + 295 * 2597 * m)))))))) = 7393598 * m := by
        have hc : 1020 * 661 + (645 * 1124 + (511 * 1397 + (440 * 1681 +
            (440 * 1752 + (364 * 1986 + (364 * 2107 + (322 * 2317 +
            (322 * 2385 + 295 * 2597)))))))) = 7393598 := by decide
        simp only [← Nat.add_mul, hc]
      rw [hsum] at hmul
      have hcs_eq : cfgsCard cs =
          (2 * 3) ^ (1020 * m) * ((3 * 7) ^ (645 * m) * ((4 * 11) ^ (511 * m) *
          ((5 * 19) ^ (440 * m) * ((5 * 23) ^ (440 * m) * ((7 * 31) ^ (364 * m) *
          ((7 * 43) ^ (364 * m) * ((9 * 59) ^ (322 * m) * ((9 * 71) ^ (322 * m) *
          (11 * 103) ^ (295 * m))))))))) := by
        simp [cs, krachunCfgs, cfgsCard, krachunChain3, krachunChain7, krachunChain11, krachunChain19,
          krachunChain23, krachunChain31, krachunChain43, krachunChain59, krachunChain71, krachunChain103]
      rwa [hcs_eq]
    -- Combine all 10 primes for `M ^ 256 ≤ 2 ^ (U_M * m)` where `U_M = 9568598`!
    have hM_ub : M ^ 256 ≤ 2 ^ (9568598 * m) := by
      have q1  := liftU2 (c := 1020) hU1
      have q2  := liftU2 (c := 645)  hU2
      have q3  := liftU2 (c := 511)  hU3
      have q4  := liftU2 (c := 440)  hU4
      have q5  := liftU2 (c := 440)  hU5
      have q6  := liftU2 (c := 364)  hU6
      have q7  := liftU2 (c := 364)  hU7
      have q8  := liftU2 (c := 322)  hU8
      have q9  := liftU2 (c := 322)  hU9
      have q10 := liftU2 (c := 295)  hU10
      have hmul := Nat.mul_le_mul q1 (Nat.mul_le_mul q2 (Nat.mul_le_mul q3 (Nat.mul_le_mul q4
        (Nat.mul_le_mul q5 (Nat.mul_le_mul q6 (Nat.mul_le_mul q7 (Nat.mul_le_mul q8 (Nat.mul_le_mul q9 q10))))))))
      simp only [← Nat.pow_add, ← Nat.mul_pow] at hmul
      have hsum : 2 * 1020 * 406 * m + (2 * 645 * 719 * m + (2 * 511 * 886 * m + (2 * 440 * 1088 * m +
          (2 * 440 * 1159 * m + (2 * 364 * 1269 * m + (2 * 364 * 1390 * m + (2 * 322 * 1506 * m +
          (2 * 322 * 1575 * m + 2 * 295 * 1712 * m)))))))) = 9568598 * m := by
        have hc : 2 * 1020 * 406 + (2 * 645 * 719 + (2 * 511 * 886 + (2 * 440 * 1088 +
            (2 * 440 * 1159 + (2 * 364 * 1269 + (2 * 364 * 1390 + (2 * 322 * 1506 +
            (2 * 322 * 1575 + 2 * 295 * 1712)))))))) = 9568598 := by decide
        simp only [← Nat.add_mul, hc]
      rw [hsum] at hmul
      have hM_eq : M =
          3 ^ (2 * (1020 * m)) * (7 ^ (2 * (645 * m)) * (11 ^ (2 * (511 * m)) *
          (19 ^ (2 * (440 * m)) * (23 ^ (2 * (440 * m)) * (31 ^ (2 * (364 * m)) *
          (43 ^ (2 * (364 * m)) * (59 ^ (2 * (322 * m)) * (71 ^ (2 * (322 * m)) *
          103 ^ (2 * (295 * m)))))))))) := by
        simp [M, cs, krachunCfgs, cfgsMod]
      rwa [hM_eq]
    -- Bound `R ≤ 16 * 2 ^ (1024 * m)` (since each of the 10 terms `t_i^(c_i*m) ≤ 2^(1024*m)` and `1 ≤ 2^(1024*m)`!)
    have hR_ub : R ^ 256 ≤ 2 ^ (1024 + 262144 * m) := by
      have term_le : ∀ {t u c : Nat}, t ^ 256 ≤ 2 ^ u → c * u ≤ 262144 → t ^ (c * m) ≤ 2 ^ (1024 * m) := by
        intro t u c ht hcu
        have h1 := liftU (c := c) ht
        have h2 : c * u * m ≤ 262144 * m := Nat.mul_le_mul_right m hcu
        have h3 : (t ^ (c * m)) ^ 256 ≤ (2 ^ (1024 * m)) ^ 256 := by
          rw [← Nat.pow_mul 2 (1024 * m) 256]
          have e : 1024 * m * 256 = 262144 * m := by omega
          rw [e]; exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide : 0 < 2) h2)
        apply Classical.byContradiction; intro hgt
        have hlt : 2 ^ (1024 * m) < t ^ (c * m) := Nat.lt_of_not_le hgt
        have hpow : ∀ r, 0 < r → (2 ^ (1024 * m)) ^ r < (t ^ (c * m)) ^ r := by
          intro r; induction r with
          | zero => intro h; omega
          | succ k ih =>
              intro _; by_cases hk : k = 0
              · subst hk; simpa using hlt
              · rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_lt_mul_of_lt_of_lt (ih (by omega)) hlt
        exact Nat.not_lt_of_ge h3 (hpow 256 (by decide))
      have r1  : 2 ^ (1020 * m)  ≤ 2 ^ (1024 * m) := term_le hT1  (by omega)
      have r2  : 3 ^ (645 * m)   ≤ 2 ^ (1024 * m) := term_le hT2  (by omega)
      have r3  : 4 ^ (511 * m)   ≤ 2 ^ (1024 * m) := term_le hT3  (by omega)
      have r4  : 5 ^ (440 * m)   ≤ 2 ^ (1024 * m) := term_le hT4  (by omega)
      have r6  : 7 ^ (364 * m)   ≤ 2 ^ (1024 * m) := term_le hT6  (by omega)
      have r8  : 9 ^ (322 * m)   ≤ 2 ^ (1024 * m) := term_le hT8  (by omega)
      have r10 : 11 ^ (295 * m)  ≤ 2 ^ (1024 * m) := term_le hT10 (by omega)
      have h1_le : 1 ≤ 2 ^ (1024 * m) := Nat.pow_pos (by omega)
      have hR_le : R ≤ 2 ^ (4 + 1024 * m) := by
        have hR_eq : R = 2 ^ (1020 * m) + (3 ^ (645 * m) + (4 ^ (511 * m) + (5 ^ (440 * m) +
            (5 ^ (440 * m) + (7 ^ (364 * m) + (7 ^ (364 * m) + (9 ^ (322 * m) +
            (9 ^ (322 * m) + (11 ^ (295 * m) + 1))))))))) := by
          simp [R, cs, krachunCfgs, cfgsRankBound, krachunChain3, krachunChain7, krachunChain11, krachunChain19,
            krachunChain23, krachunChain31, krachunChain43, krachunChain59, krachunChain71, krachunChain103]
        have h16 : 2 ^ (4 + 1024 * m) = 16 * 2 ^ (1024 * m) := by
          rw [Nat.pow_add]
        rw [hR_eq, h16]; omega
      have hpow := Nat.pow_le_pow_left hR_le 256
      rw [← Nat.pow_mul] at hpow
      have e : (4 + 1024 * m) * 256 = 1024 + 262144 * m := by omega
      rwa [e] at hpow
    -- Multiply `M^256 * R^256 ≤ 2 ^ (1024 + 9830742 * m)` and raise to `752` vs `1000`!
    have hN_ub : N ^ 256 ≤ 2 ^ (1024 + 9830742 * m) := by
      have hm := Nat.mul_le_mul hM_ub hR_ub
      rw [← Nat.mul_pow, ← Nat.pow_add] at hm
      have e : 9568598 * m + (1024 + 262144 * m) = 1024 + 9830742 * m := by omega
      rwa [e] at hm
    -- Compare exponents: `752 * (1024 + 9830742 * m) < 1000 * (7393598 * m)` since `m ≥ 10`!
    -- Check: `1000 * 7393598 - 752 * 9830742 = 7393598000 - 7392717984 = 880016` per `m`,
    -- while `752 * 1024 = 770048 < 8800160 ≤ 880016 * m`! MASSIVE MARGIN!
    have hexp_lt : 752 * (1024 + 9830742 * m) < 1000 * (7393598 * m) := by omega
    have h256_lt : (N ^ 752) ^ 256 < ((cfgsCard cs) ^ 1000) ^ 256 := by
      have hL : N ^ (752 * 256) ≤ 2 ^ (752 * (1024 + 9830742 * m)) := by
        have h1 := Nat.pow_le_pow_left hN_ub 752
        rw [← Nat.pow_mul N 256 752, ← Nat.pow_mul 2 (1024 + 9830742 * m) 752,
            Nat.mul_comm 256 752, Nat.mul_comm (1024 + 9830742 * m) 752] at h1
        exact h1
      have hR : 2 ^ (1000 * (7393598 * m)) ≤ (cfgsCard cs) ^ (1000 * 256) := by
        have h1 := Nat.pow_le_pow_left hCard_lb 1000
        rw [← Nat.pow_mul 2 (7393598 * m) 1000, ← Nat.pow_mul (cfgsCard cs) 256 1000,
            Nat.mul_comm (7393598 * m) 1000, Nat.mul_comm 256 1000] at h1
        exact h1
      rw [← Nat.pow_mul N 752 256, ← Nat.pow_mul (cfgsCard cs) 1000 256]
      have hstrict : 2 ^ (752 * (1024 + 9830742 * m)) < 2 ^ (1000 * (7393598 * m)) :=
        Nat.pow_lt_pow_right (a := 2) (by decide) hexp_lt
      exact Nat.lt_of_le_of_lt hL (Nat.lt_of_lt_of_le hstrict hR)
    apply Classical.byContradiction; intro hge
    have hle : (cfgsCard cs) ^ 1000 ≤ N ^ 752 := Nat.le_of_not_lt hge
    have hpow := Nat.pow_le_pow_left hle 256
    exact Nat.not_lt_of_ge hpow h256_lt
  refine ⟨N, A, ?_, hsdf, by rw [hcard]; exact h752_card, ?_⟩
  · -- `K ≤ N` (since `3 ^ (2 * 1020 * m) ≤ M ≤ N` and `K < m < 3 ^ m`!)
    have hM_ge : 3 ^ (2 * (1020 * m)) ≤ M := by
      have htail_pos : 0 < cfgsMod (krachunCfgs m).tail := cfgsMod_pos hv.2.2.2.2
      change 3 ^ (2 * (1020 * m)) ≤ 3 ^ (2 * (1020 * m)) * cfgsMod (krachunCfgs m).tail
      exact Nat.le_mul_of_pos_right _ htail_pos
    have hR_pos : 0 < R := by simp only [R, cs, krachunCfgs, cfgsRankBound]; omega
    have h3_ge : ∀ r, r ≤ 3 ^ r := by
      intro r; induction r with
      | zero => omega
      | succ k ih =>
          have hpos : 1 ≤ 3 ^ k := Nat.pow_pos (by decide : 0 < 3)
          rw [Nat.pow_succ]; omega
    have h1 : K ≤ 2 * (1020 * m) := by omega
    have h2 : 2 * (1020 * m) ≤ 3 ^ (2 * (1020 * m)) := h3_ge _
    have h3 : M ≤ N := Nat.le_mul_of_pos_right M hR_pos
    omega
  · -- Corollary: `N ^ 3 < (countRange A N) ^ 4` from `N ^ 752 < (countRange A N) ^ 1000`!
    have h752 : N ^ 752 < (countRange A N) ^ 1000 := by rw [hcard]; exact h752_card
    have hN_pos : 1 ≤ N := by
      have hM_pos := cfgsMod_pos hv
      have hR_pos : 0 < R := by simp only [R, cs, krachunCfgs, cfgsRankBound]; omega
      exact Nat.mul_pos hM_pos hR_pos
    exact pow_lt_of_scaled (a := 3) (b := 4) (k := 250) (d := 2) hN_pos (by decide) (by decide) h752

end PFRFrontier
