/-
Copyright (c) 2026 Alexander Stephen Donahue.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PFRFrontier.RegularBohrAndKelleyMeka

/-!
# Pillar 4 (`R314`): Skew-Corner Theory (Walsh–Fourier Potential Bound, Infinite Lower Families,
# Pure-Kernel Exact Values & Group Splitting) + 4-AP Sherali–Adams Round-2 (`SA_R2`) Dual Bridge
(`PFRFrontier/SkewCornersAndSA4AP.lean`)

Zero-Mathlib, zero-`Real`, zero-`native_decide`, pure-`Nat`/pure-`Int` formalization of:

## Part A — Skew-Corner Theory (Pratt 2024 / Beker 2024 / Jaber–Lovett–Ostuni 2024)
1. Walsh–Fourier orthogonality, Parseval, and XOR autocorrelation identity on `𝔽₂ⁿ`.
2. **Unconditional All-`n` Skew-Corner Upper Bound (`skew_corner_f2_walsh_bound`)**:
   Via hyperplane isomorphism + square-root-free potential `Φ = |S|² / (|B| · 2^{3n})` induction:
     `(n + 1) * |S|² ≤ 16 * |B| * 2^{3n} ≤ 16 * 16ⁿ`
   (and `n * |S|² ≤ 144 * 16ⁿ`, i.e. `|S| ≤ 4 · 4ⁿ / √(n + 1)` unconditionally for ALL `n`).
3. **Two Infinite Lower-Bound Families**:
   - `skew_corner_f2_lower_family`: `∀ n ≥ 1, sc(𝔽₂ⁿ) ≥ (n + 1) * 2^(n - 1)`.
   - `skew_corner_z2m_lower_family`: `∀ m ≥ 3, sc(ℤ/2mℤ) ≥ 3 * m`.
4. **Universal Cayley Clique-Translate Bound & Pure-Kernel Exact Values (`0 native_decide`)**:
   - Order-4 non-isomorphic group splitting: `sc(ℤ/4ℤ) = 4 < 6 = sc(𝔽₂²)`.
   - Skew vs. classical corner separation: `sc(ℤ/5ℤ) = 5 < 12 ≤ cor(ℤ/5ℤ)`.
   - Exact phase dip: `sc(ℤ/6ℤ) = 9 > 7 = sc(ℤ/7ℤ) < 12 = sc(ℤ/8ℤ)`.
   - Order-8 non-isomorphic group splitting: `sc(ℤ/8ℤ) = 12 < 16 = sc(𝔽₂³)`.
   - First prime breaking `sc(ℤ/pℤ) = p`: `sc(ℤ/11ℤ) = 15 > 11`.

## Part B — 4-AP Sherali–Adams Round-2 (`SA_R2`) Dual Bridge (`B23`/`M27`/`M03`)
5. **Universal All-`p`, All-`n` Analytic `SA_R2` Dual on `(ℤ/pℤ)ⁿ` (`sa_r2_fpn_strict_improvement`)**:
   For EVERY integer `p ≥ 3` and EVERY `n ≥ 1`:
     `(p² - 3p + 3) * ∑ y(x) ≤ (p - 2)² * pⁿ * D`,
   strictly sharper than Round-1 `LP₁ = (p - 2)/(p - 1) * pⁿ` (specializing at `p = 5` to
   `13 * ∑ y(x) ≤ 9 * 5ⁿ * D`, beating `3/4` for ALL `n ≥ 1`!).
6. **Exact Integer `SA_R2` Dual Certificates for 4-APs on `[0, N)`**:
   - `[7]`: `∑ y ≤ 5 D` (`5/7 < 3/4`, 5 unit-weight constraints).
   - `[11]`: `∑ y ≤ 8 D` (strictly below `LP₁([11]) = 33/4 = 8.25`).
   - `[12]`: `7 * ∑ y ≤ 60 D` (strictly below `LP₁([12]) = 9 = 63/7`).
   - `[13]`: `∑ y ≤ 9 D` (`9/13 < 5/7 < 3/4`, 14 unit-weight constraints).
   - **All-`N` Subadditivity (`sa_r2_4ap_all_N_subadditive`)**:
     `7 * ∑ y ≤ (5 * N + 12) * D` AND `13 * ∑ y ≤ (9 * N + 48) * D` for EVERY `N : Nat`!
-/

namespace PFRFrontier

/-! ## Part A.1: Pure-`Nat` / Pure-`Int` Walsh–Fourier Analysis on `𝔽₂ⁿ` -/

private theorem int_pow_two_sc (z : Int) : z ^ 2 = z * z := by
  simp [Int.pow_succ]

private theorem natCast_1 : ((1 : Nat) : Int) = 1 := rfl
private theorem natCast_2 : ((2 : Nat) : Int) = 2 := rfl
private theorem natCast_4 : ((4 : Nat) : Int) = 4 := rfl
private theorem natCast_8 : ((8 : Nat) : Int) = 8 := rfl
private theorem natCast_16 : ((16 : Nat) : Int) = 16 := rfl

private theorem int_mul_self_nonneg_sc (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -z := by omega
    have hnn := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at hnn

private theorem and_one_eq_one_iff_testBit0 (x : Nat) :
    (x &&& 1 == 1) = Nat.testBit x 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  cases h : x % 2 with
  | zero => rfl
  | succ r =>
      have : x % 2 < 2 := Nat.mod_lt x (by decide)
      have hr : r = 0 := by omega
      subst hr; rfl

private theorem div_two_xor (x y : Nat) : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two, Nat.testBit_div_two]

private theorem sumRange_neg (f : Nat → Int) (n : Nat) :
    sumRange (fun i => -f i) n = -sumRange f n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]; omega

theorem dotParity_zero_left (b : Nat) : dotParity 0 b = false := by
  rw [dotParity]

theorem dotParity_zero_right (a : Nat) : dotParity a 0 = false := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
      cases a with
      | zero => exact dotParity_zero_left 0
      | succ k =>
          rw [dotParity]
          have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by decide)
          have h0 : ((0 : Nat) &&& 1 == 1) = false := rfl
          have hd0 : (0 : Nat) / 2 = 0 := rfl
          simp only [h0, hd0, Bool.and_false, Bool.false_xor]
          exact ih ((k + 1) / 2) hlt

theorem dotParity_xor_right (a x y : Nat) :
    dotParity a (x ^^^ y) = xor (dotParity a x) (dotParity a y) := by
  induction a using Nat.strongRecOn generalizing x y with
  | ind a ih =>
      cases a with
      | zero => simp [dotParity_zero_left]
      | succ k =>
          rw [dotParity, dotParity, dotParity]
          have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by decide)
          rw [div_two_xor, ih ((k + 1) / 2) hlt (x / 2) (y / 2)]
          simp only [and_one_eq_one_iff_testBit0, Nat.testBit_xor]
          cases Nat.testBit (k + 1) 0 <;> cases Nat.testBit x 0 <;> cases Nat.testBit y 0 <;>
            cases dotParity ((k + 1) / 2) (x / 2) <;> cases dotParity ((k + 1) / 2) (y / 2) <;> rfl

theorem dotParity_pow2 (a k : Nat) : dotParity a (2 ^ k) = Nat.testBit a k := by
  induction k generalizing a with
  | zero =>
      cases a with
      | zero => rw [dotParity_zero_left, Nat.zero_testBit]
      | succ m =>
          rw [dotParity]
          have h1 : (2 ^ 0 &&& 1 == 1) = true := rfl
          have h2 : (2 ^ 0 : Nat) / 2 = 0 := rfl
          rw [h1, h2, Bool.and_true, dotParity_zero_right, Bool.xor_false, and_one_eq_one_iff_testBit0]
  | succ r ih =>
      cases a with
      | zero => rw [dotParity_zero_left, Nat.zero_testBit]
      | succ m =>
          rw [dotParity]
          have heven : (2 ^ (r + 1) &&& 1 == 1) = false := by
            rw [and_one_eq_one_iff_testBit0, Nat.testBit_two_pow]; rfl
          have hhalf : 2 ^ (r + 1) / 2 = 2 ^ r := by
            rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
          rw [heven, Bool.and_false, Bool.false_xor, hhalf, ih ((m + 1) / 2), Nat.testBit_div_two]

theorem dotParity_comm (a b : Nat) : dotParity a b = dotParity b a := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
      cases a with
      | zero => simp [dotParity, dotParity_zero_right]
      | succ k =>
          cases b with
          | zero => simp [dotParity, dotParity_zero_right]
          | succ m =>
              rw [dotParity, dotParity]
              rw [ih ((k + 1) / 2) (Nat.div_lt_self (by omega) (by decide)) ((m + 1) / 2), Bool.and_comm]

theorem exists_testBit_true {n g : Nat} (hg0 : 0 < g) (hgn : g < 2 ^ n) :
    ∃ k, k < n ∧ Nat.testBit g k = true := by
  induction n generalizing g with
  | zero => simp at hgn; omega
  | succ m ih =>
      by_cases h0 : Nat.testBit g 0 = true
      · exact ⟨0, Nat.zero_lt_succ m, h0⟩
      · have hmod : g % 2 = 0 := by
          rw [Nat.testBit_zero] at h0
          have := Nat.mod_lt g (by decide : 0 < 2)
          cases hm : g % 2 with
          | zero => rfl
          | succ r =>
              have hr : r = 0 := by omega
              subst hr; simp [hm] at h0
        have hpos : 0 < g / 2 := by omega
        have hlt : g / 2 < 2 ^ m := by rw [Nat.pow_succ] at hgn; omega
        obtain ⟨k, hkm, htk⟩ := ih hpos hlt
        refine ⟨k + 1, Nat.succ_lt_succ hkm, ?_⟩
        rwa [← Nat.testBit_div_two]

theorem walshChi_zero_left (x : Nat) : walshChi 0 x = 1 := by
  unfold walshChi; rw [dotParity_zero_left]; rfl

theorem walshChi_mul (g x y : Nat) : walshChi g (x ^^^ y) = walshChi g x * walshChi g y := by
  unfold walshChi; rw [dotParity_xor_right]
  cases dotParity g x <;> cases dotParity g y <;> decide

/-- Exact Walsh character orthogonality on `𝔽₂ⁿ`. -/
theorem walsh_orthogonality (n g : Nat) (hg : g < 2 ^ n) :
    sumRange (fun x => walshChi g x) (2 ^ n) = if g = 0 then (2 ^ n : Int) else 0 := by
  by_cases hg0 : g = 0
  · subst hg0; simp only [↓reduceIte, walshChi_zero_left, sumRange_const, Int.mul_one, Int.natCast_pow, natCast_2]
  · simp only [hg0, ↓reduceIte]
    obtain ⟨k, hkn, htk⟩ := exists_testBit_true (by omega) hg
    have hpow_lt : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) hkn
    have hchi_neg : walshChi g (2 ^ k) = -1 := by
      unfold walshChi; rw [dotParity_pow2, htk]; rfl
    have hsh := sumRange_xor_shift hpow_lt (fun x => walshChi g x)
    have hneg : sumRange (fun x => walshChi g (x ^^^ 2 ^ k)) (2 ^ n) =
        (-1 : Int) * sumRange (fun x => walshChi g x) (2 ^ n) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr; intro x _
      rw [walshChi_mul, hchi_neg, Int.mul_comm]
    rw [hneg] at hsh; omega

/-- Unnormalized Walsh–Fourier transform `f̂(g) = ∑_{x < 2^n} f(x) χ_g(x)`. -/
def walshHat (n : Nat) (f : Nat → Int) (g : Nat) : Int :=
  sumRange (fun x => f x * walshChi g x) (2 ^ n)

private theorem sumRange_delta (n a : Nat) (v : Int) (ha : a < n) :
    sumRange (fun x => if x = a then v else 0) n = v := by
  have hdel : ∀ m, (a < m → sumRange (fun x => if x = a then v else 0) m = v) ∧
                   (m ≤ a → sumRange (fun x => if x = a then v else 0) m = 0) := by
    intro m; induction m with
    | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
    | succ r ihr =>
        constructor
        · intro h; simp only [sumRange]
          by_cases heq : r = a
          · rw [ihr.2 (by omega)]; simp [heq]
          · rw [ihr.1 (by omega)]; simp [heq]
        · intro h; simp only [sumRange]
          have hne : r ≠ a := by omega
          rw [ihr.2 (by omega)]; simp [hne]
  exact (hdel n).1 ha

/-- Exact Parseval / Plancherel identity on `𝔽₂ⁿ`: `∑_g f̂(g)² = 2^n ∑_x f(x)²`. -/
theorem walsh_parseval (n : Nat) (f : Nat → Int) :
    sumRange (fun g => (walshHat n f g) ^ 2) (2 ^ n) =
    (2 ^ n : Int) * sumRange (fun x => (f x) ^ 2) (2 ^ n) := by
  have horth2 : ∀ z, z < 2 ^ n → sumRange (fun g => walshChi g z) (2 ^ n) = if z = 0 then (2 ^ n : Int) else 0 := by
    intro z hz
    have hc : sumRange (fun g => walshChi g z) (2 ^ n) = sumRange (fun g => walshChi z g) (2 ^ n) :=
      sumRange_congr (fun g _ => by unfold walshChi; rw [dotParity_comm])
    rw [hc]; exact walsh_orthogonality n z hz
  have h1 : sumRange (fun g => (walshHat n f g) ^ 2) (2 ^ n) =
      sumRange (fun g => sumRange (fun x => sumRange (fun y =>
        (f x * f y) * walshChi g (x ^^^ y)) (2 ^ n)) (2 ^ n)) (2 ^ n) := by
    apply sumRange_congr; intro g _
    rw [int_pow_two_sc]; unfold walshHat
    rw [← sumRange_mul_right]
    apply sumRange_congr; intro x _
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro y _
    rw [walshChi_mul]; ac_rfl
  rw [h1, sumRange_swap]
  have h2 : sumRange (fun x => sumRange (fun g => sumRange (fun y =>
      (f x * f y) * walshChi g (x ^^^ y)) (2 ^ n)) (2 ^ n)) (2 ^ n) =
      sumRange (fun x => sumRange (fun y =>
        (f x * f y) * sumRange (fun g => walshChi g (x ^^^ y)) (2 ^ n)) (2 ^ n)) (2 ^ n) := by
    apply sumRange_congr; intro x _
    rw [sumRange_swap]
    exact sumRange_congr (fun y _ => sumRange_mul_left _ _ _)
  rw [h2]
  have hinner : ∀ x, x < 2 ^ n →
      sumRange (fun y => (f x * f y) * sumRange (fun g => walshChi g (x ^^^ y)) (2 ^ n)) (2 ^ n) =
      (2 ^ n : Int) * (f x) ^ 2 := by
    intro x hx
    have hcongr : sumRange (fun y => (f x * f y) * sumRange (fun g => walshChi g (x ^^^ y)) (2 ^ n)) (2 ^ n) =
        sumRange (fun y => if y = x then (2 ^ n : Int) * (f x) ^ 2 else 0) (2 ^ n) := by
      apply sumRange_congr; intro y hy
      rw [horth2 (x ^^^ y) (xor_lt_pow_two hx hy)]
      by_cases hxy : x = y
      · subst hxy; simp [int_pow_two_sc, Int.mul_comm]
      · have hne : x ^^^ y ≠ 0 := by
          intro hz
          have : y = x := by
            have := congrArg (x ^^^ ·) hz
            rwa [xor_cancel_left, xor_zero_right'] at this
          exact hxy this.symm
        have hne' : y ≠ x := fun h => hxy h.symm
        simp [hne, hne']
    rw [hcongr]; exact sumRange_delta (2 ^ n) x _ hx
  rw [sumRange_congr hinner, sumRange_mul_left]

/-- Exact XOR Autocorrelation Identity on `𝔽₂ⁿ`:
    `2^n * ∑_{y < 2^n} f(y) f(y ⊕ d) = ∑_{g < 2^n} f̂(g)² χ_g(d)`. -/
theorem walsh_autocorr_identity (n d : Nat) (hd : d < 2 ^ n) (f : Nat → Int) :
    (2 ^ n : Int) * sumRange (fun y => f y * f (y ^^^ d)) (2 ^ n) =
    sumRange (fun g => (walshHat n f g) ^ 2 * walshChi g d) (2 ^ n) := by
  have horth2 : ∀ z, z < 2 ^ n → sumRange (fun g => walshChi g z) (2 ^ n) = if z = 0 then (2 ^ n : Int) else 0 := by
    intro z hz
    have hc : sumRange (fun g => walshChi g z) (2 ^ n) = sumRange (fun g => walshChi z g) (2 ^ n) :=
      sumRange_congr (fun g _ => by unfold walshChi; rw [dotParity_comm])
    rw [hc]; exact walsh_orthogonality n z hz
  symm
  have h1 : sumRange (fun g => (walshHat n f g) ^ 2 * walshChi g d) (2 ^ n) =
      sumRange (fun g => sumRange (fun y => sumRange (fun z =>
        (f y * f z) * walshChi g ((y ^^^ z) ^^^ d)) (2 ^ n)) (2 ^ n)) (2 ^ n) := by
    apply sumRange_congr; intro g _
    rw [int_pow_two_sc]; unfold walshHat
    rw [← sumRange_mul_right, ← sumRange_mul_right]
    apply sumRange_congr; intro y _
    rw [← sumRange_mul_left, ← sumRange_mul_right]
    apply sumRange_congr; intro z _
    rw [walshChi_mul, walshChi_mul]; ac_rfl
  rw [h1, sumRange_swap]
  have h2 : sumRange (fun y => sumRange (fun g => sumRange (fun z =>
      (f y * f z) * walshChi g ((y ^^^ z) ^^^ d)) (2 ^ n)) (2 ^ n)) (2 ^ n) =
      sumRange (fun y => sumRange (fun z =>
        (f y * f z) * sumRange (fun g => walshChi g ((y ^^^ z) ^^^ d)) (2 ^ n)) (2 ^ n)) (2 ^ n) := by
    apply sumRange_congr; intro y _
    rw [sumRange_swap]
    exact sumRange_congr (fun z _ => sumRange_mul_left _ _ _)
  rw [h2]
  have hinner : ∀ y, y < 2 ^ n →
      sumRange (fun z => (f y * f z) * sumRange (fun g => walshChi g ((y ^^^ z) ^^^ d)) (2 ^ n)) (2 ^ n) =
      (2 ^ n : Int) * (f y * f (y ^^^ d)) := by
    intro y hy
    have hyd_lt : y ^^^ d < 2 ^ n := xor_lt_pow_two hy hd
    have hcongr : sumRange (fun z => (f y * f z) * sumRange (fun g => walshChi g ((y ^^^ z) ^^^ d)) (2 ^ n)) (2 ^ n) =
        sumRange (fun z => if z = y ^^^ d then (2 ^ n : Int) * (f y * f (y ^^^ d)) else 0) (2 ^ n) := by
      apply sumRange_congr; intro z hz
      rw [horth2 ((y ^^^ z) ^^^ d) (xor_lt_pow_two (xor_lt_pow_two hy hz) hd)]
      by_cases hzd : z = y ^^^ d
      · subst hzd
        have hzero : (y ^^^ (y ^^^ d)) ^^^ d = 0 := by rw [xor_cancel_left, xor_self_zero]
        simp [hzero, Int.mul_comm]
      · have hne : (y ^^^ z) ^^^ d ≠ 0 := by
          intro h0
          have : z = y ^^^ d := by
            have e1 := congrArg (· ^^^ d) h0
            rw [xor_cancel_right, xor_zero_left'] at e1
            have e2 := congrArg (y ^^^ ·) e1
            rwa [xor_cancel_left] at e2
          exact hzd this
        simp [hne, hzd]
    rw [hcongr]; exact sumRange_delta (2 ^ n) (y ^^^ d) _ hyd_lt
  rw [sumRange_congr hinner, sumRange_mul_left]

/-! ## Part A.2: Hyperplane Isomorphism & Unconditional All-`n` Skew-Corner Bound on `𝔽₂ⁿ × 𝔽₂ⁿ` -/

/-- Skew-corner-free predicate on `𝔽₂ⁿ × 𝔽₂ⁿ`: no `(x, y), (x, y ⊕ a), (x ⊕ a, y') ∈ S` with `a ≠ 0`. -/
def IsSkewCornerFreeF2 (n : Nat) (S : Nat → Nat → Bool) : Prop :=
  ∀ x y y' a, x < 2 ^ n → y < 2 ^ n → y' < 2 ^ n → a < 2 ^ n → a ≠ 0 →
    S x y = true → S x (y ^^^ a) = true → S (x ^^^ a) y' = false

/-- Total cardinality `|S|` of `S ⊆ 𝔽₂ⁿ × 𝔽₂ⁿ`. -/
def skewCardF2 (n : Nat) (S : Nat → Nat → Bool) : Nat :=
  sumRangeNat (fun x => countRange (fun y => S x y) (2 ^ n)) (2 ^ n)

/-- First-coordinate nonempty column projection `B = {x ∈ 𝔽₂ⁿ : ∃ y, (x, y) ∈ S}`. -/
def skewProjF2 (n : Nat) (S : Nat → Nat → Bool) (x : Nat) : Bool :=
  (List.range (2 ^ n)).any (fun y => S x y)

private theorem skewProjF2_iff (n : Nat) (S : Nat → Nat → Bool) (x : Nat) :
    skewProjF2 n S x = true ↔ ∃ y, y < 2 ^ n ∧ S x y = true := by
  unfold skewProjF2; rw [List.any_eq_true]
  constructor
  · rintro ⟨y, hy, hS⟩; exact ⟨y, List.mem_range.mp hy, hS⟩
  · rintro ⟨y, hy, hS⟩; exact ⟨y, List.mem_range.mpr hy, hS⟩

private theorem countRange_col_eq_zero_of_proj_false (n : Nat) (S : Nat → Nat → Bool) (x : Nat)
    (hB : skewProjF2 n S x = false) :
    countRange (fun y => S x y) (2 ^ n) = 0 := by
  apply Classical.byContradiction; intro hnz
  obtain ⟨y, hy, hS⟩ := countRange_pos_iff.mp (Nat.pos_of_ne_zero hnz)
  have ht := (skewProjF2_iff n S x).mpr ⟨y, hy, hS⟩
  rw [hB] at ht; cases ht

private theorem int_cauchy_schwarz_sc (a b : Nat → Int) (N : Nat) :
    (sumRange (fun i => a i * b i) N) ^ 2 ≤
    sumRange (fun i => (a i) ^ 2) N * sumRange (fun i => (b i) ^ 2) N := by
  let A := sumRange (fun i => (a i) ^ 2) N
  let B := sumRange (fun i => (b i) ^ 2) N
  let C := sumRange (fun i => a i * b i) N
  have hnonneg : 0 ≤ sumRange (fun i => sumRange (fun j => (a i * b j - a j * b i) ^ 2) N) N :=
    sumRange_nonneg (fun i _ => sumRange_nonneg (fun j _ => by rw [int_pow_two_sc]; exact int_mul_self_nonneg_sc _))
  have hid : sumRange (fun i => sumRange (fun j => (a i * b j - a j * b i) ^ 2) N) N =
             2 * (A * B - C ^ 2) := by
    have hexp : ∀ i j, (a i * b j - a j * b i) ^ 2 =
        (a i) ^ 2 * (b j) ^ 2 + (a j) ^ 2 * (b i) ^ 2 - 2 * ((a i * b i) * (a j * b j)) := by
      intro i j
      simp only [int_pow_two_sc, Int.sub_mul, Int.mul_sub]
      have p1 : a i * b j * (a i * b j) = a i * a i * (b j * b j) := by ac_rfl
      have p2 : a j * b i * (a j * b i) = a j * a j * (b i * b i) := by ac_rfl
      have p3 : a i * b j * (a j * b i) = a i * b i * (a j * b j) := by ac_rfl
      have p4 : a j * b i * (a i * b j) = a i * b i * (a j * b j) := by ac_rfl
      rw [p1, p2, p3, p4]; omega
    have h1 : sumRange (fun i => sumRange (fun j => (a i * b j - a j * b i) ^ 2) N) N =
              sumRange (fun i => sumRange (fun j => (a i) ^ 2 * (b j) ^ 2) N) N +
              sumRange (fun i => sumRange (fun j => (a j) ^ 2 * (b i) ^ 2) N) N -
              sumRange (fun i => sumRange (fun j => 2 * ((a i * b i) * (a j * b j))) N) N := by
      rw [← sumRange_add, ← sumRange_sub]
      apply sumRange_congr; intro i _
      rw [← sumRange_add, ← sumRange_sub]
      exact sumRange_congr (fun j _ => hexp i j)
    have s1 : sumRange (fun i => sumRange (fun j => (a i) ^ 2 * (b j) ^ 2) N) N = A * B := by
      calc sumRange (fun i => sumRange (fun j => (a i) ^ 2 * (b j) ^ 2) N) N
          = sumRange (fun i => (a i) ^ 2 * B) N := sumRange_congr (fun i _ => sumRange_mul_left _ _ _)
        _ = A * B := sumRange_mul_right _ _ _
    have s2 : sumRange (fun i => sumRange (fun j => (a j) ^ 2 * (b i) ^ 2) N) N = A * B := by
      rw [sumRange_swap]
      calc sumRange (fun j => sumRange (fun i => (a j) ^ 2 * (b i) ^ 2) N) N
          = sumRange (fun j => (a j) ^ 2 * B) N := sumRange_congr (fun j _ => sumRange_mul_left _ _ _)
        _ = A * B := sumRange_mul_right _ _ _
    have s3 : sumRange (fun i => sumRange (fun j => 2 * ((a i * b i) * (a j * b j))) N) N = 2 * C ^ 2 := by
      calc sumRange (fun i => sumRange (fun j => 2 * ((a i * b i) * (a j * b j))) N) N
          = sumRange (fun i => 2 * sumRange (fun j => (a i * b i) * (a j * b j)) N) N :=
            sumRange_congr (fun i _ => sumRange_mul_left _ _ _)
        _ = 2 * sumRange (fun i => (a i * b i) * C) N := by
            rw [sumRange_mul_left]; congr 1
            exact sumRange_congr (fun i _ => sumRange_mul_left _ _ _)
        _ = 2 * C ^ 2 := by rw [sumRange_mul_right, int_pow_two_sc]
    rw [h1, s1, s2, s3]; omega
  change C ^ 2 ≤ A * B; omega

/-- **Large Nonzero Walsh Coefficient of Column Projection `B` (`skew_corner_f2_large_fourier`):**
    If `S ⊆ 𝔽₂ⁿ × 𝔽₂ⁿ` is skew-corner-free with `|S| > 2 * 2^n`, then there exists a nonzero
    frequency `0 < g < 2^n` with `|S| ≤ 2 * 2^n * |B̂(g)|`. -/
theorem skew_corner_f2_large_fourier (n : Nat) (S : Nat → Nat → Bool)
    (hscf : IsSkewCornerFreeF2 n S) (hbig : 2 * 2 ^ n < skewCardF2 n S) :
    let indB : Nat → Int := fun x => if skewProjF2 n S x then 1 else 0
    ∃ g, 0 < g ∧ g < 2 ^ n ∧ skewCardF2 n S ≤ 2 * 2 ^ n * Int.natAbs (walshHat n indB g) := by
  intro indB
  let indA : Nat → Nat → Int := fun x y => if S x y then 1 else 0
  let sCard : Int := (skewCardF2 n S : Int)
  let bCard : Int := (countRange (skewProjF2 n S) (2 ^ n) : Int)
  have hdiag : sumRange (fun x => sumRange (fun x' =>
      indB x * indB x' * sumRange (fun y => indA x y * indA x (y ^^^ (x ^^^ x'))) (2 ^ n)) (2 ^ n)) (2 ^ n) =
      sCard := by
    have hrow : ∀ x, x < 2 ^ n →
        sumRange (fun x' => indB x * indB x' * sumRange (fun y => indA x y * indA x (y ^^^ (x ^^^ x'))) (2 ^ n)) (2 ^ n) =
        (countRange (fun y => S x y) (2 ^ n) : Int) := by
      intro x hx
      have hterm : ∀ x', x' < 2 ^ n →
          indB x * indB x' * sumRange (fun y => indA x y * indA x (y ^^^ (x ^^^ x'))) (2 ^ n) =
          if x' = x then (countRange (fun y => S x y) (2 ^ n) : Int) else 0 := by
        intro x' hx'
        by_cases heq : x' = x
        · subst x'
          simp only [↓reduceIte, xor_self_zero, xor_zero_right']
          cases hBx : skewProjF2 n S x with
          | false =>
              have h0 := countRange_col_eq_zero_of_proj_false n S x hBx
              simp [indB, hBx, h0]
          | true =>
              simp only [indB, hBx, ↓reduceIte, Int.mul_one, Int.one_mul]
              rw [countRange_eq_sumRangeNat, ← sumRange_ofNat]
              apply sumRange_congr; intro y _; simp only [indA]; cases S x y <;> simp
        · simp only [heq, ↓reduceIte]
          cases hBx' : skewProjF2 n S x' with
          | false => simp [indB, hBx']
          | true =>
              obtain ⟨y', hy', hSy'⟩ := (skewProjF2_iff n S x').mp hBx'
              have hzero : sumRange (fun y => indA x y * indA x (y ^^^ (x ^^^ x'))) (2 ^ n) = 0 := by
                have hc : sumRange (fun y => indA x y * indA x (y ^^^ (x ^^^ x'))) (2 ^ n) =
                    sumRange (fun _ => (0 : Int)) (2 ^ n) := by
                  apply sumRange_congr; intro y hy
                  cases hSy : S x y with
                  | false => simp [indA, hSy]
                  | true =>
                      have ha_lt : x ^^^ x' < 2 ^ n := xor_lt_pow_two hx hx'
                      have ha_ne : x ^^^ x' ≠ 0 := by
                        intro hz
                        have : x' = x := by
                          have := congrArg (x ^^^ ·) hz
                          rwa [xor_cancel_left, xor_zero_right'] at this
                        exact heq this
                      cases hSy2 : S x (y ^^^ (x ^^^ x')) with
                      | false => simp [indA, hSy2]
                      | true =>
                          have hfls := hscf x y y' (x ^^^ x') hx hy hy' ha_lt ha_ne hSy hSy2
                          rw [xor_cancel_left] at hfls
                          rw [hfls] at hSy'; cases hSy'
                rw [hc, sumRange_const, Int.mul_zero]
              rw [hzero, Int.mul_zero]
      rw [sumRange_congr hterm]; exact sumRange_delta (2 ^ n) x _ hx
    rw [sumRange_congr hrow, sumRange_ofNat]; rfl
  have hfourier : (2 ^ n : Int) * sCard =
      sumRange (fun g => walshHat n indB g *
        sumRange (fun x => indB x * (walshHat n (indA x) g) ^ 2 * walshChi g x) (2 ^ n)) (2 ^ n) := by
    calc (2 ^ n : Int) * sCard
        = (2 ^ n : Int) * sumRange (fun x => sumRange (fun x' =>
            indB x * indB x' * sumRange (fun y => indA x y * indA x (y ^^^ (x ^^^ x'))) (2 ^ n)) (2 ^ n)) (2 ^ n) := by
            rw [hdiag]
      _ = sumRange (fun x => sumRange (fun x' =>
            indB x * indB x' * ((2 ^ n : Int) * sumRange (fun y => indA x y * indA x (y ^^^ (x ^^^ x'))) (2 ^ n))) (2 ^ n)) (2 ^ n) := by
            rw [← sumRange_mul_left]
            apply sumRange_congr; intro x _
            rw [← sumRange_mul_left]
            exact sumRange_congr (fun x' _ => by ac_rfl)
      _ = sumRange (fun x => sumRange (fun x' =>
            indB x * indB x' * sumRange (fun g => (walshHat n (indA x) g) ^ 2 * walshChi g (x ^^^ x')) (2 ^ n)) (2 ^ n)) (2 ^ n) := by
            apply sumRange_congr; intro x hx; apply sumRange_congr; intro x' hx'
            rw [walsh_autocorr_identity n (x ^^^ x') (xor_lt_pow_two hx hx') (indA x)]
      _ = sumRange (fun x => sumRange (fun g =>
            (indB x * (walshHat n (indA x) g) ^ 2 * walshChi g x) *
            sumRange (fun x' => indB x' * walshChi g x') (2 ^ n)) (2 ^ n)) (2 ^ n) := by
            apply sumRange_congr; intro x _
            have h1 : sumRange (fun x' => indB x * indB x' * sumRange (fun g => (walshHat n (indA x) g) ^ 2 * walshChi g (x ^^^ x')) (2 ^ n)) (2 ^ n) =
                sumRange (fun x' => sumRange (fun g => (indB x * (walshHat n (indA x) g) ^ 2 * walshChi g x) * (indB x' * walshChi g x')) (2 ^ n)) (2 ^ n) := by
              apply sumRange_congr; intro x' _
              rw [← sumRange_mul_left]
              apply sumRange_congr; intro g _
              rw [walshChi_mul]; ac_rfl
            rw [h1, sumRange_swap]
            exact sumRange_congr (fun g _ => sumRange_mul_left _ _ _)
      _ = sumRange (fun g => walshHat n indB g *
            sumRange (fun x => indB x * (walshHat n (indA x) g) ^ 2 * walshChi g x) (2 ^ n)) (2 ^ n) := by
            rw [sumRange_swap]
            apply sumRange_congr; intro g _
            rw [sumRange_mul_right, Int.mul_comm]; rfl
  have hpow_pos : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
  have hsplit : sumRange (fun g => walshHat n indB g *
      sumRange (fun x => indB x * (walshHat n (indA x) g) ^ 2 * walshChi g x) (2 ^ n)) (2 ^ n) =
      walshHat n indB 0 * sumRange (fun x => indB x * (walshHat n (indA x) 0) ^ 2 * walshChi 0 x) (2 ^ n) +
      sumRange (fun g => if g = 0 then 0 else walshHat n indB g *
        sumRange (fun x => indB x * (walshHat n (indA x) g) ^ 2 * walshChi g x) (2 ^ n)) (2 ^ n) := by
    have haux : ∀ (F : Nat → Int) (m : Nat), 0 < m →
        sumRange F m = F 0 + sumRange (fun g => if g = 0 then 0 else F g) m := by
      intro F m; induction m with
      | zero => intro h; omega
      | succ r ih =>
          intro _
          by_cases hr : r = 0
          · subst hr; simp [sumRange]
          · simp only [sumRange, ih (by omega), hr, ↓reduceIte]; omega
    exact haux _ (2 ^ n) hpow_pos
  have hg0_B : walshHat n indB 0 = bCard := by
    unfold walshHat; simp only [walshChi_zero_left, Int.mul_one, bCard]
    rw [countRange_eq_sumRangeNat, ← sumRange_ofNat]
    apply sumRange_congr; intro x _; simp only [indB]; cases skewProjF2 n S x <;> simp
  have hg0_Ax : ∀ x, walshHat n (indA x) 0 = (countRange (fun y => S x y) (2 ^ n) : Int) := by
    intro x; unfold walshHat; simp only [walshChi_zero_left, Int.mul_one]
    rw [countRange_eq_sumRangeNat, ← sumRange_ofNat]
    apply sumRange_congr; intro y _; simp only [indA]; cases S x y <;> simp
  have hg0_ge : sCard ^ 2 ≤
      walshHat n indB 0 * sumRange (fun x => indB x * (walshHat n (indA x) 0) ^ 2 * walshChi 0 x) (2 ^ n) := by
    have hcs := int_cauchy_schwarz_sc indB (fun x => (countRange (fun y => S x y) (2 ^ n) : Int)) (2 ^ n)
    have hprod : sumRange (fun x => indB x * (countRange (fun y => S x y) (2 ^ n) : Int)) (2 ^ n) = sCard := by
      have hc : sumRange (fun x => indB x * (countRange (fun y => S x y) (2 ^ n) : Int)) (2 ^ n) =
                sumRange (fun x => (countRange (fun y => S x y) (2 ^ n) : Int)) (2 ^ n) := by
        apply sumRange_congr; intro x _
        cases hBx : skewProjF2 n S x with
        | true => simp [indB, hBx]
        | false =>
            have h0 := countRange_col_eq_zero_of_proj_false n S x hBx
            simp [indB, hBx, h0]
      rw [hc, sumRange_ofNat]; rfl
    have hBsq : sumRange (fun x => (indB x) ^ 2) (2 ^ n) = bCard := by
      simp only [bCard]
      rw [countRange_eq_sumRangeNat, ← sumRange_ofNat]
      apply sumRange_congr; intro x _; simp only [indB]; cases skewProjF2 n S x <;> simp
    have hAsq : sumRange (fun x => ((countRange (fun y => S x y) (2 ^ n) : Int)) ^ 2) (2 ^ n) =
        sumRange (fun x => indB x * (walshHat n (indA x) 0) ^ 2 * walshChi 0 x) (2 ^ n) := by
      apply sumRange_congr; intro x _
      rw [hg0_Ax x, walshChi_zero_left, Int.mul_one]
      cases hBx : skewProjF2 n S x with
      | true => simp [indB, hBx]
      | false =>
          have h0 := countRange_col_eq_zero_of_proj_false n S x hBx
          simp [indB, hBx, h0]
    rw [hprod, hBsq, hAsq] at hcs
    rwa [hg0_B]
  have h2n_pos : (0 : Int) < (2 ^ n : Int) := by
    have h1 : (0 : Int) < ((2 ^ n : Nat) : Int) := Int.ofNat_lt.mpr hpow_pos
    rwa [Int.natCast_pow, natCast_2] at h1
  have hsCard_big : 2 * (2 ^ n : Int) < sCard := by
    have h1 : ((2 * 2 ^ n : Nat) : Int) < sCard := Int.ofNat_lt.mpr hbig
    rwa [Int.natCast_mul, Int.natCast_pow, natCast_2] at h1
  apply Classical.byContradiction; intro hno
  have hall_lt : ∀ g, 0 < g → g < 2 ^ n → 2 * 2 ^ n * Int.natAbs (walshHat n indB g) < skewCardF2 n S := by
    intro g hg0 hgn
    apply Classical.byContradiction; intro hge
    exact hno ⟨g, hg0, hgn, Nat.le_of_not_lt hge⟩
  have hterm_ub : ∀ g, g < 2 ^ n →
      -(2 * (2 ^ n : Int) * (if g = 0 then 0 else walshHat n indB g *
        sumRange (fun x => indB x * (walshHat n (indA x) g) ^ 2 * walshChi g x) (2 ^ n))) ≤
      (sCard - 1) * sumRange (fun x => (walshHat n (indA x) g) ^ 2) (2 ^ n) := by
    intro g hgn
    by_cases hg0 : g = 0
    · simp only [hg0, ↓reduceIte, Int.mul_zero, Int.neg_zero]
      have hs1 : 0 ≤ sCard - 1 := by omega
      have hnn : 0 ≤ sumRange (fun x => (walshHat n (indA x) 0) ^ 2) (2 ^ n) :=
        sumRange_nonneg (fun x _ => by rw [int_pow_two_sc]; exact int_mul_self_nonneg_sc _)
      exact Int.mul_nonneg hs1 hnn
    · simp only [hg0, ↓reduceIte]
      have hlt := hall_lt g (by omega) hgn
      have hB_le : 2 * (2 ^ n : Int) * (Int.natAbs (walshHat n indB g) : Int) ≤ sCard - 1 := by
        have h1 := Int.ofNat_le.mpr (Nat.le_sub_one_of_lt hlt)
        have hs1 : (1 : Nat) ≤ skewCardF2 n S := by omega
        rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow, natCast_2, Int.natCast_sub hs1, natCast_1] at h1
        exact h1
      have hinner_abs : -(walshHat n indB g * sumRange (fun x => indB x * (walshHat n (indA x) g) ^ 2 * walshChi g x) (2 ^ n)) ≤
          (Int.natAbs (walshHat n indB g) : Int) * sumRange (fun x => (walshHat n (indA x) g) ^ 2) (2 ^ n) := by
        have h1 : -(walshHat n indB g * sumRange (fun x => indB x * (walshHat n (indA x) g) ^ 2 * walshChi g x) (2 ^ n)) =
            sumRange (fun x => -(walshHat n indB g * (indB x * (walshHat n (indA x) g) ^ 2 * walshChi g x))) (2 ^ n) := by
          rw [← sumRange_mul_left, ← sumRange_neg]
        have h2 : (Int.natAbs (walshHat n indB g) : Int) * sumRange (fun x => (walshHat n (indA x) g) ^ 2) (2 ^ n) =
            sumRange (fun x => (Int.natAbs (walshHat n indB g) : Int) * (walshHat n (indA x) g) ^ 2) (2 ^ n) :=
          (sumRange_mul_left _ _ _).symm
        rw [h1, h2]
        apply sumRange_le; intro x _
        have hsq_nn : 0 ≤ (walshHat n (indA x) g) ^ 2 := by rw [int_pow_two_sc]; exact int_mul_self_nonneg_sc _
        have hfac : -(walshHat n indB g * (indB x * (walshHat n (indA x) g) ^ 2 * walshChi g x)) =
            (-(walshHat n indB g * indB x * walshChi g x)) * (walshHat n (indA x) g) ^ 2 := by
          have : walshHat n indB g * (indB x * (walshHat n (indA x) g) ^ 2 * walshChi g x) =
                 (walshHat n indB g * indB x * walshChi g x) * (walshHat n (indA x) g) ^ 2 := by ac_rfl
          rw [this, Int.neg_mul]
        rw [hfac]
        apply Int.mul_le_mul_of_nonneg_right _ hsq_nn
        simp only [indB, walshChi]
        cases skewProjF2 n S x <;> cases dotParity g x <;> simp [Int.mul_neg_one] <;> omega
      have hmul := Int.mul_le_mul_of_nonneg_left hinner_abs (by omega : (0 : Int) ≤ 2 * (2 ^ n : Int))
      have hnn_sum : 0 ≤ sumRange (fun x => (walshHat n (indA x) g) ^ 2) (2 ^ n) :=
        sumRange_nonneg (fun x _ => by rw [int_pow_two_sc]; exact int_mul_self_nonneg_sc _)
      have hmul2 := Int.mul_le_mul_of_nonneg_right hB_le hnn_sum
      have heqL : 2 * (2 ^ n : Int) * -(walshHat n indB g * sumRange (fun x => indB x * (walshHat n (indA x) g) ^ 2 * walshChi g x) (2 ^ n)) =
          -(2 * (2 ^ n : Int) * (walshHat n indB g * sumRange (fun x => indB x * (walshHat n (indA x) g) ^ 2 * walshChi g x) (2 ^ n))) :=
        Int.mul_neg _ _
      have heqR : 2 * (2 ^ n : Int) * ((Int.natAbs (walshHat n indB g) : Int) * sumRange (fun x => (walshHat n (indA x) g) ^ 2) (2 ^ n)) =
          (2 * (2 ^ n : Int) * (Int.natAbs (walshHat n indB g) : Int)) * sumRange (fun x => (walshHat n (indA x) g) ^ 2) (2 ^ n) := by ac_rfl
      rw [heqL, heqR] at hmul
      exact Int.le_trans hmul hmul2
  have hsum_ub := sumRange_le hterm_ub
  rw [sumRange_neg, sumRange_mul_left, sumRange_mul_left] at hsum_ub
  have hparseval_tot : sumRange (fun g => sumRange (fun x => (walshHat n (indA x) g) ^ 2) (2 ^ n)) (2 ^ n) =
      (2 ^ n : Int) * sCard := by
    rw [sumRange_swap]
    have hrow : ∀ x, x < 2 ^ n →
        sumRange (fun g => (walshHat n (indA x) g) ^ 2) (2 ^ n) =
        (2 ^ n : Int) * (countRange (fun y => S x y) (2 ^ n) : Int) := by
      intro x _
      rw [walsh_parseval n (indA x)]
      congr 1
      rw [countRange_eq_sumRangeNat, ← sumRange_ofNat]
      apply sumRange_congr; intro y _; simp only [indA]; cases S x y <;> simp
    rw [sumRange_congr hrow, sumRange_mul_left, sumRange_ofNat]; rfl
  rw [hparseval_tot] at hsum_ub
  have hdiff : 2 * (2 ^ n : Int) * (sCard ^ 2 - (2 ^ n : Int) * sCard) ≤
      (sCard - 1) * ((2 ^ n : Int) * sCard) := by
    have hstep1 : sCard ^ 2 - (2 ^ n : Int) * sCard ≤
        -sumRange (fun g => if g = 0 then 0 else walshHat n indB g *
          sumRange (fun x => indB x * (walshHat n (indA x) g) ^ 2 * walshChi g x) (2 ^ n)) (2 ^ n) := by
      rw [hsplit] at hfourier; omega
    have hmul := Int.mul_le_mul_of_nonneg_left hstep1 (by omega : (0 : Int) ≤ 2 * (2 ^ n : Int))
    rw [Int.mul_neg] at hmul
    exact Int.le_trans hmul hsum_ub
  have hfactor : 2 * (2 ^ n : Int) * (sCard ^ 2 - (2 ^ n : Int) * sCard) - (sCard - 1) * ((2 ^ n : Int) * sCard) =
      ((2 ^ n : Int) * sCard) * (sCard - 2 * (2 ^ n : Int) + 1) := by
    rw [int_pow_two_sc, Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_sub, Int.mul_one]
    have e1 : 2 * (2 ^ n : Int) * (sCard * sCard) = 2 * ((2 ^ n : Int) * sCard * sCard) := by ac_rfl
    have e2 : 2 * (2 ^ n : Int) * ((2 ^ n : Int) * sCard) = ((2 ^ n : Int) * sCard) * (2 * (2 ^ n : Int)) := by ac_rfl
    have e3 : sCard * ((2 ^ n : Int) * sCard) = (2 ^ n : Int) * sCard * sCard := by ac_rfl
    rw [e1, e2, e3]; omega
  have hpos_f : (0 : Int) < (2 ^ n : Int) * sCard := Int.mul_pos (by omega) (by omega)
  have hpos_g : (0 : Int) < sCard - 2 * (2 ^ n : Int) + 1 := by omega
  have hpos_prod := Int.mul_pos hpos_f hpos_g
  omega

/-! ### Explicit Linear Hyperplane Isomorphism `𝔽₂ᵐ ≃ ker(χ_g) ⊆ 𝔽₂^{m+1}` -/

private theorem testBit_mul_two_pow_add (q r p i : Nat) (hr : r < 2 ^ p) :
    Nat.testBit (q * 2 ^ p + r) i = if i < p then Nat.testBit r i else Nat.testBit q (i - p) := by
  have h1 : (q * 2 ^ p + r) / 2 ^ i = if i < p then q * 2 ^ (p - i) + r / 2 ^ i else q / 2 ^ (i - p) := by
    by_cases hip : i < p
    · have hpow : 2 ^ p = 2 ^ i * 2 ^ (p - i) := by rw [← Nat.pow_add]; congr 1; omega
      have hfac : q * 2 ^ p = 2 ^ i * (q * 2 ^ (p - i)) := by rw [hpow]; ac_rfl
      simp only [hip, ↓reduceIte]
      rw [hfac, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2))]
    · have hpow : 2 ^ i = 2 ^ p * 2 ^ (i - p) := by rw [← Nat.pow_add]; congr 1; omega
      simp only [hip, ↓reduceIte]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm q (2 ^ p),
          Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hr, Nat.add_zero]
  rw [Nat.testBit_eq_decide_div_mod_eq, h1]
  by_cases hip : i < p
  · simp only [hip, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ (p - i) = 2 * 2 ^ (p - i - 1) := by
      calc 2 ^ (p - i) = 2 ^ ((p - i - 1) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (p - i - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hmul : q * (2 * 2 ^ (p - i - 1)) = 2 * (q * 2 ^ (p - i - 1)) := by ac_rfl
    rw [hmul, Nat.mul_add_mod]
  · simp only [hip, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]

private def insertBit (k u b : Nat) : Nat :=
  ((u / 2 ^ k) * 2 + b) * 2 ^ k + u % 2 ^ k

private def removeBit (k x : Nat) : Nat :=
  (x / 2 ^ (k + 1)) * 2 ^ k + x % 2 ^ k

private theorem testBit_insertBit (k u b i : Nat) (hb : b < 2) :
    Nat.testBit (insertBit k u b) i =
      if i < k then Nat.testBit u i
      else if i = k then (b == 1)
      else Nat.testBit u (i - 1) := by
  unfold insertBit
  have h2k : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  rw [testBit_mul_two_pow_add _ _ k i (Nat.mod_lt u h2k)]
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte, Nat.testBit_mod_two_pow, decide_true, Bool.true_and]
  · simp only [hik, ↓reduceIte]
    have h1 : (u / 2 ^ k) * 2 + b = (u / 2 ^ k) * 2 ^ 1 + b := by simp
    rw [h1, testBit_mul_two_pow_add _ _ 1 (i - k) (by simpa using hb)]
    by_cases heq : i = k
    · subst heq; simp only [Nat.sub_self, Nat.zero_lt_one, ↓reduceIte, ← and_one_eq_one_iff_testBit0, Nat.and_one_is_mod, Nat.mod_eq_of_lt hb]
    · have hgt : ¬(i - k < 1) := by omega
      simp only [hgt, heq, ↓reduceIte, Nat.testBit_div_two_pow]
      congr 1; omega

private theorem testBit_removeBit (k x i : Nat) :
    Nat.testBit (removeBit k x) i =
      if i < k then Nat.testBit x i else Nat.testBit x (i + 1) := by
  unfold removeBit
  have h2k : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  rw [testBit_mul_two_pow_add _ _ k i (Nat.mod_lt x h2k)]
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte, Nat.testBit_mod_two_pow, decide_true, Bool.true_and]
  · simp only [hik, ↓reduceIte, Nat.testBit_div_two_pow]
    congr 1; omega

private theorem insertBit_lt {m k u b : Nat} (hkm : k ≤ m) (hu : u < 2 ^ m) (hb : b < 2) :
    insertBit k u b < 2 ^ (m + 1) := by
  unfold insertBit
  have h2k : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  have hpow : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hq : u / 2 ^ k < 2 ^ (m - k) := by
    rw [hpow, Nat.mul_comm] at hu; exact Nat.div_lt_of_lt_mul hu
  have htop : (u / 2 ^ k) * 2 + b < 2 ^ (m - k) * 2 := by omega
  have hmul : ((u / 2 ^ k) * 2 + b + 1) * 2 ^ k ≤ (2 ^ (m - k) * 2) * 2 ^ k :=
    Nat.mul_le_mul_right _ htop
  have hpow2 : (2 ^ (m - k) * 2) * 2 ^ k = 2 ^ (m + 1) := by
    calc (2 ^ (m - k) * 2) * 2 ^ k = (2 ^ (m - k) * 2 ^ k) * 2 := by ac_rfl
      _ = 2 ^ m * 2 := by rw [← hpow]
      _ = 2 ^ (m + 1) := (Nat.pow_succ 2 m).symm
  have hmod : u % 2 ^ k < 2 ^ k := Nat.mod_lt u h2k
  rw [Nat.add_mul, Nat.one_mul, hpow2] at hmul; omega

private theorem removeBit_lt {m k x : Nat} (hkm : k ≤ m) (hx : x < 2 ^ (m + 1)) :
    removeBit k x < 2 ^ m := by
  unfold removeBit
  have h2k : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  have hpow : 2 ^ (m + 1) = 2 ^ (m - k) * 2 ^ (k + 1) := by rw [← Nat.pow_add]; congr 1; omega
  have hq : x / 2 ^ (k + 1) < 2 ^ (m - k) := by
    rw [hpow, Nat.mul_comm] at hx; exact Nat.div_lt_of_lt_mul hx
  have hmul : (x / 2 ^ (k + 1) + 1) * 2 ^ k ≤ 2 ^ (m - k) * 2 ^ k :=
    Nat.mul_le_mul_right _ hq
  have hpow2 : 2 ^ (m - k) * 2 ^ k = 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
  have hmod : x % 2 ^ k < 2 ^ k := Nat.mod_lt x h2k
  rw [Nat.add_mul, Nat.one_mul, hpow2] at hmul; omega

private theorem insertBit_xor_zero (k u v : Nat) :
    insertBit k (u ^^^ v) 0 = insertBit k u 0 ^^^ insertBit k v 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, testBit_insertBit k (u ^^^ v) 0 i (by decide),
      testBit_insertBit k u 0 i (by decide), testBit_insertBit k v 0 i (by decide)]
  by_cases hik : i < k
  · simp [hik, Nat.testBit_xor]
  · by_cases heq : i = k
    · simp [heq]
    · simp [hik, heq, Nat.testBit_xor]

private theorem insertBit_one_eq_xor (k u : Nat) :
    insertBit k u 1 = insertBit k u 0 ^^^ 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, testBit_insertBit k u 1 i (by decide),
      testBit_insertBit k u 0 i (by decide), Nat.testBit_two_pow]
  by_cases hik : i < k
  · have hne : k ≠ i := by omega
    simp [hik, hne]
  · by_cases heq : i = k
    · subst heq; simp
    · have hne : k ≠ i := fun h => heq h.symm
      simp [hik, heq, hne]

private theorem removeBit_insertBit (k u b : Nat) (hb : b < 2) :
    removeBit k (insertBit k u b) = u := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_removeBit]
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte, testBit_insertBit k u b i hb]
  · have h1 : ¬(i + 1 < k) := by omega
    have h2 : i + 1 ≠ k := by omega
    simp only [hik, ↓reduceIte, testBit_insertBit k u b (i + 1) hb, h1, h2, Nat.add_sub_cancel]

private theorem insertBit_removeBit (k x : Nat) :
    insertBit k (removeBit k x) (if Nat.testBit x k then 1 else 0) = x := by
  apply Nat.eq_of_testBit_eq; intro i
  have hb : (if Nat.testBit x k then 1 else 0) < 2 := by cases Nat.testBit x k <;> decide
  rw [testBit_insertBit k (removeBit k x) _ i hb]
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte, testBit_removeBit]
  · by_cases heq : i = k
    · subst heq; simp only [hik, ↓reduceIte]; cases Nat.testBit x i <;> rfl
    · have h1 : ¬(i - 1 < k) := by omega
      have h2 : i - 1 + 1 = i := by omega
      simp only [hik, heq, ↓reduceIte, testBit_removeBit, h1, h2]

private theorem sumRangeNat_add_split_sc (G : Nat → Nat) (m n : Nat) :
    sumRangeNat G (m + n) = sumRangeNat G m + sumRangeNat (fun r => G (m + r)) n := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ r ih =>
      change sumRangeNat G ((m + r) + 1) = _
      simp only [sumRangeNat, ih]; omega

/-- **Unconditional All-`n` Skew-Corner Potential Theorem (`skew_corner_f2_potential_bound`):**
    For EVERY `n : Nat` and EVERY skew-corner-free `S ⊆ 𝔽₂ⁿ × 𝔽₂ⁿ`:
      `(n + 1) * |S|² ≤ 16 * |B| * 2^{3n}`
    where `B = skewProjF2 n S` is the first-coordinate projection. -/
theorem skew_corner_f2_potential_bound : ∀ (n : Nat) (S : Nat → Nat → Bool),
    IsSkewCornerFreeF2 n S →
    (n + 1) * (skewCardF2 n S) ^ 2 ≤ 16 * countRange (skewProjF2 n S) (2 ^ n) * 2 ^ (3 * n) := by
  intro n
  induction n with
  | zero =>
      intro S _
      have hcard : skewCardF2 0 S = countRange (skewProjF2 0 S) 1 := by
        simp only [skewCardF2, sumRangeNat, countRange, skewProjF2, List.range, List.range.loop,
          List.any_cons, List.any_nil, Bool.or_false, Nat.pow_zero, Nat.zero_add]
      have hle1 : countRange (skewProjF2 0 S) 1 ≤ 1 := countRange_le _ 1
      rw [hcard, Nat.pow_two]; simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
      have : countRange (skewProjF2 0 S) 1 * countRange (skewProjF2 0 S) 1 ≤ countRange (skewProjF2 0 S) 1 := by
        calc countRange (skewProjF2 0 S) 1 * countRange (skewProjF2 0 S) 1
            ≤ 1 * countRange (skewProjF2 0 S) 1 := Nat.mul_le_mul_right _ hle1
          _ = countRange (skewProjF2 0 S) 1 := Nat.one_mul _
      omega
  | succ m ih =>
      intro S hscf
      let N := 2 ^ (m + 1)
      let M := 2 ^ m
      let sCard := skewCardF2 (m + 1) S
      let bCard := countRange (skewProjF2 (m + 1) S) N
      have hM_pos : 0 < M := Nat.pow_pos (by decide : 0 < 2)
      have hN_eq : N = 2 * M := by simp only [N, M, Nat.pow_succ, Nat.mul_comm]
      by_cases hsmall : sCard ≤ 2 * N
      · -- Case 1: `|S| ≤ 2 * 2^(m+1)`!
        by_cases hS0 : sCard = 0
        · change (m + 1 + 1) * sCard ^ 2 ≤ _
          simp [hS0]
        · have hb_pos : 1 ≤ bCard := by
            apply Classical.byContradiction; intro h0
            have hb0 : bCard = 0 := by omega
            have hall0 : ∀ x, x < N → countRange (fun y => S x y) N = 0 := by
              intro x hx
              have hBf : skewProjF2 (m + 1) S x = false := by
                cases h : skewProjF2 (m + 1) S x with
                | false => rfl
                | true =>
                    have : 0 < bCard := countRange_pos_iff.mpr ⟨x, hx, h⟩
                    omega
              exact countRange_col_eq_zero_of_proj_false (m + 1) S x hBf
            have : sCard = 0 := by
              change sumRangeNat (fun x => countRange (fun y => S x y) N) N = 0
              rw [sumRangeNat_congr hall0]; simp [sumRangeNat_zero]
            omega
          have hpow_ge : m + 2 ≤ N := by
            have hlin : ∀ r, r + 1 ≤ 2 ^ r := by
              intro r; induction r with
              | zero => omega
              | succ k ihk => rw [Nat.pow_succ]; omega
            exact hlin (m + 1)
          have hsq : sCard ^ 2 ≤ 4 * N ^ 2 := by
            have := Nat.pow_le_pow_left hsmall 2
            rwa [Nat.mul_pow] at this
          have h3 : N * N ^ 2 = 2 ^ (3 * (m + 1)) := by
            calc N * N ^ 2 = N ^ 1 * N ^ 2 := by rw [Nat.pow_one]
              _ = N ^ (1 + 2) := (Nat.pow_add N 1 2).symm
              _ = (2 ^ (m + 1)) ^ 3 := rfl
              _ = 2 ^ ((m + 1) * 3) := (Nat.pow_mul 2 (m + 1) 3).symm
              _ = 2 ^ (3 * (m + 1)) := by rw [Nat.mul_comm]
          calc (m + 1 + 1) * sCard ^ 2
              ≤ N * (4 * N ^ 2) := Nat.mul_le_mul hpow_ge hsq
            _ = 4 * (N * N ^ 2) := by ac_rfl
            _ = 4 * 2 ^ (3 * (m + 1)) := by rw [h3]
            _ ≤ 16 * 1 * 2 ^ (3 * (m + 1)) := Nat.mul_le_mul_right _ (by omega)
            _ ≤ 16 * bCard * 2 ^ (3 * (m + 1)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hb_pos)
      · -- Case 2: `|S| > 2 * 2^(m+1)` — extract large Walsh frequency `0 < g < 2^(m+1)`!
        have hbig : 2 * 2 ^ (m + 1) < sCard := Nat.lt_of_not_le hsmall
        obtain ⟨g, hg0, hgn, hfourier⟩ := skew_corner_f2_large_fourier (m + 1) S hscf hbig
        obtain ⟨k, hkn, htk⟩ := exists_testBit_true hg0 hgn
        have hkm : k ≤ m := by omega
        -- Explicit linear hyperplane isomorphism `phi0 : [0, 2^m) → ker(χ_g)` and coset `phi1 = phi0 ⊕ 2^k`!
        let phi0 : Nat → Nat := fun u => insertBit k u (if dotParity g (insertBit k u 0) then 1 else 0)
        let phi1 : Nat → Nat := fun u => phi0 u ^^^ 2 ^ k
        have hphi0_lt : ∀ u, u < M → phi0 u < N := fun u hu =>
          insertBit_lt hkm hu (by cases dotParity g (insertBit k u 0) <;> decide)
        have hphi1_lt : ∀ u, u < M → phi1 u < N := fun u hu =>
          xor_lt_pow_two (hphi0_lt u hu) (Nat.pow_lt_pow_right (by decide : 1 < 2) hkn)
        have hphi0_ker : ∀ u, dotParity g (phi0 u) = false := by
          intro u; simp only [phi0]
          cases hdp : dotParity g (insertBit k u 0) with
          | false => exact hdp
          | true =>
              simp only [↓reduceIte, insertBit_one_eq_xor, dotParity_xor_right, hdp, dotParity_pow2, htk]
              rfl
        have hphi1_coset : ∀ u, dotParity g (phi1 u) = true := by
          intro u; simp only [phi1, dotParity_xor_right, hphi0_ker u, dotParity_pow2, htk]; rfl
        have hphi0_hom : ∀ u v, phi0 (u ^^^ v) = phi0 u ^^^ phi0 v := by
          intro u v
          have h1 : dotParity g (insertBit k (u ^^^ v) 0) =
                    xor (dotParity g (insertBit k u 0)) (dotParity g (insertBit k v 0)) := by
            rw [insertBit_xor_zero, dotParity_xor_right]
          simp only [phi0, h1]
          cases hdu : dotParity g (insertBit k u 0) <;> cases hdv : dotParity g (insertBit k v 0)
          · simp [insertBit_xor_zero]
          · simp [insertBit_one_eq_xor, insertBit_xor_zero, xor_assoc']
          · simp [insertBit_one_eq_xor, insertBit_xor_zero]
            rw [xor_assoc', xor_comm' (insertBit k v 0) (2 ^ k), ← xor_assoc']
          · simp [insertBit_one_eq_xor, insertBit_xor_zero]
            calc insertBit k u 0 ^^^ insertBit k v 0
                = insertBit k u 0 ^^^ (2 ^ k ^^^ (2 ^ k ^^^ insertBit k v 0)) := by rw [xor_cancel_left]
              _ = (insertBit k u 0 ^^^ 2 ^ k) ^^^ (2 ^ k ^^^ insertBit k v 0) := (xor_assoc' _ _ _).symm
              _ = (insertBit k u 0 ^^^ 2 ^ k) ^^^ (insertBit k v 0 ^^^ 2 ^ k) := by rw [xor_comm' (2 ^ k)]
        have hphi1_hom : ∀ u v, phi1 u ^^^ phi0 v = phi1 (u ^^^ v) := by
          intro u v; simp only [phi1, hphi0_hom]
          rw [xor_assoc', xor_comm' (2 ^ k) (phi0 v), ← xor_assoc']
        have hphi0_nz : ∀ u, u ≠ 0 → phi0 u ≠ 0 := by
          intro u hu hz
          have hrem := congrArg (removeBit k) hz
          have hb : (if dotParity g (insertBit k u 0) then 1 else 0) < 2 := by
            cases dotParity g (insertBit k u 0) <;> decide
          rw [removeBit_insertBit k u _ hb] at hrem
          have hrem0 : removeBit k 0 = 0 := by simp [removeBit]
          rw [hrem0] at hrem; exact hu hrem
        -- Explicit bijection `enc x = (if dotParity g x then M else 0) + removeBit k x` on `[0, 2^(m+1))`!
        let enc : Nat → Nat := fun x => (if dotParity g x then M else 0) + removeBit k x
        let dec : Nat → Nat := fun w => if w < M then phi0 w else phi1 (w - M)
        have henc_lt : ∀ x, x < N → enc x < N := by
          intro x hx
          have hr := removeBit_lt hkm hx
          simp only [enc]; cases dotParity g x <;> simp <;> omega
        have hdec_lt : ∀ w, w < N → dec w < N := by
          intro w hw
          simp only [dec]; by_cases hwm : w < M
          · simp only [hwm, ↓reduceIte]; exact hphi0_lt w hwm
          · simp only [hwm, ↓reduceIte]; exact hphi1_lt (w - M) (by omega)
        have hLR : ∀ x, x < N → dec (enc x) = x := by
          intro x hx
          have hr := removeBit_lt hkm hx
          have hbit_eq : ∀ y, dotParity g y = false →
              Nat.testBit y k = dotParity g (insertBit k (removeBit k y) 0) := by
            intro y hdy
            have hrec := insertBit_removeBit k y
            cases hty : Nat.testBit y k with
            | false =>
                simp only [hty, Bool.false_eq_true, ↓reduceIte] at hrec
                rw [hrec, hdy]
            | true =>
                simp only [hty, ↓reduceIte, insertBit_one_eq_xor] at hrec
                have h2 := congrArg (dotParity g) hrec
                rw [dotParity_xor_right, hdy, dotParity_pow2, htk] at h2
                cases hdp : dotParity g (insertBit k (removeBit k y) 0) <;> simp [hdp] at h2 ⊢
          cases hdx : dotParity g x with
          | false =>
              have hlt : enc x < M := by simp only [enc, hdx, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact hr
              simp only [dec, hlt, ↓reduceIte]
              simp only [enc, hdx, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, phi0]
              rw [← hbit_eq x hdx]
              exact insertBit_removeBit k x
          | true =>
              have hge : ¬(enc x < M) := by simp only [enc, hdx, ↓reduceIte]; omega
              have hsub : enc x - M = removeBit k x := by simp only [enc, hdx, ↓reduceIte]; omega
              simp only [dec, hge, ↓reduceIte, hsub, phi1]
              have hdx' : dotParity g (x ^^^ 2 ^ k) = false := by
                rw [dotParity_xor_right, hdx, dotParity_pow2, htk]; rfl
              have hrem_eq : removeBit k (x ^^^ 2 ^ k) = removeBit k x := by
                apply Nat.eq_of_testBit_eq; intro i
                rw [testBit_removeBit, testBit_removeBit]
                by_cases hik : i < k
                · have hne : k ≠ i := by omega
                  simp [hik, Nat.testBit_xor, hne]
                · have hne : k ≠ i + 1 := by omega
                  simp [hik, Nat.testBit_xor, hne]
              have hphi0_x' : phi0 (removeBit k x) = x ^^^ 2 ^ k := by
                rw [← hrem_eq]
                simp only [phi0]; rw [← hbit_eq (x ^^^ 2 ^ k) hdx']
                exact insertBit_removeBit k (x ^^^ 2 ^ k)
              rw [hphi0_x', xor_cancel_right]
        have hRL : ∀ w, w < N → enc (dec w) = w := by
          intro w hw
          by_cases hwm : w < M
          · simp only [dec, hwm, ↓reduceIte, enc, hphi0_ker w, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact removeBit_insertBit k w _ (by cases dotParity g (insertBit k w 0) <;> decide)
          · simp only [dec, hwm, ↓reduceIte, enc, hphi1_coset (w - M), ↓reduceIte]
            have hrem1 : removeBit k (phi1 (w - M)) = w - M := by
              have heq : removeBit k (phi0 (w - M) ^^^ 2 ^ k) = removeBit k (phi0 (w - M)) := by
                apply Nat.eq_of_testBit_eq; intro i
                rw [testBit_removeBit, testBit_removeBit]
                by_cases hik : i < k
                · have hne : k ≠ i := by omega
                  simp [hik, Nat.testBit_xor, hne]
                · have hne : k ≠ i + 1 := by omega
                  simp [hik, Nat.testBit_xor, hne]
              simp only [phi1, heq]
              exact removeBit_insertBit k (w - M) _ (by cases dotParity g (insertBit k (w - M) 0) <;> decide)
            rw [hrem1]; omega
        -- Universal partition identity for ANY `F : Nat → Nat` and `G : Nat → Int`:
        have hpartNat : ∀ F : Nat → Nat,
            sumRangeNat F N = sumRangeNat (fun u => F (phi0 u)) M + sumRangeNat (fun u => F (phi1 u)) M := by
          intro F
          have hbij := sumRangeNat_eq_of_bij F (fun w => F (dec w)) enc dec henc_lt hdec_lt hLR hRL
            (fun x hx => by rw [hLR x hx])
          have hN2 : N = M + M := by omega
          rw [hbij, hN2, sumRangeNat_add_split_sc]
          congr 1
          · exact sumRangeNat_congr (fun u hu => by simp only [dec, hu, ↓reduceIte])
          · exact sumRangeNat_congr (fun u _ => by
              have hge : ¬(M + u < M) := by omega
              have hsub : M + u - M = u := by omega
              simp only [dec, hge, ↓reduceIte, hsub])
        -- Define the 4 induced skew-corner-free sets `S_{i,j}` on `𝔽₂ᵐ × 𝔽₂ᵐ`!
        let S00 : Nat → Nat → Bool := fun u v => S (phi0 u) (phi0 v)
        let S01 : Nat → Nat → Bool := fun u v => S (phi0 u) (phi1 v)
        let S10 : Nat → Nat → Bool := fun u v => S (phi1 u) (phi0 v)
        let S11 : Nat → Nat → Bool := fun u v => S (phi1 u) (phi1 v)
        have hscf00 : IsSkewCornerFreeF2 m S00 := by
          intro u v v' a hu hv hv' ha ha0 h1 h2
          simp only [S00] at h1 h2 ⊢
          rw [hphi0_hom v a] at h2; rw [hphi0_hom u a]
          exact hscf (phi0 u) (phi0 v) (phi0 v') (phi0 a) (hphi0_lt u hu) (hphi0_lt v hv) (hphi0_lt v' hv')
            (hphi0_lt a ha) (hphi0_nz a ha0) h1 h2
        have hscf01 : IsSkewCornerFreeF2 m S01 := by
          intro u v v' a hu hv hv' ha ha0 h1 h2
          simp only [S01] at h1 h2 ⊢
          rw [← hphi1_hom v a] at h2; rw [hphi0_hom u a]
          exact hscf (phi0 u) (phi1 v) (phi1 v') (phi0 a) (hphi0_lt u hu) (hphi1_lt v hv) (hphi1_lt v' hv')
            (hphi0_lt a ha) (hphi0_nz a ha0) h1 h2
        have hscf10 : IsSkewCornerFreeF2 m S10 := by
          intro u v v' a hu hv hv' ha ha0 h1 h2
          simp only [S10] at h1 h2 ⊢
          rw [hphi0_hom v a] at h2; rw [← hphi1_hom u a]
          exact hscf (phi1 u) (phi0 v) (phi0 v') (phi0 a) (hphi1_lt u hu) (hphi0_lt v hv) (hphi0_lt v' hv')
            (hphi0_lt a ha) (hphi0_nz a ha0) h1 h2
        have hscf11 : IsSkewCornerFreeF2 m S11 := by
          intro u v v' a hu hv hv' ha ha0 h1 h2
          simp only [S11] at h1 h2 ⊢
          rw [← hphi1_hom v a] at h2; rw [← hphi1_hom u a]
          exact hscf (phi1 u) (phi1 v) (phi1 v') (phi0 a) (hphi1_lt u hu) (hphi1_lt v hv) (hphi1_lt v' hv')
            (hphi0_lt a ha) (hphi0_nz a ha0) h1 h2
        -- Decompose `sCard = s0 + s1` where `s0 = |S00| + |S01|` and `s1 = |S10| + |S11|`!
        let s0 := skewCardF2 m S00 + skewCardF2 m S01
        let s1 := skewCardF2 m S10 + skewCardF2 m S11
        have hcol_split : ∀ x, countRange (fun y => S x y) N =
            countRange (fun v => S x (phi0 v)) M + countRange (fun v => S x (phi1 v)) M := by
          intro x
          rw [countRange_eq_sumRangeNat, countRange_eq_sumRangeNat, countRange_eq_sumRangeNat]
          exact hpartNat (fun y => if S x y = true then 1 else 0)
        have hs_split : sCard = s0 + s1 := by
          change sumRangeNat (fun x => countRange (fun y => S x y) N) N = _
          rw [hpartNat (fun x => countRange (fun y => S x y) N)]
          congr 1
          · rw [sumRangeNat_congr (fun u _ => hcol_split (phi0 u)), sumRangeNat_add]; rfl
          · rw [sumRangeNat_congr (fun u _ => hcol_split (phi1 u)), sumRangeNat_add]; rfl
        -- Decompose `bCard = b0 + b1` and relate `|b0 - b1| = |B̂(g)|`!
        let b0 := countRange (fun u => skewProjF2 (m + 1) S (phi0 u)) M
        let b1 := countRange (fun u => skewProjF2 (m + 1) S (phi1 u)) M
        have hb_split : bCard = b0 + b1 := by
          simp only [bCard, b0, b1, countRange_eq_sumRangeNat]
          exact hpartNat (fun x => if skewProjF2 (m + 1) S x = true then 1 else 0)
        have hBhat_eq : walshHat (m + 1) (fun x => if skewProjF2 (m + 1) S x then 1 else 0) g =
            (b0 : Int) - (b1 : Int) := by
          unfold walshHat
          have hpartInt : ∀ F : Nat → Int,
              sumRange F N = sumRange (fun u => F (phi0 u)) M + sumRange (fun u => F (phi1 u)) M := by
            intro F
            have hbij := sumRange_eq_of_bij F (fun w => F (dec w)) enc dec henc_lt hdec_lt hLR hRL
              (fun x hx => by rw [hLR x hx])
            have hN2 : N = M + M := by omega
            have hadd : ∀ a b, sumRange (fun w => F (dec w)) (a + b) =
                sumRange (fun w => F (dec w)) a + sumRange (fun r => F (dec (a + r))) b := by
              intro a b; induction b with
              | zero => simp [sumRange]
              | succ r ihr =>
                  change sumRange (fun w => F (dec w)) ((a + r) + 1) = _
                  simp only [sumRange, ihr]; omega
            rw [hbij, hN2, hadd M M]
            congr 1
            · exact sumRange_congr (fun u hu => by simp only [dec, hu, ↓reduceIte])
            · exact sumRange_congr (fun u _ => by
                have hge : ¬(M + u < M) := by omega
                have hsub : M + u - M = u := by omega
                simp only [dec, hge, ↓reduceIte, hsub])
          rw [hpartInt]
          have h0 : sumRange (fun u => (if skewProjF2 (m + 1) S (phi0 u) then (1 : Int) else 0) * walshChi g (phi0 u)) M = (b0 : Int) := by
            simp only [b0, countRange_eq_sumRangeNat, ← sumRange_ofNat]
            apply sumRange_congr; intro u _
            have hchi : walshChi g (phi0 u) = 1 := by unfold walshChi; rw [hphi0_ker u]; rfl
            rw [hchi, Int.mul_one]; cases skewProjF2 (m + 1) S (phi0 u) <;> simp
          have h1 : sumRange (fun u => (if skewProjF2 (m + 1) S (phi1 u) then (1 : Int) else 0) * walshChi g (phi1 u)) M = -(b1 : Int) := by
            simp only [b1, countRange_eq_sumRangeNat, ← sumRange_ofNat, ← sumRange_neg]
            apply sumRange_congr; intro u _
            have hchi : walshChi g (phi1 u) = -1 := by unfold walshChi; rw [hphi1_coset u]; rfl
            rw [hchi]; cases skewProjF2 (m + 1) S (phi1 u) <;> simp
          rw [h0, h1]; omega
        -- Projections of `S00, S01` are subsets of `b0`, and `S10, S11` are subsets of `b1`!
        have hb00 : countRange (skewProjF2 m S00) M ≤ b0 := by
          simp only [b0, countRange_eq_sumRangeNat]
          apply sumRangeNat_le; intro u _
          cases h : skewProjF2 m S00 u with
          | false => simp
          | true =>
              obtain ⟨v, hv, hS⟩ := (skewProjF2_iff m S00 u).mp h
              have ht : skewProjF2 (m + 1) S (phi0 u) = true :=
                (skewProjF2_iff (m + 1) S (phi0 u)).mpr ⟨phi0 v, hphi0_lt v hv, hS⟩
              simp [ht]
        have hb01 : countRange (skewProjF2 m S01) M ≤ b0 := by
          simp only [b0, countRange_eq_sumRangeNat]
          apply sumRangeNat_le; intro u _
          cases h : skewProjF2 m S01 u with
          | false => simp
          | true =>
              obtain ⟨v, hv, hS⟩ := (skewProjF2_iff m S01 u).mp h
              have ht : skewProjF2 (m + 1) S (phi0 u) = true :=
                (skewProjF2_iff (m + 1) S (phi0 u)).mpr ⟨phi1 v, hphi1_lt v hv, hS⟩
              simp [ht]
        have hb10 : countRange (skewProjF2 m S10) M ≤ b1 := by
          simp only [b1, countRange_eq_sumRangeNat]
          apply sumRangeNat_le; intro u _
          cases h : skewProjF2 m S10 u with
          | false => simp
          | true =>
              obtain ⟨v, hv, hS⟩ := (skewProjF2_iff m S10 u).mp h
              have ht : skewProjF2 (m + 1) S (phi1 u) = true :=
                (skewProjF2_iff (m + 1) S (phi1 u)).mpr ⟨phi0 v, hphi0_lt v hv, hS⟩
              simp [ht]
        have hb11 : countRange (skewProjF2 m S11) M ≤ b1 := by
          simp only [b1, countRange_eq_sumRangeNat]
          apply sumRangeNat_le; intro u _
          cases h : skewProjF2 m S11 u with
          | false => simp
          | true =>
              obtain ⟨v, hv, hS⟩ := (skewProjF2_iff m S11 u).mp h
              have ht : skewProjF2 (m + 1) S (phi1 u) = true :=
                (skewProjF2_iff (m + 1) S (phi1 u)).mpr ⟨phi1 v, hphi1_lt v hv, hS⟩
              simp [ht]
        -- Apply IH to the larger of `(S00, S01)` and `(S10, S11)`!
        let L : Nat := 8 * 2 ^ (3 * (m + 1))
        have h8pow : 8 * 2 ^ (3 * m) = 2 ^ (3 * (m + 1)) := by
          have : 3 * (m + 1) = 3 * m + 3 := by omega
          rw [this, Nat.pow_add]; ac_rfl
        have hs0_bd : (m + 1) * s0 ^ 2 ≤ L * b0 := by
          have hmax : s0 ≤ 2 * max (skewCardF2 m S00) (skewCardF2 m S01) := by
            simp only [s0]; omega
          have hsq : s0 ^ 2 ≤ 4 * (max (skewCardF2 m S00) (skewCardF2 m S01)) ^ 2 := by
            have := Nat.pow_le_pow_left hmax 2; rwa [Nat.mul_pow] at this
          have hih_max : (m + 1) * (max (skewCardF2 m S00) (skewCardF2 m S01)) ^ 2 ≤ 16 * b0 * 2 ^ (3 * m) := by
            by_cases hle : skewCardF2 m S00 ≤ skewCardF2 m S01
            · rw [Nat.max_eq_right hle]
              exact Nat.le_trans (ih S01 hscf01) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hb01))
            · rw [Nat.max_eq_left (by omega)]
              exact Nat.le_trans (ih S00 hscf00) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hb00))
          calc (m + 1) * s0 ^ 2
              ≤ (m + 1) * (4 * (max (skewCardF2 m S00) (skewCardF2 m S01)) ^ 2) := Nat.mul_le_mul_left _ hsq
            _ = 4 * ((m + 1) * (max (skewCardF2 m S00) (skewCardF2 m S01)) ^ 2) := by ac_rfl
            _ ≤ 4 * (16 * b0 * 2 ^ (3 * m)) := Nat.mul_le_mul_left 4 hih_max
            _ = (4 * 16) * (2 ^ (3 * m) * b0) := by ac_rfl
            _ = (8 * 8) * (2 ^ (3 * m) * b0) := rfl
            _ = 8 * (8 * 2 ^ (3 * m)) * b0 := by ac_rfl
            _ = L * b0 := by rw [h8pow]
        have hs1_bd : (m + 1) * s1 ^ 2 ≤ L * b1 := by
          have hmax : s1 ≤ 2 * max (skewCardF2 m S10) (skewCardF2 m S11) := by
            simp only [s1]; omega
          have hsq : s1 ^ 2 ≤ 4 * (max (skewCardF2 m S10) (skewCardF2 m S11)) ^ 2 := by
            have := Nat.pow_le_pow_left hmax 2; rwa [Nat.mul_pow] at this
          have hih_max : (m + 1) * (max (skewCardF2 m S10) (skewCardF2 m S11)) ^ 2 ≤ 16 * b1 * 2 ^ (3 * m) := by
            by_cases hle : skewCardF2 m S10 ≤ skewCardF2 m S11
            · rw [Nat.max_eq_right hle]
              exact Nat.le_trans (ih S11 hscf11) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hb11))
            · rw [Nat.max_eq_left (by omega)]
              exact Nat.le_trans (ih S10 hscf10) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hb10))
          calc (m + 1) * s1 ^ 2
              ≤ (m + 1) * (4 * (max (skewCardF2 m S10) (skewCardF2 m S11)) ^ 2) := Nat.mul_le_mul_left _ hsq
            _ = 4 * ((m + 1) * (max (skewCardF2 m S10) (skewCardF2 m S11)) ^ 2) := by ac_rfl
            _ ≤ 4 * (16 * b1 * 2 ^ (3 * m)) := Nat.mul_le_mul_left 4 hih_max
            _ = (4 * 16) * (2 ^ (3 * m) * b1) := by ac_rfl
            _ = (8 * 8) * (2 ^ (3 * m) * b1) := rfl
            _ = 8 * (8 * 2 ^ (3 * m)) * b1 := by ac_rfl
            _ = L * b1 := by rw [h8pow]
        -- Magic square-root-free potential cancellation `(m + 2) * m < (m + 1)^2`!!
        by_cases hhalf : (m + 1) * sCard ^ 2 ≤ L * bCard
        · -- Already `2 * (m + 1) * sCard^2 ≤ 16 * bCard * 2^(3(m+1))`, and `m + 2 ≤ 2*(m+1)`!
          have h2 : (m + 1 + 1) * sCard ^ 2 ≤ 2 * ((m + 1) * sCard ^ 2) := by
            have : m + 1 + 1 ≤ 2 * (m + 1) := by omega
            calc (m + 1 + 1) * sCard ^ 2 ≤ (2 * (m + 1)) * sCard ^ 2 := Nat.mul_le_mul_right _ this
              _ = 2 * ((m + 1) * sCard ^ 2) := by ac_rfl
          calc (m + 1 + 1) * sCard ^ 2
              ≤ 2 * (L * bCard) := Nat.le_trans h2 (Nat.mul_le_mul_left 2 hhalf)
            _ = (2 * 8) * (bCard * 2 ^ (3 * (m + 1))) := by simp only [L]; ac_rfl
            _ = 16 * (bCard * 2 ^ (3 * (m + 1))) := rfl
            _ = 16 * bCard * 2 ^ (3 * (m + 1)) := by ac_rfl
        · -- `L * bCard < (m + 1) * sCard^2`: square `0 < (m+1)*sCard^2 - L*bCard ≤ 2*(m+1)*s0*s1`!
          have hgt : L * bCard < (m + 1) * sCard ^ 2 := Nat.lt_of_not_le hhalf
          have hdiff_le : (m + 1) * sCard ^ 2 - L * bCard ≤ 2 * (m + 1) * s0 * s1 := by
            have hsum_sq : sCard ^ 2 = s0 ^ 2 + s1 ^ 2 + 2 * s0 * s1 := by
              rw [hs_split, Nat.pow_two, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add s0, Nat.mul_add s1,
                  Nat.mul_comm s1 s0, Nat.mul_assoc 2 s0 s1, Nat.two_mul]
              omega
            have hmul_sum : (m + 1) * sCard ^ 2 = (m + 1) * s0 ^ 2 + (m + 1) * s1 ^ 2 + 2 * (m + 1) * s0 * s1 := by
              rw [hsum_sq, Nat.mul_add, Nat.mul_add]
              congr 1; ac_rfl
            have hadd_bd : (m + 1) * s0 ^ 2 + (m + 1) * s1 ^ 2 ≤ L * bCard := by
              rw [hb_split, Nat.mul_add]; exact Nat.add_le_add hs0_bd hs1_bd
            omega
          -- Cast to `Int` to expand `((m+1)*sCard^2 - L*bCard)^2 ≤ L^2 * (bCard^2 - (b0 - b1)^2)` cleanly!
          let nI : Int := (m + 1 : Int)
          let sI : Int := (sCard : Int)
          let bI : Int := (bCard : Int)
          let LI : Int := (L : Int)
          let dI : Int := (b0 : Int) - (b1 : Int)
          have hsq_int : (nI * sI ^ 2 - LI * bI) ^ 2 ≤ LI ^ 2 * (bI ^ 2 - dI ^ 2) := by
            have h1_nat : ((m + 1) * sCard ^ 2 - L * bCard) ^ 2 ≤ (2 * (m + 1) * s0 * s1) ^ 2 :=
              Nat.pow_le_pow_left hdiff_le 2
            have h2_nat : (2 * (m + 1) * s0 * s1) ^ 2 ≤ 4 * L ^ 2 * b0 * b1 := by
              have hprod : ((m + 1) * s0 ^ 2) * ((m + 1) * s1 ^ 2) ≤ (L * b0) * (L * b1) :=
                Nat.mul_le_mul hs0_bd hs1_bd
              have eL : (2 * (m + 1) * s0 * s1) ^ 2 = 4 * (((m + 1) * s0 ^ 2) * ((m + 1) * s1 ^ 2)) := by
                calc (2 * (m + 1) * s0 * s1) ^ 2
                    = (2 * 2) * (((m + 1) * (s0 * s0)) * ((m + 1) * (s1 * s1))) := by simp only [Nat.pow_two]; ac_rfl
                  _ = 4 * (((m + 1) * s0 ^ 2) * ((m + 1) * s1 ^ 2)) := by simp only [Nat.pow_two]
              have eR : 4 * L ^ 2 * b0 * b1 = 4 * ((L * b0) * (L * b1)) := by
                simp only [Nat.pow_two]; ac_rfl
              rw [eL, eR]; exact Nat.mul_le_mul_left 4 hprod
            have h3_nat := Nat.le_trans h1_nat h2_nat
            have h3_int := Int.ofNat_le.mpr h3_nat
            have hsub_cast : (((m + 1) * sCard ^ 2 - L * bCard : Nat) : Int) = nI * sI ^ 2 - LI * bI := by
              rw [Int.natCast_sub (Nat.le_of_lt hgt), Int.natCast_mul, Int.natCast_pow, Int.natCast_mul]
              rfl
            rw [Int.natCast_pow, hsub_cast] at h3_int
            have h4b : ((4 * L ^ 2 * b0 * b1 : Nat) : Int) = LI ^ 2 * (bI ^ 2 - dI ^ 2) := by
              have hbI : bI = (b0 : Int) + (b1 : Int) := by
                simp only [bI, hb_split, Int.natCast_add]
              have h4id : 4 * ((b0 : Int) * (b1 : Int)) = bI ^ 2 - dI ^ 2 := by
                simp only [hbI, dI, int_pow_two_sc, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
                have e1 : (b1 : Int) * (b0 : Int) = (b0 : Int) * (b1 : Int) := Int.mul_comm _ _
                omega
              simp only [Int.natCast_mul, Int.natCast_pow, natCast_4, ← h4id]
              change 4 * LI ^ 2 * (b0 : Int) * (b1 : Int) = LI ^ 2 * (4 * ((b0 : Int) * (b1 : Int)))
              ac_rfl
            rwa [h4b] at h3_int
          -- Cancel `LI^2 * bI^2`: `nI^2 * sI^4 + LI^2 * dI^2 ≤ 2 * nI * LI * bI * sI^2`!
          have hcancel : nI ^ 2 * sI ^ 4 + LI ^ 2 * dI ^ 2 ≤ 2 * nI * LI * bI * sI ^ 2 := by
            have hexpL : (nI * sI ^ 2 - LI * bI) ^ 2 = nI ^ 2 * sI ^ 4 - 2 * nI * LI * bI * sI ^ 2 + LI ^ 2 * bI ^ 2 := by
              have hs4 : sI ^ 4 = (sI ^ 2) * (sI ^ 2) := by
                calc sI ^ 4 = sI ^ (2 + 2) := rfl
                  _ = sI ^ 2 * sI ^ 2 := Int.pow_add sI 2 2
              rw [hs4]
              simp only [int_pow_two_sc, Int.sub_mul, Int.mul_sub]
              have e1 : nI * (sI * sI) * (nI * (sI * sI)) = nI * nI * (sI * sI * (sI * sI)) := by ac_rfl
              have e2 : nI * (sI * sI) * (LI * bI) = nI * LI * bI * (sI * sI) := by ac_rfl
              have e3 : LI * bI * (nI * (sI * sI)) = nI * LI * bI * (sI * sI) := by ac_rfl
              have e4 : LI * bI * (LI * bI) = LI * LI * (bI * bI) := by ac_rfl
              have e5 : 2 * nI * LI * bI * (sI * sI) = 2 * (nI * LI * bI * (sI * sI)) := by ac_rfl
              rw [e1, e2, e3, e4, e5]; omega
            rw [hexpL, Int.mul_sub] at hsq_int; omega
          -- Substitute Fourier lower bound `4 * N^2 * dI^2 ≥ sI^2` ⇒ `LI^2 * dI^2 ≥ 16 * 2^(4(m+1)) * sI^2`!
          have hd_lb : sI ^ 2 ≤ 4 * (N : Int) ^ 2 * dI ^ 2 := by
            rw [hBhat_eq] at hfourier
            have hnat := Nat.pow_le_pow_left hfourier 2
            have hint := Int.ofNat_le.mpr hnat
            have hsq_abs : ((Int.natAbs dI ^ 2 : Nat) : Int) = dI ^ 2 := by
              rw [Nat.pow_two, Int.natCast_mul, Int.natAbs_mul_self', int_pow_two_sc]
            rw [Nat.mul_pow, Nat.mul_pow, Int.natCast_mul, Int.natCast_mul, Int.natCast_pow,
                Int.natCast_pow, Int.natCast_pow, natCast_2, hsq_abs] at hint
            have h2sq : (2 : Int) ^ 2 = 4 := rfl
            rw [h2sq] at hint
            exact hint
          have hL2_eq : LI ^ 2 = (16 * (2 ^ (4 * (m + 1)) : Int)) * (4 * (N : Int) ^ 2) := by
            have hnat : L ^ 2 = (16 * 2 ^ (4 * (m + 1))) * (4 * N ^ 2) := by
              simp only [L, N, Nat.mul_pow, ← Nat.pow_mul]
              have h6 : 3 * (m + 1) * 2 = 4 * (m + 1) + (m + 1) * 2 := by omega
              rw [h6, Nat.pow_add]
              calc 8 ^ 2 * (2 ^ (4 * (m + 1)) * 2 ^ ((m + 1) * 2))
                  = (16 * 4) * (2 ^ (4 * (m + 1)) * 2 ^ ((m + 1) * 2)) := rfl
                _ = 16 * 2 ^ (4 * (m + 1)) * (4 * 2 ^ ((m + 1) * 2)) := by ac_rfl
            have := congrArg (fun x : Nat => (x : Int)) hnat
            simpa only [LI, Int.natCast_mul, Int.natCast_pow, natCast_16, natCast_4, natCast_2] using this
          have hL2d_lb : 16 * (2 ^ (4 * (m + 1)) : Int) * sI ^ 2 ≤ LI ^ 2 * dI ^ 2 := by
            rw [hL2_eq]
            have hnn : (0 : Int) ≤ 16 * (2 ^ (4 * (m + 1)) : Int) := by
              have h1 : (0 : Int) ≤ ((2 ^ (4 * (m + 1)) : Nat) : Int) := Int.natCast_nonneg _
              rw [Int.natCast_pow, natCast_2] at h1; omega
            have hmul := Int.mul_le_mul_of_nonneg_left hd_lb hnn
            rw [← Int.mul_assoc] at hmul
            exact hmul
          have hcomb : nI ^ 2 * sI ^ 4 + 16 * (2 ^ (4 * (m + 1)) : Int) * sI ^ 2 ≤ 2 * nI * LI * bI * sI ^ 2 :=
            Int.le_trans (Int.add_le_add_left hL2d_lb _) hcancel
          -- Cancel `sI ^ 2 > 0`!
          have hs2_pos : (0 : Int) < sI ^ 2 := by
            rw [int_pow_two_sc]; exact Int.mul_pos (by omega) (by omega)
          have hdiv_s2 : nI ^ 2 * sI ^ 2 + 16 * (2 ^ (4 * (m + 1)) : Int) ≤ 2 * nI * LI * bI := by
            have hfac : (nI ^ 2 * sI ^ 2 + 16 * (2 ^ (4 * (m + 1)) : Int)) * sI ^ 2 ≤ (2 * nI * LI * bI) * sI ^ 2 := by
              rw [Int.add_mul]
              have hs4 : sI ^ 4 = sI ^ 2 * sI ^ 2 := by
                calc sI ^ 4 = sI ^ (2 + 2) := rfl
                  _ = sI ^ 2 * sI ^ 2 := Int.pow_add sI 2 2
              rw [Int.mul_assoc (nI ^ 2), ← hs4]; exact hcomb
            apply Classical.byContradiction; intro hgt'
            have hlt' : 2 * nI * LI * bI < nI ^ 2 * sI ^ 2 + 16 * (2 ^ (4 * (m + 1)) : Int) := by omega
            have := Int.mul_lt_mul_of_pos_right hlt' hs2_pos
            omega
          -- Use `bI ≤ N`, so `16 * bI * 2^(3(m+1)) ≤ 16 * 2^(4(m+1))`!
          have hb_le_N : bI ≤ (N : Int) := Int.ofNat_le.mpr (countRange_le _ N)
          have h24_ge : 16 * bI * (2 ^ (3 * (m + 1)) : Int) ≤ 16 * (2 ^ (4 * (m + 1)) : Int) := by
            have hpow_split : (2 ^ (4 * (m + 1)) : Int) = (N : Int) * (2 ^ (3 * (m + 1)) : Int) := by
              have hnat : 2 ^ (4 * (m + 1)) = N * 2 ^ (3 * (m + 1)) := by
                simp only [N]; rw [← Nat.pow_add]; congr 1; omega
              have := congrArg (fun x : Nat => (x : Int)) hnat
              simpa only [Int.natCast_mul, Int.natCast_pow, natCast_2] using this
            rw [hpow_split, ← Int.mul_assoc 16 (N : Int)]
            have hnn : (0 : Int) ≤ (2 ^ (3 * (m + 1)) : Int) := by
              have h0 : (0 : Int) ≤ ((2 ^ (3 * (m + 1)) : Nat) : Int) := Int.natCast_nonneg _
              rwa [Int.natCast_pow, natCast_2] at h0
            have h1 := Int.mul_le_mul_of_nonneg_left hb_le_N (by omega : (0 : Int) ≤ 16)
            exact Int.mul_le_mul_of_nonneg_right h1 hnn
          have h2nL : 2 * nI * LI * bI = nI * (16 * bI * (2 ^ (3 * (m + 1)) : Int)) := by
            have hLI : LI = 8 * (2 ^ (3 * (m + 1)) : Int) := by
              simp only [LI, L, Int.natCast_mul, Int.natCast_pow, natCast_8, natCast_2]
            rw [hLI]
            calc 2 * nI * (8 * (2 ^ (3 * (m + 1)) : Int)) * bI
                = (2 * 8) * (nI * bI * (2 ^ (3 * (m + 1)) : Int)) := by ac_rfl
              _ = 16 * (nI * bI * (2 ^ (3 * (m + 1)) : Int)) := rfl
              _ = nI * (16 * bI * (2 ^ (3 * (m + 1)) : Int)) := by ac_rfl
          have hdrop : nI ^ 2 * sI ^ 2 ≤ (nI - 1) * (16 * bI * (2 ^ (3 * (m + 1)) : Int)) := by
            rw [Int.sub_mul, Int.one_mul, ← h2nL]; omega
          -- Multiply by `(nI + 1)`: `nI^2 * (nI + 1) * sI^2 ≤ (nI^2 - 1) * 16 * bI * 2^(3(m+1)) ≤ nI^2 * 16 * bI * 2^(3(m+1))`!!
          have hmul_n1 := Int.mul_le_mul_of_nonneg_left hdrop (by omega : (0 : Int) ≤ nI + 1)
          have hnn_rhs : (0 : Int) ≤ 16 * bI * (2 ^ (3 * (m + 1)) : Int) := by
            have hnn : (0 : Int) ≤ (2 ^ (3 * (m + 1)) : Int) := by
              have h0 : (0 : Int) ≤ ((2 ^ (3 * (m + 1)) : Nat) : Int) := Int.natCast_nonneg _
              rwa [Int.natCast_pow, natCast_2] at h0
            exact Int.mul_nonneg (by omega) hnn
          have hn2_sub : (nI + 1) * (nI - 1) ≤ nI ^ 2 := by
            rw [int_pow_two_sc, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
          have hstep_final : nI ^ 2 * ((nI + 1) * sI ^ 2) ≤ nI ^ 2 * (16 * bI * (2 ^ (3 * (m + 1)) : Int)) := by
            calc nI ^ 2 * ((nI + 1) * sI ^ 2) = (nI + 1) * (nI ^ 2 * sI ^ 2) := by ac_rfl
              _ ≤ (nI + 1) * ((nI - 1) * (16 * bI * (2 ^ (3 * (m + 1)) : Int))) := hmul_n1
              _ = ((nI + 1) * (nI - 1)) * (16 * bI * (2 ^ (3 * (m + 1)) : Int)) := by ac_rfl
              _ ≤ nI ^ 2 * (16 * bI * (2 ^ (3 * (m + 1)) : Int)) := Int.mul_le_mul_of_nonneg_right hn2_sub hnn_rhs
          have hn2_pos : (0 : Int) < nI ^ 2 := by
            rw [int_pow_two_sc]; exact Int.mul_pos (by omega) (by omega)
          have hres_int : (nI + 1) * sI ^ 2 ≤ 16 * bI * (2 ^ (3 * (m + 1)) : Int) := by
            apply Classical.byContradiction; intro hgt'
            have hlt' : 16 * bI * (2 ^ (3 * (m + 1)) : Int) < (nI + 1) * sI ^ 2 := by omega
            have := Int.mul_lt_mul_of_pos_left hlt' hn2_pos
            omega
          have hcast : (((m + 1 + 1) * sCard ^ 2 : Nat) : Int) ≤ ((16 * bCard * 2 ^ (3 * (m + 1)) : Nat) : Int) := by
            simpa only [nI, sI, bI, Int.natCast_mul, Int.natCast_add, Int.natCast_pow, natCast_1, natCast_2, natCast_16] using hres_int
          exact Int.ofNat_le.mp hcast

/-- **Unconditional All-`n` Walsh–Fourier Skew-Corner Upper Bound (`skew_corner_f2_walsh_bound`):**
    For EVERY `n : Nat` and EVERY skew-corner-free `S ⊆ 𝔽₂ⁿ × 𝔽₂ⁿ`:
      `(n + 1) * |S|² ≤ 16 * 16ⁿ` (and `n * |S|² ≤ 144 * 16ⁿ`, i.e. `|S| ≤ 4 · 4ⁿ / √(n + 1)`!). -/
theorem skew_corner_f2_walsh_bound (n : Nat) (S : Nat → Nat → Bool)
    (hscf : IsSkewCornerFreeF2 n S) :
    (n + 1) * (skewCardF2 n S) ^ 2 ≤ 16 * 16 ^ n ∧
    n * (skewCardF2 n S) ^ 2 ≤ 144 * 16 ^ n := by
  have hpot := skew_corner_f2_potential_bound n S hscf
  have hb_le : countRange (skewProjF2 n S) (2 ^ n) ≤ 2 ^ n := countRange_le _ (2 ^ n)
  have h16 : 2 ^ n * 2 ^ (3 * n) = 16 ^ n := by
    calc 2 ^ n * 2 ^ (3 * n) = 2 ^ (n + 3 * n) := (Nat.pow_add 2 n (3 * n)).symm
      _ = 2 ^ (4 * n) := by congr 1; omega
      _ = (2 ^ 4) ^ n := Nat.pow_mul 2 4 n
      _ = 16 ^ n := rfl
  have hmain : (n + 1) * (skewCardF2 n S) ^ 2 ≤ 16 * 16 ^ n := by
    calc (n + 1) * (skewCardF2 n S) ^ 2
        ≤ 16 * countRange (skewProjF2 n S) (2 ^ n) * 2 ^ (3 * n) := hpot
      _ ≤ 16 * 2 ^ n * 2 ^ (3 * n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hb_le)
      _ = 16 * (2 ^ n * 2 ^ (3 * n)) := by ac_rfl
      _ = 16 * 16 ^ n := by rw [h16]
  refine ⟨hmain, ?_⟩
  calc n * (skewCardF2 n S) ^ 2
      ≤ (n + 1) * (skewCardF2 n S) ^ 2 := Nat.mul_le_mul_right _ (Nat.le_succ n)
    _ ≤ 16 * 16 ^ n := hmain
    _ ≤ 144 * 16 ^ n := Nat.mul_le_mul_right _ (by decide)

/-! ## Part A.3: Two Infinite Skew-Corner Lower-Bound Families -/

private def popcountParity : Nat → Bool
  | 0 => false
  | k + 1 => xor (((k + 1) &&& 1) == 1) (popcountParity ((k + 1) / 2))
termination_by k => k

private theorem popcountParity_zero : popcountParity 0 = false := by rw [popcountParity]
private theorem popcountParity_one : popcountParity 1 = true := by
  rw [popcountParity, popcountParity_zero]; rfl

private theorem popcountParity_xor (x y : Nat) :
    popcountParity (x ^^^ y) = xor (popcountParity x) (popcountParity y) := by
  suffices h : ∀ s x y, x + y ≤ s → popcountParity (x ^^^ y) = xor (popcountParity x) (popcountParity y) from
    h (x + y) x y (Nat.le_refl _)
  intro s
  induction s with
  | zero =>
      intro x y hxy
      have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx; subst hy; simp [popcountParity_zero]
  | succ r ih =>
      intro x y hxy
      cases x with
      | zero => simp [popcountParity_zero]
      | succ x' =>
          cases y with
          | zero => simp [popcountParity_zero]
          | succ y' =>
              have hlt : (x' + 1) / 2 + (y' + 1) / 2 ≤ r := by omega
              have hbit : (((x' + 1) ^^^ (y' + 1)) &&& 1 == 1) =
                  xor (((x' + 1) &&& 1) == 1) (((y' + 1) &&& 1) == 1) := by
                rw [and_one_eq_one_iff_testBit0, and_one_eq_one_iff_testBit0, and_one_eq_one_iff_testBit0,
                    Nat.testBit_xor]
              cases hxy0 : (x' + 1) ^^^ (y' + 1) with
              | zero =>
                  have heq : x' + 1 = y' + 1 := by
                    have := congrArg ((x' + 1) ^^^ ·) hxy0
                    rw [xor_cancel_left, xor_zero_right'] at this
                    exact this.symm
                  rw [heq]; simp [popcountParity_zero]
              | succ z =>
                  rw [popcountParity, popcountParity, popcountParity]
                  rw [← hxy0, div_two_xor, ih _ _ hlt, hbit]
                  cases (((x' + 1) &&& 1) == 1) <;> cases (((y' + 1) &&& 1) == 1) <;>
                    cases popcountParity ((x' + 1) / 2) <;> cases popcountParity ((y' + 1) / 2) <;> rfl

private theorem popcountParity_pow2 (j : Nat) : popcountParity (2 ^ j) = true := by
  induction j with
  | zero => exact popcountParity_one
  | succ k ih =>
      have hpos : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide : 0 < 2)
      obtain ⟨m, hm⟩ : ∃ m, 2 ^ (k + 1) = m + 1 := ⟨2 ^ (k + 1) - 1, by omega⟩
      rw [hm, popcountParity, ← hm]
      have hev : (2 ^ (k + 1) &&& 1 == 1) = false := by
        rw [and_one_eq_one_iff_testBit0, Nat.testBit_two_pow]; rfl
      have hhalf : 2 ^ (k + 1) / 2 = 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      rw [hev, hhalf, Bool.false_xor, ih]

private theorem countRange_even_parity (n : Nat) (hn : 1 ≤ n) :
    countRange (fun y => !popcountParity y) (2 ^ n) = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : countRange (fun y => !popcountParity y) (2 ^ (m + 1)) +
            countRange (fun y => popcountParity y) (2 ^ (m + 1)) = 2 ^ (m + 1) := by
    rw [countRange_eq_sumRangeNat, countRange_eq_sumRangeNat, ← sumRangeNat_add]
    have hc : sumRangeNat (fun y => (if (!popcountParity y) = true then 1 else 0) +
        (if popcountParity y = true then 1 else 0)) (2 ^ (m + 1)) =
        sumRangeNat (fun _ => 1) (2 ^ (m + 1)) :=
      sumRangeNat_congr (fun y _ => by cases popcountParity y <;> rfl)
    rw [hc, sumRangeNat_const, Nat.mul_one]
  have h2 : countRange (fun y => !popcountParity y) (2 ^ (m + 1)) =
            countRange (fun y => popcountParity y) (2 ^ (m + 1)) := by
    rw [countRange_eq_sumRangeNat, countRange_eq_sumRangeNat]
    have h1lt : 1 < 2 ^ (m + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    have hsh := sumRangeNat_xor_shift (n := m + 1) h1lt (fun y => if popcountParity y = true then 1 else 0)
    rw [← hsh]
    apply sumRangeNat_congr; intro y _
    have hp1 : popcountParity 1 = true := popcountParity_pow2 0
    rw [popcountParity_xor, hp1]; cases popcountParity y <;> rfl
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  simp only [Nat.add_sub_cancel]; omega

private theorem countRange_bit_false (n j : Nat) (hj : j < n) :
    countRange (fun y => !Nat.testBit y j) (2 ^ n) = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : countRange (fun y => !Nat.testBit y j) (2 ^ (m + 1)) +
            countRange (fun y => Nat.testBit y j) (2 ^ (m + 1)) = 2 ^ (m + 1) := by
    rw [countRange_eq_sumRangeNat, countRange_eq_sumRangeNat, ← sumRangeNat_add]
    have hc : sumRangeNat (fun y => (if (!Nat.testBit y j) = true then 1 else 0) +
        (if Nat.testBit y j = true then 1 else 0)) (2 ^ (m + 1)) =
        sumRangeNat (fun _ => 1) (2 ^ (m + 1)) :=
      sumRangeNat_congr (fun y _ => by cases Nat.testBit y j <;> rfl)
    rw [hc, sumRangeNat_const, Nat.mul_one]
  have h2 : countRange (fun y => !Nat.testBit y j) (2 ^ (m + 1)) =
            countRange (fun y => Nat.testBit y j) (2 ^ (m + 1)) := by
    rw [countRange_eq_sumRangeNat, countRange_eq_sumRangeNat]
    have hjlt : 2 ^ j < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) hj
    have hsh := sumRangeNat_xor_shift (n := m + 1) hjlt (fun y => if Nat.testBit y j = true then 1 else 0)
    rw [← hsh]
    apply sumRangeNat_congr; intro y _
    rw [Nat.testBit_xor, Nat.testBit_two_pow_self]; cases Nat.testBit y j <;> rfl
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  simp only [Nat.add_sub_cancel]; omega

private def findBasisIdx (n x : Nat) : Option Nat :=
  (List.range n).find? (fun j => decide (x = 2 ^ j))

private theorem findBasisIdx_spec {n x j : Nat} (h : findBasisIdx n x = some j) :
    j < n ∧ x = 2 ^ j := by
  unfold findBasisIdx at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  exact ⟨List.mem_range.mp hm, of_decide_eq_true hp⟩

private theorem findBasisIdx_pow2 {n j : Nat} (hj : j < n) :
    findBasisIdx n (2 ^ j) = some j := by
  cases h : findBasisIdx n (2 ^ j) with
  | none =>
      have hnone := List.find?_eq_none.mp h j (List.mem_range.mpr hj)
      simp at hnone
  | some k =>
      obtain ⟨_, heq⟩ := findBasisIdx_spec h
      have hkj : j = k := by
        apply Classical.byContradiction; intro hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt; omega
        · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt; omega
      subst hkj; rfl

private theorem findBasisIdx_zero (n : Nat) : findBasisIdx n 0 = none := by
  rw [findBasisIdx, List.find?_eq_none]
  intro j _
  have : 0 < 2 ^ j := Nat.pow_pos (by decide : 0 < 2)
  simp; omega

/-- **Infinite Lower-Bound Family on `𝔽₂ⁿ` (`skew_corner_f2_lower_family`):**
    For EVERY `n ≥ 1`, there exists a skew-corner-free `S ⊆ 𝔽₂ⁿ × 𝔽₂ⁿ` of exact cardinality
    `|S| = (n + 1) * 2^(n - 1)` (tight for `n = 1, 2, 3`: `2, 6, 16`!). -/
theorem skew_corner_f2_lower_family (n : Nat) (hn : 1 ≤ n) :
    ∃ S : Nat → Nat → Bool,
      IsSkewCornerFreeF2 n S ∧ skewCardF2 n S = (n + 1) * 2 ^ (n - 1) := by
  let S : Nat → Nat → Bool := fun x y =>
    if x = 0 then !popcountParity y
    else match findBasisIdx n x with
         | some j => !Nat.testBit y j
         | none => false
  refine ⟨S, ?_, ?_⟩
  · -- Prove `IsSkewCornerFreeF2 n S`!
    intro x y y' a _ _ _ _ ha0 h1 h2
    by_cases hx0 : x = 0
    · subst hx0
      simp only [S, ↓reduceIte, Bool.not_eq_true'] at h1 h2
      have hpa : popcountParity a = false := by
        rw [popcountParity_xor, h1, Bool.false_xor] at h2; exact h2
      simp only [S, xor_zero_left', ha0, ↓reduceIte]
      cases hfa : findBasisIdx n a with
      | none => rfl
      | some j =>
          obtain ⟨_, rfl⟩ := findBasisIdx_spec hfa
          rw [popcountParity_pow2] at hpa; cases hpa
    · simp only [S, hx0, ↓reduceIte] at h1 h2
      cases hfx : findBasisIdx n x with
      | none => rw [hfx] at h1; cases h1
      | some j =>
          rw [hfx] at h1 h2
          simp only [Bool.not_eq_true'] at h1 h2
          obtain ⟨hjn, rfl⟩ := findBasisIdx_spec hfx
          have hbit_a : Nat.testBit a j = false := by
            rw [Nat.testBit_xor, h1, Bool.false_xor] at h2; exact h2
          have hbit_xa : Nat.testBit (2 ^ j ^^^ a) j = true := by
            rw [Nat.testBit_xor, Nat.testBit_two_pow_self, hbit_a]; rfl
          have hxa_ne0 : 2 ^ j ^^^ a ≠ 0 := by
            intro h0; rw [h0, Nat.zero_testBit] at hbit_xa; cases hbit_xa
          simp only [S, hxa_ne0, ↓reduceIte]
          cases hfxa : findBasisIdx n (2 ^ j ^^^ a) with
          | none => rfl
          | some k =>
              obtain ⟨_, heq⟩ := findBasisIdx_spec hfxa
              rw [heq, Nat.testBit_two_pow] at hbit_xa
              have hkj : k = j := of_decide_eq_true hbit_xa
              subst hkj
              have ha_eq0 : a = 0 := by
                have := congrArg (2 ^ k ^^^ ·) heq
                rwa [xor_cancel_left, xor_self_zero] at this
              exact (ha0 ha_eq0).elim
  · -- Compute exact cardinality `skewCardF2 n S = (n + 1) * 2^(n - 1)`!
    have hcol : ∀ x, x < 2 ^ n →
        countRange (fun y => S x y) (2 ^ n) =
        if x = 0 ∨ (findBasisIdx n x).isSome then 2 ^ (n - 1) else 0 := by
      intro x _
      by_cases hx0 : x = 0
      · subst hx0
        simp only [S, ↓reduceIte, true_or]
        exact countRange_even_parity n hn
      · simp only [S, hx0, ↓reduceIte, false_or]
        cases hfx : findBasisIdx n x with
        | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            rw [countRange_eq_sumRangeNat]; simp [sumRangeNat_zero]
        | some j =>
            simp only [Option.isSome_some, ↓reduceIte]
            exact countRange_bit_false n j (findBasisIdx_spec hfx).1
    unfold skewCardF2
    rw [sumRangeNat_congr hcol]
    have hfactor : sumRangeNat (fun x => if x = 0 ∨ (findBasisIdx n x).isSome then 2 ^ (n - 1) else 0) (2 ^ n) =
        countRange (fun x => decide (x = 0) || (findBasisIdx n x).isSome) (2 ^ n) * 2 ^ (n - 1) := by
      rw [countRange_eq_sumRangeNat, ← sumRangeNat_mul_right]
      apply sumRangeNat_congr; intro x _
      by_cases h0 : x = 0 <;> cases hfx : (findBasisIdx n x).isSome <;> simp [h0]
    rw [hfactor]; congr 1
    -- Count `{0} ∪ {2^j : j < n}` inside `[0, 2^n)` equals `n + 1`!
    have hcnt : ∀ k, k ≤ n →
        countRange (fun x => decide (x = 0) || (findBasisIdx k x).isSome) (2 ^ n) = k + 1 := by
      intro k; induction k with
      | zero =>
          intro _
          have hc : countRange (fun x => decide (x = 0) || (findBasisIdx 0 x).isSome) (2 ^ n) =
                    countRange (fun x => decide (x = 0)) (2 ^ n) :=
            countRange_congr (fun x _ => by simp [findBasisIdx])
          rw [hc, countRange_eq_sumRangeNat]
          have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
          have h1 : ∀ m, 0 < m → sumRangeNat (fun x => if decide (x = 0) = true then 1 else 0) m = 1 := by
            intro m; induction m with
            | zero => intro h; omega
            | succ r ihr =>
                intro _; cases r with
                | zero => simp [sumRangeNat]
                | succ s =>
                    rw [sumRangeNat, ihr (Nat.zero_lt_succ s)]
                    simp
          exact h1 (2 ^ n) hpos
      | succ r ihr =>
          intro hr
          have hpow_lt : 2 ^ r < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) hr
          have hdiff : ∀ x, x < 2 ^ n →
              (if (decide (x = 0) || (findBasisIdx (r + 1) x).isSome) = true then 1 else 0) =
              (if (decide (x = 0) || (findBasisIdx r x).isSome) = true then 1 else 0) +
              (if x = 2 ^ r then 1 else 0) := by
            intro x _
            by_cases hx : x = 2 ^ r
            · subst hx
              have hne0 : 2 ^ r ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))
              have hf1 : (findBasisIdx (r + 1) (2 ^ r)).isSome = true := by
                rw [findBasisIdx_pow2 (Nat.lt_succ_self r)]; rfl
              have hf0 : (findBasisIdx r (2 ^ r)).isSome = false := by
                cases h : findBasisIdx r (2 ^ r) with
                | none => rfl
                | some j =>
                    obtain ⟨hjr, heq⟩ := findBasisIdx_spec h
                    have hltj := Nat.pow_lt_pow_right (by decide : 1 < 2) hjr
                    rw [← heq] at hltj; omega
              simp only [hne0, decide_false, Bool.false_or, hf1, hf0, ↓reduceIte, Bool.false_eq_true]
            · have hsame : (findBasisIdx (r + 1) x).isSome = (findBasisIdx r x).isSome := by
                have hiff : (findBasisIdx (r + 1) x).isSome = true ↔ (findBasisIdx r x).isSome = true := by
                  constructor
                  · intro h
                    cases h1 : findBasisIdx (r + 1) x with
                    | none => rw [h1] at h; cases h
                    | some j =>
                        obtain ⟨hjr1, rfl⟩ := findBasisIdx_spec h1
                        have hjr : j < r := by
                          by_cases heq : j = r
                          · subst heq; exact (hx rfl).elim
                          · omega
                        rw [findBasisIdx_pow2 hjr]; rfl
                  · intro h
                    cases h1 : findBasisIdx r x with
                    | none => rw [h1] at h; cases h
                    | some j =>
                        obtain ⟨hjr, rfl⟩ := findBasisIdx_spec h1
                        rw [findBasisIdx_pow2 (Nat.lt_succ_of_lt hjr)]; rfl
                cases h1 : (findBasisIdx (r + 1) x).isSome <;> cases h2 : (findBasisIdx r x).isSome <;> simp_all
              simp [hx, hsame]
          rw [countRange_eq_sumRangeNat, sumRangeNat_congr hdiff, sumRangeNat_add, ← countRange_eq_sumRangeNat,
              ihr (by omega)]
          have hdel : ∀ m, (2 ^ r < m → sumRangeNat (fun x => if x = 2 ^ r then 1 else 0) m = 1) ∧
                           (m ≤ 2 ^ r → sumRangeNat (fun x => if x = 2 ^ r then 1 else 0) m = 0) := by
            intro m; induction m with
            | zero => exact ⟨fun h => False.elim (Nat.not_lt_zero _ h), fun _ => rfl⟩
            | succ s ihs =>
                constructor
                · intro h; simp only [sumRangeNat]
                  by_cases heq : s = 2 ^ r
                  · rw [ihs.2 (Nat.le_of_eq heq)]; simp [heq]
                  · rw [ihs.1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (Ne.symm heq))]; simp [heq]
                · intro h; simp only [sumRangeNat]
                  have hne : s ≠ 2 ^ r := Nat.ne_of_lt (Nat.lt_of_succ_le h)
                  rw [ihs.2 (Nat.le_of_succ_le h)]; simp [hne]
          rw [(hdel (2 ^ n)).1 hpow_lt]
    exact hcnt n (Nat.le_refl n)

/-- Skew-corner-free predicate on `ℤ/Nℤ × ℤ/Nℤ`:
    no `(x, y), (x, y + a), (x + a, y') ∈ S` with `0 < a < N`. -/
def IsSkewCornerFreeZ (N : Nat) (S : Nat → Nat → Bool) : Prop :=
  ∀ x y y' a, x < N → y < N → y' < N → 0 < a → a < N →
    S x y = true → S x (addMod N y a) = true → S (addMod N x a) y' = false

/-- Total cardinality `|S|` of `S ⊆ ℤ/Nℤ × ℤ/Nℤ`. -/
def skewCardZ (N : Nat) (S : Nat → Nat → Bool) : Nat :=
  sumRangeNat (fun x => countRange (fun y => S x y) N) N

/-- **Infinite Lower-Bound Family on `ℤ/2mℤ` (`skew_corner_z2m_lower_family`):**
    For EVERY `m ≥ 3`, there exists a skew-corner-free `S ⊆ ℤ/2mℤ × ℤ/2mℤ` of exact cardinality
    `|S| = 3 * m` (matching `sc(ℤ/6ℤ) = 9`, `sc(ℤ/8ℤ) = 12`, `sc(ℤ/10ℤ) = 15`!). -/
theorem skew_corner_z2m_lower_family (m : Nat) (hm : 3 ≤ m) :
    ∃ S : Nat → Nat → Bool,
      IsSkewCornerFreeZ (2 * m) S ∧ skewCardZ (2 * m) S = 3 * m := by
  let N := 2 * m
  -- `B = {1} ∪ {even < 2m}`:
  -- For `x = 1`: `A_1 = {even < 2m}` (size `m`);
  -- For `x` even: `A_x = {0, d_x}` where `d_x = 3` if `x ∈ {0, 2}` else `d_x = 1` (size `2`)!
  let dEven : Nat → Nat := fun x => if x = 0 ∨ x = 2 then 3 else 1
  let S : Nat → Nat → Bool := fun x y =>
    if x = 1 then decide (y % 2 = 0)
    else if x % 2 = 0 then decide (y = 0 ∨ y = dEven x)
    else false
  refine ⟨S, ?_, ?_⟩
  · intro x y y' a hx hy hy' ha0 haN h1 h2
    have hadd_mod : ∀ u v, addMod N u v = (u + v) % N := fun _ _ => rfl
    have hadd_parity : ∀ u v, (addMod N u v) % 2 = (u + v) % 2 := by
      intro u v
      have h2N : 2 ∣ N := ⟨m, rfl⟩
      rw [hadd_mod, Nat.mod_mod_of_dvd _ h2N]
    by_cases hx1 : x = 1
    · subst hx1
      simp only [S, ↓reduceIte, decide_eq_true_eq] at h1 h2
      have ha_even : a % 2 = 0 := by rw [hadd_parity] at h2; omega
      have hxa_odd : addMod N 1 a % 2 = 1 := by rw [hadd_parity]; omega
      have hxa_ne1 : addMod N 1 a ≠ 1 := by
        intro heq
        have hlt : 1 + a < N ∨ N ≤ 1 + a := by omega
        rcases hlt with hlt | hge
        · rw [hadd_mod, Nat.mod_eq_of_lt hlt] at heq; omega
        · have hsub : (1 + a) % N = 1 + a - N := by
            have e : 1 + a = (1 + a - N) + N := by omega
            calc (1 + a) % N = ((1 + a - N) + N) % N := by rw [← e]
              _ = (1 + a - N) % N := Nat.add_mod_right _ _
              _ = 1 + a - N := Nat.mod_eq_of_lt (by omega)
          rw [hadd_mod, hsub] at heq; omega
      have hne0 : addMod N 1 a % 2 ≠ 0 := by omega
      change addMod (2 * m) 1 a ≠ 1 at hxa_ne1
      change addMod (2 * m) 1 a % 2 ≠ 0 at hne0
      simp only [S, hxa_ne1, hne0, ↓reduceIte]
    · by_cases hxev : x % 2 = 0
      · simp only [S, hx1, hxev, ↓reduceIte, decide_eq_true_eq] at h1 h2
        have hd_lt : dEven x < N := by simp only [dEven]; split <;> omega
        have hd_odd : dEven x % 2 = 1 := by simp only [dEven]; split <;> decide
        have ha_val : a = dEven x ∨ a = N - dEven x := by
          rcases h1 with rfl | rfl
          · rcases h2 with h2 | h2
            · rw [hadd_mod, Nat.zero_add, Nat.mod_eq_of_lt haN] at h2; omega
            · rw [hadd_mod, Nat.zero_add, Nat.mod_eq_of_lt haN] at h2; exact Or.inl h2
          · rcases h2 with h2 | h2
            · have hge : N ≤ dEven x + a := by
                by_cases hlt : dEven x + a < N
                · rw [hadd_mod, Nat.mod_eq_of_lt hlt] at h2; omega
                · omega
              have hsub : (dEven x + a) % N = dEven x + a - N := by
                have e : dEven x + a = (dEven x + a - N) + N := by omega
                calc (dEven x + a) % N = ((dEven x + a - N) + N) % N := by rw [← e]
                  _ = (dEven x + a - N) % N := Nat.add_mod_right _ _
                  _ = dEven x + a - N := Nat.mod_eq_of_lt (by omega)
              rw [hadd_mod, hsub] at h2; exact Or.inr (by omega)
            · have hlt_or : dEven x + a < N ∨ N ≤ dEven x + a := by omega
              rcases hlt_or with hlt | hge
              · rw [hadd_mod, Nat.mod_eq_of_lt hlt] at h2; omega
              · have hsub : (dEven x + a) % N = dEven x + a - N := by
                  have e : dEven x + a = (dEven x + a - N) + N := by omega
                  calc (dEven x + a) % N = ((dEven x + a - N) + N) % N := by rw [← e]
                    _ = (dEven x + a - N) % N := Nat.add_mod_right _ _
                    _ = dEven x + a - N := Nat.mod_eq_of_lt (by omega)
                rw [hadd_mod, hsub] at h2; omega
        have ha_odd : a % 2 = 1 := by rcases ha_val with rfl | rfl <;> omega
        have hxa_odd : addMod N x a % 2 = 1 := by rw [hadd_parity]; omega
        have hxa_ne1 : addMod N x a ≠ 1 := by
          intro heq
          by_cases hx02 : x = 0 ∨ x = 2
          · have hd3 : dEven x = 3 := by simp [dEven, hx02]
            rw [hd3] at ha_val
            rcases hx02 with rfl | rfl <;> rcases ha_val with rfl | rfl
            · rw [hadd_mod, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at heq; omega
            · rw [hadd_mod, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at heq; omega
            · rw [hadd_mod, Nat.mod_eq_of_lt (by omega)] at heq; omega
            · have hsum : 2 + (N - 3) = N - 1 := by omega
              rw [hadd_mod, hsum, Nat.mod_eq_of_lt (by omega)] at heq; omega
          · have hd1 : dEven x = 1 := by simp [dEven, hx02]
            rw [hd1] at ha_val
            rcases ha_val with rfl | rfl
            · rw [hadd_mod, Nat.mod_eq_of_lt (by omega)] at heq; omega
            · have hsub : (x + (N - 1)) % N = x - 1 := by
                have e : x + (N - 1) = (x - 1) + N := by omega
                calc (x + (N - 1)) % N = ((x - 1) + N) % N := by rw [← e]
                  _ = (x - 1) % N := Nat.add_mod_right _ _
                  _ = x - 1 := Nat.mod_eq_of_lt (by omega)
              rw [hadd_mod, hsub] at heq; omega
        have hxa_ne0 : addMod N x a % 2 ≠ 0 := by omega
        change addMod (2 * m) x a ≠ 1 at hxa_ne1
        change addMod (2 * m) x a % 2 ≠ 0 at hxa_ne0
        simp only [S, hxa_ne1, hxa_ne0, ↓reduceIte]
      · simp only [S, hx1, hxev, ↓reduceIte] at h1; cases h1
  · -- Compute exact cardinality `skewCardZ (2*m) S = m + 2*m = 3*m`!
    have hcount_even : countRange (fun y => decide (y % 2 = 0)) (2 * m) = m := by
      have haux : ∀ k, countRange (fun y => decide (y % 2 = 0)) (2 * k) = k := by
        intro k; induction k with
        | zero => rfl
        | succ r ih =>
            have h2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
            rw [h2]; simp only [countRange]
            have hodd : (2 * r + 1) % 2 ≠ 0 := by omega
            have hev : (2 * r) % 2 = 0 := by omega
            simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
                       hev, decide_true, ih]
      exact haux m
    have hcount_pair : ∀ d, 0 < d → d < 2 * m →
        countRange (fun y => decide (y = 0 ∨ y = d)) (2 * m) = 2 := by
      intro d hd0 hdN
      have haux : ∀ k, countRange (fun y => decide (y = 0 ∨ y = d)) k =
          (if 0 < k then 1 else 0) + (if d < k then 1 else 0) := by
        intro k; induction k with
        | zero => simp [countRange]
        | succ r ih =>
            simp only [countRange, ih]
            by_cases hr0 : r = 0
            · subst hr0; simp [show ¬(0 = d) by omega, show ¬(d < 1) by omega]
            · by_cases hrd : r = d
              · subst hrd; simp [hr0, Nat.zero_lt_succ, Nat.lt_irrefl]
              · have hne : ¬(r = 0 ∨ r = d) := fun h => h.elim hr0 hrd
                have hlt1 : (d < r + 1) ↔ (d < r) := by omega
                have h0r : 0 < r := by omega
                simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
                           h0r, Nat.zero_lt_succ]
                by_cases hlt : d < r
                · simp only [hlt, hlt1.mpr hlt, ↓reduceIte]
                · simp only [hlt, show ¬(d < r + 1) by omega, ↓reduceIte]
      rw [haux (2 * m)]
      have h02m : 0 < 2 * m := by omega
      simp only [h02m, hdN, ↓reduceIte]
    unfold skewCardZ
    have hrow : ∀ x, x < 2 * m →
        countRange (fun y => S x y) (2 * m) =
        (if x = 1 then m else 0) + (if x % 2 = 0 then 2 else 0) := by
      intro x _
      by_cases hx1 : x = 1
      · subst hx1; simp only [S, ↓reduceIte, show ¬(1 % 2 = 0) by decide, Nat.add_zero]; exact hcount_even
      · by_cases hxev : x % 2 = 0
        · simp only [S, hx1, hxev, ↓reduceIte, Nat.zero_add]
          exact hcount_pair (dEven x) (by simp only [dEven]; split <;> omega) (by simp only [dEven]; split <;> omega)
        · simp only [S, hx1, hxev, ↓reduceIte, Nat.add_zero]
          rw [countRange_eq_sumRangeNat]; simp [sumRangeNat_zero]
    rw [sumRangeNat_congr hrow, sumRangeNat_add]
    have h1 : sumRangeNat (fun x => if x = 1 then m else 0) (2 * m) = m := by
      have hdel : ∀ k, (1 < k → sumRangeNat (fun x => if x = 1 then m else 0) k = m) ∧
                       (k ≤ 1 → sumRangeNat (fun x => if x = 1 then m else 0) k = 0) := by
        intro k; induction k with
        | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
        | succ r ihr =>
            constructor
            · intro h; simp only [sumRangeNat]
              by_cases heq : r = 1
              · rw [ihr.2 (by omega)]; simp [heq]
              · rw [ihr.1 (by omega)]; simp [heq]
            · intro h; simp only [sumRangeNat]
              have hne : r ≠ 1 := by omega
              rw [ihr.2 (by omega)]; simp [hne]
      exact (hdel (2 * m)).1 (by omega)
    have h2 : sumRangeNat (fun x => if x % 2 = 0 then 2 else 0) (2 * m) = 2 * m := by
      have hfac : sumRangeNat (fun x => if x % 2 = 0 then 2 else 0) (2 * m) =
                  countRange (fun x => decide (x % 2 = 0)) (2 * m) * 2 := by
        rw [countRange_eq_sumRangeNat, ← sumRangeNat_mul_right]
        apply sumRangeNat_congr; intro x _; by_cases h : x % 2 = 0 <;> simp [h]
      rw [hfac, hcount_even, Nat.mul_comm]
    rw [h1, h2]; omega

/-! ## Part A.4: Universal Cayley Clique-Translate Bound & Pure-Kernel Exact Values (`0 native_decide`) -/

private theorem sumRangeNat_addMod_shift_sc {N a : Nat} (hN : 0 < N) (f : Nat → Nat) :
    sumRangeNat (fun x => f (addMod N x a)) N = sumRangeNat f N := by
  refine sumRangeNat_eq_of_bij (fun x => f (addMod N x a)) f
    (fun x => addMod N x a) (fun y => subMod N y a)
    (fun _ _ => Nat.mod_lt _ hN)
    (fun _ _ => Nat.mod_lt _ hN)
    (fun x hx => subMod_addMod_cancel hN hx)
    (fun y hy => addMod_subMod_cancel hN hy)
    (fun _ _ => rfl)

private def listSumNatSC (L : List Nat) (f : Nat → Nat) : Nat :=
  L.foldl (fun acc x => acc + f x) 0

private theorem listSumNatSC_cons (a : Nat) (as : List Nat) (f : Nat → Nat) :
    listSumNatSC (a :: as) f = f a + listSumNatSC as f := by
  have hgen : ∀ acc (L : List Nat), L.foldl (fun s x => s + f x) acc = acc + L.foldl (fun s x => s + f x) 0 := by
    intro acc L; induction L generalizing acc with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons, Nat.zero_add]; rw [ih (acc + f x), ih (f x)]; omega
  simp only [listSumNatSC, List.foldl_cons, Nat.zero_add]; exact hgen (f a) as

private theorem listSumNatSC_sumRangeNat (L : List Nat) (g : Nat → Nat → Nat) (N : Nat) :
    listSumNatSC L (fun u => sumRangeNat (fun t => g u t) N) =
    sumRangeNat (fun t => listSumNatSC L (fun u => g u t)) N := by
  induction L with
  | nil => simp [listSumNatSC, sumRangeNat_zero]
  | cons a as ih =>
      rw [listSumNatSC_cons, ih]
      have hcongr : sumRangeNat (fun t => listSumNatSC (a :: as) (fun u => g u t)) N =
          sumRangeNat (fun t => g a t + listSumNatSC as (fun u => g u t)) N :=
        sumRangeNat_congr (fun t _ => listSumNatSC_cons a as (fun u => g u t))
      rw [hcongr, sumRangeNat_add]

/-- **Universal Cayley Clique-Translate Lemma on `ℤ/Nℤ` (`cayley_indep_mul_clique_le_Z`):**
    If `K` is a clique in `Cay(ℤ/Nℤ, D)` (all distinct pairs in `K` have difference in `D`)
    and `A` is independent in `Cay(ℤ/Nℤ, D)`, then `K.length * |A| ≤ N`, so `|A| ≤ N / K.length`! -/
theorem cayley_indep_mul_clique_le_Z {N : Nat} (hN : 0 < N) (D : Nat → Bool) (A : Nat → Bool)
    (K : List Nat)
    (hK_lt : ∀ u ∈ K, u < N)
    (hK_cliq : ∀ i j, i < j → j < K.length →
      let u := K.getD i 0
      let v := K.getD j 0
      u ≠ v ∧ (D (subMod N u v) = true ∨ D (subMod N v u) = true))
    (hA_ind : ∀ x y, x < N → y < N → A x = true → A y = true → D (subMod N x y) = true → False) :
    K.length * countRange A N ≤ N := by
  have hdouble : listSumNatSC K (fun u => sumRangeNat (fun t => if A (addMod N t u) = true then 1 else 0) N) =
      K.length * countRange A N := by
    induction K with
    | nil => simp [listSumNatSC]
    | cons a as ih =>
        rw [listSumNatSC_cons, List.length_cons, Nat.add_mul, Nat.one_mul,
            sumRangeNat_addMod_shift_sc hN (fun y => if A y = true then 1 else 0),
            ← countRange_eq_sumRangeNat,
            ih (fun u hu => hK_lt u (List.mem_cons_of_mem a hu))
               (fun i j hij hj => hK_cliq (i + 1) (j + 1) (by omega) (by simp at hj ⊢; omega))]
        omega
  rw [← hdouble, listSumNatSC_sumRangeNat]
  have hfiber : ∀ t, t < N → listSumNatSC K (fun u => if A (addMod N t u) = true then 1 else 0) ≤ 1 := by
    intro t _
    -- Prove by induction on `K` using pairwise incompatibility!
    have haux : ∀ (L : List Nat), (∀ u ∈ L, u < N) →
        (∀ i j, i < j → j < L.length →
          let u := L.getD i 0
          let v := L.getD j 0
          u ≠ v ∧ (D (subMod N u v) = true ∨ D (subMod N v u) = true)) →
        listSumNatSC L (fun u => if A (addMod N t u) = true then 1 else 0) ≤ 1 := by
      intro L; induction L with
      | nil => intro _ _; simp [listSumNatSC]
      | cons a as ih =>
          intro hlt hcl
          rw [listSumNatSC_cons]
          cases hAa : A (addMod N t a) with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact ih (fun u hu => hlt u (List.mem_cons_of_mem a hu))
                (fun i j hij hj => hcl (i + 1) (j + 1) (by omega) (by simp at hj ⊢; omega))
          | true =>
              simp only [↓reduceIte]
              -- Every element `b ∈ as` has `A (addMod N t b) = false`!
              have hall0 : ∀ (M : List Nat),
                  (∀ b ∈ M, A (addMod N t b) = false) →
                  listSumNatSC M (fun u => if A (addMod N t u) = true then 1 else 0) = 0 := by
                intro M; induction M with
                | nil => intro _; rfl
                | cons b bs ihm =>
                    intro hb
                    rw [listSumNatSC_cons, hb b (List.mem_cons_self ..)]
                    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                    exact ihm (fun x hx => hb x (List.mem_cons_of_mem b hx))
              have htail0 : ∀ b ∈ as, A (addMod N t b) = false := by
                intro b hb
                -- Find index `idx` of `b` in `as`
                have hex : ∃ idx, idx < as.length ∧ as.getD idx 0 = b := by
                  have hgen : ∀ (M : List Nat), b ∈ M → ∃ idx, idx < M.length ∧ M.getD idx 0 = b := by
                    intro M; induction M with
                    | nil => intro h; cases h
                    | cons c cs ihc =>
                        intro h; rcases List.mem_cons.mp h with rfl | ht
                        · exact ⟨0, by simp, rfl⟩
                        · obtain ⟨k, hk, hget⟩ := ihc ht
                          exact ⟨k + 1, by simp; omega, hget⟩
                  exact hgen as hb
                obtain ⟨idx, hidx, hget⟩ := hex
                have hpair := hcl 0 (idx + 1) (by omega) (by simp; omega)
                have h0 : (a :: as).getD 0 0 = a := rfl
                have h1 : (a :: as).getD (idx + 1) 0 = b := hget
                rw [h0, h1] at hpair
                cases hAb : A (addMod N t b) with
                | false => rfl
                | true =>
                    exfalso
                    have hsub_eq : ∀ u v, u < N → v < N →
                        subMod N (addMod N t u) (addMod N t v) = subMod N u v := by
                      intro u v hu hv
                      have hi : ((subMod N (addMod N t u) (addMod N t v) : Nat) : Int) = ((subMod N u v : Nat) : Int) := by
                        simp only [subMod, addMod]
                        have hcast : ∀ p q, p < N → q < N → (((p % N + (N - q % N)) % N : Nat) : Int) = ((p : Int) - (q : Int)) % (N : Int) := by
                          intro p q hp hq
                          rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq, Int.natCast_emod, Int.natCast_add, Int.natCast_sub (Nat.le_of_lt hq)]
                          have : (p : Int) + ((N : Int) - (q : Int)) = ((p : Int) - (q : Int)) + (N : Int) := by omega
                          rw [this, Int.add_emod_right]
                        rw [hcast _ _ (Nat.mod_lt _ hN) (Nat.mod_lt _ hN), hcast u v hu hv]
                        rw [Int.natCast_emod, Int.natCast_emod, Int.sub_emod, Int.emod_emod, Int.emod_emod,
                            Int.natCast_add, Int.natCast_add, ← Int.sub_emod]
                        congr 1; omega
                      exact Int.ofNat.inj hi
                    have ha_lt := hlt a (List.mem_cons_self ..)
                    have hb_lt := hlt b (List.mem_cons_of_mem a hb)
                    rcases hpair.2 with hD1 | hD2
                    · rw [← hsub_eq a b ha_lt hb_lt] at hD1
                      exact hA_ind _ _ (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) hAa hAb hD1
                    · rw [← hsub_eq b a hb_lt ha_lt] at hD2
                      exact hA_ind _ _ (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) hAb hAa hD2
              rw [hall0 as htail0]; omega
    exact haux K hK_lt hK_cliq
  have hsum := sumRangeNat_le hfiber
  simpa [sumRangeNat_const] using hsum

/-- **Universal Cayley Clique-Translate Lemma on `𝔽₂ⁿ` (`cayley_indep_mul_clique_le_F2`):** -/
theorem cayley_indep_mul_clique_le_F2 {n : Nat} (D : Nat → Bool) (A : Nat → Bool)
    (K : List Nat)
    (hK_lt : ∀ u ∈ K, u < 2 ^ n)
    (hK_cliq : ∀ i j, i < j → j < K.length →
      let u := K.getD i 0
      let v := K.getD j 0
      u ≠ v ∧ D (u ^^^ v) = true)
    (hA_ind : ∀ x y, x < 2 ^ n → y < 2 ^ n → A x = true → A y = true → D (x ^^^ y) = true → False) :
    K.length * countRange A (2 ^ n) ≤ 2 ^ n := by
  have hdouble : listSumNatSC K (fun u => sumRangeNat (fun t => if A (t ^^^ u) = true then 1 else 0) (2 ^ n)) =
      K.length * countRange A (2 ^ n) := by
    induction K with
    | nil => simp [listSumNatSC]
    | cons a as ih =>
        rw [listSumNatSC_cons, List.length_cons, Nat.add_mul, Nat.one_mul,
            sumRangeNat_xor_shift (hK_lt a (List.mem_cons_self ..)) (fun y => if A y = true then 1 else 0),
            ← countRange_eq_sumRangeNat,
            ih (fun u hu => hK_lt u (List.mem_cons_of_mem a hu))
               (fun i j hij hj => hK_cliq (i + 1) (j + 1) (by omega) (by simp at hj ⊢; omega))]
        omega
  rw [← hdouble, listSumNatSC_sumRangeNat]
  have hfiber : ∀ t, t < 2 ^ n → listSumNatSC K (fun u => if A (t ^^^ u) = true then 1 else 0) ≤ 1 := by
    intro t ht
    have haux : ∀ (L : List Nat), (∀ u ∈ L, u < 2 ^ n) →
        (∀ i j, i < j → j < L.length →
          let u := L.getD i 0
          let v := L.getD j 0
          u ≠ v ∧ D (u ^^^ v) = true) →
        listSumNatSC L (fun u => if A (t ^^^ u) = true then 1 else 0) ≤ 1 := by
      intro L; induction L with
      | nil => intro _ _; simp [listSumNatSC]
      | cons a as ih =>
          intro hlt hcl
          rw [listSumNatSC_cons]
          cases hAa : A (t ^^^ a) with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact ih (fun u hu => hlt u (List.mem_cons_of_mem a hu))
                (fun i j hij hj => hcl (i + 1) (j + 1) (by omega) (by simp at hj ⊢; omega))
          | true =>
              simp only [↓reduceIte]
              have hall0 : ∀ (M : List Nat),
                  (∀ b ∈ M, A (t ^^^ b) = false) →
                  listSumNatSC M (fun u => if A (t ^^^ u) = true then 1 else 0) = 0 := by
                intro M; induction M with
                | nil => intro _; rfl
                | cons b bs ihm =>
                    intro hb; rw [listSumNatSC_cons, hb b (List.mem_cons_self ..)]
                    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                    exact ihm (fun x hx => hb x (List.mem_cons_of_mem b hx))
              have htail0 : ∀ b ∈ as, A (t ^^^ b) = false := by
                intro b hb
                have hex : ∃ idx, idx < as.length ∧ as.getD idx 0 = b := by
                  have hgen : ∀ (M : List Nat), b ∈ M → ∃ idx, idx < M.length ∧ M.getD idx 0 = b := by
                    intro M; induction M with
                    | nil => intro h; cases h
                    | cons c cs ihc =>
                        intro h; rcases List.mem_cons.mp h with rfl | ht'
                        · exact ⟨0, by simp, rfl⟩
                        · obtain ⟨k, hk, hget⟩ := ihc ht'
                          exact ⟨k + 1, by simp; omega, hget⟩
                  exact hgen as hb
                obtain ⟨idx, hidx, hget⟩ := hex
                have hpair := hcl 0 (idx + 1) (by omega) (by simp; omega)
                have h0 : (a :: as).getD 0 0 = a := rfl
                have h1 : (a :: as).getD (idx + 1) 0 = b := hget
                rw [h0, h1] at hpair
                cases hAb : A (t ^^^ b) with
                | false => rfl
                | true =>
                    exfalso
                    have hxor_eq : (t ^^^ a) ^^^ (t ^^^ b) = a ^^^ b := by
                      rw [xor_assoc', ← xor_assoc' a t b, xor_comm' a t, xor_assoc' t a b, xor_cancel_left]
                    have hD := hpair.2
                    rw [← hxor_eq] at hD
                    exact hA_ind _ _ (xor_lt_pow_two ht (hlt a (List.mem_cons_self ..)))
                      (xor_lt_pow_two ht (hlt b (List.mem_cons_of_mem a hb))) hAa hAb hD
              rw [hall0 as htail0]; omega
    exact haux K hK_lt hK_cliq
  have hsum := sumRangeNat_le hfiber
  simpa [sumRangeNat_const] using hsum

/-! ### Verified Clique-Table Upper-Bound Checkers (`0 native_decide`) -/

private def maskHas (mask i : Nat) : Bool := ((mask / 2 ^ i) % 2) == 1

private def symDiffKeyZ (N Bmask x : Nat) : Nat :=
  let half := N / 2
  (List.range half).foldl (fun acc idx =>
    let d := idx + 1
    if maskHas Bmask (addMod N x d) || maskHas Bmask (subMod N x d) then acc + 2 ^ idx else acc) 0

private def checkCliqueZ (N key : Nat) (K : List Nat) : Bool :=
  0 < K.length &&
  K.all (fun u => decide (u < N)) &&
  (List.range K.length).all (fun i =>
    (List.range K.length).all (fun j =>
      if i < j then
        let u := K.getD i 0
        let v := K.getD j 0
        let d := subMod N u v
        let dm := min d (N - d)
        decide (u ≠ v) && decide (1 ≤ dm) && maskHas key (dm - 1)
      else true))

private def allPow2 (P : Nat → Bool) : Nat → Nat → Bool
  | 0, base => P base
  | k + 1, base => allPow2 P k base && allPow2 P k (base + 2 ^ k)

private theorem allPow2_sound (P : Nat → Bool) :
    ∀ k base, allPow2 P k base = true → ∀ i, i < 2 ^ k → P (base + i) = true
  | 0, base, h, i, hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa [allPow2] using h
  | k + 1, base, h, i, hi => by
      simp only [allPow2] at h
      have h12 := (Bool.and_eq_true _ _).mp h
      by_cases hlt : i < 2 ^ k
      · exact allPow2_sound P k base h12.1 i hlt
      · have hge : 2 ^ k ≤ i := Nat.le_of_not_lt hlt
        have hsub : i - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hi; omega
        have heq : base + 2 ^ k + (i - 2 ^ k) = base + i := by omega
        rw [← heq]
        exact allPow2_sound P k (base + 2 ^ k) h12.2 (i - 2 ^ k) hsub

private def checkTableZ (N bound : Nat) (tbl : List (List Nat)) : Bool :=
  let half := N / 2
  decide (0 < N) &&
  decide (tbl.length = 2 ^ half) &&
  (List.range (2 ^ half)).all (fun key => checkCliqueZ N key (tbl.getD key [])) &&
  allPow2 (fun Bsub =>
    let Bmask := 2 * Bsub + 1
    let tot := (List.range N).foldl (fun acc x =>
      acc + if maskHas Bmask x then N / (tbl.getD (symDiffKeyZ N Bmask x) [0]).length else 0) 0
    decide (tot ≤ bound)) (N - 1) 0

private theorem maskHas_eq_testBit (a j : Nat) : maskHas a j = Nat.testBit a j := by
  unfold maskHas; rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : a / 2 ^ j % 2 = 1 <;> simp [h]

private theorem maskHas_foldl_range (m : Nat) (P : Nat → Bool) (idx : Nat) :
    maskHas ((List.range m).foldl (fun acc k => if P k then acc + 2 ^ k else acc) 0) idx =
    (decide (idx < m) && P idx) := by
  have hlt_fold : ∀ r, (List.range r).foldl (fun acc k => if P k then acc + 2 ^ k else acc) 0 < 2 ^ r := by
    intro r; induction r with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.pow_succ]
        cases P k <;> simp <;> omega
  induction m with
  | zero => simp [maskHas]
  | succ r ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let prev := (List.range r).foldl (fun acc k => if P k then acc + 2 ^ k else acc) 0
      have hprev_lt : prev < 2 ^ r := hlt_fold r
      rw [maskHas_eq_testBit]
      cases hPr : P r with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ← maskHas_eq_testBit]
          rw [ih]
          by_cases heq : idx = r
          · subst heq; simp [hPr]
          · by_cases hlt : idx < r
            · simp [hlt, show idx < r + 1 by omega]
            · simp [hlt, show ¬(idx < r + 1) by omega]
      | true =>
          simp only [↓reduceIte]
          have hadd : prev + 2 ^ r = 1 * 2 ^ r + prev := by omega
          rw [hadd, testBit_mul_two_pow_add 1 prev r idx hprev_lt]
          by_cases hlt : idx < r
          · simp only [hlt, ↓reduceIte, ← maskHas_eq_testBit, show idx < r + 1 by omega, decide_true, Bool.true_and]
            rw [ih]; simp [hlt]
          · by_cases heq : idx = r
            · subst heq; simp [hlt, hPr]
            · have hgt : ¬(idx < r + 1) := by omega
              have htb0 : Nat.testBit 1 (idx - r) = false := by
                have h1 : (1 : Nat) = 2 ^ 0 := rfl
                rw [h1, Nat.testBit_two_pow]; simp [show 0 ≠ idx - r by omega]
              simp [hlt, hgt, htb0]

private theorem maskHas_symDiffKeyZ {N Bmask x d : Nat} (hd1 : 1 ≤ d) (_hdh : d ≤ N / 2)
    (h : maskHas (symDiffKeyZ N Bmask x) (d - 1) = true) :
    maskHas Bmask (addMod N x d) = true ∨ maskHas Bmask (subMod N x d) = true := by
  simp only [symDiffKeyZ] at h
  rw [maskHas_foldl_range] at h
  have h1 := (Bool.and_eq_true _ _).mp h
  have hd_eq : d - 1 + 1 = d := by omega
  rw [hd_eq] at h1
  exact Bool.or_eq_true_iff.mp h1.2

private def encodeMask (N : Nat) (P : Nat → Bool) : Nat :=
  (List.range N).foldl (fun acc k => if P k then acc + 2 ^ k else acc) 0

private theorem maskHas_encodeMask {N : Nat} (P : Nat → Bool) {x : Nat} (hx : x < N) :
    maskHas (encodeMask N P) x = P x := by
  unfold encodeMask; rw [maskHas_foldl_range]; simp [hx]

private theorem encodeMask_lt (N : Nat) (P : Nat → Bool) : encodeMask N P < 2 ^ N := by
  unfold encodeMask
  induction N with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.pow_succ]
      cases P k <;> simp <;> omega

private theorem foldl_range_eq_sumRangeNat (N : Nat) (f : Nat → Nat) :
    (List.range N).foldl (fun acc x => acc + f x) 0 = sumRangeNat f N := by
  induction N with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; rfl

/-- **Soundness of Clique-Table Skew-Corner Bound on `ℤ/Nℤ` (`skew_bound_of_clique_table_Z`):** -/
theorem skew_bound_of_clique_table_Z (N bound : Nat) (tbl : List (List Nat))
    (hchk : checkTableZ N bound tbl = true) :
    ∀ S : Nat → Nat → Bool, IsSkewCornerFreeZ N S → skewCardZ N S ≤ bound := by
  unfold checkTableZ at hchk
  have h1234 := (Bool.and_eq_true _ _).mp hchk
  have h123 := (Bool.and_eq_true _ _).mp h1234.1
  have h12 := (Bool.and_eq_true _ _).mp h123.1
  have hN : 0 < N := of_decide_eq_true h12.1
  have htbl_len : tbl.length = 2 ^ (N / 2) := of_decide_eq_true h12.2
  have hcliqs_ok := List.all_eq_true.mp h123.2
  have hmasks_ok := allPow2_sound _ (N - 1) 0 h1234.2
  intro S hscf
  -- If `S` is empty, `skewCardZ N S = 0 ≤ bound`; else translate some `(x0, y0) ∈ S` to `x = 0`!
  by_cases hempty : skewCardZ N S = 0
  · omega
  · have hex0 : ∃ x0, x0 < N ∧ 0 < countRange (fun y => S x0 y) N := by
      apply Classical.byContradiction; intro hno
      have hall : ∀ x, x < N → countRange (fun y => S x y) N = 0 := by
        intro x hx; apply Classical.byContradiction; intro hnz; exact hno ⟨x, hx, Nat.pos_of_ne_zero hnz⟩
      have : skewCardZ N S = 0 := by
        unfold skewCardZ; rw [sumRangeNat_congr hall]; simp [sumRangeNat_zero]
      exact hempty this
    obtain ⟨x0, hx0, hc0⟩ := hex0
    obtain ⟨y0, hy0, hS0⟩ := countRange_pos_iff.mp hc0
    let S' : Nat → Nat → Bool := fun x y => S (addMod N x x0) y
    have hcard_eq : skewCardZ N S' = skewCardZ N S := by
      unfold skewCardZ
      exact sumRangeNat_addMod_shift_sc hN (fun x => countRange (fun y => S x y) N)
    have hscf' : IsSkewCornerFreeZ N S' := by
      intro x y y' a hx hy hy' ha0 haN h1 h2
      simp only [S'] at h1 h2 ⊢
      have hcomm : addMod N (addMod N x a) x0 = addMod N (addMod N x x0) a := by
        simp only [addMod]
        rw [Nat.add_mod ((x + a) % N) x0, Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_mod ((x + x0) % N) a, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [hcomm]
      exact hscf (addMod N x x0) y y' a (Nat.mod_lt _ hN) hy hy' ha0 haN h1 h2
    rw [← hcard_eq]
    let B : Nat → Bool := fun x => (List.range N).any (fun y => S' x y)
    have hB0 : B 0 = true := by
      simp only [B]; rw [List.any_eq_true]
      refine ⟨y0, List.mem_range.mpr hy0, ?_⟩
      simp only [S', addMod, Nat.zero_add, Nat.mod_eq_of_lt hx0]; exact hS0
    let Bmask := encodeMask N B
    have hBmask_lt : Bmask < 2 ^ N := encodeMask_lt N B
    have hBmask_odd : Bmask % 2 = 1 := by
      have hm0 : maskHas Bmask 0 = true := by rw [maskHas_encodeMask B hN, hB0]
      simp only [maskHas, Nat.pow_zero, Nat.div_one, beq_iff_eq] at hm0; exact hm0
    let Bsub := Bmask / 2
    have hBsub_lt : Bsub < 2 ^ (N - 1) := by
      have hpow : 2 ^ N = 2 ^ (N - 1) * 2 := by
        calc 2 ^ N = 2 ^ ((N - 1) + 1) := by congr 1; omega
          _ = 2 ^ (N - 1) * 2 := Nat.pow_succ 2 (N - 1)
      omega
    have hBmask_eq : 2 * Bsub + 1 = Bmask := by omega
    have hbd_tot := of_decide_eq_true (hmasks_ok Bsub hBsub_lt)
    rw [Nat.zero_add, hBmask_eq, foldl_range_eq_sumRangeNat] at hbd_tot
    -- Show each column `countRange (S' x) N ≤ if maskHas Bmask x then N / K.length else 0`!
    refine Nat.le_trans ?_ hbd_tot
    unfold skewCardZ
    apply sumRangeNat_le; intro x hx
    rw [maskHas_encodeMask B hx]
    cases hBx : B x with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply Classical.byContradiction; intro hnz
        obtain ⟨y, hy, hSy⟩ := countRange_pos_iff.mp (by omega : 0 < countRange (fun y => S' x y) N)
        have ht : B x = true := List.any_eq_true.mpr ⟨y, List.mem_range.mpr hy, hSy⟩
        rw [hBx] at ht; cases ht
    | true =>
        simp only [↓reduceIte]
        let key := symDiffKeyZ N Bmask x
        have hkey_lt : key < 2 ^ (N / 2) := by
          have hlt_f : ∀ m (P : Nat → Bool), (List.range m).foldl (fun acc k => if P k then acc + 2 ^ k else acc) 0 < 2 ^ m := by
            intro m P; induction m with
            | zero => simp
            | succ r ihr =>
                rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.pow_succ]
                cases P r <;> simp <;> omega
          exact hlt_f (N / 2) _
        let K := tbl.getD key []
        have hK_eq : tbl.getD key [0] = K := by
          have h1 : ∀ (L : List (List Nat)) (i : Nat) (d1 d2 : List Nat), i < L.length → L.getD i d1 = L.getD i d2 := by
            intro L; induction L with
            | nil => intro _ _ _ h; simp at h
            | cons a as ihl =>
                intro i d1 d2 hi; cases i with
                | zero => rfl
                | succ r => exact ihl r d1 d2 (by simp at hi; omega)
          exact h1 tbl key [0] [] (by rw [htbl_len]; exact hkey_lt)
        rw [hK_eq]
        have hK_ok := hcliqs_ok key (List.mem_range.mpr hkey_lt)
        unfold checkCliqueZ at hK_ok
        have hc123 := (Bool.and_eq_true _ _).mp hK_ok
        have hc12 := (Bool.and_eq_true _ _).mp hc123.1
        have hK_pos : 0 < K.length := of_decide_eq_true hc12.1
        have hK_lt : ∀ u ∈ K, u < N := fun u hu => of_decide_eq_true (List.all_eq_true.mp hc12.2 u hu)
        -- Apply `cayley_indep_mul_clique_le_Z` with `D d := decide (0 < d ∧ d < N) && (B (addMod N x d) || B (subMod N x d))`!
        let D : Nat → Bool := fun d => decide (0 < d ∧ d < N) && (B (addMod N x d) || B (subMod N x d))
        have hmul := cayley_indep_mul_clique_le_Z hN D (fun y => S' x y) K hK_lt
          (fun i j hij hj => by
            have hi := List.all_eq_true.mp hc123.2 i (List.mem_range.mpr (by dsimp only [K] at hj; omega))
            have hj' := List.all_eq_true.mp hi j (List.mem_range.mpr hj)
            simp only [hij, ↓reduceIte] at hj'
            have hp12 := (Bool.and_eq_true _ _).mp hj'
            have hp1 := (Bool.and_eq_true _ _).mp hp12.1
            have hne : K.getD i 0 ≠ K.getD j 0 := of_decide_eq_true hp1.1
            have hdm1 : 1 ≤ min (subMod N (K.getD i 0) (K.getD j 0)) (N - subMod N (K.getD i 0) (K.getD j 0)) :=
              of_decide_eq_true hp1.2
            let d := subMod N (K.getD i 0) (K.getD j 0)
            let dm := min d (N - d)
            have hd_lt : d < N := Nat.mod_lt _ hN
            have hdm_half : dm ≤ N / 2 := by omega
            have hbor := maskHas_symDiffKeyZ hdm1 hdm_half hp12.2
            dsimp only [Bmask] at hbor
            have hlt1 : addMod N x (min (subMod N (K.getD i 0) (K.getD j 0)) (N - subMod N (K.getD i 0) (K.getD j 0))) < N := Nat.mod_lt _ hN
            have hlt2 : subMod N x (min (subMod N (K.getD i 0) (K.getD j 0)) (N - subMod N (K.getD i 0) (K.getD j 0))) < N := Nat.mod_lt _ hN
            rw [maskHas_encodeMask B hlt1, maskHas_encodeMask B hlt2] at hbor
            have hBdm : B (addMod N x dm) = true ∨ B (subMod N x dm) = true := hbor
            refine ⟨hne, ?_⟩
            -- Note `d = dm` or `subMod N v u = N - d = dm`!
            by_cases hle : d ≤ N - d
            · have hdm_eq : dm = d := Nat.min_eq_left hle
              rw [hdm_eq] at hBdm
              left; simp only [D]
              have hd0 : 0 < d := by omega
              rw [decide_eq_true ⟨hd0, hd_lt⟩, Bool.true_and, Bool.or_eq_true_iff]
              exact hBdm
            · have hdm_eq : dm = N - d := Nat.min_eq_right (by omega)
              rw [hdm_eq] at hBdm
              have hrev : subMod N (K.getD j 0) (K.getD i 0) = N - d := by
                have hmem_l : ∀ idx, idx < K.length → K.getD idx 0 ∈ K := by
                  have hg : ∀ (L : List Nat) idx, idx < L.length → L.getD idx 0 ∈ L := by
                    intro L; induction L with
                    | nil => intro _ h; simp at h
                    | cons a as ih =>
                        intro idx hidx; cases idx with
                        | zero => exact List.mem_cons_self ..
                        | succ r => exact List.mem_cons_of_mem a (ih r (by simp at hidx; omega))
                  exact hg K
                have hu_lt := hK_lt _ (hmem_l i (by omega))
                have hv_lt := hK_lt _ (hmem_l j hj)
                have hsum : (d + subMod N (K.getD j 0) (K.getD i 0)) % N = 0 := by
                  simp only [d, subMod]
                  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
                      Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hv_lt]
                  have he : K.getD i 0 + (N - K.getD j 0) + (K.getD j 0 + (N - K.getD i 0)) = 2 * N := by omega
                  rw [he, Nat.mul_mod_left]
                have hlt2 : subMod N (K.getD j 0) (K.getD i 0) < N := Nat.mod_lt _ hN
                have hd0 : 0 < d := by omega
                have h2pos : 0 < subMod N (K.getD j 0) (K.getD i 0) := by
                  by_cases hz : subMod N (K.getD j 0) (K.getD i 0) = 0
                  · rw [hz, Nat.add_zero, Nat.mod_eq_of_lt hd_lt] at hsum; omega
                  · omega
                have hltN : d + subMod N (K.getD j 0) (K.getD i 0) < 2 * N := by omega
                have hgeN : N ≤ d + subMod N (K.getD j 0) (K.getD i 0) := by
                  by_cases hlt' : d + subMod N (K.getD j 0) (K.getD i 0) < N
                  · rw [Nat.mod_eq_of_lt hlt'] at hsum; omega
                  · omega
                have hsub' : (d + subMod N (K.getD j 0) (K.getD i 0)) % N = d + subMod N (K.getD j 0) (K.getD i 0) - N := by
                  have e : d + subMod N (K.getD j 0) (K.getD i 0) = (d + subMod N (K.getD j 0) (K.getD i 0) - N) + N := by omega
                  calc (d + subMod N (K.getD j 0) (K.getD i 0)) % N
                      = ((d + subMod N (K.getD j 0) (K.getD i 0) - N) + N) % N := by rw [← e]
                    _ = (d + subMod N (K.getD j 0) (K.getD i 0) - N) % N := Nat.add_mod_right _ _
                    _ = d + subMod N (K.getD j 0) (K.getD i 0) - N := Nat.mod_eq_of_lt (by omega)
                rw [hsub'] at hsum; omega
              right; simp only [D, hrev]
              rw [decide_eq_true ⟨by omega, by omega⟩, Bool.true_and, Bool.or_eq_true_iff]
              exact hBdm)
          (fun y1 y2 hy1 hy2 hS1 hS2 hD => by
            simp only [D] at hD
            have h12 := (Bool.and_eq_true _ _).mp hD
            obtain ⟨hd0, hdN⟩ := of_decide_eq_true h12.1
            have hadd_y : addMod N y2 (subMod N y1 y2) = y1 := by
              simp only [addMod, subMod]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mod_eq_of_lt hy1, Nat.mod_eq_of_lt hy2]
              have e : y2 + (y1 + (N - y2)) = y1 + N := by omega
              rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hy1]
            rcases Bool.or_eq_true_iff.mp h12.2 with hB1 | hB2
            · obtain ⟨y', hy', hSy'⟩ := List.any_eq_true.mp hB1
              have hfls := hscf' x y2 y' (subMod N y1 y2) hx hy2 (List.mem_range.mp hy') hd0 hdN hS2 (by rwa [hadd_y])
              rw [hfls] at hSy'; cases hSy'
            · -- `B (subMod N x d) = true`, where `subMod N x d = addMod N x (N - d)` and `addMod N y1 (N - d) = y2`!
              let d := subMod N y1 y2
              have hNd0 : 0 < N - d := by omega
              have hNdN : N - d < N := by omega
              have hsub_eq : subMod N x d = addMod N x (N - d) := by
                simp only [subMod, addMod]; rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hdN]
              have hadd_y' : addMod N y1 (N - d) = y2 := by
                have h1 : addMod N (addMod N y2 d) (N - d) = y2 := by
                  simp only [addMod]
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  have e : y2 + d + (N - d) = y2 + N := by omega
                  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hy2]
                rwa [hadd_y] at h1
              rw [hsub_eq] at hB2
              obtain ⟨y', hy', hSy'⟩ := List.any_eq_true.mp hB2
              have hfls := hscf' x y1 y' (N - d) hx hy1 (List.mem_range.mp hy') hNd0 hNdN hS1 (by rwa [hadd_y'])
              rw [hfls] at hSy'; cases hSy')
        exact Nat.le_div_iff_mul_le hK_pos |>.mpr (by rw [Nat.mul_comm]; exact hmul)

/-! ### Verified Clique-Table Checker on `𝔽₂ⁿ` (`0 native_decide`) -/

private def xorDiffKeyF2 (n Bmask x : Nat) : Nat :=
  let N := 2 ^ n
  (List.range (N - 1)).foldl (fun acc idx =>
    let d := idx + 1
    if maskHas Bmask (x ^^^ d) then acc + 2 ^ idx else acc) 0

private def checkCliqueF2 (n key : Nat) (K : List Nat) : Bool :=
  let N := 2 ^ n
  0 < K.length &&
  K.all (fun u => decide (u < N)) &&
  (List.range K.length).all (fun i =>
    (List.range K.length).all (fun j =>
      if i < j then
        let u := K.getD i 0
        let v := K.getD j 0
        let d := u ^^^ v
        decide (u ≠ v) && decide (1 ≤ d) && maskHas key (d - 1)
      else true))

private def bestSubspaceCliqueF2 (cands : List (List Nat)) (n key : Nat) : List Nat :=
  cands.foldl (fun best K =>
    if best.length < K.length && checkCliqueF2 n key K then K else best) [0]

private def checkTableF2 (n bound : Nat) (cands : List (List Nat)) : Bool :=
  let N := 2 ^ n
  decide (1 ≤ n) &&
  allPow2 (fun Bsub =>
    let Bmask := 2 * Bsub + 1
    let tot := (List.range N).foldl (fun acc x =>
      acc + if maskHas Bmask x then
        let key := xorDiffKeyF2 n Bmask x
        let K := bestSubspaceCliqueF2 cands n key
        N / K.length
      else 0) 0
    decide (tot ≤ bound)) (N - 1) 0

private theorem bestSubspaceCliqueF2_valid (cands : List (List Nat)) (n key : Nat) (_hn : 1 ≤ n) :
    checkCliqueF2 n key (bestSubspaceCliqueF2 cands n key) = true := by
  have hbase : checkCliqueF2 n key [0] = true := by
    unfold checkCliqueF2
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
    simp [hpos]
  have hgen : ∀ (L : List (List Nat)) (acc : List Nat), checkCliqueF2 n key acc = true →
      checkCliqueF2 n key (L.foldl (fun best K => if best.length < K.length && checkCliqueF2 n key K then K else best) acc) = true := by
    intro L; induction L with
    | nil => intro acc h; exact h
    | cons K Ks ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        apply ih
        cases hcond : (acc.length < K.length && checkCliqueF2 n key K) with
        | false => simp [hacc]
        | true => simp [(Bool.and_eq_true _ _).mp hcond |>.2]
  exact hgen cands [0] hbase

/-- **Soundness of Subspace Clique-Cover Skew-Corner Bound on `𝔽₂ⁿ` (`skew_bound_of_subspaces_F2`):** -/
theorem skew_bound_of_subspaces_F2 (n bound : Nat) (cands : List (List Nat))
    (hchk : checkTableF2 n bound cands = true) :
    ∀ S : Nat → Nat → Bool, IsSkewCornerFreeF2 n S → skewCardF2 n S ≤ bound := by
  unfold checkTableF2 at hchk
  have h12 := (Bool.and_eq_true _ _).mp hchk
  have hn : 1 ≤ n := of_decide_eq_true h12.1
  have hmasks_ok := allPow2_sound _ (2 ^ n - 1) 0 h12.2
  let N := 2 ^ n
  have hN : 0 < N := Nat.pow_pos (by decide : 0 < 2)
  intro S hscf
  by_cases hempty : skewCardF2 n S = 0
  · omega
  · have hex0 : ∃ x0, x0 < N ∧ 0 < countRange (fun y => S x0 y) N := by
      apply Classical.byContradiction; intro hno
      have hall : ∀ x, x < N → countRange (fun y => S x y) N = 0 := by
        intro x hx; apply Classical.byContradiction; intro hnz; exact hno ⟨x, hx, Nat.pos_of_ne_zero hnz⟩
      have : skewCardF2 n S = 0 := by
        unfold skewCardF2; rw [sumRangeNat_congr hall]; simp [sumRangeNat_zero]
      exact hempty this
    obtain ⟨x0, hx0, hc0⟩ := hex0
    obtain ⟨y0, hy0, hS0⟩ := countRange_pos_iff.mp hc0
    let S' : Nat → Nat → Bool := fun x y => S (x ^^^ x0) y
    have hcard_eq : skewCardF2 n S' = skewCardF2 n S :=
      sumRangeNat_xor_shift hx0 (fun x => countRange (fun y => S x y) N)
    have hscf' : IsSkewCornerFreeF2 n S' := by
      intro x y y' a hx hy hy' ha ha0 h1 h2
      simp only [S'] at h1 h2 ⊢
      have hcomm : (x ^^^ a) ^^^ x0 = (x ^^^ x0) ^^^ a := by
        rw [xor_assoc', xor_comm' a x0, ← xor_assoc']
      rw [hcomm]
      exact hscf (x ^^^ x0) y y' a (xor_lt_pow_two hx hx0) hy hy' ha ha0 h1 h2
    rw [← hcard_eq]
    let B : Nat → Bool := fun x => (List.range N).any (fun y => S' x y)
    have hB0 : B 0 = true := by
      simp only [B]; rw [List.any_eq_true]
      exact ⟨y0, List.mem_range.mpr hy0, by simp only [S', xor_zero_left']; exact hS0⟩
    let Bmask := encodeMask N B
    have hBmask_lt : Bmask < 2 ^ N := encodeMask_lt N B
    have hBmask_odd : Bmask % 2 = 1 := by
      have hm0 : maskHas Bmask 0 = true := by rw [maskHas_encodeMask B hN, hB0]
      simp only [maskHas, Nat.pow_zero, Nat.div_one, beq_iff_eq] at hm0; exact hm0
    let Bsub := Bmask / 2
    have hBsub_lt : Bsub < 2 ^ (N - 1) := by
      have hpow : 2 ^ N = 2 ^ (N - 1) * 2 := by
        calc 2 ^ N = 2 ^ ((N - 1) + 1) := by congr 1; omega
          _ = 2 ^ (N - 1) * 2 := Nat.pow_succ 2 (N - 1)
      omega
    have hBmask_eq : 2 * Bsub + 1 = Bmask := by omega
    have hbd_tot := of_decide_eq_true (hmasks_ok Bsub hBsub_lt)
    rw [Nat.zero_add, hBmask_eq, foldl_range_eq_sumRangeNat] at hbd_tot
    refine Nat.le_trans ?_ hbd_tot
    unfold skewCardF2
    apply sumRangeNat_le; intro x hx
    rw [maskHas_encodeMask B hx]
    cases hBx : B x with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply Classical.byContradiction; intro hnz
        obtain ⟨y, hy, hSy⟩ := countRange_pos_iff.mp (by omega : 0 < countRange (fun y => S' x y) (2 ^ n))
        have ht : B x = true := List.any_eq_true.mpr ⟨y, List.mem_range.mpr hy, hSy⟩
        rw [hBx] at ht; cases ht
    | true =>
        simp only [↓reduceIte]
        let key := xorDiffKeyF2 n Bmask x
        let K := bestSubspaceCliqueF2 cands n key
        have hK_ok := bestSubspaceCliqueF2_valid cands n key hn
        unfold checkCliqueF2 at hK_ok
        have hc123 := (Bool.and_eq_true _ _).mp hK_ok
        have hc12 := (Bool.and_eq_true _ _).mp hc123.1
        have hK_pos : 0 < K.length := of_decide_eq_true hc12.1
        have hK_lt : ∀ u ∈ K, u < N := fun u hu => of_decide_eq_true (List.all_eq_true.mp hc12.2 u hu)
        let D : Nat → Bool := fun d => decide (0 < d ∧ d < N) && B (x ^^^ d)
        have hmask_key : ∀ d, 1 ≤ d → d < N → maskHas key (d - 1) = true → B (x ^^^ d) = true := by
          intro d hd1 hdN hmk
          simp only [key, xorDiffKeyF2] at hmk
          rw [maskHas_foldl_range] at hmk
          have h1 := ((Bool.and_eq_true _ _).mp hmk).2
          have hd_eq : d - 1 + 1 = d := by omega
          rw [hd_eq, maskHas_encodeMask B (xor_lt_pow_two hx hdN)] at h1
          exact h1
        have hmul := cayley_indep_mul_clique_le_F2 (n := n) D (fun y => S' x y) K hK_lt
          (fun i j hij hj => by
            have hi := List.all_eq_true.mp hc123.2 i (List.mem_range.mpr (by dsimp only [K] at hj; omega))
            have hj' := List.all_eq_true.mp hi j (List.mem_range.mpr hj)
            simp only [hij, ↓reduceIte] at hj'
            have hp12 := (Bool.and_eq_true _ _).mp hj'
            have hp1 := (Bool.and_eq_true _ _).mp hp12.1
            have hne := of_decide_eq_true hp1.1
            have hd1 := of_decide_eq_true hp1.2
            have hmem_l : ∀ idx, idx < K.length → K.getD idx 0 ∈ K := by
              have hg : ∀ (L : List Nat) idx, idx < L.length → L.getD idx 0 ∈ L := by
                intro L; induction L with
                | nil => intro _ h; simp at h
                | cons a as ih =>
                    intro idx hidx; cases idx with
                    | zero => exact List.mem_cons_self ..
                    | succ r => exact List.mem_cons_of_mem a (ih r (by simp at hidx; omega))
              exact hg K
            have hdN : K.getD i 0 ^^^ K.getD j 0 < N :=
              xor_lt_pow_two (hK_lt _ (hmem_l i (by omega))) (hK_lt _ (hmem_l j hj))
            refine ⟨hne, ?_⟩
            simp only [D]
            rw [decide_eq_true ⟨hd1, hdN⟩, Bool.true_and]
            exact hmask_key _ hd1 hdN hp12.2)
          (fun y1 y2 hy1 hy2 hS1 hS2 hD => by
            simp only [D] at hD
            have h12 := (Bool.and_eq_true _ _).mp hD
            obtain ⟨hd0, hdN⟩ := of_decide_eq_true h12.1
            obtain ⟨y', hy', hSy'⟩ := List.any_eq_true.mp h12.2
            have hy12 : y1 ^^^ (y1 ^^^ y2) = y2 := xor_cancel_left y1 y2
            have hfls := hscf' x y1 y' (y1 ^^^ y2) hx hy1 (List.mem_range.mp hy') hdN (by omega) hS1 (by rwa [hy12])
            rw [hfls] at hSy'; cases hSy')
        exact Nat.le_div_iff_mul_le hK_pos |>.mpr (by rw [Nat.mul_comm]; exact hmul)

/-! ### Exact Pure-Kernel Skew-Corner Values, Phase Dip, Group Splitting & Corner Separation -/

private def cliqueTblZ4 : List (List Nat) :=
  [[0], [0, 1], [0, 2], [0, 1, 2, 3]]

private def cliqueTblZ5 : List (List Nat) :=
  [[0], [0, 1], [0, 2], [0, 1, 2, 3, 4]]

private def cliqueTblZ6 : List (List Nat) :=
  [[0], [0, 1], [0, 2, 4], [0, 1, 2], [0, 3], [0, 1], [0, 2, 4], [0, 1, 2, 3, 4, 5]]

private def cliqueTblZ7 : List (List Nat) :=
  [[0], [0, 1], [0, 2], [0, 1, 2], [0, 3], [0, 1, 4], [0, 2, 4], [0, 1, 2, 3, 4, 5, 6]]

private def cliqueTblZ8 : List (List Nat) :=
  [[0], [0, 1], [0, 2], [0, 1, 2], [0, 3], [0, 1], [0, 2, 5], [0, 1, 2, 3],
   [0, 4], [0, 1], [0, 2, 4, 6], [0, 2, 4, 6], [0, 3], [0, 1, 4, 5], [0, 2, 4, 6], [0, 1, 2, 3, 4, 5, 6, 7]]

private def cliqueTblZ11 : List (List Nat) :=
  [[0], [0, 1], [0, 2], [0, 1, 2], [0, 3], [0, 1], [0, 2], [0, 1, 2, 3],
   [0, 4], [0, 1], [0, 2, 4], [0, 1, 2], [0, 3, 7], [0, 1, 4, 8], [0, 2, 4], [0, 1, 2, 3, 4],
   [0, 5], [0, 1, 6], [0, 2], [0, 1, 2], [0, 3, 6], [0, 1, 6], [0, 2, 5, 8], [0, 1, 3, 6, 9],
   [0, 4], [0, 1, 5, 6], [0, 2, 4, 6], [0, 1, 2, 6, 7], [0, 3, 6], [0, 1, 4, 5, 8], [0, 2, 4, 6, 8],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]]

private def subspacesF2_2 : List (List Nat) :=
  [[0], [0, 1], [0, 2], [0, 3], [0, 1, 2, 3]]

private def subspacesF2_3 : List (List Nat) :=
  [[0], [0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6], [0, 7],
   [0, 1, 2, 3], [0, 1, 4, 5], [0, 2, 4, 6], [0, 3, 5, 6],
   [0, 3, 4, 7], [0, 2, 5, 7], [0, 1, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7]]

private def checkSkewFreeZ (N : Nat) (S : Nat → Nat → Bool) : Bool :=
  (List.range N).all (fun x =>
    (List.range N).all (fun y =>
      (List.range N).all (fun y' =>
        (List.range N).all (fun a =>
          if 0 < a && S x y && S x (addMod N y a) then !S (addMod N x a) y' else true))))

private theorem checkSkewFreeZ_sound (N : Nat) (S : Nat → Nat → Bool) (h : checkSkewFreeZ N S = true) :
    IsSkewCornerFreeZ N S := by
  intro x y y' a hx hy hy' ha0 haN h1 h2
  have h1' := List.all_eq_true.mp h x (List.mem_range.mpr hx)
  have h2' := List.all_eq_true.mp h1' y (List.mem_range.mpr hy)
  have h3' := List.all_eq_true.mp h2' y' (List.mem_range.mpr hy')
  have h4' := List.all_eq_true.mp h3' a (List.mem_range.mpr haN)
  have hcond : (0 < a && S x y && S x (addMod N y a)) = true := by
    simp [ha0, h1, h2]
  rw [hcond] at h4'; simp only [↓reduceIte, Bool.not_eq_true'] at h4'; exact h4'

/-- Exact value `sc(ℤ/4ℤ) = 4`. -/
theorem sc_Z4_eq :
    (∀ S, IsSkewCornerFreeZ 4 S → skewCardZ 4 S ≤ 4) ∧
    (∃ S, IsSkewCornerFreeZ 4 S ∧ skewCardZ 4 S = 4) := by
  refine ⟨skew_bound_of_clique_table_Z 4 4 cliqueTblZ4 (by decide), ?_⟩
  let S : Nat → Nat → Bool := fun x _ => decide (x = 0)
  exact ⟨S, checkSkewFreeZ_sound 4 S (by decide), by decide⟩

/-- Exact value `sc(𝔽₂²) = 6` (proving Order-4 non-isomorphic group splitting `4 < 6`!). -/
theorem sc_F2_2_eq :
    (∀ S, IsSkewCornerFreeF2 2 S → skewCardF2 2 S ≤ 6) ∧
    (∃ S, IsSkewCornerFreeF2 2 S ∧ skewCardF2 2 S = 6) := by
  refine ⟨skew_bound_of_subspaces_F2 2 6 subspacesF2_2 (by decide), ?_⟩
  obtain ⟨S, hscf, hcard⟩ := skew_corner_f2_lower_family 2 (by decide)
  exact ⟨S, hscf, hcard⟩

/-- Exact value `sc(ℤ/5ℤ) = 5`. -/
theorem sc_Z5_eq :
    (∀ S, IsSkewCornerFreeZ 5 S → skewCardZ 5 S ≤ 5) ∧
    (∃ S, IsSkewCornerFreeZ 5 S ∧ skewCardZ 5 S = 5) := by
  refine ⟨skew_bound_of_clique_table_Z 5 5 cliqueTblZ5 (by decide), ?_⟩
  let S : Nat → Nat → Bool := fun x _ => decide (x = 0)
  exact ⟨S, checkSkewFreeZ_sound 5 S (by decide), by decide⟩

/-- Classical corner-free predicate on `ℤ/Nℤ × ℤ/Nℤ`:
    no `(x, y), (x + d, y), (x, y + d) ∈ S` with `0 < d < N`. -/
def IsClassicalCornerFreeZ (N : Nat) (S : Nat → Nat → Bool) : Prop :=
  ∀ x y d, x < N → y < N → 0 < d → d < N →
    S x y = true → S (addMod N x d) y = true → S x (addMod N y d) = false

private def checkClassicalCornerFreeZ (N : Nat) (S : Nat → Nat → Bool) : Bool :=
  (List.range N).all (fun x =>
    (List.range N).all (fun y =>
      (List.range N).all (fun d =>
        if 0 < d && S x y && S (addMod N x d) y then !S x (addMod N y d) else true)))

private theorem checkClassicalCornerFreeZ_sound (N : Nat) (S : Nat → Nat → Bool)
    (h : checkClassicalCornerFreeZ N S = true) : IsClassicalCornerFreeZ N S := by
  intro x y d hx hy hd0 hdN h1 h2
  have h1' := List.all_eq_true.mp h x (List.mem_range.mpr hx)
  have h2' := List.all_eq_true.mp h1' y (List.mem_range.mpr hy)
  have h3' := List.all_eq_true.mp h2' d (List.mem_range.mpr hdN)
  have hcond : (0 < d && S x y && S (addMod N x d) y) = true := by simp [hd0, h1, h2]
  rw [hcond] at h3'; simp only [↓reduceIte, Bool.not_eq_true'] at h3'; exact h3'

/-- **Skew vs. Classical Corner Separation on `ℤ/5ℤ` (`skew_vs_classical_corner_separation`):**
    `sc(ℤ/5ℤ) = 5 < 12 ≤ cor(ℤ/5ℤ)`. -/
theorem skew_vs_classical_corner_separation :
    (∀ S, IsSkewCornerFreeZ 5 S → skewCardZ 5 S ≤ 5) ∧
    (∃ C, IsClassicalCornerFreeZ 5 C ∧ skewCardZ 5 C = 12) := by
  refine ⟨sc_Z5_eq.1, ?_⟩
  let pts : List (Nat × Nat) :=
    [(0, 0), (0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (2, 1), (2, 3), (3, 0), (3, 3), (4, 3), (4, 4)]
  let C : Nat → Nat → Bool := fun x y => pts.contains (x, y)
  exact ⟨C, checkClassicalCornerFreeZ_sound 5 C (by decide), by decide⟩

/-- Exact values `sc(ℤ/6ℤ) = 9`, `sc(ℤ/7ℤ) = 7`, `sc(ℤ/8ℤ) = 12` (**Exact Phase Dip `9 > 7 < 12`**!). -/
theorem sc_Z6_Z7_Z8_phase_dip :
    ((∀ S, IsSkewCornerFreeZ 6 S → skewCardZ 6 S ≤ 9) ∧ (∃ S, IsSkewCornerFreeZ 6 S ∧ skewCardZ 6 S = 9)) ∧
    ((∀ S, IsSkewCornerFreeZ 7 S → skewCardZ 7 S ≤ 7) ∧ (∃ S, IsSkewCornerFreeZ 7 S ∧ skewCardZ 7 S = 7)) ∧
    ((∀ S, IsSkewCornerFreeZ 8 S → skewCardZ 8 S ≤ 12) ∧ (∃ S, IsSkewCornerFreeZ 8 S ∧ skewCardZ 8 S = 12)) := by
  refine ⟨⟨skew_bound_of_clique_table_Z 6 9 cliqueTblZ6 (by decide), ?_⟩,
          ⟨skew_bound_of_clique_table_Z 7 7 cliqueTblZ7 (by decide), ?_⟩,
          ⟨skew_bound_of_clique_table_Z 8 12 cliqueTblZ8 (by decide), ?_⟩⟩
  · obtain ⟨S, hscf, hcard⟩ := skew_corner_z2m_lower_family 3 (by decide)
    exact ⟨S, hscf, hcard⟩
  · let S7 : Nat → Nat → Bool := fun x _ => decide (x = 0)
    exact ⟨S7, checkSkewFreeZ_sound 7 S7 (by decide), by decide⟩
  · obtain ⟨S, hscf, hcard⟩ := skew_corner_z2m_lower_family 4 (by decide)
    exact ⟨S, hscf, hcard⟩

/-- Exact value `sc(𝔽₂³) = 16` (**Order-8 Non-Isomorphic Group Splitting `sc(ℤ/8ℤ) = 12 < 16 = sc(𝔽₂³)`**!). -/
theorem sc_F2_3_eq :
    (∀ S, IsSkewCornerFreeF2 3 S → skewCardF2 3 S ≤ 16) ∧
    (∃ S, IsSkewCornerFreeF2 3 S ∧ skewCardF2 3 S = 16) := by
  refine ⟨skew_bound_of_subspaces_F2 3 16 subspacesF2_3 (by decide), ?_⟩
  obtain ⟨S, hscf, hcard⟩ := skew_corner_f2_lower_family 3 (by decide)
  exact ⟨S, hscf, hcard⟩

/-- **Exact Value `sc(ℤ/11ℤ) = 15 > 11` (`sc_Z11_eq`):**
    First prime `p` breaking the `sc(ℤ/pℤ) = p` law! -/
theorem sc_Z11_eq :
    (∀ S, IsSkewCornerFreeZ 11 S → skewCardZ 11 S ≤ 15) ∧
    (∃ S, IsSkewCornerFreeZ 11 S ∧ skewCardZ 11 S = 15) := by
  refine ⟨skew_bound_of_clique_table_Z 11 15 cliqueTblZ11 (by decide), ?_⟩
  let pts11 : List (Nat × Nat) :=
    [(0, 0), (0, 3), (0, 6), (1, 0), (1, 2), (1, 4), (2, 0), (2, 3), (2, 7),
     (4, 0), (4, 1), (4, 6), (7, 0), (7, 1), (7, 2)]
  let S11 : Nat → Nat → Bool := fun x y => pts11.contains (x, y)
  exact ⟨S11, checkSkewFreeZ_sound 11 S11 (by decide), by decide⟩

/-! ## Part B: 4-AP Sherali–Adams Round-2 (`SA_R2`) Dual Bridge (`B23`/`M27`/`M03`) -/

/-! ### Part B.1: Universal All-`p`, All-`n` Analytic `SA_R2` Dual on `(ℤ/pℤ)ⁿ` -/

/-- Exact integer-scaled Sherali–Adams Round-2 (`SA_R2`) feasibility for `(p - 1)`-AP-free
    sets on `(ℤ/pℤ)ⁿ` (indexed via `[0, p^n)` as `q * p + r` with fiber coordinate `r ∈ ℤ/pℤ`).
    For every base fiber `q < p^(n-1)` and every omitted residue `w < p`, the `(p-1)`-AP
    `E_{q, w} = {q * p + ((w + 1 + t) % p) : 0 ≤ t < p - 1}` is a genuine `(p - 1)`-term
    arithmetic progression along the first coordinate `e₀ = (1, 0, …, 0)`. -/
structure IsSAR2_Fpn (p n : Nat) (D : Int) (y : Nat → Int) (z : Nat → Nat → Int) : Prop where
  hp : 3 ≤ p
  hn : 1 ≤ n
  hD : 0 < D
  hdiag : ∀ x, x < p ^ n → z x x = y x
  hsym : ∀ x w, x < p ^ n → w < p ^ n → z x w = z w x
  hnonneg : ∀ x w, x < p ^ n → w < p ^ n → 0 ≤ z x w
  hle_y : ∀ x w, x < p ^ n → w < p ^ n → z x w ≤ y x
  hy_le : ∀ x, x < p ^ n → y x ≤ D
  hpair : ∀ x w, x < p ^ n → w < p ^ n → y x + y w - D ≤ z x w
  /-- Lifted by `x_v` on every coordinate `(p-1)`-AP `E_{q, w}` (`v` on same fiber `q`). -/
  hlift_pos : ∀ q w v, q < p ^ (n - 1) → w < p → v < p →
    sumRange (fun t => z (q * p + v) (q * p + (w + 1 + t) % p)) (p - 1) ≤ ((p - 2 : Nat) : Int) * y (q * p + v)
  /-- Lifted by `(1 - x_v)` on every coordinate `(p-1)`-AP `E_{q, w}` (`v` on same fiber `q`). -/
  hlift_neg : ∀ q w v, q < p ^ (n - 1) → w < p → v < p →
    sumRange (fun t => y (q * p + (w + 1 + t) % p) - z (q * p + v) (q * p + (w + 1 + t) % p)) (p - 1) ≤
    ((p - 2 : Nat) : Int) * (D - y (q * p + v))

private theorem sumRange_omit_mod (p w : Nat) (hw : w < p) (f : Nat → Int) :
    sumRange (fun t => f ((w + 1 + t) % p)) (p - 1) + f w = sumRange f p := by
  have hp : 0 < p := by omega
  -- Reindex `t ↦ (w + 1 + t) % p` over `[0, p)` (whose last element `t = p - 1` hits `w`!)
  have hsh : sumRange (fun t => f ((w + 1 + t) % p)) p = sumRange f p := by
    refine sumRange_eq_of_bij (fun t => f ((w + 1 + t) % p)) f
      (fun t => (w + 1 + t) % p) (fun r => (r + (p - (w + 1) % p)) % p)
      (fun _ _ => Nat.mod_lt _ hp)
      (fun _ _ => Nat.mod_lt _ hp)
      (fun t ht => by
        have h1 : ((w + 1 + t) % p + (p - (w + 1) % p)) % p = t % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h2 : (w + 1 + t + (p - (w + 1) % p)) = t + ((w + 1) + (p - (w + 1) % p)) := by omega
          rw [h2, Nat.add_mod]
          have h3 : ((w + 1) + (p - (w + 1) % p)) % p = 0 := by
            have hmlt : (w + 1) % p < p := Nat.mod_lt _ hp
            rw [Nat.add_mod]
            by_cases hz : (w + 1) % p = 0
            · rw [hz, Nat.sub_zero, Nat.zero_add, Nat.mod_self, Nat.zero_mod]
            · rw [Nat.mod_eq_of_lt (by omega : p - (w + 1) % p < p)]
              have : (w + 1) % p + (p - (w + 1) % p) = p := by omega
              rw [this, Nat.mod_self]
          rw [h3, Nat.add_zero, Nat.mod_mod]
        rw [h1, Nat.mod_eq_of_lt ht])
      (fun r hr => by
        have h1 : (w + 1 + (r + (p - (w + 1) % p)) % p) % p = r % p := by
          rw [Nat.add_mod (w + 1), Nat.mod_mod, ← Nat.add_mod]
          have h2 : w + 1 + (r + (p - (w + 1) % p)) = r + ((w + 1) + (p - (w + 1) % p)) := by omega
          rw [h2, Nat.add_mod]
          have h3 : ((w + 1) + (p - (w + 1) % p)) % p = 0 := by
            have hmlt : (w + 1) % p < p := Nat.mod_lt _ hp
            rw [Nat.add_mod]
            by_cases hz : (w + 1) % p = 0
            · rw [hz, Nat.sub_zero, Nat.zero_add, Nat.mod_self, Nat.zero_mod]
            · rw [Nat.mod_eq_of_lt (by omega : p - (w + 1) % p < p)]
              have : (w + 1) % p + (p - (w + 1) % p) = p := by omega
              rw [this, Nat.mod_self]
          rw [h3, Nat.add_zero, Nat.mod_mod]
        rw [h1, Nat.mod_eq_of_lt hr])
      (fun _ _ => rfl)
  rw [← hsh]
  have hp_eq : p = (p - 1) + 1 := by omega
  have hlast : (w + 1 + (p - 1)) % p = w := by
    have : w + 1 + (p - 1) = w + p := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hw]
  calc sumRange (fun t => f ((w + 1 + t) % p)) (p - 1) + f w
      = sumRange (fun t => f ((w + 1 + t) % p)) (p - 1) + f ((w + 1 + (p - 1)) % p) := by rw [hlast]
    _ = sumRange (fun t => f ((w + 1 + t) % p)) ((p - 1) + 1) := rfl
    _ = sumRange (fun t => f ((w + 1 + t) % p)) p := by rw [← hp_eq]

/-- **Universal All-`p`, All-`n` Analytic `SA_R2` Dual Theorem on `(ℤ/pℤ)ⁿ` (`sa_r2_fpn_strict_improvement`):**
    For EVERY integer `p ≥ 3`, EVERY `n ≥ 1`, and EVERY `SA_R2`-feasible `(y, z)` for
    `(p - 1)`-AP-free sets on `(ℤ/pℤ)ⁿ`:
      1. `(p² - 3p + 3) * ∑ y(x) ≤ (p - 2)² * pⁿ * D`, AND
      2. Strict gap over Round-1 `LP₁ = (p - 2)/(p - 1) * pⁿ`:
         `(p - 2)² * (p - 1) < (p - 2) * (p² - 3p + 3)`. -/
theorem sa_r2_fpn_strict_improvement {p n : Nat} {D : Int} {y : Nat → Int} {z : Nat → Nat → Int}
    (h : IsSAR2_Fpn p n D y z) :
    ((p : Int) ^ 2 - 3 * (p : Int) + 3) * sumRange y (p ^ n) ≤
      (((p : Int) - 2) ^ 2) * ((p ^ n : Nat) : Int) * D ∧
    (((p : Int) - 2) ^ 2) * ((p : Int) - 1) < ((p : Int) - 2) * ((p : Int) ^ 2 - 3 * (p : Int) + 3) := by
  have hp3 := h.hp
  have hn1 := h.hn
  have hpn : p ^ n = p ^ (n - 1) * p := by
    calc p ^ n = p ^ ((n - 1) + 1) := by congr 1; omega
      _ = p ^ (n - 1) * p := Nat.pow_succ p (n - 1)
  have hsplit_int : ∀ (G : Nat → Int) (a b : Nat),
      sumRange G (a * b) = sumRange (fun q => sumRange (fun r => G (q * b + r)) b) a := by
    intro G a b; induction a with
    | zero => simp [sumRange]
    | succ k ih =>
        rw [Nat.succ_mul]
        have hadd : ∀ m r, sumRange G (m + r) = sumRange G m + sumRange (fun i => G (m + i)) r := by
          intro m r; induction r with
          | zero => simp [sumRange]
          | succ s ihs => change sumRange G ((m + s) + 1) = _; simp only [sumRange, ihs]; omega
        rw [hadd, ih]; rfl
  -- Prove the exact fiber bound `(p² - 3p + 3) * S_q ≤ p * (p - 2)² * D` on EVERY fiber `q < p^(n-1)`!
  have hfiber : ∀ q, q < p ^ (n - 1) →
      ((p : Int) ^ 2 - 3 * (p : Int) + 3) * sumRange (fun r => y (q * p + r)) p ≤
      (p : Int) * (((p : Int) - 2) ^ 2) * D := by
    intro q hq
    let S := sumRange (fun r => y (q * p + r)) p
    let P := sumRange (fun v => sumRange (fun u => if u = v then 0 else z (q * p + v) (q * p + u)) p) p
    have hqp_lt : ∀ r, r < p → q * p + r < p ^ n := by
      intro r hr; rw [hpn]
      have hm : (q + 1) * p ≤ p ^ (n - 1) * p := Nat.mul_le_mul_right p hq
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    -- Step 1: Lifted-by-`x_v` over all `w ≠ v` gives `(p - 2) * P ≤ (p - 1) * (p - 3) * S`!
    have hP_ub : ((p : Int) - 2) * P ≤ ((p : Int) - 1) * ((p : Int) - 3) * S := by
      have hrow_v : ∀ v, v < p →
          ((p : Int) - 2) * sumRange (fun u => if u = v then 0 else z (q * p + v) (q * p + u)) p ≤
          ((p : Int) - 1) * ((p : Int) - 3) * y (q * p + v) := by
        intro v hv
        let Zv := sumRange (fun u => if u = v then 0 else z (q * p + v) (q * p + u)) p
        have hdiag_v : z (q * p + v) (q * p + v) = y (q * p + v) := h.hdiag _ (hqp_lt v hv)
        -- For every `w ≠ v`, `Zv - z(v, w) ≤ (p - 3) * y(v)` (since `v ∈ E_{q, w}` gives `y(v) + (Zv - z(v, w)) ≤ (p-2) y(v)`!)
        have hstep_w : ∀ w, w < p →
            (if w = v then 0 else Zv - z (q * p + v) (q * p + w)) ≤
            (if w = v then 0 else ((p : Int) - 3) * y (q * p + v)) := by
          intro w hw
          by_cases hwv : w = v
          · simp [hwv]
          · simp only [hwv, ↓reduceIte]
            have hlp := h.hlift_pos q w v hq hw hv
            have hom := sumRange_omit_mod p w hw (fun u => z (q * p + v) (q * p + u))
            have hZfull : sumRange (fun u => z (q * p + v) (q * p + u)) p = Zv + y (q * p + v) := by
              have hc : sumRange (fun u => z (q * p + v) (q * p + u)) p =
                  sumRange (fun u => (if u = v then 0 else z (q * p + v) (q * p + u)) +
                    (if u = v then y (q * p + v) else 0)) p :=
                sumRange_congr (fun u _ => by by_cases huv : u = v <;> simp [huv, hdiag_v])
              rw [hc, sumRange_add, sumRange_delta p v _ hv]
            have hp2 : ((p - 2 : Nat) : Int) = (p : Int) - 2 := by omega
            rw [hp2] at hlp
            have hsub : ((p : Int) - 2) * y (q * p + v) - y (q * p + v) = ((p : Int) - 3) * y (q * p + v) := by
              rw [Int.sub_mul, Int.sub_mul]; omega
            omega
        have hsum_w := sumRange_le hstep_w
        have hL_eq : sumRange (fun w => if w = v then 0 else Zv - z (q * p + v) (q * p + w)) p =
            ((p : Int) - 2) * Zv := by
          have hc : sumRange (fun w => if w = v then 0 else Zv - z (q * p + v) (q * p + w)) p =
              sumRange (fun w => (if w = v then 0 else Zv) - (if w = v then 0 else z (q * p + v) (q * p + w))) p :=
            sumRange_congr (fun w _ => by by_cases hwv : w = v <;> simp [hwv])
          rw [hc, sumRange_sub]
          have h1 : sumRange (fun w => if w = v then 0 else Zv) p = ((p : Int) - 1) * Zv := by
            have hadd : sumRange (fun w => if w = v then 0 else Zv) p +
                sumRange (fun w => if w = v then Zv else 0) p = (p : Int) * Zv := by
              rw [← sumRange_add]
              have hcc : sumRange (fun w => (if w = v then 0 else Zv) + (if w = v then Zv else 0)) p =
                  sumRange (fun _ => Zv) p :=
                sumRange_congr (fun w _ => by by_cases hwv : w = v <;> simp [hwv])
              rw [hcc, sumRange_const]
            rw [sumRange_delta p v Zv hv] at hadd
            rw [Int.sub_mul, Int.one_mul]; omega
          rw [h1, Int.sub_mul, Int.sub_mul, Int.one_mul]; omega
        have hR_eq : sumRange (fun w => if w = v then 0 else ((p : Int) - 3) * y (q * p + v)) p =
            ((p : Int) - 1) * ((p : Int) - 3) * y (q * p + v) := by
          have hadd : sumRange (fun w => if w = v then 0 else ((p : Int) - 3) * y (q * p + v)) p +
              sumRange (fun w => if w = v then ((p : Int) - 3) * y (q * p + v) else 0) p =
              (p : Int) * (((p : Int) - 3) * y (q * p + v)) := by
            rw [← sumRange_add]
            have hcc : sumRange (fun w => (if w = v then 0 else ((p : Int) - 3) * y (q * p + v)) +
                (if w = v then ((p : Int) - 3) * y (q * p + v) else 0)) p =
                sumRange (fun _ => ((p : Int) - 3) * y (q * p + v)) p :=
              sumRange_congr (fun w _ => by by_cases hwv : w = v <;> simp [hwv])
            rw [hcc, sumRange_const]
          rw [sumRange_delta p v _ hv] at hadd
          have h1 : ((p : Int) - 1) * (((p : Int) - 3) * y (q * p + v)) =
              (p : Int) * (((p : Int) - 3) * y (q * p + v)) - (((p : Int) - 3) * y (q * p + v)) := by
            rw [Int.sub_mul, Int.one_mul]
          have he : ((p : Int) - 1) * (((p : Int) - 3) * y (q * p + v)) =
              ((p : Int) - 1) * ((p : Int) - 3) * y (q * p + v) := by ac_rfl
          omega
        rwa [hL_eq, hR_eq] at hsum_w
      have htot := sumRange_le hrow_v
      rwa [sumRange_mul_left, sumRange_mul_left] at htot
    -- Step 2: Lifted-by-`(1 - x_v)` on `E_{q, v}` gives `(2p - 3) * S - P ≤ p * (p - 2) * D`!
    have hP_lb : (2 * (p : Int) - 3) * S - P ≤ (p : Int) * ((p : Int) - 2) * D := by
      have hrow_v : ∀ v, v < p →
          S + ((p : Int) - 3) * y (q * p + v) -
            sumRange (fun u => if u = v then 0 else z (q * p + v) (q * p + u)) p ≤
          ((p : Int) - 2) * D := by
        intro v hv
        have hln := h.hlift_neg q v v hq hv hv
        rw [sumRange_sub] at hln
        have hom_y := sumRange_omit_mod p v hv (fun u => y (q * p + u))
        have hom_z := sumRange_omit_mod p v hv (fun u => z (q * p + v) (q * p + u))
        have hdiag_v : z (q * p + v) (q * p + v) = y (q * p + v) := h.hdiag _ (hqp_lt v hv)
        have hZfull : sumRange (fun u => z (q * p + v) (q * p + u)) p =
            sumRange (fun u => if u = v then 0 else z (q * p + v) (q * p + u)) p + y (q * p + v) := by
          have hc : sumRange (fun u => z (q * p + v) (q * p + u)) p =
              sumRange (fun u => (if u = v then 0 else z (q * p + v) (q * p + u)) +
                (if u = v then y (q * p + v) else 0)) p :=
            sumRange_congr (fun u _ => by by_cases huv : u = v <;> simp [huv, hdiag_v])
          rw [hc, sumRange_add, sumRange_delta p v _ hv]
        have hp2 : ((p - 2 : Nat) : Int) = (p : Int) - 2 := by omega
        rw [hp2, Int.mul_sub] at hln
        have h3 : ((p : Int) - 2) * y (q * p + v) - y (q * p + v) = ((p : Int) - 3) * y (q * p + v) := by
          rw [Int.sub_mul, Int.sub_mul]; omega
        omega
      have htot := sumRange_le hrow_v
      rw [sumRange_sub, sumRange_add, sumRange_const, sumRange_const, sumRange_mul_left] at htot
      have h2p : (p : Int) * S + ((p : Int) - 3) * S = (2 * (p : Int) - 3) * S := by
        rw [← Int.add_mul]; congr 1; omega
      have hR : (p : Int) * (((p : Int) - 2) * D) = (p : Int) * ((p : Int) - 2) * D := by ac_rfl
      rw [h2p, hR] at htot; exact htot
    -- Step 3: Multiply `hP_lb` by `(p - 2)` and add `hP_ub`, cancelling `(p - 2) * P`!
    have hmul2 := Int.mul_le_mul_of_nonneg_left hP_lb (by omega : (0 : Int) ≤ (p : Int) - 2)
    rw [Int.mul_sub] at hmul2
    have hcomb := Int.add_le_add hmul2 hP_ub
    have hcoeff : ((p : Int) - 2) * ((2 * (p : Int) - 3) * S) - ((p : Int) - 1) * ((p : Int) - 3) * S =
        ((p : Int) ^ 2 - 3 * (p : Int) + 3) * S := by
      have e1 : ((p : Int) - 2) * ((2 * (p : Int) - 3) * S) = (((p : Int) - 2) * (2 * (p : Int) - 3)) * S := by ac_rfl
      rw [e1, ← Int.sub_mul]; congr 1
      rw [int_pow_two_sc, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have p2 : (p : Int) * (2 * (p : Int)) = 2 * ((p : Int) * (p : Int)) := by ac_rfl
      have p3 : (p : Int) * 3 = 3 * (p : Int) := Int.mul_comm _ _
      have p1 : (1 : Int) * (p : Int) = (p : Int) := Int.one_mul _
      have p4 : 2 * (2 * (p : Int)) = 4 * (p : Int) := by omega
      rw [p2, p3, p1, p4]; omega
    have hR2 : ((p : Int) - 2) * ((p : Int) * ((p : Int) - 2) * D) = (p : Int) * (((p : Int) - 2) ^ 2) * D := by
      rw [int_pow_two_sc]; ac_rfl
    rw [hR2] at hcomb
    change ((p : Int) ^ 2 - 3 * (p : Int) + 3) * S ≤ (p : Int) * (((p : Int) - 2) ^ 2) * D
    omega
  constructor
  · -- Sum `hfiber` over all `q < p^(n - 1)`!
    have hsum := sumRange_le hfiber
    rw [sumRange_mul_left, sumRange_const] at hsum
    have hL : sumRange (fun q => sumRange (fun r => y (q * p + r)) p) (p ^ (n - 1)) = sumRange y (p ^ n) := by
      rw [hpn, hsplit_int]
    have hR : ((p ^ (n - 1) : Nat) : Int) * ((p : Int) * (((p : Int) - 2) ^ 2) * D) =
        (((p : Int) - 2) ^ 2) * ((p ^ n : Nat) : Int) * D := by
      rw [hpn, Int.natCast_mul]; ac_rfl
    rwa [hL, hR] at hsum
  · -- Strict improvement over Round-1 `LP₁ = (p - 2)/(p - 1) * p^n`:
    -- `(p - 2) * (p² - 3p + 3) - (p - 2)² * (p - 1) = (p - 2) * 1 = p - 2 > 0`!
    have hgap : ((p : Int) - 2) * ((p : Int) ^ 2 - 3 * (p : Int) + 3) - (((p : Int) - 2) ^ 2) * ((p : Int) - 1) =
        (p : Int) - 2 := by
      rw [int_pow_two_sc, int_pow_two_sc]
      have hfac : ((p : Int) - 2) * ((p : Int) - 2) * ((p : Int) - 1) =
          ((p : Int) - 2) * (((p : Int) - 2) * ((p : Int) - 1)) := by ac_rfl
      rw [hfac, ← Int.mul_sub]
      have h1 : (p : Int) * (p : Int) - 3 * (p : Int) + 3 - ((p : Int) - 2) * ((p : Int) - 1) = 1 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one]; omega
      rw [h1, Int.mul_one]
    omega

/-- **Corollary at `p = 5` (`sa_r2_f5n_beats_three_quarters`):**
    For EVERY `n ≥ 1`, every `SA_R2`-feasible 4-AP solution on `𝔽₅ⁿ` satisfies
    `13 * ∑ y(x) ≤ 9 * 5ⁿ * D` (density `9/13 < 3/4 = LP₁` for ALL `n ≥ 1`!). -/
theorem sa_r2_f5n_beats_three_quarters {n : Nat} {D : Int} {y : Nat → Int} {z : Nat → Nat → Int}
    (h : IsSAR2_Fpn 5 n D y z) :
    13 * sumRange y (5 ^ n) ≤ 9 * ((5 ^ n : Nat) : Int) * D := by
  have hm := (sa_r2_fpn_strict_improvement h).1
  simpa using hm

/-! ### Part B.2: Exact Integer `SA_R2` Duals for 4-APs on `[0, N)` (`[7]`, `[11]`, `[12]`, `[13]` & All-`N`) -/

/-- Exact integer-scaled Sherali–Adams Round-2 (`SA_R2`) feasibility for 4-AP-free sets on `[0, N)`. -/
structure IsSAR2_4AP (N : Nat) (D : Int) (y : Nat → Int) (z : Nat → Nat → Int) : Prop where
  hD : 0 < D
  hdiag : ∀ x, x < N → z x x = y x
  hsym : ∀ x w, x < N → w < N → z x w = z w x
  hnonneg : ∀ x w, x < N → w < N → 0 ≤ z x w
  hle_y : ∀ x w, x < N → w < N → z x w ≤ y x
  hy_le : ∀ x, x < N → y x ≤ D
  hpair : ∀ x w, x < N → w < N → y x + y w - D ≤ z x w
  /-- Lifted by `x_v` on every 4-AP `(a, a+d, a+2d, a+3d)` in `[0, N)` (`d ≥ 1`). -/
  hlift_pos : ∀ a d v, 1 ≤ d → a + 3 * d < N → v < N →
    z v a + z v (a + d) + z v (a + 2 * d) + z v (a + 3 * d) ≤ 3 * y v
  /-- Lifted by `(1 - x_v)` on every 4-AP `(a, a+d, a+2d, a+3d)` in `[0, N)` (`d ≥ 1`). -/
  hlift_neg : ∀ a d v, 1 ≤ d → a + 3 * d < N → v < N →
    (y a - z v a) + (y (a + d) - z v (a + d)) + (y (a + 2 * d) - z v (a + 2 * d)) +
      (y (a + 3 * d) - z v (a + 3 * d)) ≤ 3 * (D - y v)

private theorem sar2_4ap_shift {N s M : Nat} {D : Int} {y : Nat → Int} {z : Nat → Nat → Int}
    (h : IsSAR2_4AP N D y z) (hs : s + M ≤ N) :
    IsSAR2_4AP M D (fun i => y (s + i)) (fun i j => z (s + i) (s + j)) :=
  { hD := h.hD
    hdiag := fun x hx => h.hdiag (s + x) (by omega)
    hsym := fun x w hx hw => h.hsym (s + x) (s + w) (by omega) (by omega)
    hnonneg := fun x w hx hw => h.hnonneg (s + x) (s + w) (by omega) (by omega)
    hle_y := fun x w hx hw => h.hle_y (s + x) (s + w) (by omega) (by omega)
    hy_le := fun x hx => h.hy_le (s + x) (by omega)
    hpair := fun x w hx hw => h.hpair (s + x) (s + w) (by omega) (by omega)
    hlift_pos := fun a d v hd ha hv => by
      have hp := h.hlift_pos (s + a) d (s + v) hd (by omega) (by omega)
      simpa only [Nat.add_assoc] using hp
    hlift_neg := fun a d v hd ha hv => by
      have hn := h.hlift_neg (s + a) d (s + v) hd (by omega) (by omega)
      simpa only [Nat.add_assoc] using hn }

private theorem lift_pos_at {N : Nat} {D : Int} {y : Nat → Int} {z : Nat → Nat → Int}
    (h : IsSAR2_4AP N D y z) (a b c d v step : Nat)
    (hstep : 1 ≤ step) (hd : a + 3 * step < N) (hv : v < N)
    (hb : a + step = b) (hc : a + 2 * step = c) (hd' : a + 3 * step = d) :
    z v a + z v b + z v c + z v d ≤ 3 * y v := by
  subst hb; subst hc; subst hd'; exact h.hlift_pos a step v hstep hd hv

private theorem lift_neg_at {N : Nat} {D : Int} {y : Nat → Int} {z : Nat → Nat → Int}
    (h : IsSAR2_4AP N D y z) (a b c d v step : Nat)
    (hstep : 1 ≤ step) (hd : a + 3 * step < N) (hv : v < N)
    (hb : a + step = b) (hc : a + 2 * step = c) (hd' : a + 3 * step = d) :
    (y a - z v a) + (y b - z v b) + (y c - z v c) + (y d - z v d) ≤ 3 * (D - y v) := by
  subst hb; subst hc; subst hd'; exact h.hlift_neg a step v hstep hd hv

/-- **Exact 5-Constraint Unit-Weight `SA_R2` Dual on `[7]` (`sa_r2_4ap_7_le_5`):**
    `∑_{x < 7} y(x) ≤ 5 * D` (density `5/7 < 3/4 = LP₁`!). -/
theorem sa_r2_4ap_7_le_5 {D : Int} {y : Nat → Int} {z : Nat → Nat → Int}
    (h : IsSAR2_4AP 7 D y z) : sumRange y 7 ≤ 5 * D := by
  have p1 := h.hpair 1 3 (by decide) (by decide)
  have p2 := h.hpair 3 5 (by decide) (by decide)
  have lp1 := lift_pos_at h 0 1 2 3 3 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have ln1 := lift_neg_at h 0 2 4 6 3 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have lp2 := lift_pos_at h 3 4 5 6 3 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have hd3 := h.hdiag 3 (by decide)
  have hs13 := h.hsym 1 3 (by decide) (by decide)
  simp only [sumRange]
  omega

/-- **Exact Integer `SA_R2` Dual on `[11]` (`sa_r2_4ap_11_le_8`):**
    `∑_{x < 11} y(x) ≤ 8 * D` (strictly below `LP₁([11]) = 33/4 = 8.25`!). -/
theorem sa_r2_4ap_11_le_8 {D : Int} {y : Nat → Int} {z : Nat → Nat → Int}
    (h : IsSAR2_4AP 11 D y z) : sumRange y 11 ≤ 8 * D := by
  have h1  := h.hpair 0 1 (by decide) (by decide)
  have h2  := h.hle_y 4 0 (by decide) (by decide)
  have h3  := h.hpair 1 3 (by decide) (by decide)
  have h4  := h.hpair 3 5 (by decide) (by decide)
  have h5  := h.hpair 4 10 (by decide) (by decide)
  have h6  := h.hpair 6 8 (by decide) (by decide)
  have h7  := h.hpair 7 9 (by decide) (by decide)
  have h8  := h.hle_y 8 9 (by decide) (by decide)
  have h9  := h.hpair 8 10 (by decide) (by decide)
  have c1  := lift_pos_at h 0 1 2 3 1 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c2  := lift_pos_at h 0 1 2 3 3 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c3  := lift_neg_at h 0 1 2 3 4 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c4  := lift_pos_at h 0 1 2 3 5 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c5  := lift_neg_at h 0 1 2 3 7 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c6  := lift_neg_at h 0 2 4 6 3 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have c7  := lift_neg_at h 0 2 4 6 5 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have c8  := lift_pos_at h 0 2 4 6 7 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have c9  := lift_pos_at h 1 4 7 10 4 3 (by decide) (by decide) (by decide) rfl rfl rfl
  have c10 := lift_pos_at h 1 4 7 10 7 3 (by decide) (by decide) (by decide) rfl rfl rfl
  have c11 := lift_neg_at h 2 3 4 5 1 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c12 := lift_pos_at h 2 3 4 5 4 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c13 := lift_pos_at h 3 4 5 6 3 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c14 := lift_pos_at h 3 5 7 9 7 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have c15 := lift_neg_at h 4 5 6 7 5 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c16 := lift_neg_at h 4 6 8 10 7 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have c17 := lift_pos_at h 5 6 7 8 6 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c18 := lift_pos_at h 6 7 8 9 7 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c19 := lift_pos_at h 7 8 9 10 7 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c20 := lift_neg_at h 7 8 9 10 9 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c21 := lift_pos_at h 7 8 9 10 10 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have d1 := h.hdiag 1 (by decide); have d3 := h.hdiag 3 (by decide); have d4 := h.hdiag 4 (by decide)
  have d5 := h.hdiag 5 (by decide); have d6 := h.hdiag 6 (by decide); have d7 := h.hdiag 7 (by decide)
  have d9 := h.hdiag 9 (by decide); have d10 := h.hdiag 10 (by decide)
  have s01 := h.hsym 0 1 (by decide) (by decide); have s03 := h.hsym 0 3 (by decide) (by decide)
  have s04 := h.hsym 0 4 (by decide) (by decide); have s05 := h.hsym 0 5 (by decide) (by decide)
  have s07 := h.hsym 0 7 (by decide) (by decide); have s12 := h.hsym 1 2 (by decide) (by decide)
  have s13 := h.hsym 1 3 (by decide) (by decide); have s14 := h.hsym 1 4 (by decide) (by decide)
  have s15 := h.hsym 1 5 (by decide) (by decide); have s17 := h.hsym 1 7 (by decide) (by decide)
  have s23 := h.hsym 2 3 (by decide) (by decide); have s24 := h.hsym 2 4 (by decide) (by decide)
  have s25 := h.hsym 2 5 (by decide) (by decide); have s27 := h.hsym 2 7 (by decide) (by decide)
  have s34 := h.hsym 3 4 (by decide) (by decide); have s35 := h.hsym 3 5 (by decide) (by decide)
  have s36 := h.hsym 3 6 (by decide) (by decide); have s37 := h.hsym 3 7 (by decide) (by decide)
  have s45 := h.hsym 4 5 (by decide) (by decide); have s46 := h.hsym 4 6 (by decide) (by decide)
  have s47 := h.hsym 4 7 (by decide) (by decide); have s410 := h.hsym 4 10 (by decide) (by decide)
  have s56 := h.hsym 5 6 (by decide) (by decide); have s57 := h.hsym 5 7 (by decide) (by decide)
  have s67 := h.hsym 6 7 (by decide) (by decide); have s68 := h.hsym 6 8 (by decide) (by decide)
  have s78 := h.hsym 7 8 (by decide) (by decide); have s79 := h.hsym 7 9 (by decide) (by decide)
  have s710 := h.hsym 7 10 (by decide) (by decide); have s89 := h.hsym 8 9 (by decide) (by decide)
  have s810 := h.hsym 8 10 (by decide) (by decide); have s910 := h.hsym 9 10 (by decide) (by decide)
  simp only [sumRange]
  have hcomb :
      1 * (y 0 + y 1 - D - z 0 1) + 2 * (z 4 0 - y 4) + 3 * (y 1 + y 3 - D - z 1 3) +
      4 * (y 3 + y 5 - D - z 3 5) + 3 * (y 4 + y 10 - D - z 4 10) + 2 * (y 6 + y 8 - D - z 6 8) +
      5 * (y 7 + y 9 - D - z 7 9) + 1 * (z 8 9 - y 8) + 1 * (y 8 + y 10 - D - z 8 10) +
      1 * (z 1 0 + z 1 1 + z 1 2 + z 1 3 - 3 * y 1) +
      3 * (z 3 0 + z 3 1 + z 3 2 + z 3 3 - 3 * y 3) +
      2 * ((y 0 - z 4 0) + (y 1 - z 4 1) + (y 2 - z 4 2) + (y 3 - z 4 3) - 3 * (D - y 4)) +
      1 * (z 5 0 + z 5 1 + z 5 2 + z 5 3 - 3 * y 5) +
      1 * ((y 0 - z 7 0) + (y 1 - z 7 1) + (y 2 - z 7 2) + (y 3 - z 7 3) - 3 * (D - y 7)) +
      3 * ((y 0 - z 3 0) + (y 2 - z 3 2) + (y 4 - z 3 4) + (y 6 - z 3 6) - 3 * (D - y 3)) +
      1 * ((y 0 - z 5 0) + (y 2 - z 5 2) + (y 4 - z 5 4) + (y 6 - z 5 6) - 3 * (D - y 5)) +
      1 * (z 7 0 + z 7 2 + z 7 4 + z 7 6 - 3 * y 7) +
      3 * (z 4 1 + z 4 4 + z 4 7 + z 4 10 - 3 * y 4) +
      1 * (z 7 1 + z 7 4 + z 7 7 + z 7 10 - 3 * y 7) +
      1 * ((y 2 - z 1 2) + (y 3 - z 1 3) + (y 4 - z 1 4) + (y 5 - z 1 5) - 3 * (D - y 1)) +
      2 * (z 4 2 + z 4 3 + z 4 4 + z 4 5 - 3 * y 4) +
      3 * (z 3 3 + z 3 4 + z 3 5 + z 3 6 - 3 * y 3) +
      1 * (z 7 3 + z 7 5 + z 7 7 + z 7 9 - 3 * y 7) +
      1 * ((y 4 - z 5 4) + (y 5 - z 5 5) + (y 6 - z 5 6) + (y 7 - z 5 7) - 3 * (D - y 5)) +
      5 * ((y 4 - z 7 4) + (y 6 - z 7 6) + (y 8 - z 7 8) + (y 10 - z 7 10) - 3 * (D - y 7)) +
      2 * (z 6 5 + z 6 6 + z 6 7 + z 6 8 - 3 * y 6) +
      2 * (z 7 6 + z 7 7 + z 7 8 + z 7 9 - 3 * y 7) +
      3 * (z 7 7 + z 7 8 + z 7 9 + z 7 10 - 3 * y 7) +
      1 * ((y 7 - z 9 7) + (y 8 - z 9 8) + (y 9 - z 9 9) + (y 10 - z 9 10) - 3 * (D - y 9)) +
      1 * (z 10 7 + z 10 8 + z 10 9 + z 10 10 - 3 * y 10) ≤ 0 := by omega
  omega

/-- **Exact Integer `SA_R2` Dual on `[12]` (`sa_r2_4ap_12_le_60_7`):**
    `7 * ∑_{x < 12} y(x) ≤ 60 * D` (strictly below `LP₁([12]) = 9 = 63/7`!). -/
theorem sa_r2_4ap_12_le_60_7 {D : Int} {y : Nat → Int} {z : Nat → Nat → Int}
    (h : IsSAR2_4AP 12 D y z) : 7 * sumRange y 12 ≤ 60 * D := by
  have p1  := h.hpair 0 2 (by decide) (by decide)
  have p2  := h.hpair 0 6 (by decide) (by decide)
  have p3  := h.hpair 1 3 (by decide) (by decide)
  have p4  := h.hpair 1 7 (by decide) (by decide)
  have p5  := h.hpair 4 6 (by decide) (by decide)
  have p6  := h.hpair 4 10 (by decide) (by decide)
  have p7  := h.hpair 5 11 (by decide) (by decide)
  have p8  := h.hpair 6 8 (by decide) (by decide)
  have p9  := h.hpair 7 9 (by decide) (by decide)
  have p10 := h.hpair 8 10 (by decide) (by decide)
  have p11 := h.hpair 9 11 (by decide) (by decide)
  have c1  := lift_pos_at h 0 1 2 3 2 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c2  := lift_pos_at h 0 1 2 3 3 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c3  := lift_pos_at h 0 2 4 6 2 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have c4  := lift_neg_at h 0 2 4 6 3 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have c5  := lift_pos_at h 0 2 4 6 6 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have c6  := lift_pos_at h 0 3 6 9 6 3 (by decide) (by decide) (by decide) rfl rfl rfl
  have c7  := lift_pos_at h 1 2 3 4 3 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c8  := lift_pos_at h 1 3 5 7 1 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have c9  := lift_pos_at h 1 3 5 7 7 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have c10 := lift_pos_at h 1 4 7 10 4 3 (by decide) (by decide) (by decide) rfl rfl rfl
  have c11 := lift_pos_at h 1 4 7 10 7 3 (by decide) (by decide) (by decide) rfl rfl rfl
  have c12 := lift_neg_at h 2 3 4 5 1 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c13 := lift_pos_at h 2 3 4 5 4 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c14 := lift_pos_at h 2 5 8 11 5 3 (by decide) (by decide) (by decide) rfl rfl rfl
  have c15 := lift_neg_at h 3 4 5 6 2 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c16 := lift_neg_at h 3 4 5 6 7 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c17 := lift_pos_at h 4 6 8 10 4 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have c18 := lift_pos_at h 4 6 8 10 6 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have c19 := lift_neg_at h 5 6 7 8 4 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c20 := lift_neg_at h 5 6 7 8 9 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c21 := lift_neg_at h 5 7 9 11 8 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have c22 := lift_pos_at h 5 7 9 11 9 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have c23 := lift_pos_at h 6 7 8 9 7 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c24 := lift_neg_at h 6 7 8 9 10 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c25 := lift_pos_at h 7 8 9 10 8 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c26 := lift_pos_at h 8 9 10 11 8 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c27 := lift_pos_at h 8 9 10 11 9 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have d1 := h.hdiag 1 (by decide); have d2 := h.hdiag 2 (by decide); have d3 := h.hdiag 3 (by decide)
  have d4 := h.hdiag 4 (by decide); have d5 := h.hdiag 5 (by decide); have d6 := h.hdiag 6 (by decide)
  have d7 := h.hdiag 7 (by decide); have d8 := h.hdiag 8 (by decide); have d9 := h.hdiag 9 (by decide)
  have s02 := h.hsym 0 2 (by decide) (by decide); have s03 := h.hsym 0 3 (by decide) (by decide)
  have s06 := h.hsym 0 6 (by decide) (by decide); have s12 := h.hsym 1 2 (by decide) (by decide)
  have s13 := h.hsym 1 3 (by decide) (by decide); have s14 := h.hsym 1 4 (by decide) (by decide)
  have s15 := h.hsym 1 5 (by decide) (by decide); have s17 := h.hsym 1 7 (by decide) (by decide)
  have s23 := h.hsym 2 3 (by decide) (by decide); have s24 := h.hsym 2 4 (by decide) (by decide)
  have s25 := h.hsym 2 5 (by decide) (by decide); have s26 := h.hsym 2 6 (by decide) (by decide)
  have s34 := h.hsym 3 4 (by decide) (by decide); have s35 := h.hsym 3 5 (by decide) (by decide)
  have s36 := h.hsym 3 6 (by decide) (by decide); have s37 := h.hsym 3 7 (by decide) (by decide)
  have s45 := h.hsym 4 5 (by decide) (by decide); have s46 := h.hsym 4 6 (by decide) (by decide)
  have s47 := h.hsym 4 7 (by decide) (by decide); have s48 := h.hsym 4 8 (by decide) (by decide)
  have s410 := h.hsym 4 10 (by decide) (by decide); have s56 := h.hsym 5 6 (by decide) (by decide)
  have s57 := h.hsym 5 7 (by decide) (by decide); have s58 := h.hsym 5 8 (by decide) (by decide)
  have s59 := h.hsym 5 9 (by decide) (by decide); have s511 := h.hsym 5 11 (by decide) (by decide)
  have s67 := h.hsym 6 7 (by decide) (by decide); have s68 := h.hsym 6 8 (by decide) (by decide)
  have s69 := h.hsym 6 9 (by decide) (by decide); have s610 := h.hsym 6 10 (by decide) (by decide)
  have s78 := h.hsym 7 8 (by decide) (by decide); have s79 := h.hsym 7 9 (by decide) (by decide)
  have s710 := h.hsym 7 10 (by decide) (by decide); have s711 := h.hsym 7 11 (by decide) (by decide)
  have s89 := h.hsym 8 9 (by decide) (by decide); have s810 := h.hsym 8 10 (by decide) (by decide)
  have s811 := h.hsym 8 11 (by decide) (by decide); have s910 := h.hsym 9 10 (by decide) (by decide)
  have s911 := h.hsym 9 11 (by decide) (by decide)
  simp only [sumRange]
  have hcomb :
      2 * (y 0 + y 2 - D - z 0 2) + 3 * (y 0 + y 6 - D - z 0 6) + 3 * (y 1 + y 3 - D - z 1 3) +
      3 * (y 1 + y 7 - D - z 1 7) + 2 * (y 4 + y 6 - D - z 4 6) + 2 * (y 4 + y 10 - D - z 4 10) +
      2 * (y 5 + y 11 - D - z 5 11) + 1 * (y 6 + y 8 - D - z 6 8) + 1 * (y 7 + y 9 - D - z 7 9) +
      2 * (y 8 + y 10 - D - z 8 10) + 3 * (y 9 + y 11 - D - z 9 11) +
      1 * (z 2 0 + z 2 1 + z 2 2 + z 2 3 - 3 * y 2) +
      2 * (z 3 0 + z 3 1 + z 3 2 + z 3 3 - 3 * y 3) +
      1 * (z 2 0 + z 2 2 + z 2 4 + z 2 6 - 3 * y 2) +
      2 * ((y 0 - z 3 0) + (y 2 - z 3 2) + (y 4 - z 3 4) + (y 6 - z 3 6) - 3 * (D - y 3)) +
      1 * (z 6 0 + z 6 2 + z 6 4 + z 6 6 - 3 * y 6) +
      2 * (z 6 0 + z 6 3 + z 6 6 + z 6 9 - 3 * y 6) +
      1 * (z 3 1 + z 3 2 + z 3 3 + z 3 4 - 3 * y 3) +
      1 * (z 1 1 + z 1 3 + z 1 5 + z 1 7 - 3 * y 1) +
      1 * (z 7 1 + z 7 3 + z 7 5 + z 7 7 - 3 * y 7) +
      1 * (z 4 1 + z 4 4 + z 4 7 + z 4 10 - 3 * y 4) +
      1 * (z 7 1 + z 7 4 + z 7 7 + z 7 10 - 3 * y 7) +
      1 * ((y 2 - z 1 2) + (y 3 - z 1 3) + (y 4 - z 1 4) + (y 5 - z 1 5) - 3 * (D - y 1)) +
      1 * (z 4 2 + z 4 3 + z 4 4 + z 4 5 - 3 * y 4) +
      2 * (z 5 2 + z 5 5 + z 5 8 + z 5 11 - 3 * y 5) +
      2 * ((y 3 - z 2 3) + (y 4 - z 2 4) + (y 5 - z 2 5) + (y 6 - z 2 6) - 3 * (D - y 2)) +
      1 * ((y 3 - z 7 3) + (y 4 - z 7 4) + (y 5 - z 7 5) + (y 6 - z 7 6) - 3 * (D - y 7)) +
      1 * (z 4 4 + z 4 6 + z 4 8 + z 4 10 - 3 * y 4) +
      1 * (z 6 4 + z 6 6 + z 6 8 + z 6 10 - 3 * y 6) +
      1 * ((y 5 - z 4 5) + (y 6 - z 4 6) + (y 7 - z 4 7) + (y 8 - z 4 8) - 3 * (D - y 4)) +
      2 * ((y 5 - z 9 5) + (y 6 - z 9 6) + (y 7 - z 9 7) + (y 8 - z 9 8) - 3 * (D - y 9)) +
      2 * ((y 5 - z 8 5) + (y 7 - z 8 7) + (y 9 - z 8 9) + (y 11 - z 8 11) - 3 * (D - y 8)) +
      2 * (z 9 5 + z 9 7 + z 9 9 + z 9 11 - 3 * y 9) +
      1 * (z 7 6 + z 7 7 + z 7 8 + z 7 9 - 3 * y 7) +
      1 * ((y 6 - z 10 6) + (y 7 - z 10 7) + (y 8 - z 10 8) + (y 9 - z 10 9) - 3 * (D - y 10)) +
      1 * (z 8 7 + z 8 8 + z 8 9 + z 8 10 - 3 * y 8) +
      2 * (z 8 8 + z 8 9 + z 8 10 + z 8 11 - 3 * y 8) +
      1 * (z 9 8 + z 9 9 + z 9 10 + z 9 11 - 3 * y 9) ≤ 0 := by omega
  omega

/-- **Exact 14-Constraint Unit-Weight `SA_R2` Dual on `[13]` (`sa_r2_4ap_13_le_9`):**
    `∑_{x < 13} y(x) ≤ 9 * D` (density `9/13 < 5/7 < 3/4`!). -/
theorem sa_r2_4ap_13_le_9 {D : Int} {y : Nat → Int} {z : Nat → Nat → Int}
    (h : IsSAR2_4AP 13 D y z) : sumRange y 13 ≤ 9 * D := by
  have c1  := lift_pos_at h 0 1 2 3 0 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c2  := lift_neg_at h 0 2 4 6 8 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have c3  := lift_pos_at h 0 4 8 12 4 4 (by decide) (by decide) (by decide) rfl rfl rfl
  have c4  := lift_pos_at h 0 4 8 12 8 4 (by decide) (by decide) (by decide) rfl rfl rfl
  have c5  := lift_neg_at h 1 2 3 4 0 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c6  := lift_neg_at h 1 3 5 7 4 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have c7  := lift_pos_at h 1 4 7 10 4 3 (by decide) (by decide) (by decide) rfl rfl rfl
  have c8  := lift_pos_at h 2 5 8 11 8 3 (by decide) (by decide) (by decide) rfl rfl rfl
  have c9  := lift_pos_at h 3 4 5 6 4 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c10 := lift_neg_at h 5 7 9 11 8 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have c11 := lift_pos_at h 6 7 8 9 8 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c12 := lift_neg_at h 6 8 10 12 4 2 (by decide) (by decide) (by decide) rfl rfl rfl
  have c13 := lift_neg_at h 8 9 10 11 12 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have c14 := lift_pos_at h 9 10 11 12 12 1 (by decide) (by decide) (by decide) rfl rfl rfl
  have d0 := h.hdiag 0 (by decide); have d4 := h.hdiag 4 (by decide)
  have d8 := h.hdiag 8 (by decide); have d12 := h.hdiag 12 (by decide)
  have s04 := h.hsym 0 4 (by decide) (by decide)
  have s48 := h.hsym 4 8 (by decide) (by decide)
  have s812 := h.hsym 8 12 (by decide) (by decide)
  have s412 := h.hsym 4 12 (by decide) (by decide)
  have s08 := h.hsym 0 8 (by decide) (by decide)
  simp only [sumRange]
  omega

/-- **All-`N` Subadditive 4-AP `SA_R2` Barrier Breaking (`sa_r2_4ap_all_N_subadditive`):**
    For EVERY `N : Nat` and EVERY `SA_R2`-feasible 4-AP solution on `[0, N)`:
      1. `7 * ∑_{x < N} y(x) ≤ (5 * N + 12) * D` (asymptotic density `5/7 < 3/4`), AND
      2. `13 * ∑_{x < N} y(x) ≤ (9 * N + 48) * D` (asymptotic density `9/13 < 5/7 < 3/4`)! -/
theorem sa_r2_4ap_all_N_subadditive {N : Nat} {D : Int} {y : Nat → Int} {z : Nat → Nat → Int}
    (h : IsSAR2_4AP N D y z) :
    7 * sumRange y N ≤ (5 * (N : Int) + 12) * D ∧
    13 * sumRange y N ≤ (9 * (N : Int) + 48) * D := by
  have hD := h.hD
  have hsum_add : ∀ a b, sumRange y (a + b) = sumRange y a + sumRange (fun r => y (a + r)) b := by
    intro a b; induction b with
    | zero => simp [sumRange]
    | succ r ihr => change sumRange y ((a + r) + 1) = _; simp only [sumRange, ihr]; omega
  -- Generic block subadditivity helper: if every `B`-block satisfies `∑ ≤ K * D`,
  -- then `B * ∑_{x < M} y(x) ≤ (K * M + (B - K) * (B - 1)) * D` for all `M ≤ N`!
  have hblock : ∀ (B K : Nat), 0 < B → K ≤ B →
      (∀ s, s + B ≤ N → sumRange (fun r => y (s + r)) B ≤ (K : Int) * D) →
      ∀ M, M ≤ N → (B : Int) * sumRange y M ≤ ((K : Int) * (M : Int) + ((B - K : Nat) : Int) * ((B - 1 : Nat) : Int)) * D := by
    intro B K hB hKB hblk M
    induction M using Nat.strongRecOn with
    | ind M ih =>
        intro hMN
        by_cases hlt : M < B
        · have htriv : sumRange y M ≤ (M : Int) * D := by
            have := sumRange_le (n := M) (f := y) (g := fun _ => D) (fun x hx => h.hy_le x (by omega))
            rwa [sumRange_const] at this
          have h1 := Int.mul_le_mul_of_nonneg_left htriv (by omega : (0 : Int) ≤ (B : Int))
          have hgap : (B : Int) * (M : Int) ≤ (K : Int) * (M : Int) + ((B - K : Nat) : Int) * ((B - 1 : Nat) : Int) := by
            have hBK : ((B - K : Nat) : Int) = (B : Int) - (K : Int) := Int.natCast_sub hKB
            have hB1 : ((B - 1 : Nat) : Int) = (B : Int) - 1 := Int.natCast_sub (by omega)
            rw [hBK, hB1]
            have hMle : (M : Int) ≤ (B : Int) - 1 := by omega
            have hmul := Int.mul_le_mul_of_nonneg_left hMle (by omega : (0 : Int) ≤ (B : Int) - (K : Int))
            rw [Int.sub_mul] at hmul; omega
          have h2 := Int.mul_le_mul_of_nonneg_right hgap (Int.le_of_lt hD)
          have hassoc : (B : Int) * ((M : Int) * D) = ((B : Int) * (M : Int)) * D := by ac_rfl
          rw [hassoc] at h1
          exact Int.le_trans h1 h2
        · have hge : B ≤ M := by omega
          have hM_eq : M = (M - B) + B := by omega
          have hrec := ih (M - B) (by omega) (by omega)
          have hlast := hblk (M - B) (by omega)
          have hsplit : sumRange y M = sumRange y (M - B) + sumRange (fun r => y ((M - B) + r)) B := by
            calc sumRange y M = sumRange y ((M - B) + B) := by rw [← hM_eq]
              _ = sumRange y (M - B) + sumRange (fun r => y ((M - B) + r)) B := hsum_add (M - B) B
          rw [hsplit, Int.mul_add]
          have hlast_mul := Int.mul_le_mul_of_nonneg_left hlast (by omega : (0 : Int) ≤ (B : Int))
          have hsum_le := Int.add_le_add hrec hlast_mul
          have hM_cast : ((M - B : Nat) : Int) = (M : Int) - (B : Int) := Int.natCast_sub hge
          rw [hM_cast] at hsum_le
          have hrhs : ((K : Int) * ((M : Int) - (B : Int)) + ((B - K : Nat) : Int) * ((B - 1 : Nat) : Int)) * D +
              (B : Int) * ((K : Int) * D) =
              ((K : Int) * (M : Int) + ((B - K : Nat) : Int) * ((B - 1 : Nat) : Int)) * D := by
            rw [Int.mul_sub, ← Int.mul_assoc (B : Int) (K : Int) D, ← Int.add_mul]
            congr 1
            have hc : (B : Int) * (K : Int) = (K : Int) * (B : Int) := Int.mul_comm _ _
            omega
          rwa [hrhs] at hsum_le
  constructor
  · have h7 := hblock 7 5 (by decide) (by decide) (fun s hs => sa_r2_4ap_7_le_5 (sar2_4ap_shift h hs)) N (Nat.le_refl N)
    simpa using h7
  · have h13 := hblock 13 9 (by decide) (by decide) (fun s hs => sa_r2_4ap_13_le_9 (sar2_4ap_shift h hs)) N (Nat.le_refl N)
    simpa using h13

end PFRFrontier
