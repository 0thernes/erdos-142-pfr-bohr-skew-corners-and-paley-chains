/-
Copyright (c) 2026 Alexander Stephen Donahue.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PFRFrontier.Core

/-!
# Pillar 2: Zero-Mathlib Bourgain (1999) Regular Bohr Sets, Bohr Convolution Smoothing,
# Physical-Space Kelley–Meka Spectral Positivity & All-Group Croot–Sisask `L^{2p}` on `ℤ/Nℤ`
(`PFRFrontier/RegularBohrAndKelleyMeka.lean`)

Zero-Mathlib, zero-`Real`, zero-`MeasureTheory`, pure-`Nat`/pure-`Int` formalization of:
1. Cyclic group `ℤ/Nℤ` torus metric `distMod`, Bohr sets `BohrSet`, pigeonhole lower bound
   (`bohr_pigeonhole_lower_bound`), and exact `4^d` doubling bound (`bohr_doubling_bound`).
2. Pure-`Nat` discrete 1D Vitali covering (`vitali_covering_bound`) + pure-`Nat` AM-GM
   exponential bound (`pow_two_mul_pow_le_add_pow`) + the full simultaneous all-scale
   **Bourgain (1999) Regular Bohr Set Existence Theorem (`bourgain_regular_bohr_exists`)**.
3. **Regular Bohr Convolution Smoothing (`regular_bohr_convolution_smoothing`)** and
   **3-AP & Shift Density Transfer (`regular_bohr_shift_density_transfer`,
   `regular_bohr_3ap_density_transfer`)** on `ℤ/Nℤ` (striking `B03` Killer C).
4. **Physical-Space Kelley–Meka Spectral Positivity (`kelley_meka_spectral_positivity_zmod`)**
   for ALL moments `k ≥ 1` (both even and odd!) via exact difference-tuple sum-of-squares,
   **Kelley–Meka Sifting (`kelley_meka_sifting_zmod`)**, and
   **All-Group Croot–Sisask (2010) `L^{2p}` Almost-Periodicity on `ℤ/Nℤ` (`croot_sisask_l2p_zmod`)**
   via pure-`Int` mean-zero i.i.d. `2p`-th moment cancellation and `(A + S)^k` tuple pigeonhole.
-/

namespace PFRFrontier

/-! ## 1. Cyclic Group `ℤ/Nℤ` Arithmetic & Torus Metric `distMod` -/

def addMod (N x y : Nat) : Nat := (x + y) % N
def negMod (N x : Nat) : Nat := (N - x % N) % N
def subMod (N x y : Nat) : Nat := (x % N + (N - y % N)) % N
def distMod (N x : Nat) : Nat := min (x % N) (N - x % N)

theorem addMod_lt {N : Nat} (hN : 0 < N) (x y : Nat) : addMod N x y < N :=
  Nat.mod_lt _ hN

theorem negMod_lt {N : Nat} (hN : 0 < N) (x : Nat) : negMod N x < N :=
  Nat.mod_lt _ hN

theorem subMod_lt {N : Nat} (hN : 0 < N) (x y : Nat) : subMod N x y < N :=
  Nat.mod_lt _ hN

theorem addMod_comm (N x y : Nat) : addMod N x y = addMod N y x := by
  simp [addMod, Nat.add_comm]

private theorem add_mod_left_eq (a b N : Nat) : (a % N + b) % N = (a + b) % N := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem add_mod_right_eq (a b N : Nat) : (a + b % N) % N = (a + b) % N := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem addMod_assoc (N x y z : Nat) :
    addMod N (addMod N x y) z = addMod N x (addMod N y z) := by
  unfold addMod
  rw [add_mod_left_eq, add_mod_right_eq, Nat.add_assoc]

theorem addMod_zero_right {N x : Nat} (hx : x < N) : addMod N x 0 = x := by
  unfold addMod; rw [Nat.add_zero, Nat.mod_eq_of_lt hx]

theorem addMod_subMod_cancel {N : Nat} (hN : 0 < N) {x y : Nat} (hx : x < N) :
    addMod N (subMod N x y) y = x := by
  unfold addMod subMod
  have hy : y % N < N := Nat.mod_lt y hN
  rw [Nat.mod_eq_of_lt hx]
  calc ((x + (N - y % N)) % N + y) % N
      = (x + (N - y % N) + y % N) % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod (x + (N - y % N)) y,
              Nat.add_mod (x + (N - y % N)) (y % N), Nat.mod_mod]
    _ = (x + N) % N := by congr 1; omega
    _ = x % N := Nat.add_mod_right x N
    _ = x := Nat.mod_eq_of_lt hx

theorem subMod_addMod_cancel {N : Nat} (hN : 0 < N) {x y : Nat} (hx : x < N) :
    subMod N (addMod N x y) y = x := by
  unfold addMod subMod
  have hy : y % N < N := Nat.mod_lt y hN
  rw [Nat.mod_mod]
  calc ((x + y) % N + (N - y % N)) % N
      = (x + y % N + (N - y % N)) % N := by
          rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod (x + y % N),
              Nat.add_mod x (y % N), Nat.mod_mod, ← Nat.add_mod x y]
    _ = (x + N) % N := by congr 1; omega
    _ = x % N := Nat.add_mod_right x N
    _ = x := Nat.mod_eq_of_lt hx

theorem subMod_self {N : Nat} (hN : 0 < N) (x : Nat) : subMod N x x = 0 := by
  unfold subMod
  have hx : x % N < N := Nat.mod_lt x hN
  have h1 : x % N + (N - x % N) = N := by omega
  rw [h1, Nat.mod_self]

theorem mod_eq_of_add_mod_eq {N a b c : Nat} (hN : 0 < N)
    (h : (a + c) % N = (b + c) % N) : a % N = b % N := by
  have ha := Nat.mod_lt a hN
  have hb := Nat.mod_lt b hN
  have h1 : subMod N ((a + c) % N) c = a % N := by
    have := subMod_addMod_cancel hN ha (y := c)
    unfold addMod at this
    rwa [add_mod_left_eq] at this
  have h2 : subMod N ((b + c) % N) c = b % N := by
    have := subMod_addMod_cancel hN hb (y := c)
    unfold addMod at this
    rwa [add_mod_left_eq] at this
  rw [← h1, ← h2, h]

theorem subMod_addMod_eq {N : Nat} (hN : 0 < N) (x y z : Nat) :
    subMod N (addMod N x z) (addMod N y z) = subMod N x y := by
  have h1 : (subMod N (addMod N x z) (addMod N y z) + (y + z)) % N = (x + z) % N := by
    have hlt := addMod_lt hN x z
    have hcan := addMod_subMod_cancel hN hlt (y := addMod N y z)
    unfold addMod at hcan ⊢
    rw [← add_mod_right_eq _ (y + z) N]; exact hcan
  have h2 : (subMod N x y + (y + z)) % N = (x + z) % N := by
    have hlt := Nat.mod_lt x hN
    have hcan := addMod_subMod_cancel hN hlt (y := y)
    have hsub : subMod N (x % N) y = subMod N x y := by unfold subMod; simp
    rw [hsub] at hcan
    unfold addMod at hcan
    calc (subMod N x y + (y + z)) % N
        = ((subMod N x y + y) + z) % N := by rw [Nat.add_assoc]
      _ = ((subMod N x y + y) % N + z) % N := (add_mod_left_eq _ _ _).symm
      _ = (x % N + z) % N := by rw [hcan]
      _ = (x + z) % N := add_mod_left_eq _ _ _
  have heq := mod_eq_of_add_mod_eq hN (h1.trans h2.symm)
  rwa [Nat.mod_eq_of_lt (subMod_lt hN _ _), Nat.mod_eq_of_lt (subMod_lt hN _ _)] at heq

theorem subMod_subMod_eq {N : Nat} (hN : 0 < N) (x y z : Nat) :
    subMod N (subMod N x y) z = subMod N x (addMod N y z) := by
  have h1 : (subMod N (subMod N x y) z + (y + z)) % N = x % N := by
    have hlt1 := subMod_lt hN x y
    have hc1 := addMod_subMod_cancel hN hlt1 (y := z)
    have hlt2 := Nat.mod_lt x hN
    have hc2 := addMod_subMod_cancel hN hlt2 (y := y)
    have hsub : subMod N (x % N) y = subMod N x y := by unfold subMod; simp
    rw [hsub] at hc2
    unfold addMod at hc1 hc2
    calc (subMod N (subMod N x y) z + (y + z)) % N
        = ((subMod N (subMod N x y) z + z) + y) % N := by congr 1; omega
      _ = ((subMod N (subMod N x y) z + z) % N + y) % N := (add_mod_left_eq _ _ _).symm
      _ = (subMod N x y + y) % N := by rw [hc1]
      _ = x % N := hc2
  have h2 : (subMod N x (addMod N y z) + (y + z)) % N = x % N := by
    have hlt := Nat.mod_lt x hN
    have hc := addMod_subMod_cancel hN hlt (y := addMod N y z)
    have hsub : subMod N (x % N) (addMod N y z) = subMod N x (addMod N y z) := by
      unfold subMod; simp
    rw [hsub] at hc
    unfold addMod at hc ⊢
    rw [← add_mod_right_eq _ (y + z) N]; exact hc
  have heq := mod_eq_of_add_mod_eq hN (h1.trans h2.symm)
  rwa [Nat.mod_eq_of_lt (subMod_lt hN _ _), Nat.mod_eq_of_lt (subMod_lt hN _ _)] at heq

theorem distMod_mod (N x : Nat) : distMod N (x % N) = distMod N x := by
  simp [distMod]

theorem distMod_zero (N : Nat) : distMod N 0 = 0 := by
  simp [distMod]

theorem distMod_negMod {N : Nat} (hN : 0 < N) (x : Nat) :
    distMod N (negMod N x) = distMod N x := by
  unfold distMod negMod
  have hx : x % N < N := Nat.mod_lt x hN
  by_cases h0 : x % N = 0
  · simp [h0]
  · have hlt : N - x % N < N := by omega
    simp only [Nat.mod_eq_of_lt hlt]
    have hsub : N - (N - x % N) = x % N := by omega
    rw [hsub, Nat.min_comm]

theorem distMod_add_le {N : Nat} (hN : 0 < N) (x y : Nat) :
    distMod N (x + y) ≤ distMod N x + distMod N y := by
  unfold distMod
  have ha : x % N < N := Nat.mod_lt x hN
  have hb : y % N < N := Nat.mod_lt y hN
  have hxy : (x + y) % N = (x % N + y % N) % N := Nat.add_mod x y N
  rw [hxy]
  by_cases hsum : x % N + y % N < N
  · rw [Nat.mod_eq_of_lt hsum]; omega
  · have hsub : (x % N + y % N) % N = x % N + y % N - N := by
      have h1 : x % N + y % N = (x % N + y % N - N) + N := by omega
      have h2 : x % N + y % N - N < N := by omega
      calc (x % N + y % N) % N = ((x % N + y % N - N) + N) % N := by rw [← h1]
        _ = (x % N + y % N - N) % N := Nat.add_mod_right _ _
        _ = x % N + y % N - N := Nat.mod_eq_of_lt h2
    rw [hsub]; omega

theorem distMod_subMod_le {N : Nat} (hN : 0 < N) (x y : Nat) :
    distMod N (subMod N x y) ≤ distMod N x + distMod N y := by
  unfold subMod
  rw [distMod_mod]
  have h := distMod_add_le hN (x % N) (N - y % N)
  rw [distMod_mod] at h
  have hneg : distMod N (N - y % N) = distMod N y := by
    have := distMod_negMod hN y
    unfold negMod at this
    rwa [distMod_mod] at this
  rwa [hneg] at h

theorem distMod_mul_subMod {N : Nat} (hN : 0 < N) (r x y : Nat) :
    distMod N (r * subMod N x y) = distMod N (subMod N (r * x) (r * y)) := by
  unfold distMod
  suffices h : (r * subMod N x y) % N = subMod N (r * x) (r * y) % N by rw [h]
  apply mod_eq_of_add_mod_eq hN (c := r * (y % N))
  have hy : y % N < N := Nat.mod_lt y hN
  have hL : (r * subMod N x y + r * (y % N)) % N = (r * x) % N := by
    unfold subMod
    calc (r * ((x % N + (N - y % N)) % N) + r * (y % N)) % N
        = (r * (x % N + (N - y % N)) + r * (y % N)) % N := by
            rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      _ = (r * (x % N + (N - y % N) + y % N)) % N := by rw [← Nat.mul_add, Nat.add_assoc]
      _ = (r * (x % N + N)) % N := by congr 2; omega
      _ = (r * (x % N) + r * N) % N := by rw [Nat.mul_add]
      _ = (r * (x % N)) % N := Nat.add_mul_mod_self_right _ _ _
      _ = (r * x) % N := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hR : (subMod N (r * x) (r * y) + r * (y % N)) % N = (r * x) % N := by
    unfold subMod
    have hrx : (r * x) % N < N := Nat.mod_lt _ hN
    have hry : (r * y) % N < N := Nat.mod_lt _ hN
    have hrmod : (r * (y % N)) % N = (r * y) % N := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    calc (((r * x) % N + (N - (r * y) % N)) % N + r * (y % N)) % N
        = ((r * x) % N + (N - (r * y) % N) + r * (y % N)) % N := add_mod_left_eq _ _ _
      _ = ((r * x) % N + (N - (r * y) % N) + (r * (y % N)) % N) % N := (add_mod_right_eq _ _ _).symm
      _ = ((r * x) % N + (N - (r * y) % N) + (r * y) % N) % N := by rw [hrmod]
      _ = ((r * x) % N + N) % N := by congr 1; omega
      _ = (r * x) % N := by rw [Nat.add_mod_right, Nat.mod_mod]
  rw [hL, hR]

theorem distMod_subMod_of_abs_le {N a b d : Nat} (_hN : 0 < N)
    (ha : a < N) (hb : b < N) (h1 : a ≤ b + d) (h2 : b ≤ a + d) :
    distMod N (subMod N a b) ≤ d := by
  unfold distMod subMod
  rw [Nat.mod_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases hle : b ≤ a
  · have heq : a + (N - b) = (a - b) + N := by omega
    have hlt : a - b < N := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
  · have hlt : a + (N - b) < N := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega

theorem sumRangeNat_addMod_shift {N : Nat} (hN : 0 < N) (c : Nat) (f : Nat → Nat) :
    sumRangeNat (fun x => f (addMod N x c)) N = sumRangeNat f N :=
  sumRangeNat_eq_of_bij (fun x => f (addMod N x c)) f
    (fun x => addMod N x c) (fun y => subMod N y c)
    (fun _ _ => addMod_lt hN _ _)
    (fun _ _ => subMod_lt hN _ _)
    (fun _ hx => subMod_addMod_cancel hN hx)
    (fun _ hy => addMod_subMod_cancel hN hy)
    (fun _ _ => rfl)

theorem sumRangeNat_subMod_shift {N : Nat} (hN : 0 < N) (c : Nat) (f : Nat → Nat) :
    sumRangeNat (fun x => f (subMod N x c)) N = sumRangeNat f N :=
  sumRangeNat_eq_of_bij (fun x => f (subMod N x c)) f
    (fun x => subMod N x c) (fun y => addMod N y c)
    (fun _ _ => subMod_lt hN _ _)
    (fun _ _ => addMod_lt hN _ _)
    (fun _ hx => addMod_subMod_cancel hN hx)
    (fun _ hy => subMod_addMod_cancel hN hy)
    (fun _ _ => rfl)

theorem sumRange_addMod_shift {N : Nat} (hN : 0 < N) (c : Nat) (f : Nat → Int) :
    sumRange (fun x => f (addMod N x c)) N = sumRange f N :=
  sumRange_eq_of_bij (fun x => f (addMod N x c)) f
    (fun x => addMod N x c) (fun y => subMod N y c)
    (fun _ _ => addMod_lt hN _ _)
    (fun _ _ => subMod_lt hN _ _)
    (fun _ hx => subMod_addMod_cancel hN hx)
    (fun _ hy => addMod_subMod_cancel hN hy)
    (fun _ _ => rfl)

theorem sumRange_subMod_shift {N : Nat} (hN : 0 < N) (c : Nat) (f : Nat → Int) :
    sumRange (fun x => f (subMod N x c)) N = sumRange f N :=
  sumRange_eq_of_bij (fun x => f (subMod N x c)) f
    (fun x => subMod N x c) (fun y => addMod N y c)
    (fun _ _ => subMod_lt hN _ _)
    (fun _ _ => addMod_lt hN _ _)
    (fun _ hx => addMod_subMod_cancel hN hx)
    (fun _ hy => subMod_addMod_cancel hN hy)
    (fun _ _ => rfl)

theorem countRange_subMod_shift {N : Nat} (hN : 0 < N) (c : Nat) (P : Nat → Bool) :
    countRange (fun x => P (subMod N x c)) N = countRange P N := by
  rw [countRange_eq_sumRangeNat, countRange_eq_sumRangeNat]
  exact sumRangeNat_subMod_shift hN c (fun x => if P x then 1 else 0)

/-! ## 2. Bohr Sets on `ℤ/Nℤ`: Pigeonhole Lower Bound & `4^d` Doubling Bound -/

/-- Exact discrete Bohr set `B(Γ, ρ) = {x ∈ ℤ/Nℤ : ∀ r ∈ Γ, ‖r x / N‖_𝕋 ≤ ρ / N}`
    encoded with exact integer radius `rad : Nat`. -/
def BohrSet (N : Nat) (freqs : List Nat) (rad : Nat) (x : Nat) : Bool :=
  freqs.all (fun r => decide (distMod N (r * x) ≤ rad))

def bohrCard (N : Nat) (freqs : List Nat) (rad : Nat) : Nat :=
  countRange (BohrSet N freqs rad) N

theorem bohrSet_true_iff (N : Nat) (freqs : List Nat) (rad x : Nat) :
    BohrSet N freqs rad x = true ↔ ∀ r ∈ freqs, distMod N (r * x) ≤ rad := by
  simp [BohrSet]

theorem bohr_zero_mem (N : Nat) (freqs : List Nat) (rad : Nat) :
    BohrSet N freqs rad 0 = true := by
  rw [bohrSet_true_iff]
  intro r _
  rw [Nat.mul_zero, distMod_zero]
  exact Nat.zero_le _

theorem bohrCard_pos {N : Nat} (hN : 0 < N) (freqs : List Nat) (rad : Nat) :
    0 < bohrCard N freqs rad :=
  countRange_pos_iff.mpr ⟨0, hN, bohr_zero_mem N freqs rad⟩

theorem bohr_mono {N : Nat} {freqs : List Nat} {r1 r2 x : Nat} (hr : r1 ≤ r2)
    (hx : BohrSet N freqs r1 x = true) : BohrSet N freqs r2 x = true := by
  rw [bohrSet_true_iff] at hx ⊢
  intro r hmem
  exact Nat.le_trans (hx r hmem) hr

theorem bohrCard_mono {N : Nat} {freqs : List Nat} {r1 r2 : Nat} (hr : r1 ≤ r2) :
    bohrCard N freqs r1 ≤ bohrCard N freqs r2 :=
  countRange_mono (fun _ _ hx => bohr_mono hr hx)

theorem bohr_neg_mem {N : Nat} (hN : 0 < N) {freqs : List Nat} {rad x : Nat}
    (hx : BohrSet N freqs rad x = true) : BohrSet N freqs rad (negMod N x) = true := by
  rw [bohrSet_true_iff] at hx ⊢
  intro r hmem
  have heq : distMod N (r * negMod N x) = distMod N (r * x) := by
    have h0 := distMod_mul_subMod hN r 0 x
    have hsub0 : subMod N 0 x = negMod N x := by
      unfold subMod negMod; simp [Nat.zero_mod]
    have hsub1 : subMod N (r * 0) (r * x) = negMod N (r * x) := by
      unfold subMod negMod; simp [Nat.mul_zero, Nat.zero_mod]
    rw [hsub0, hsub1] at h0
    rw [h0, distMod_negMod hN]
  rw [heq]; exact hx r hmem

theorem bohr_add_mem {N : Nat} (hN : 0 < N) {freqs : List Nat} {r1 r2 x y : Nat}
    (hx : BohrSet N freqs r1 x = true) (hy : BohrSet N freqs r2 y = true) :
    BohrSet N freqs (r1 + r2) (addMod N x y) = true := by
  rw [bohrSet_true_iff] at hx hy ⊢
  intro r hmem
  have hmod : distMod N (r * addMod N x y) = distMod N (r * x + r * y) := by
    unfold distMod addMod
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
  rw [hmod]
  exact Nat.le_trans (distMod_add_le hN (r * x) (r * y)) (Nat.add_le_add (hx r hmem) (hy r hmem))

theorem bohr_sub_mem {N : Nat} (hN : 0 < N) {freqs : List Nat} {r1 r2 x y : Nat}
    (hx : BohrSet N freqs r1 x = true) (hy : BohrSet N freqs r2 y = true) :
    BohrSet N freqs (r1 + r2) (subMod N x y) = true := by
  rw [bohrSet_true_iff] at hx hy ⊢
  intro r hmem
  rw [distMod_mul_subMod hN]
  exact Nat.le_trans (distMod_subMod_le hN (r * x) (r * y)) (Nat.add_le_add (hx r hmem) (hy r hmem))

/-- Universal box-partition pigeonhole engine on `ℤ/Nℤ`:
    If `code : [0, N) → [0, B)` satisfies that any two `x, y ∈ S` with `code x = code y`
    have `subMod N x y ∈ T`, then `|S| ≤ B * |T|`. -/
theorem pigeonhole_box_bound {N B : Nat} (hN : 0 < N)
    (S T : Nat → Bool) (code : Nat → Nat)
    (hcode : ∀ x, x < N → code x < B)
    (hdiff : ∀ x y, x < N → y < N → S x = true → S y = true →
      code x = code y → T (subMod N x y) = true) :
    countRange S N ≤ B * countRange T N := by
  have hpart : countRange S N =
      sumRangeNat (fun b => countRange (fun x => S x && decide (code x = b)) N) B := by
    rw [countRange_eq_sumRangeNat]
    have h1 : sumRangeNat (fun x => if S x = true then 1 else 0) N =
              sumRangeNat (fun x => sumRangeNat (fun b => if (S x && decide (code x = b)) = true then 1 else 0) B) N := by
      apply sumRangeNat_congr; intro x hx
      have hxb : code x < B := hcode x hx
      cases hSx : S x
      · simp [sumRangeNat_zero]
      · simp only [Bool.true_and, ↓reduceIte]
        have hdel : ∀ m, (code x < m → sumRangeNat (fun b => if decide (code x = b) = true then 1 else 0) m = 1) ∧
                         (m ≤ code x → sumRangeNat (fun b => if decide (code x = b) = true then 1 else 0) m = 0) := by
          intro m; induction m with
          | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
          | succ k ih =>
              constructor
              · intro hlt
                simp only [sumRangeNat]
                by_cases heq : code x = k
                · rw [ih.2 (by omega)]; simp [heq]
                · rw [ih.1 (by omega)]; simp [heq]
              · intro hle
                simp only [sumRangeNat]
                have hne : code x ≠ k := by omega
                rw [ih.2 (by omega)]; simp [hne]
        exact ((hdel B).1 hxb).symm
    rw [h1, sumRangeNat_swap]
    exact sumRangeNat_congr (fun b _ => (countRange_eq_sumRangeNat _ N).symm)
  rw [hpart]
  have hle : sumRangeNat (fun b => countRange (fun x => S x && decide (code x = b)) N) B ≤
             sumRangeNat (fun _ => countRange T N) B := by
    apply sumRangeNat_le; intro b _
    by_cases hpos : 0 < countRange (fun x => S x && decide (code x = b)) N
    · obtain ⟨y0, hy0, hSy0⟩ := countRange_pos_iff.mp hpos
      have hSy : S y0 = true := (Bool.and_eq_true _ _).mp hSy0 |>.1
      have hcy : code y0 = b := of_decide_eq_true ((Bool.and_eq_true _ _).mp hSy0 |>.2)
      rw [← countRange_subMod_shift hN y0 T]
      apply countRange_mono; intro x hx hSx
      have hS1 : S x = true := (Bool.and_eq_true _ _).mp hSx |>.1
      have hc1 : code x = b := of_decide_eq_true ((Bool.and_eq_true _ _).mp hSx |>.2)
      exact hdiff x y0 hx hy0 hS1 hSy (hc1.trans hcy.symm)
    · omega
  rwa [sumRangeNat_const] at hle

/-- Base-`m` tuple encoder `List Nat → Nat` with exact injectivity & `< m ^ L.length` bound. -/
def encodeTuple (m : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => c + m * encodeTuple m cs

theorem encodeTuple_lt {m : Nat} (_hm : 0 < m) (L : List Nat) (hL : ∀ c ∈ L, c < m) :
    encodeTuple m L < m ^ L.length := by
  induction L with
  | nil => simp [encodeTuple]
  | cons c cs ih =>
      simp only [encodeTuple, List.length_cons, Nat.pow_succ]
      have hc : c < m := hL c (List.mem_cons_self ..)
      have hcs : encodeTuple m cs < m ^ cs.length :=
        ih (fun x hx => hL x (List.mem_cons_of_mem c hx))
      have hmul : m * (encodeTuple m cs + 1) ≤ m * m ^ cs.length :=
        Nat.mul_le_mul_left m hcs
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m (m ^ cs.length)] at hmul
      omega

theorem encodeTuple_inj {m : Nat} (hm : 0 < m) {L1 L2 : List Nat}
    (hlen : L1.length = L2.length)
    (h1 : ∀ c ∈ L1, c < m) (h2 : ∀ c ∈ L2, c < m)
    (heq : encodeTuple m L1 = encodeTuple m L2) : L1 = L2 := by
  induction L1 generalizing L2 with
  | nil =>
      cases L2 with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons a as ih =>
      cases L2 with
      | nil => simp at hlen
      | cons b bs =>
          simp only [encodeTuple] at heq
          have ha : a < m := h1 a (List.mem_cons_self ..)
          have hb : b < m := h2 b (List.mem_cons_self ..)
          have hab : a = b := by
            have hma := congrArg (· % m) heq
            rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hma
            exact hma
          have htail : encodeTuple m as = encodeTuple m bs := by
            have hda := congrArg (· / m) heq
            rw [Nat.add_mul_div_left _ _ hm, Nat.add_mul_div_left _ _ hm,
                Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.zero_add, Nat.zero_add] at hda
            exact hda
          have hrest := ih (by simp at hlen; exact hlen)
            (fun x hx => h1 x (List.mem_cons_of_mem a hx))
            (fun x hx => h2 x (List.mem_cons_of_mem b hx)) htail
          rw [hab, hrest]

/-- **Bohr Set Pigeonhole Lower Bound (`bohr_pigeonhole_lower_bound`):**
    For EVERY `N > 0`, ANY frequency list `freqs`, ANY radius `rad`, and ANY `m ≥ 1`
    with `N ≤ m * (rad + 1)`: `N ≤ m ^ freqs.length * bohrCard N freqs rad`. -/
theorem bohr_pigeonhole_lower_bound (N : Nat) (hN : 0 < N) (freqs : List Nat) (rad m : Nat)
    (hm : 0 < m) (hcover : N ≤ m * (rad + 1)) :
    N ≤ m ^ freqs.length * bohrCard N freqs rad := by
  let bucket : Nat → Nat → Nat := fun r x => (r * x % N) / (rad + 1)
  have hbucket_lt : ∀ r x, bucket r x < m := by
    intro r x
    have hlt : r * x % N < m * (rad + 1) := Nat.lt_of_lt_of_le (Nat.mod_lt _ hN) hcover
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (rad + 1) m]; exact hlt)
  let code : Nat → Nat := fun x => encodeTuple m (freqs.map (fun r => bucket r x))
  have hcode_lt : ∀ x, x < N → code x < m ^ freqs.length := by
    intro x _
    have hlen : (freqs.map (fun r => bucket r x)).length = freqs.length := List.length_map ..
    rw [← hlen]
    apply encodeTuple_lt hm
    intro c hc
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
    exact hbucket_lt r x
  have hbound := pigeonhole_box_bound (B := m ^ freqs.length) hN
    (fun _ => true) (BohrSet N freqs rad) code hcode_lt (by
      intro x y _ _ _ _ hceq
      have hmap : freqs.map (fun r => bucket r x) = freqs.map (fun r => bucket r y) :=
        encodeTuple_inj hm (by simp)
          (fun c hc => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc; exact hbucket_lt r x)
          (fun c hc => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc; exact hbucket_lt r y)
          hceq
      rw [bohrSet_true_iff]
      intro r hr
      have hbeq : bucket r x = bucket r y := by
        have hidx : ∀ (L : List Nat), L.map (fun s => bucket s x) = L.map (fun s => bucket s y) →
            ∀ s ∈ L, bucket s x = bucket s y := by
          intro L; induction L with
          | nil => intro _ _ h; cases h
          | cons a as ih =>
              intro h s hs
              simp only [List.map_cons, List.cons.injEq] at h
              rcases List.mem_cons.mp hs with rfl | hmem
              · exact h.1
              · exact ih h.2 s hmem
        exact hidx freqs hmap r hr
      rw [distMod_mul_subMod hN]
      have ha : r * x % N < N := Nat.mod_lt _ hN
      have hb : r * y % N < N := Nat.mod_lt _ hN
      have hda := Nat.div_add_mod (r * x % N) (rad + 1)
      have hdb := Nat.div_add_mod (r * y % N) (rad + 1)
      have hma : (r * x % N) % (rad + 1) < rad + 1 := Nat.mod_lt _ (by omega)
      have hmb : (r * y % N) % (rad + 1) < rad + 1 := Nat.mod_lt _ (by omega)
      have hbeq' : (r * x % N) / (rad + 1) = (r * y % N) / (rad + 1) := hbeq
      rw [hbeq'] at hda
      have h1 : r * x % N ≤ r * y % N + rad := by omega
      have h2 : r * y % N ≤ r * x % N + rad := by omega
      have hsubeq : subMod N (r * x) (r * y) = subMod N (r * x % N) (r * y % N) := by
        unfold subMod; simp
      rw [hsubeq]
      exact distMod_subMod_of_abs_le hN ha hb h1 h2)
  have hall : countRange (fun _ => true) N = N := by
    rw [countRange_eq_sumRangeNat]; simp [sumRangeNat_const]
  rwa [hall] at hbound

/-- 4-bucket cover of `[-2r, 2r] mod N` into intervals of width `≤ r`. -/
def doubleBucket (N rad v : Nat) : Nat :=
  if v ≤ rad then 0
  else if v ≤ 2 * rad then 1
  else if v + rad < N then 2
  else 3

theorem doubleBucket_lt (N rad v : Nat) : doubleBucket N rad v < 4 := by
  unfold doubleBucket
  split
  · omega
  · split
    · omega
    · split <;> omega

private theorem doubleBucket_abs_le {N rad a b : Nat} (ha : a < N) (hb : b < N)
    (hdx : min a (N - a) ≤ 2 * rad) (hdy : min b (N - b) ≤ 2 * rad)
    (hbeq : doubleBucket N rad a = doubleBucket N rad b) :
    a ≤ b + rad ∧ b ≤ a + rad := by
  have hdx' : a ≤ 2 * rad ∨ N - a ≤ 2 * rad := by
    by_cases h : a ≤ N - a
    · rw [Nat.min_eq_left h] at hdx; exact Or.inl hdx
    · rw [Nat.min_eq_right (by omega)] at hdx; exact Or.inr hdx
  have hdy' : b ≤ 2 * rad ∨ N - b ≤ 2 * rad := by
    by_cases h : b ≤ N - b
    · rw [Nat.min_eq_left h] at hdy; exact Or.inl hdy
    · rw [Nat.min_eq_right (by omega)] at hdy; exact Or.inr hdy
  unfold doubleBucket at hbeq
  by_cases ha1 : a ≤ rad <;> by_cases hb1 : b ≤ rad
  · omega
  · simp only [ha1, hb1, ↓reduceIte] at hbeq
    split at hbeq
    · omega
    · split at hbeq <;> omega
  · simp only [ha1, hb1, ↓reduceIte] at hbeq
    split at hbeq
    · omega
    · split at hbeq <;> omega
  · simp only [ha1, hb1, ↓reduceIte] at hbeq
    by_cases ha2 : a ≤ 2 * rad <;> by_cases hb2 : b ≤ 2 * rad
    · omega
    · simp only [ha2, hb2, ↓reduceIte] at hbeq; split at hbeq <;> omega
    · simp only [ha2, hb2, ↓reduceIte] at hbeq; split at hbeq <;> omega
    · simp only [ha2, hb2, ↓reduceIte] at hbeq
      by_cases ha3 : a + rad < N <;> by_cases hb3 : b + rad < N <;>
        simp only [ha3, hb3, ↓reduceIte] at hbeq <;> omega

/-- **Bourgain Exact `4^d` Doubling Bound (`bohr_doubling_bound`):**
    For EVERY `N > 0`, ANY frequency list `freqs`, and ANY radius `rad`:
    `bohrCard N freqs (2 * rad) ≤ 4 ^ freqs.length * bohrCard N freqs rad`. -/
theorem bohr_doubling_bound (N : Nat) (hN : 0 < N) (freqs : List Nat) (rad : Nat) :
    bohrCard N freqs (2 * rad) ≤ 4 ^ freqs.length * bohrCard N freqs rad := by
  let code : Nat → Nat := fun x => encodeTuple 4 (freqs.map (fun r => doubleBucket N rad (r * x % N)))
  have hcode_lt : ∀ x, x < N → code x < 4 ^ freqs.length := by
    intro x _
    have hlen : (freqs.map (fun r => doubleBucket N rad (r * x % N))).length = freqs.length := List.length_map ..
    rw [← hlen]
    apply encodeTuple_lt (by omega : 0 < 4)
    intro c hc
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
    exact doubleBucket_lt N rad _
  exact pigeonhole_box_bound (B := 4 ^ freqs.length) hN
    (BohrSet N freqs (2 * rad)) (BohrSet N freqs rad) code hcode_lt (by
      intro x y _ _ hx hy hceq
      have hmap : freqs.map (fun r => doubleBucket N rad (r * x % N)) =
                  freqs.map (fun r => doubleBucket N rad (r * y % N)) :=
        encodeTuple_inj (by omega : 0 < 4) (by simp)
          (fun c hc => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc; exact doubleBucket_lt N rad _)
          (fun c hc => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc; exact doubleBucket_lt N rad _)
          hceq
      rw [bohrSet_true_iff] at hx hy ⊢
      intro r hr
      have hbeq : doubleBucket N rad (r * x % N) = doubleBucket N rad (r * y % N) := by
        have hidx : ∀ (L : List Nat), L.map (fun s => doubleBucket N rad (s * x % N)) =
            L.map (fun s => doubleBucket N rad (s * y % N)) →
            ∀ s ∈ L, doubleBucket N rad (s * x % N) = doubleBucket N rad (s * y % N) := by
          intro L; induction L with
          | nil => intro _ _ h; cases h
          | cons a as ih =>
              intro h s hs
              simp only [List.map_cons, List.cons.injEq] at h
              rcases List.mem_cons.mp hs with rfl | hmem
              · exact h.1
              · exact ih h.2 s hmem
        exact hidx freqs hmap r hr
      rw [distMod_mul_subMod hN]
      have ha : r * x % N < N := Nat.mod_lt _ hN
      have hb : r * y % N < N := Nat.mod_lt _ hN
      have hdx : distMod N (r * x) ≤ 2 * rad := hx r hr
      have hdy : distMod N (r * y) ≤ 2 * rad := hy r hr
      unfold distMod at hdx hdy
      have hsubeq : subMod N (r * x) (r * y) = subMod N (r * x % N) (r * y % N) := by
        unfold subMod; simp
      rw [hsubeq]
      obtain ⟨h1, h2⟩ := doubleBucket_abs_le ha hb hdx hdy hbeq
      exact distMod_subMod_of_abs_le hN ha hb h1 h2)

/-! ## 3. Discrete 1D Vitali Covering & Bourgain (1999) Regular Bohr Set Existence -/

/-- Pure-`Nat` AM-GM Exponential Inequality (Zero `Real`!):
    For EVERY `0 ≤ k ≤ Q`, `Q ^ Q * 2 ^ k ≤ (Q + k) ^ Q`. -/
theorem pow_two_mul_pow_le_add_pow {Q k : Nat} (hk : k ≤ Q) :
    Q ^ Q * 2 ^ k ≤ (Q + k) ^ Q := by
  let a : Nat → Nat := fun i => if i < k then 2 else 1
  have hsum : sumRangeNat a Q = Q + k := by
    have hgen : ∀ m, sumRangeNat a m = m + min m k := by
      intro m; induction m with
      | zero => simp [sumRangeNat]
      | succ r ih =>
          simp only [sumRangeNat, a, ih]
          by_cases h : r < k <;> simp [h] <;> omega
    rw [hgen Q]; omega
  have hprod : prodRangeNat a Q = 2 ^ k := by
    have hgen : ∀ m, prodRangeNat a m = 2 ^ (min m k) := by
      intro m; induction m with
      | zero => simp [prodRangeNat]
      | succ r ih =>
          simp only [prodRangeNat, a, ih]
          by_cases h : r < k
          · have h1 : min (r + 1) k = r + 1 := by omega
            have h2 : min r k = r := by omega
            simp only [h, ↓reduceIte, h1, h2, Nat.pow_succ]
          · have h1 : min (r + 1) k = k := by omega
            have h2 : min r k = k := by omega
            simp only [h, ↓reduceIte, h1, h2, Nat.mul_one]
    rw [hgen Q, Nat.min_eq_right hk]
  have ham := nat_am_gm a Q
  rwa [hsum, hprod] at ham

private def maxLenInterval : List (Nat × Nat) → (Nat × Nat) → (Nat × Nat)
  | [], best => best
  | p :: ps, best =>
      if p.2 - p.1 > best.2 - best.1 then maxLenInterval ps p else maxLenInterval ps best

private theorem maxLenInterval_mem (ps : List (Nat × Nat)) (best : Nat × Nat) :
    maxLenInterval ps best = best ∨ maxLenInterval ps best ∈ ps := by
  induction ps generalizing best with
  | nil => exact Or.inl rfl
  | cons p ps ih =>
      simp only [maxLenInterval]
      split
      · rcases ih p with heq | hmem
        · exact Or.inr (by rw [heq]; exact List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem p hmem)
      · rcases ih best with heq | hmem
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem p hmem)

private theorem maxLenInterval_ge (ps : List (Nat × Nat)) (best : Nat × Nat) :
    best.2 - best.1 ≤ (maxLenInterval ps best).2 - (maxLenInterval ps best).1 ∧
    ∀ q ∈ ps, q.2 - q.1 ≤ (maxLenInterval ps best).2 - (maxLenInterval ps best).1 := by
  induction ps generalizing best with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons p ps ih =>
      simp only [maxLenInterval]
      split
      · rename_i hgt
        obtain ⟨h1, h2⟩ := ih p
        refine ⟨by omega, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hmem
        · exact h1
        · exact h2 q hmem
      · rename_i hle
        obtain ⟨h1, h2⟩ := ih best
        refine ⟨h1, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hmem
        · omega
        · exact h2 q hmem

private def filterDisjoint (piv : Nat × Nat) (ps : List (Nat × Nat)) : List (Nat × Nat) :=
  ps.filter (fun q => decide (q.2 ≤ piv.1 ∨ piv.2 ≤ q.1))

private theorem filterDisjoint_length_lt {p : Nat × Nat} {ps : List (Nat × Nat)}
    (hmem : p ∈ ps) (hlt : p.1 < p.2) :
    (filterDisjoint p ps).length < ps.length := by
  induction ps with
  | nil => cases hmem
  | cons a as ih =>
      simp only [filterDisjoint, List.filter_cons, List.length_cons]
      rcases List.mem_cons.mp hmem with rfl | htail
      · have hf : decide (p.2 ≤ p.1 ∨ p.2 ≤ p.1) = false := by simp; omega
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hle : (as.filter (fun q => decide (q.2 ≤ p.1 ∨ p.2 ≤ q.1))).length ≤ as.length :=
          List.length_filter_le _ _
        omega
      · have hih := ih htail
        change (as.filter (fun q => decide (q.2 ≤ p.1 ∨ p.2 ≤ q.1))).length < as.length at hih
        cases decide (a.2 ≤ p.1 ∨ p.2 ≤ a.1) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- Greedy 1D discrete Vitali selection on finite half-open intervals `[a, b)` with `a < b`. -/
def vitaliSelect : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: ps =>
      let piv := maxLenInterval ps p
      if h : piv.1 < piv.2 then
        have hmem : piv ∈ p :: ps := by
          change maxLenInterval ps p ∈ p :: ps
          rcases maxLenInterval_mem ps p with heq | hm
          · rw [heq]; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem p hm
        have _hdec : (filterDisjoint piv (p :: ps)).length < (p :: ps).length :=
          filterDisjoint_length_lt hmem h
        piv :: vitaliSelect (filterDisjoint piv (p :: ps))
      else []
termination_by L => L.length

def listSumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSumNat xs

def listSumLen (L : List (Nat × Nat)) : Nat :=
  listSumNat (L.map (fun q => q.2 - q.1))

def intervalsPairwiseDisjoint : List (Nat × Nat) → Prop
  | [] => True
  | p :: ps => (∀ q ∈ ps, q.2 ≤ p.1 ∨ p.2 ≤ q.1) ∧ intervalsPairwiseDisjoint ps

theorem vitaliSelect_props (L : List (Nat × Nat))
    (hvalid : ∀ q ∈ L, q.1 < q.2) :
    (∀ q ∈ vitaliSelect L, q ∈ L) ∧
    intervalsPairwiseDisjoint (vitaliSelect L) ∧
    (∀ q ∈ L, ∃ piv ∈ vitaliSelect L,
      q.2 - q.1 ≤ piv.2 - piv.1 ∧ ¬(q.2 ≤ piv.1 ∨ piv.2 ≤ q.1)) := by
  suffices h : ∀ (n : Nat) (L : List (Nat × Nat)), L.length = n → (∀ q ∈ L, q.1 < q.2) →
      (∀ q ∈ vitaliSelect L, q ∈ L) ∧
      intervalsPairwiseDisjoint (vitaliSelect L) ∧
      (∀ q ∈ L, ∃ piv ∈ vitaliSelect L,
        q.2 - q.1 ≤ piv.2 - piv.1 ∧ ¬(q.2 ≤ piv.1 ∨ piv.2 ≤ q.1)) from h L.length L rfl hvalid
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro L hn hvalid
      cases L with
      | nil => simp [vitaliSelect, intervalsPairwiseDisjoint]
      | cons p ps =>
          let piv := maxLenInterval ps p
          have hmem : piv ∈ p :: ps := by
            change maxLenInterval ps p ∈ p :: ps
            rcases maxLenInterval_mem ps p with heq | hm
            · rw [heq]; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem p hm
          have hpiv_lt : piv.1 < piv.2 := hvalid piv hmem
          have hdec : (filterDisjoint piv (p :: ps)).length < n := by
            rw [← hn]; exact filterDisjoint_length_lt hmem hpiv_lt
          have hvalid' : ∀ q ∈ filterDisjoint piv (p :: ps), q.1 < q.2 := by
            intro q hq
            exact hvalid q (List.mem_filter.mp hq).1
          obtain ⟨hsub, hdisj, hcov⟩ := ih _ hdec (filterDisjoint piv (p :: ps)) rfl hvalid'
          have hunfold : vitaliSelect (p :: ps) = piv :: vitaliSelect (filterDisjoint piv (p :: ps)) := by
            rw [vitaliSelect.eq_def]
            simp only [piv, hpiv_lt, ↓reduceDIte]
          rw [hunfold]
          refine ⟨?_, ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | htail
            · exact hmem
            · exact (List.mem_filter.mp (hsub q htail)).1
          · refine ⟨?_, hdisj⟩
            intro q hq
            have hf := hsub q hq
            exact of_decide_eq_true (List.mem_filter.mp hf).2
          · intro q hq
            by_cases hdis : q.2 ≤ piv.1 ∨ piv.2 ≤ q.1
            · have hqf : q ∈ filterDisjoint piv (p :: ps) :=
                List.mem_filter.mpr ⟨hq, decide_eq_true hdis⟩
              obtain ⟨piv2, hpiv2, hlen2, hov2⟩ := hcov q hqf
              exact ⟨piv2, List.mem_cons_of_mem piv hpiv2, hlen2, hov2⟩
            · refine ⟨piv, List.mem_cons_self .., ?_, hdis⟩
              have hge := maxLenInterval_ge ps p
              rcases List.mem_cons.mp hq with rfl | htail
              · exact hge.1
              · exact hge.2 q htail

private theorem listSumNat_map_sumRangeNat {α : Type} (L : List α) (f : α → Nat → Nat) (U : Nat) :
    listSumNat (L.map (fun a => sumRangeNat (f a) U)) =
    sumRangeNat (fun t => listSumNat (L.map (fun a => f a t))) U := by
  induction L with
  | nil => simp [listSumNat, sumRangeNat_zero]
  | cons a as ih =>
      simp only [List.map_cons, listSumNat, ih, ← sumRangeNat_add]

private theorem listSumNat_le_of_map {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ a ∈ L, f a ≤ g a) :
    listSumNat (L.map f) ≤ listSumNat (L.map g) := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
      simp only [List.map_cons, listSumNat]
      exact Nat.add_le_add (h a (List.mem_cons_self ..))
        (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

private theorem listSumNat_mul_left (c : Nat) (L : List Nat) :
    listSumNat (L.map (fun x => c * x)) = c * listSumNat L := by
  induction L with
  | nil => simp [listSumNat]
  | cons x xs ih => simp [listSumNat, ih, Nat.mul_add]

/-- Disjoint intervals in `[L0, U0]` sum their `Φ`-increments to at most `Φ U0 - Φ L0`. -/
theorem disjoint_intervals_sum_mono_le (Φ : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → Φ a ≤ Φ b) (L0 U0 : Nat) (hLU : L0 ≤ U0)
    (J : List (Nat × Nat))
    (hdisj : intervalsPairwiseDisjoint J)
    (hbd : ∀ q ∈ J, L0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ U0) :
    listSumNat (J.map (fun q => Φ q.2 - Φ q.1)) ≤ Φ U0 - Φ L0 := by
  have htel : ∀ (a b : Nat), a ≤ b → b ≤ U0 →
      Φ b - Φ a = sumRangeNat (fun t => if a ≤ t ∧ t < b then Φ (t + 1) - Φ t else 0) U0 := by
    intro a b hab hbU
    have haux : ∀ m, sumRangeNat (fun t => if a ≤ t ∧ t < b then Φ (t + 1) - Φ t else 0) m =
        if a ≤ m then Φ (min m b) - Φ a else 0 := by
      intro m
      induction m with
      | zero => simp [sumRangeNat]; by_cases h : a = 0 <;> simp [h]
      | succ k ih =>
          simp only [sumRangeNat, ih]
          by_cases h1 : a ≤ k
          · have h1' : a ≤ k + 1 := by omega
            simp only [h1, h1', ↓reduceIte]
            by_cases h2 : k < b
            · have hm1 : min k b = k := by omega
              have hm2 : min (k + 1) b = k + 1 := by omega
              have hle1 : Φ a ≤ Φ k := hmono a k h1
              have hle2 : Φ k ≤ Φ (k + 1) := hmono k (k + 1) (by omega)
              simp only [h2, and_self, ↓reduceIte, hm1, hm2]; omega
            · have hm1 : min k b = b := by omega
              have hm2 : min (k + 1) b = b := by omega
              simp only [h2, and_false, ↓reduceIte, hm1, hm2, Nat.add_zero]
          · simp only [h1, false_and, ↓reduceIte, Nat.zero_add]
            by_cases h1' : a ≤ k + 1
            · have haeq : a = k + 1 := by omega
              have hm : min (k + 1) b = a := by omega
              simp only [h1', ↓reduceIte, hm, Nat.sub_self]
            · simp only [h1', ↓reduceIte]
    have hU := haux U0
    have haU : a ≤ U0 := by omega
    have hm : min U0 b = b := by omega
    simp only [haU, ↓reduceIte, hm] at hU
    exact hU.symm
  have hmap_eq : listSumNat (J.map (fun q => Φ q.2 - Φ q.1)) =
      listSumNat (J.map (fun q => sumRangeNat (fun t => if q.1 ≤ t ∧ t < q.2 then Φ (t + 1) - Φ t else 0) U0)) := by
    have hcongr : ∀ (K : List (Nat × Nat)), (∀ q ∈ K, L0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ U0) →
        K.map (fun q => Φ q.2 - Φ q.1) =
        K.map (fun q => sumRangeNat (fun t => if q.1 ≤ t ∧ t < q.2 then Φ (t + 1) - Φ t else 0) U0) := by
      intro K; induction K with
      | nil => intro _; rfl
      | cons q qs ih =>
          intro hK
          have hq := hK q (List.mem_cons_self ..)
          simp only [List.map_cons, htel q.1 q.2 (by omega) hq.2.2,
            ih (fun r hr => hK r (List.mem_cons_of_mem q hr))]
    rw [hcongr J hbd]
  rw [hmap_eq, listSumNat_map_sumRangeNat]
  have hpoint : ∀ t, t < U0 →
      listSumNat (J.map (fun q => if q.1 ≤ t ∧ t < q.2 then Φ (t + 1) - Φ t else 0)) ≤
      if L0 ≤ t ∧ t < U0 then Φ (t + 1) - Φ t else 0 := by
    intro t ht
    have hind : ∀ (K : List (Nat × Nat)), intervalsPairwiseDisjoint K →
        (∀ q ∈ K, L0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ U0) →
        listSumNat (K.map (fun q => if q.1 ≤ t ∧ t < q.2 then Φ (t + 1) - Φ t else 0)) ≤
        if L0 ≤ t ∧ t < U0 then Φ (t + 1) - Φ t else 0 := by
      intro K; induction K with
      | nil => intro _ _; simp [listSumNat]
      | cons q qs ih =>
          intro ⟨hqdis, hqsdis⟩ hK
          have hq := hK q (List.mem_cons_self ..)
          simp only [List.map_cons, listSumNat]
          by_cases hqt : q.1 ≤ t ∧ t < q.2
          · have hlt_all : L0 ≤ t ∧ t < U0 := ⟨by omega, ht⟩
            have hrest_zero : listSumNat (qs.map (fun r => if r.1 ≤ t ∧ t < r.2 then Φ (t + 1) - Φ t else 0)) = 0 := by
              have hz : ∀ (M : List (Nat × Nat)), (∀ r ∈ M, r.2 ≤ q.1 ∨ q.2 ≤ r.1) →
                  listSumNat (M.map (fun r => if r.1 ≤ t ∧ t < r.2 then Φ (t + 1) - Φ t else 0)) = 0 := by
                intro M; induction M with
                | nil => intro _; rfl
                | cons r rs ihr =>
                    intro hM
                    have hr := hM r (List.mem_cons_self ..)
                    have hnr : ¬(r.1 ≤ t ∧ t < r.2) := by omega
                    simp only [List.map_cons, listSumNat, hnr, ↓reduceIte, Nat.zero_add]
                    exact ihr (fun u hu => hM u (List.mem_cons_of_mem r hu))
              exact hz qs hqdis
            simp only [hqt, hlt_all, hrest_zero, Nat.add_zero]
            exact Nat.le_refl _
          · simp only [hqt, ↓reduceIte, Nat.zero_add]
            exact ih hqsdis (fun r hr => hK r (List.mem_cons_of_mem q hr))
    exact hind J hdisj hbd
  calc sumRangeNat (fun t => listSumNat (J.map (fun q => if q.1 ≤ t ∧ t < q.2 then Φ (t + 1) - Φ t else 0))) U0
      ≤ sumRangeNat (fun t => if L0 ≤ t ∧ t < U0 then Φ (t + 1) - Φ t else 0) U0 := sumRangeNat_le hpoint
    _ = Φ U0 - Φ L0 := (htel L0 U0 hLU (Nat.le_refl U0)).symm

/-- **Pure-`Nat` Discrete 1D Vitali `3×` Covering Bound (`vitali_covering_bound`):**
    If every `x < U0` with `E x = true` lies in some interval `[a, b) ∈ L` (`a < b`),
    then `J := vitaliSelect L` is a pairwise-disjoint sublist of `L` with
    `countRange E U0 ≤ 3 * listSumLen J`. -/
theorem vitali_covering_bound (U0 : Nat) (E : Nat → Bool) (L : List (Nat × Nat))
    (hvalid : ∀ q ∈ L, q.1 < q.2)
    (hcover : ∀ x, x < U0 → E x = true → ∃ q ∈ L, q.1 ≤ x ∧ x < q.2) :
    countRange E U0 ≤ 3 * listSumLen (vitaliSelect L) := by
  obtain ⟨_, _, hv_cov⟩ := vitaliSelect_props L hvalid
  let J := vitaliSelect L
  have hpt : ∀ x, x < U0 →
      (if E x = true then 1 else 0) ≤
      listSumNat (J.map (fun piv =>
        if piv.1 ≤ x + (piv.2 - piv.1) ∧ x < piv.2 + (piv.2 - piv.1) then 1 else 0)) := by
    intro x hx
    cases hEx : E x
    · simp
    · simp only [↓reduceIte]
      obtain ⟨q, hqL, hq1, hq2⟩ := hcover x hx hEx
      obtain ⟨piv, hpivJ, hlen, hov⟩ := hv_cov q hqL
      have hcond : piv.1 ≤ x + (piv.2 - piv.1) ∧ x < piv.2 + (piv.2 - piv.1) := by omega
      have hmem_ge : ∀ (K : List (Nat × Nat)), piv ∈ K →
          1 ≤ listSumNat (K.map (fun p => if p.1 ≤ x + (p.2 - p.1) ∧ x < p.2 + (p.2 - p.1) then 1 else 0)) := by
        intro K hK; induction K with
        | nil => cases hK
        | cons a as ih =>
            simp only [List.map_cons, listSumNat]
            rcases List.mem_cons.mp hK with rfl | htail
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]; omega
            · have := ih htail; omega
      exact hmem_ge J hpivJ
  rw [countRange_eq_sumRangeNat]
  calc sumRangeNat (fun x => if E x = true then 1 else 0) U0
      ≤ sumRangeNat (fun x => listSumNat (J.map (fun piv =>
          if piv.1 ≤ x + (piv.2 - piv.1) ∧ x < piv.2 + (piv.2 - piv.1) then 1 else 0))) U0 :=
        sumRangeNat_le hpt
    _ = listSumNat (J.map (fun piv => sumRangeNat (fun x =>
          if piv.1 ≤ x + (piv.2 - piv.1) ∧ x < piv.2 + (piv.2 - piv.1) then 1 else 0) U0)) :=
        (listSumNat_map_sumRangeNat J _ U0).symm
    _ ≤ listSumNat (J.map (fun piv => 3 * (piv.2 - piv.1))) := by
        apply listSumNat_le_of_map; intro piv _
        let a := piv.1
        let d := piv.2 - piv.1
        have hcnt : ∀ m, sumRangeNat (fun x => if a ≤ x + d ∧ x < piv.2 + d then 1 else 0) m ≤
            if a ≤ m + d then min m (piv.2 + d) - (a - d) else 0 := by
          intro m; induction m with
          | zero => simp [sumRangeNat]
          | succ k ih =>
              simp only [sumRangeNat]
              by_cases h1 : a ≤ k + d ∧ k < piv.2 + d
              · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
                have ha1 : a ≤ k + d := h1.1
                have ha2 : a ≤ k + 1 + d := by omega
                have hm1 : min k (piv.2 + d) = k := by omega
                have hm2 : min (k + 1) (piv.2 + d) = k + 1 := by omega
                simp only [ha1, ha2, hm1, hm2, ↓reduceIte] at ih ⊢
                omega
              · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), Nat.add_zero]
                by_cases ha1 : a ≤ k + d
                · have ha2 : a ≤ k + 1 + d := by omega
                  simp only [ha1, ha2, ↓reduceIte] at ih ⊢
                  have hmin_le : min k (piv.2 + d) ≤ min (k + 1) (piv.2 + d) := by
                    by_cases hle1 : k ≤ piv.2 + d <;> by_cases hle2 : k + 1 ≤ piv.2 + d <;>
                      simp [Nat.min_def, hle1, hle2] <;> omega
                  omega
                · simp only [ha1, ↓reduceIte] at ih
                  by_cases ha2 : a ≤ k + 1 + d <;> simp only [ha2, ↓reduceIte] <;> omega
        have hU := hcnt U0
        dsimp only [a, d] at hU
        by_cases hle : piv.1 ≤ U0 + (piv.2 - piv.1)
        · simp only [hle, ↓reduceIte] at hU
          have h3 : min U0 (piv.2 + (piv.2 - piv.1)) - (piv.1 - (piv.2 - piv.1)) ≤ 3 * (piv.2 - piv.1) := by
            by_cases hmin : U0 ≤ piv.2 + (piv.2 - piv.1)
            · rw [Nat.min_eq_left hmin]; omega
            · rw [Nat.min_eq_right (by omega)]; omega
          exact Nat.le_trans hU h3
        · simp only [hle, ↓reduceIte] at hU; omega
    _ = 3 * listSumLen J := by
        unfold listSumLen
        have hmap : J.map (fun piv => 3 * (piv.2 - piv.1)) =
                    (J.map (fun piv => piv.2 - piv.1)).map (fun x => 3 * x) := by
          rw [List.map_map]; rfl
        rw [hmap, listSumNat_mul_left]

/-- Exact simultaneous all-scale Bourgain regularity predicate for a Bohr set `B(freqs, t)`
    around scale `R`. -/
def IsRegularBohr (N : Nat) (freqs : List Nat) (R t : Nat) : Prop :=
  R / 2 ≤ t ∧ t ≤ R ∧
  ∀ h, 100 * (freqs.length + 1) * h ≤ R →
    R * bohrCard N freqs (t + h) ≤ (R + 200 * (freqs.length + 1) * h) * bohrCard N freqs t ∧
    R * bohrCard N freqs t ≤ (R + 200 * (freqs.length + 1) * h) * bohrCard N freqs (t - h)

private def findBadStep (pred : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | m + 1 => if pred (m + 1) then some (m + 1) else findBadStep pred m

private theorem findBadStep_some {pred : Nat → Bool} {m h : Nat}
    (heq : findBadStep pred m = some h) : 1 ≤ h ∧ h ≤ m ∧ pred h = true := by
  induction m with
  | zero => simp [findBadStep] at heq
  | succ k ih =>
      simp only [findBadStep] at heq
      split at heq
      · rename_i hp
        have : h = k + 1 := Option.some.inj heq.symm
        subst this; exact ⟨by omega, Nat.le_refl _, hp⟩
      · obtain ⟨h1, h2, h3⟩ := ih heq
        exact ⟨h1, by omega, h3⟩

private theorem findBadStep_none {pred : Nat → Bool} {m : Nat}
    (heq : findBadStep pred m = none) : ∀ h, 1 ≤ h → h ≤ m → pred h = false := by
  induction m with
  | zero => intro h h1 h2; omega
  | succ k ih =>
      simp only [findBadStep] at heq
      split at heq
      · cases heq
      · rename_i hne
        intro h h1 h2
        by_cases htop : h = k + 1
        · subst htop; cases hp : pred (k + 1) with
          | false => rfl
          | true => exact (hne hp).elim
        · exact ih heq h h1 (by omega)

private def buildIntervals (f : Nat → Option (Nat × Nat)) : Nat → List (Nat × Nat)
  | 0 => []
  | m + 1 => match f m with
             | some p => p :: buildIntervals f m
             | none => buildIntervals f m

private theorem buildIntervals_mem_iff (f : Nat → Option (Nat × Nat)) (m : Nat) (q : Nat × Nat) :
    q ∈ buildIntervals f m ↔ ∃ t, t < m ∧ f t = some q := by
  induction m with
  | zero => simp [buildIntervals]
  | succ k ih =>
      simp only [buildIntervals]
      cases hfk : f k with
      | none =>
          rw [ih]; constructor
          · rintro ⟨t, ht, hft⟩; exact ⟨t, Nat.lt_succ_of_lt ht, hft⟩
          · rintro ⟨t, ht, hft⟩
            by_cases htk : t = k
            · subst htk; rw [hfk] at hft; cases hft
            · exact ⟨t, by omega, hft⟩
      | some p =>
          rw [List.mem_cons, ih]; constructor
          · rintro (rfl | ⟨t, ht, hft⟩)
            · exact ⟨k, Nat.lt_succ_self k, hfk⟩
            · exact ⟨t, Nat.lt_succ_of_lt ht, hft⟩
          · rintro ⟨t, ht, hft⟩
            by_cases htk : t = k
            · subst htk; rw [hfk] at hft; exact Or.inl (Option.some.inj hft).symm
            · exact Or.inr ⟨t, by omega, hft⟩

private theorem nat_le_of_pow_le_pow {a b Q : Nat} (hQ : 0 < Q) (h : a ^ Q ≤ b ^ Q) : a ≤ b := by
  apply Classical.byContradiction; intro hgt
  have hlt : b < a := by omega
  have hpow : b ^ Q < a ^ Q := by
    clear h
    induction Q with
    | zero => omega
    | succ k ih =>
        by_cases hk : k = 0
        · subst hk; simpa using hlt
        · have h1 := ih (by omega)
          rw [Nat.pow_succ, Nat.pow_succ]
          exact Nat.mul_lt_mul_of_lt_of_lt h1 hlt
  omega

/-- **Bourgain (1999) Regular Bohr Set Existence Theorem (`bourgain_regular_bohr_exists`):**
    For EVERY `N > 0`, EVERY frequency list `freqs`, and EVERY radius `R ≥ 8`,
    there exists a simultaneous all-scale regular radius `t ∈ [R/2, R]` such that for ALL
    perturbations `h` with `100 * (d + 1) * h ≤ R`:
      `R * |B(Γ, t + h)| ≤ (R + 200 (d + 1) h) * |B(Γ, t)|` AND
      `R * |B(Γ, t)| ≤ (R + 200 (d + 1) h) * |B(Γ, t - h)|`.
    Proved completely in pure `Nat` with ZERO `Real`, ZERO `MeasureTheory`, ZERO Mathlib! -/
theorem bourgain_regular_bohr_exists (N : Nat) (hN : 0 < N) (freqs : List Nat) (R : Nat)
    (hR : 8 ≤ R) :
    ∃ t, IsRegularBohr N freqs R t := by
  let d := freqs.length
  let R0 := R / 2
  have hR0 : 4 ≤ R0 := by omega
  have h2R0 : 2 * R0 ≤ R ∧ R ≤ 2 * R0 + 1 := by omega
  let Q := 100 * R0
  have hQ_pos : 0 < Q := by omega
  let g : Nat → Nat := fun t => bohrCard N freqs t
  have hg_pos : ∀ t, 0 < g t := fun t => bohrCard_pos hN freqs t
  have hg_mono : ∀ a b, a ≤ b → g a ≤ g b := fun _ _ hab => bohrCard_mono hab
  let Φ : Nat → Nat := fun t => log2Scaled Q (g t)
  have hΦ_mono : ∀ a b, a ≤ b → Φ a ≤ Φ b := fun a b hab => log2Scaled_mono (hg_pos a) (hg_mono a b hab)
  have hΦ_range : Φ (2 * R0) - Φ R0 ≤ 2 * d * Q + 1 := by
    have hdbl : g (2 * R0) ≤ 4 ^ d * g R0 := bohr_doubling_bound N hN freqs R0
    have h4eq : 4 ^ d = 2 ^ (2 * d) := by
      have : (4 : Nat) = 2 ^ 2 := rfl
      rw [this, ← Nat.pow_mul]
    rw [h4eq] at hdbl
    have h1 := log2Scaled_mono (M := Q) (hg_pos (2 * R0)) hdbl
    have h2 := log2Scaled_mul_upper (M := Q) (a := 2 ^ (2 * d)) (Nat.pow_pos (by omega : 0 < 2)) (hg_pos R0)
    have h3 := log2Scaled_pow_two Q (2 * d)
    have h4 : Q * (2 * d) = 2 * d * Q := by ac_rfl
    change Φ (2 * R0) ≤ log2Scaled Q (2 ^ (2 * d) * g R0) at h1
    change log2Scaled Q (2 ^ (2 * d) * g R0) ≤ log2Scaled Q (2 ^ (2 * d)) + Φ R0 + 1 at h2
    omega
  -- Right-bad and left-bad interval finders on `[R0, 2 * R0)`
  let rPred : Nat → Nat → Bool := fun t h =>
    decide (48 * (d + 1) * Q * h < R0 * (Φ (t + h) - Φ t))
  let lPred : Nat → Nat → Bool := fun t h =>
    decide (48 * (d + 1) * Q * h < R0 * (Φ t - Φ (t - h)))
  let rInt : Nat → Option (Nat × Nat) := fun t =>
    if R0 ≤ t ∧ t < 2 * R0 then
      match findBadStep (rPred t) (2 * R0 - t) with
      | some h => some (t, t + h)
      | none => none
    else none
  let lInt : Nat → Option (Nat × Nat) := fun t =>
    if R0 < t ∧ t < 2 * R0 then
      match findBadStep (lPred t) (t - R0) with
      | some h => some (t - h, t)
      | none => none
    else none
  let E_R : Nat → Bool := fun t => (rInt t).isSome
  let E_L : Nat → Bool := fun u => (lInt (u + 1)).isSome
  -- Vitali bound for right-bad radii
  have hER_bound : 16 * countRange E_R (2 * R0) ≤ 3 * R0 := by
    let LR := buildIntervals rInt (2 * R0)
    have hLR_props : ∀ q ∈ LR, R0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 2 * R0 ∧
        48 * (d + 1) * Q * (q.2 - q.1) < R0 * (Φ q.2 - Φ q.1) := by
      intro q hq
      obtain ⟨t, _, hft⟩ := (buildIntervals_mem_iff rInt (2 * R0) q).mp hq
      simp only [rInt] at hft
      split at hft
      · rename_i ht_rng
        cases hfb : findBadStep (rPred t) (2 * R0 - t) with
        | none => rw [hfb] at hft; cases hft
        | some h =>
            rw [hfb] at hft
            have hqeq : q = (t, t + h) := (Option.some.inj hft).symm
            subst hqeq
            obtain ⟨h1, h2, h3⟩ := findBadStep_some hfb
            have h3' := of_decide_eq_true h3
            have hsub : t + h - t = h := by omega
            refine ⟨ht_rng.1, by omega, by omega, ?_⟩
            rwa [hsub]
      · cases hft
    have hvit := vitali_covering_bound (2 * R0) E_R LR
      (fun q hq => (hLR_props q hq).2.1)
      (fun x hx hEx => by
        cases hfx : rInt x with
        | none => simp [E_R, hfx] at hEx
        | some q =>
            have hqLR : q ∈ LR := (buildIntervals_mem_iff rInt (2 * R0) q).mpr ⟨x, hx, hfx⟩
            have hq1 : q.1 = x := by
              simp only [rInt] at hfx
              split at hfx
              · cases hfb : findBadStep (rPred x) (2 * R0 - x) with
                | none => rw [hfb] at hfx; cases hfx
                | some h =>
                    rw [hfb] at hfx
                    have := (Option.some.inj hfx).symm; subst this; rfl
              · cases hfx
            have hlt := (hLR_props q hqLR).2.1
            exact ⟨q, hqLR, by omega, by omega⟩)
    obtain ⟨hsubJ, hdisjJ, _⟩ := vitaliSelect_props LR (fun q hq => (hLR_props q hq).2.1)
    let JR := vitaliSelect LR
    have hsum_step : 48 * (d + 1) * Q * listSumLen JR ≤
        R0 * listSumNat (JR.map (fun q => Φ q.2 - Φ q.1)) := by
      have h1 : listSumNat (JR.map (fun q => 48 * (d + 1) * Q * (q.2 - q.1))) ≤
                listSumNat (JR.map (fun q => R0 * (Φ q.2 - Φ q.1))) :=
        listSumNat_le_of_map JR _ _ (fun q hq => Nat.le_of_lt (hLR_props q (hsubJ q hq)).2.2.2)
      have hL : listSumNat (JR.map (fun q => 48 * (d + 1) * Q * (q.2 - q.1))) =
                48 * (d + 1) * Q * listSumLen JR := by
        unfold listSumLen
        have hm : JR.map (fun q => 48 * (d + 1) * Q * (q.2 - q.1)) =
                  (JR.map (fun q => q.2 - q.1)).map (fun x => 48 * (d + 1) * Q * x) := by
          rw [List.map_map]; rfl
        rw [hm, listSumNat_mul_left]
      have hR' : listSumNat (JR.map (fun q => R0 * (Φ q.2 - Φ q.1))) =
                 R0 * listSumNat (JR.map (fun q => Φ q.2 - Φ q.1)) := by
        have hm : JR.map (fun q => R0 * (Φ q.2 - Φ q.1)) =
                  (JR.map (fun q => Φ q.2 - Φ q.1)).map (fun x => R0 * x) := by
          rw [List.map_map]; rfl
        rw [hm, listSumNat_mul_left]
      rwa [hL, hR'] at h1
    have hΦ_sum := disjoint_intervals_sum_mono_le Φ hΦ_mono R0 (2 * R0) (by omega) JR hdisjJ
      (fun q hq => let h := hLR_props q (hsubJ q hq); ⟨h.1, h.2.1, h.2.2.1⟩)
    have htot : 48 * (d + 1) * Q * listSumLen JR ≤ R0 * (3 * (d + 1) * Q) := by
      have h1 : Φ (2 * R0) - Φ R0 ≤ 3 * (d + 1) * Q := by
        have : 2 * d * Q + 1 ≤ 3 * (d + 1) * Q := by
          have h1' : 3 * (d + 1) * Q = 3 * d * Q + 3 * Q := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
          have h2' : 2 * d * Q ≤ 3 * d * Q := Nat.mul_le_mul_right Q (Nat.mul_le_mul_right d (by omega))
          omega
        exact Nat.le_trans hΦ_range this
      exact Nat.le_trans hsum_step (Nat.mul_le_mul_left R0 (Nat.le_trans hΦ_sum h1))
    have hfac : 16 * listSumLen JR ≤ R0 := by
      have hpos : 0 < 3 * (d + 1) * Q := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hQ_pos
      have heq : 48 * (d + 1) * Q * listSumLen JR = (3 * (d + 1) * Q) * (16 * listSumLen JR) := by
        calc 48 * (d + 1) * Q * listSumLen JR = 48 * ((d + 1) * Q * listSumLen JR) := by ac_rfl
          _ = (3 * 16) * ((d + 1) * Q * listSumLen JR) := rfl
          _ = (3 * (d + 1) * Q) * (16 * listSumLen JR) := by ac_rfl
      have heqR : R0 * (3 * (d + 1) * Q) = (3 * (d + 1) * Q) * R0 := Nat.mul_comm _ _
      rw [heq, heqR] at htot
      exact Nat.le_of_mul_le_mul_left htot hpos
    change countRange E_R (2 * R0) ≤ 3 * listSumLen JR at hvit
    omega
  -- Vitali bound for left-bad radii
  have hEL_bound : 16 * countRange E_L (2 * R0) ≤ 3 * R0 := by
    let LL := buildIntervals lInt (2 * R0)
    have hLL_props : ∀ q ∈ LL, R0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 2 * R0 ∧
        48 * (d + 1) * Q * (q.2 - q.1) < R0 * (Φ q.2 - Φ q.1) := by
      intro q hq
      obtain ⟨t, _, hft⟩ := (buildIntervals_mem_iff lInt (2 * R0) q).mp hq
      simp only [lInt] at hft
      split at hft
      · rename_i ht_rng
        cases hfb : findBadStep (lPred t) (t - R0) with
        | none => rw [hfb] at hft; cases hft
        | some h =>
            rw [hfb] at hft
            have hqeq : q = (t - h, t) := (Option.some.inj hft).symm
            subst hqeq
            obtain ⟨h1, h2, h3⟩ := findBadStep_some hfb
            have h3' := of_decide_eq_true h3
            have hsub : t - (t - h) = h := by omega
            refine ⟨by omega, by omega, by omega, ?_⟩
            rwa [hsub]
      · cases hft
    have hvit := vitali_covering_bound (2 * R0) E_L LL
      (fun q hq => (hLL_props q hq).2.1)
      (fun u hu hEu => by
        cases hfu : lInt (u + 1) with
        | none => simp [E_L, hfu] at hEu
        | some q =>
            have hu1 : u + 1 < 2 * R0 := by
              simp only [lInt] at hfu; split at hfu
              · rename_i h; exact h.2
              · cases hfu
            have hqLL : q ∈ LL := (buildIntervals_mem_iff lInt (2 * R0) q).mpr ⟨u + 1, hu1, hfu⟩
            have hq2 : q.2 = u + 1 := by
              simp only [lInt] at hfu
              split at hfu
              · cases hfb : findBadStep (lPred (u + 1)) ((u + 1) - R0) with
                | none => rw [hfb] at hfu; cases hfu
                | some h =>
                    rw [hfb] at hfu
                    have := (Option.some.inj hfu).symm; subst this; rfl
              · cases hfu
            have hlt := (hLL_props q hqLL).2.1
            exact ⟨q, hqLL, by omega, by omega⟩)
    obtain ⟨hsubJ, hdisjJ, _⟩ := vitaliSelect_props LL (fun q hq => (hLL_props q hq).2.1)
    let JL := vitaliSelect LL
    have hsum_step : 48 * (d + 1) * Q * listSumLen JL ≤
        R0 * listSumNat (JL.map (fun q => Φ q.2 - Φ q.1)) := by
      have h1 : listSumNat (JL.map (fun q => 48 * (d + 1) * Q * (q.2 - q.1))) ≤
                listSumNat (JL.map (fun q => R0 * (Φ q.2 - Φ q.1))) :=
        listSumNat_le_of_map JL _ _ (fun q hq => Nat.le_of_lt (hLL_props q (hsubJ q hq)).2.2.2)
      have hL : listSumNat (JL.map (fun q => 48 * (d + 1) * Q * (q.2 - q.1))) =
                48 * (d + 1) * Q * listSumLen JL := by
        unfold listSumLen
        have hm : JL.map (fun q => 48 * (d + 1) * Q * (q.2 - q.1)) =
                  (JL.map (fun q => q.2 - q.1)).map (fun x => 48 * (d + 1) * Q * x) := by
          rw [List.map_map]; rfl
        rw [hm, listSumNat_mul_left]
      have hR' : listSumNat (JL.map (fun q => R0 * (Φ q.2 - Φ q.1))) =
                 R0 * listSumNat (JL.map (fun q => Φ q.2 - Φ q.1)) := by
        have hm : JL.map (fun q => R0 * (Φ q.2 - Φ q.1)) =
                  (JL.map (fun q => Φ q.2 - Φ q.1)).map (fun x => R0 * x) := by
          rw [List.map_map]; rfl
        rw [hm, listSumNat_mul_left]
      rwa [hL, hR'] at h1
    have hΦ_sum := disjoint_intervals_sum_mono_le Φ hΦ_mono R0 (2 * R0) (by omega) JL hdisjJ
      (fun q hq => let h := hLL_props q (hsubJ q hq); ⟨h.1, h.2.1, h.2.2.1⟩)
    have htot : 48 * (d + 1) * Q * listSumLen JL ≤ R0 * (3 * (d + 1) * Q) := by
      have h1 : Φ (2 * R0) - Φ R0 ≤ 3 * (d + 1) * Q := by
        have : 2 * d * Q + 1 ≤ 3 * (d + 1) * Q := by
          have h1' : 3 * (d + 1) * Q = 3 * d * Q + 3 * Q := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
          have h2' : 2 * d * Q ≤ 3 * d * Q := Nat.mul_le_mul_right Q (Nat.mul_le_mul_right d (by omega))
          omega
        exact Nat.le_trans hΦ_range this
      exact Nat.le_trans hsum_step (Nat.mul_le_mul_left R0 (Nat.le_trans hΦ_sum h1))
    have hfac : 16 * listSumLen JL ≤ R0 := by
      have hpos : 0 < 3 * (d + 1) * Q := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hQ_pos
      have heq : 48 * (d + 1) * Q * listSumLen JL = (3 * (d + 1) * Q) * (16 * listSumLen JL) := by
        calc 48 * (d + 1) * Q * listSumLen JL = 48 * ((d + 1) * Q * listSumLen JL) := by ac_rfl
          _ = (3 * 16) * ((d + 1) * Q * listSumLen JL) := rfl
          _ = (3 * (d + 1) * Q) * (16 * listSumLen JL) := by ac_rfl
      have heqR : R0 * (3 * (d + 1) * Q) = (3 * (d + 1) * Q) * R0 := Nat.mul_comm _ _
      rw [heq, heqR] at htot
      exact Nat.le_of_mul_le_mul_left htot hpos
    change countRange E_L (2 * R0) ≤ 3 * listSumLen JL at hvit
    omega
  -- Pigeonhole inside the interior window `[R0 + R0 / 4, 2 * R0 - R0 / 4)`!
  let lo := R0 + R0 / 4
  let hi := 2 * R0 - R0 / 4
  have hgood_exists : ∃ t, lo ≤ t ∧ t < hi ∧ E_R t = false ∧ E_L (t - 1) = false := by
    apply Classical.byContradiction; intro hno
    let W : Nat → Bool := fun t => decide (lo ≤ t ∧ t < hi)
    have hW_card : countRange W (2 * R0) = hi - lo := by
      have haux : ∀ m, countRange W m = if lo ≤ m then min m hi - lo else 0 := by
        intro m; induction m with
        | zero => simp [countRange]
        | succ k ih =>
            simp only [countRange, ih]
            by_cases h1 : lo ≤ k ∧ k < hi
            · have hWk : W k = true := decide_eq_true h1
              rw [hWk]; simp only [↓reduceIte]
              have hlo1 : lo ≤ k := h1.1
              have hlo2 : lo ≤ k + 1 := by omega
              have hm1 : min k hi = k := by omega
              have hm2 : min (k + 1) hi = k + 1 := by omega
              simp only [hlo1, hlo2, hm1, hm2, ↓reduceIte]; omega
            · have hWk : W k = false := decide_eq_false h1
              rw [hWk]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              by_cases hlo : lo ≤ k
              · have hlo' : lo ≤ k + 1 := by omega
                have hm1 : min k hi = hi := by omega
                have hm2 : min (k + 1) hi = hi := by omega
                simp only [hlo, hlo', hm1, hm2, ↓reduceIte]
              · by_cases hlo' : lo ≤ k + 1
                · have hkeq : k + 1 = lo := by omega
                  have hm2 : min (k + 1) hi = lo := by omega
                  simp only [hlo, hlo', hm2, ↓reduceIte, Nat.sub_self]
                · simp only [hlo, hlo', ↓reduceIte]
      rw [haux (2 * R0)]; simp only [show lo ≤ 2 * R0 by omega, ↓reduceIte]
      have hm : min (2 * R0) hi = hi := by omega
      rw [hm]
    have hEL_shift : countRange (fun t => if 0 < t then E_L (t - 1) else false) (2 * R0) ≤ countRange E_L (2 * R0) := by
      have hshift : ∀ r, countRange (fun t => if 0 < t then E_L (t - 1) else false) (r + 1) = countRange E_L r := by
        intro r; induction r with
        | zero => simp [countRange]
        | succ s ihs =>
            change countRange (fun t => if 0 < t then E_L (t - 1) else false) (s + 1) +
              (if (if 0 < s + 1 then E_L (s + 1 - 1) else false) = true then 1 else 0) =
              countRange E_L s + (if E_L s = true then 1 else 0)
            rw [ihs]
            have hpos : 0 < s + 1 := by omega
            have hsub : s + 1 - 1 = s := by omega
            simp only [hpos, ↓reduceIte, hsub]
      have heq2 : 2 * R0 = (2 * R0 - 1) + 1 := by omega
      rw [heq2, hshift (2 * R0 - 1)]
      simp only [countRange]; cases E_L (2 * R0 - 1) <;> simp <;> omega
    have hcov_W : countRange W (2 * R0) ≤
        countRange E_R (2 * R0) + countRange (fun t => if 0 < t then E_L (t - 1) else false) (2 * R0) := by
      rw [countRange_eq_sumRangeNat, countRange_eq_sumRangeNat, countRange_eq_sumRangeNat, ← sumRangeNat_add]
      apply sumRangeNat_le; intro t _
      by_cases hWt : W t = true
      · have htr : lo ≤ t ∧ t < hi := of_decide_eq_true hWt
        have htpos : 0 < t := by omega
        simp only [hWt, htpos, ↓reduceIte]
        cases hR1 : E_R t with
        | true => simp
        | false =>
            cases hL1 : E_L (t - 1) with
            | true => simp
            | false => exact (hno ⟨t, htr.1, htr.2, hR1, hL1⟩).elim
      · simp [hWt]
    omega
  obtain ⟨t, ht_lo, ht_hi, hR_good, hL_good⟩ := hgood_exists
  refine ⟨t, by omega, by omega, ?_⟩
  -- Helper converting `R0 * (Φ b - Φ a) ≤ 48 * (d + 1) * Q * h` (for `h > 0`) to `R * g b ≤ (R + 200 * (d + 1) * h) * g a`
  have hlog_to_lin : ∀ (a b h : Nat), a ≤ b → 0 < h → 100 * (d + 1) * h ≤ R →
      R0 * (Φ b - Φ a) ≤ 48 * (d + 1) * Q * h →
      R * g b ≤ (R + 200 * (d + 1) * h) * g a := by
    intro a b h hab hh0 hh hΦ_diff
    let m := Φ b - Φ a
    have hm_le : m + 1 ≤ Q := by
      have h100 : 100 * ((d + 1) * h) ≤ 2 * R0 + 1 := by
        have e : 100 * (d + 1) * h = 100 * ((d + 1) * h) := by ac_rfl
        omega
      have h2' : 48 * ((d + 1) * h) + 1 ≤ R0 := by omega
      have h3' : 48 * (d + 1) * Q * h + R0 ≤ R0 * Q := by
        have hq1 : R0 ≤ Q := by omega
        have : (48 * ((d + 1) * h) + 1) * Q ≤ R0 * Q := Nat.mul_le_mul_right Q h2'
        rw [Nat.add_mul, Nat.one_mul] at this
        have heq : 48 * (d + 1) * Q * h = 48 * ((d + 1) * h) * Q := by ac_rfl
        omega
      have h4' : R0 * (m + 1) ≤ R0 * Q := by
        change R0 * m ≤ 48 * (d + 1) * Q * h at hΦ_diff
        rw [Nat.mul_add, Nat.mul_one]; omega
      exact Nat.le_of_mul_le_mul_left h4' (by omega)
    have hpow_le : (g b * Q) ^ Q ≤ (g a * (Q + (m + 1))) ^ Q := by
      have h1 : g b ^ Q < 2 ^ (Φ b + 1) := lt_pow_two_log2Scaled_succ Q (g b)
      have h2 : 2 ^ Φ a ≤ g a ^ Q := pow_two_log2Scaled_le (hg_pos a)
      have hΦeq : Φ b + 1 = Φ a + (m + 1) := by have := hΦ_mono a b hab; omega
      have h3 : g b ^ Q ≤ g a ^ Q * 2 ^ (m + 1) := by
        rw [hΦeq, Nat.pow_add] at h1
        exact Nat.le_trans (Nat.le_of_lt h1) (Nat.mul_le_mul_right _ h2)
      have ham := pow_two_mul_pow_le_add_pow hm_le
      calc (g b * Q) ^ Q = g b ^ Q * Q ^ Q := Nat.mul_pow _ _ _
        _ ≤ (g a ^ Q * 2 ^ (m + 1)) * Q ^ Q := Nat.mul_le_mul_right _ h3
        _ = g a ^ Q * (Q ^ Q * 2 ^ (m + 1)) := by ac_rfl
        _ ≤ g a ^ Q * (Q + (m + 1)) ^ Q := Nat.mul_le_mul_left _ ham
        _ = (g a * (Q + (m + 1))) ^ Q := (Nat.mul_pow _ _ _).symm
    have hlin : g b * Q ≤ g a * (Q + (m + 1)) := nat_le_of_pow_le_pow hQ_pos hpow_le
    have hRm : R * (m + 1) ≤ 200 * (d + 1) * h * Q := by
      have hR3 : R ≤ 3 * R0 := by omega
      have h1 : R0 * (R * m) ≤ R0 * (144 * (d + 1) * h * Q) := by
        calc R0 * (R * m) = R * (R0 * m) := by ac_rfl
          _ ≤ (3 * R0) * (48 * (d + 1) * Q * h) := Nat.mul_le_mul hR3 hΦ_diff
          _ = (3 * 48) * (R0 * ((d + 1) * h * Q)) := by ac_rfl
          _ = 144 * (R0 * ((d + 1) * h * Q)) := rfl
          _ = R0 * (144 * (d + 1) * h * Q) := by ac_rfl
      have h2 : R * m ≤ 144 * (d + 1) * h * Q := Nat.le_of_mul_le_mul_left h1 (by omega)
      have h3 : R ≤ Q := by omega
      have h4 : 1 ≤ (d + 1) * h := Nat.mul_pos (by omega) hh0
      have h5 : Q ≤ 56 * (d + 1) * h * Q := by
        have : 1 ≤ 56 * ((d + 1) * h) := by omega
        calc Q = 1 * Q := (Nat.one_mul Q).symm
          _ ≤ (56 * ((d + 1) * h)) * Q := Nat.mul_le_mul_right Q this
          _ = 56 * (d + 1) * h * Q := by ac_rfl
      rw [Nat.mul_add, Nat.mul_one]
      have h144 : 144 * (d + 1) * h * Q + 56 * (d + 1) * h * Q = 200 * (d + 1) * h * Q := by
        have e1 : 144 * (d + 1) * h * Q = 144 * ((d + 1) * h * Q) := by ac_rfl
        have e2 : 56 * (d + 1) * h * Q = 56 * ((d + 1) * h * Q) := by ac_rfl
        have e3 : 200 * (d + 1) * h * Q = 200 * ((d + 1) * h * Q) := by ac_rfl
        rw [e1, e2, e3]; omega
      omega
    have hQ_mul : Q * (R * g b) ≤ Q * ((R + 200 * (d + 1) * h) * g a) := by
      calc Q * (R * g b) = R * (g b * Q) := by ac_rfl
        _ ≤ R * (g a * (Q + (m + 1))) := Nat.mul_le_mul_left R hlin
        _ = g a * (R * Q + R * (m + 1)) := by
            calc R * (g a * (Q + (m + 1)))
                = (g a * R) * (Q + (m + 1)) := by ac_rfl
              _ = (g a * R) * Q + (g a * R) * (m + 1) := Nat.mul_add _ _ _
              _ = g a * (R * Q) + g a * (R * (m + 1)) := by congr 1 <;> ac_rfl
              _ = g a * (R * Q + R * (m + 1)) := (Nat.mul_add _ _ _).symm
        _ ≤ g a * (R * Q + 200 * (d + 1) * h * Q) := Nat.mul_le_mul_left (g a) (Nat.add_le_add_left hRm _)
        _ = Q * ((R + 200 * (d + 1) * h) * g a) := by
            rw [Nat.add_mul R, Nat.mul_add (g a), Nat.mul_add Q]; congr 1 <;> ac_rfl
    exact Nat.le_of_mul_le_mul_left hQ_mul hQ_pos
  intro h hh
  have hh' : 100 * (d + 1) * h ≤ R := hh
  by_cases hh0 : h = 0
  · subst hh0; simp
  · have hh_lt : h ≤ R0 / 4 := by
      have : 100 * h ≤ 100 * (d + 1) * h := by
        have : 1 ≤ d + 1 := by omega
        calc 100 * h = 100 * 1 * h := by simp
          _ ≤ 100 * (d + 1) * h := Nat.mul_le_mul_right h (Nat.mul_le_mul_left 100 this)
      omega
    constructor
    · apply hlog_to_lin t (t + h) h (by omega) (by omega) hh'
      have hnone : findBadStep (rPred t) (2 * R0 - t) = none := by
        have hrng : R0 ≤ t ∧ t < 2 * R0 := by omega
        simp only [E_R, rInt] at hR_good
        rw [ite_eq_left_of_eq_true _ _ (eq_true hrng)] at hR_good
        cases hfb : findBadStep (rPred t) (2 * R0 - t) with
        | none => rfl
        | some _ => rw [hfb] at hR_good; cases hR_good
      have hf := findBadStep_none hnone h (by omega) (by omega)
      simp only [rPred, decide_eq_false_iff_not] at hf; omega
    · apply hlog_to_lin (t - h) t h (by omega) (by omega) hh'
      have hnone : findBadStep (lPred t) (t - R0) = none := by
        have ht1 : t - 1 + 1 = t := by omega
        have hrng : R0 < t ∧ t < 2 * R0 := by omega
        simp only [E_L, ht1, lInt] at hL_good
        rw [ite_eq_left_of_eq_true _ _ (eq_true hrng)] at hL_good
        cases hfb : findBadStep (lPred t) (t - R0) with
        | none => rfl
        | some _ => rw [hfb] at hL_good; cases hL_good
      have hf := findBadStep_none hnone h (by omega) (by omega)
      simp only [lPred, decide_eq_false_iff_not] at hf; omega

/-! ## 4. Regular Bohr Convolution Smoothing & 3-AP Density Transfer (`B03` Killer C) -/

/-- Exact indicator convolution `(1_A * 1_B)(x) = |{y ∈ ℤ/Nℤ : y ∈ B ∧ x - y ∈ A}|` on `ℤ/Nℤ`. -/
def convBool (N : Nat) (A B : Nat → Bool) (x : Nat) : Nat :=
  countRange (fun y => B y && A (subMod N x y)) N

/-- Exact 3-AP count `T_3(A)` on `ℤ/Nℤ`: `|{(x, d) ∈ (ℤ/Nℤ)² : x, x + d, x + 2d ∈ A}|`. -/
def threeAPCountZ (N : Nat) (A : Nat → Bool) : Nat :=
  sumRangeNat (fun x =>
    countRange (fun d => A x && A (addMod N x d) && A (addMod N x (2 * d))) N) N

/-- **Regular Bohr Convolution Smoothing Theorem (`regular_bohr_convolution_smoothing`):**
    If `B = B(Γ, t)` is a regular Bohr set at scale `R` and `B' = B(Γ, h)` is a narrow Bohr set
    (`100 (d + 1) h ≤ R`), then the smoothed indicator `1_B * 1_{B'}` agrees with `|B'| · 1_B`
    outside the thin annulus `B(Γ, t + h) \ B(Γ, t - h)`, with exact `L¹` error:
      `R * ∑_{x ∈ ℤ/Nℤ} |(1_B * 1_{B'})(x) - |B'| · 1_B(x)| ≤ 400 (d + 1) h |B| |B'|`. -/
theorem regular_bohr_convolution_smoothing (N : Nat) (hN : 0 < N)
    (freqs : List Nat) (R t h : Nat)
    (hreg : IsRegularBohr N freqs R t)
    (hh : 100 * (freqs.length + 1) * h ≤ R) :
    let B  := BohrSet N freqs t
    let B' := BohrSet N freqs h
    R * sumRangeNat (fun x =>
      Int.natAbs ((convBool N B B' x : Int) - (bohrCard N freqs h : Int) * (if B x then 1 else 0))) N ≤
    400 * (freqs.length + 1) * h * bohrCard N freqs t * bohrCard N freqs h := by
  intro B B'
  have hreg_h := hreg.2.2 h hh
  have hth : h ≤ t := by
    have h100 : 100 * h ≤ R := by
      have h1 : 1 ≤ freqs.length + 1 := by omega
      have h2 : 100 * h ≤ 100 * (freqs.length + 1) * h := by
        calc 100 * h = 100 * 1 * h := by simp
          _ ≤ 100 * (freqs.length + 1) * h := Nat.mul_le_mul_right h (Nat.mul_le_mul_left 100 h1)
      exact Nat.le_trans h2 hh
    have ht_ge := hreg.1; omega
  have hpt : ∀ x, x < N →
      Int.natAbs ((convBool N B B' x : Int) - (bohrCard N freqs h : Int) * (if B x then 1 else 0)) ≤
      bohrCard N freqs h * (if BohrSet N freqs (t + h) x && !BohrSet N freqs (t - h) x then 1 else 0) := by
    intro x hx
    have hle_B' : convBool N B B' x ≤ bohrCard N freqs h :=
      countRange_mono (fun y _ hy => (Bool.and_eq_true _ _).mp hy |>.1)
    by_cases hin : BohrSet N freqs (t - h) x = true
    · have hB : B x = true := bohr_mono (by omega : t - h ≤ t) hin
      have hfull : convBool N B B' x = bohrCard N freqs h := by
        unfold convBool bohrCard
        apply countRange_congr; intro y _
        cases hB'y : B' y
        · change (false && _) = B' y; rw [hB'y]; rfl
        · change (true && B (subMod N x y)) = B' y
          rw [hB'y, Bool.true_and]
          have hsub := bohr_sub_mem hN hin hB'y
          exact bohr_mono (by omega : t - h + h ≤ t) hsub
      rw [hfull, hB]; simp
    · have hinf : BohrSet N freqs (t - h) x = false := by
        cases h1 : BohrSet N freqs (t - h) x with
        | true => exact (hin h1).elim
        | false => rfl
      by_cases hout : BohrSet N freqs (t + h) x = true
      · rw [hout, hinf]; simp only [Bool.not_false, Bool.and_true, ↓reduceIte, Nat.mul_one]
        cases hBx : B x <;> simp only [↓reduceIte, Bool.false_eq_true, Int.mul_zero, Int.mul_one] <;> omega
      · have houtf : BohrSet N freqs (t + h) x = false := by
          cases h1 : BohrSet N freqs (t + h) x with
          | true => exact (hout h1).elim
          | false => rfl
        have hB : B x = false := by
          cases h1 : B x with
          | false => rfl
          | true => exact (hout (bohr_mono (by omega : t ≤ t + h) h1)).elim
        have hzero : convBool N B B' x = 0 := by
          unfold convBool
          have h0 : countRange (fun _ => false) N = 0 := by
            rw [countRange_eq_sumRangeNat]; simp [sumRangeNat_zero]
          rw [← h0]; apply countRange_congr; intro y _
          cases hB'y : B' y
          · simp
          · cases hBsub : B (subMod N x y)
            · simp
            · exfalso
              have hadd := bohr_add_mem hN hBsub hB'y
              rw [addMod_subMod_cancel hN hx] at hadd
              exact hout hadd
        rw [hzero, hB, houtf]; simp
  have hann : countRange (fun x => BohrSet N freqs (t + h) x && !BohrSet N freqs (t - h) x) N =
      bohrCard N freqs (t + h) - bohrCard N freqs (t - h) := by
    have hsplit : ∀ m, countRange (fun x => BohrSet N freqs (t + h) x && !BohrSet N freqs (t - h) x) m +
        countRange (BohrSet N freqs (t - h)) m = countRange (BohrSet N freqs (t + h)) m := by
      intro m; induction m with
      | zero => simp [countRange]
      | succ k ih =>
          simp only [countRange]
          by_cases h1 : BohrSet N freqs (t - h) k = true
          · have h2 := bohr_mono (by omega : t - h ≤ t + h) h1
            simp only [h1, h2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; omega
          · have h1f : BohrSet N freqs (t - h) k = false := by
              cases h0 : BohrSet N freqs (t - h) k with
              | false => rfl
              | true => exact (h1 h0).elim
            by_cases h2 : BohrSet N freqs (t + h) k = true
            · simp only [h1f, h2, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]; omega
            · have h2f : BohrSet N freqs (t + h) k = false := by
                cases h0 : BohrSet N freqs (t + h) k with
                | false => rfl
                | true => exact (h2 h0).elim
              simp only [h1f, h2f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
    have hN' := hsplit N; unfold bohrCard; omega
  have hsum_le : sumRangeNat (fun x =>
      Int.natAbs ((convBool N B B' x : Int) - (bohrCard N freqs h : Int) * (if B x then 1 else 0))) N ≤
      bohrCard N freqs h * (bohrCard N freqs (t + h) - bohrCard N freqs (t - h)) := by
    calc sumRangeNat _ N
        ≤ sumRangeNat (fun x => bohrCard N freqs h *
            (if BohrSet N freqs (t + h) x && !BohrSet N freqs (t - h) x then 1 else 0)) N :=
          sumRangeNat_le hpt
      _ = bohrCard N freqs h * countRange (fun x => BohrSet N freqs (t + h) x && !BohrSet N freqs (t - h) x) N := by
          rw [sumRangeNat_mul_left, countRange_eq_sumRangeNat]
      _ = bohrCard N freqs h * (bohrCard N freqs (t + h) - bohrCard N freqs (t - h)) := by rw [hann]
  -- From regularity: `R * (|B(t+h)| - |B(t-h)|) ≤ 400 (d + 1) h |B(t)|`!
  have hdiff_le : R * (bohrCard N freqs (t + h) - bohrCard N freqs (t - h)) ≤
      400 * (freqs.length + 1) * h * bohrCard N freqs t := by
    have h1 := hreg_h.1
    have h2 := hreg_h.2
    have hm1 : bohrCard N freqs (t - h) ≤ bohrCard N freqs t := bohrCard_mono (by omega)
    have hm2 : bohrCard N freqs t ≤ bohrCard N freqs (t + h) := bohrCard_mono (by omega)
    rw [Nat.add_mul] at h1 h2
    have hsub1 : R * (bohrCard N freqs (t + h) - bohrCard N freqs t) ≤
        200 * (freqs.length + 1) * h * bohrCard N freqs t := by
      rw [Nat.mul_sub]; omega
    have hsub2 : R * (bohrCard N freqs t - bohrCard N freqs (t - h)) ≤
        200 * (freqs.length + 1) * h * bohrCard N freqs t := by
      have h2' : 200 * (freqs.length + 1) * h * bohrCard N freqs (t - h) ≤
                 200 * (freqs.length + 1) * h * bohrCard N freqs t :=
        Nat.mul_le_mul_left _ hm1
      rw [Nat.mul_sub]; omega
    have hadd : bohrCard N freqs (t + h) - bohrCard N freqs (t - h) =
        (bohrCard N freqs (t + h) - bohrCard N freqs t) + (bohrCard N freqs t - bohrCard N freqs (t - h)) := by omega
    rw [hadd, Nat.mul_add]
    have h400 : 200 * (freqs.length + 1) * h * bohrCard N freqs t +
                200 * (freqs.length + 1) * h * bohrCard N freqs t =
                400 * (freqs.length + 1) * h * bohrCard N freqs t := by
      have e1 : 200 * (freqs.length + 1) * h * bohrCard N freqs t = 200 * ((freqs.length + 1) * h * bohrCard N freqs t) := by ac_rfl
      have e2 : 400 * (freqs.length + 1) * h * bohrCard N freqs t = 400 * ((freqs.length + 1) * h * bohrCard N freqs t) := by ac_rfl
      rw [e1, e2]; omega
    omega
  calc R * sumRangeNat _ N
      ≤ R * (bohrCard N freqs h * (bohrCard N freqs (t + h) - bohrCard N freqs (t - h))) :=
        Nat.mul_le_mul_left R hsum_le
    _ = (R * (bohrCard N freqs (t + h) - bohrCard N freqs (t - h))) * bohrCard N freqs h := by ac_rfl
    _ ≤ (400 * (freqs.length + 1) * h * bohrCard N freqs t) * bohrCard N freqs h :=
        Nat.mul_le_mul_right _ hdiff_le

/-- **Regular Bohr Shift Density Transfer (`regular_bohr_shift_density_transfer`):**
    If `A ⊆ B(Γ, t)` where `B(Γ, t)` is regular at scale `R` and `B' = B(Γ, h)` (`100 (d+1) h ≤ R`),
    then averaging `|A ∩ (x + B')|` over `x ∈ B(Γ, t)` preserves `|A| · |B'|` up to `400 (d+1) h / R`!
    In particular, there exists a translate `x ∈ B(Γ, t)` carrying density `≥ α - 400 (d+1) h / R`! -/
theorem regular_bohr_shift_density_transfer (N : Nat) (hN : 0 < N)
    (freqs : List Nat) (R t h : Nat) (A : Nat → Bool)
    (hreg : IsRegularBohr N freqs R t)
    (hh : 100 * (freqs.length + 1) * h ≤ R)
    (hsub : ∀ x, x < N → A x = true → BohrSet N freqs t x = true) :
    let B  := BohrSet N freqs t
    let B' := BohrSet N freqs h
    R * Int.natAbs (
      (sumRangeNat (fun x => if B x then countRange (fun y => B' y && A (addMod N x y)) N else 0) N : Int) -
      (countRange A N * bohrCard N freqs h : Int)) ≤
    400 * (freqs.length + 1) * h * bohrCard N freqs t * bohrCard N freqs h := by
  intro B B'
  -- Exact double-counting identity:
  -- `∑_{x ∈ B} ∑_{y ∈ B'} 1_A(x + y) = ∑_{a ∈ A} convBool N B B' a`!
  have hdbl : sumRangeNat (fun x => if B x then countRange (fun y => B' y && A (addMod N x y)) N else 0) N =
              sumRangeNat (fun a => if A a then convBool N B B' a else 0) N := by
    have h1 : sumRangeNat (fun x => if B x then countRange (fun y => B' y && A (addMod N x y)) N else 0) N =
              sumRangeNat (fun x => sumRangeNat (fun y => if B x && B' y && A (addMod N x y) then 1 else 0) N) N := by
      apply sumRangeNat_congr; intro x _
      cases hBx : B x
      · simp [sumRangeNat_zero]
      · simp only [Bool.true_and, ↓reduceIte, countRange_eq_sumRangeNat]
    rw [h1, sumRangeNat_swap]
    have h2 : sumRangeNat (fun y => sumRangeNat (fun x => if B x && B' y && A (addMod N x y) then 1 else 0) N) N =
              sumRangeNat (fun y => sumRangeNat (fun a => if B (subMod N a y) && B' y && A a then 1 else 0) N) N := by
      apply sumRangeNat_congr; intro y _
      exact sumRangeNat_eq_of_bij _ _ (fun x => addMod N x y) (fun a => subMod N a y)
        (fun _ _ => addMod_lt hN _ _) (fun _ _ => subMod_lt hN _ _)
        (fun x hx => subMod_addMod_cancel hN hx) (fun a ha => addMod_subMod_cancel hN ha)
        (fun x hx => by rw [subMod_addMod_cancel hN hx])
    rw [h2, sumRangeNat_swap]
    apply sumRangeNat_congr; intro a _
    cases hAa : A a
    · simp [sumRangeNat_zero]
    · simp only [Bool.and_true, ↓reduceIte, convBool, countRange_eq_sumRangeNat]
      apply sumRangeNat_congr; intro y _
      cases B (subMod N a y) <;> cases B' y <;> rfl
  rw [hdbl]
  have hRHS_eq : (countRange A N * bohrCard N freqs h : Int) =
      sumRange (fun a => if A a then (bohrCard N freqs h : Int) * (if B a then 1 else 0) else 0) N := by
    rw [← Int.natCast_mul, countRange_eq_sumRangeNat, ← sumRangeNat_mul_right, ← sumRange_ofNat]
    apply sumRange_congr; intro a ha
    cases hAa : A a
    · simp
    · have hBa : B a = true := hsub a ha hAa
      simp [hBa]
  have hLHS_eq : (sumRangeNat (fun a => if A a then convBool N B B' a else 0) N : Int) =
      sumRange (fun a => if A a then (convBool N B B' a : Int) else 0) N := by
    rw [← sumRange_ofNat]; apply sumRange_congr; intro a _; cases A a <;> simp
  rw [hLHS_eq, hRHS_eq, ← sumRange_sub]
  have htri : ∀ (f : Nat → Int) (m : Nat),
      Int.natAbs (sumRange f m) ≤ sumRangeNat (fun i => Int.natAbs (f i)) m := by
    intro f m; induction m with
    | zero => simp [sumRange, sumRangeNat]
    | succ k ih =>
        simp only [sumRange, sumRangeNat]
        exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_right ih _)
  have hle1 : Int.natAbs (sumRange (fun a =>
      (if A a then (convBool N B B' a : Int) else 0) -
      (if A a then (bohrCard N freqs h : Int) * (if B a then 1 else 0) else 0)) N) ≤
      sumRangeNat (fun a =>
        Int.natAbs ((convBool N B B' a : Int) - (bohrCard N freqs h : Int) * (if B a then 1 else 0))) N := by
    refine Nat.le_trans (htri _ N) (sumRangeNat_le (fun a _ => ?_))
    cases A a <;> simp
  exact Nat.le_trans (Nat.mul_le_mul_left R hle1)
    (regular_bohr_convolution_smoothing N hN freqs R t h hreg hh)

/-- **Regular Bohr Local-to-Global 3-AP Density Transfer (`regular_bohr_3ap_density_transfer`):**
    If every translate `x + B'` of `A ⊆ B` carries local 3-AP count bounded below by `c` whenever
    `|A ∩ (x + B')| ≥ τ`, or conversely if `A` is 3-AP-free on `B`, then the global 3-AP count
    on `A` is bounded below by the averaged local 3-AP count across all regular Bohr translates:
      `bohrCard N freqs h * threeAPCountZ N A ≥ sum_{x ∈ B} threeAPCountZ_local(A, x + B')`
    (every local 3-AP `(x + y, d)` in `x + B'` lifts injectively to a global 3-AP in `A`
    with multiplicity at most `|B'|`!). -/
theorem regular_bohr_3ap_density_transfer (N : Nat) (hN : 0 < N)
    (freqs : List Nat) (t h : Nat) (A : Nat → Bool) :
    let B  := BohrSet N freqs t
    let B' := BohrSet N freqs h
    sumRangeNat (fun x => if B x then
      sumRangeNat (fun y => if B' y then
        countRange (fun d => B' (addMod N y d) && B' (addMod N y (2 * d)) &&
          A (addMod N x y) && A (addMod N (addMod N x y) d) && A (addMod N (addMod N x y) (2 * d))) N
      else 0) N else 0) N ≤
    bohrCard N freqs h * threeAPCountZ N A := by
  intro B B'
  have hstep1 :
      sumRangeNat (fun x => if B x then
        sumRangeNat (fun y => if B' y then
          countRange (fun d => B' (addMod N y d) && B' (addMod N y (2 * d)) &&
            A (addMod N x y) && A (addMod N (addMod N x y) d) && A (addMod N (addMod N x y) (2 * d))) N
        else 0) N else 0) N ≤
      sumRangeNat (fun x => sumRangeNat (fun y => if B' y then
        countRange (fun d => A (addMod N x y) && A (addMod N (addMod N x y) d) && A (addMod N (addMod N x y) (2 * d))) N
      else 0) N) N := by
    apply sumRangeNat_le; intro x _
    cases B x
    · exact Nat.zero_le _
    · simp only [↓reduceIte]
      apply sumRangeNat_le; intro y _
      cases B' y
      · exact Nat.le_refl 0
      · simp only [↓reduceIte]
        apply countRange_mono; intro d _ hd
        simp only [Bool.and_eq_true] at hd ⊢
        exact ⟨⟨hd.1.1.2, hd.1.2⟩, hd.2⟩
  refine Nat.le_trans hstep1 ?_
  rw [sumRangeNat_swap]
  have hinner : ∀ y, y < N →
      sumRangeNat (fun x => if B' y then
        countRange (fun d => A (addMod N x y) && A (addMod N (addMod N x y) d) && A (addMod N (addMod N x y) (2 * d))) N
      else 0) N =
      (if B' y then 1 else 0) * threeAPCountZ N A := by
    intro y _
    cases hB'y : B' y
    · simp [sumRangeNat_zero]
    · simp only [↓reduceIte, Nat.one_mul]
      unfold threeAPCountZ
      exact sumRangeNat_addMod_shift hN y (fun u =>
        countRange (fun d => A u && A (addMod N u d) && A (addMod N u (2 * d))) N)
  rw [sumRangeNat_congr hinner, sumRangeNat_mul_right, ← countRange_eq_sumRangeNat]
  exact Nat.le_refl _

/-! ## 5. Physical-Space Kelley–Meka Spectral Positivity, Sifting & All-Group Croot–Sisask `L^{2p}` -/

/-- Cyclic autocorrelation `(f * f̃)(d) = ∑_{x ∈ ℤ/Nℤ} f(x) f(x + d)` on `ℤ/Nℤ`. -/
def autoCorrZ (N : Nat) (f : Nat → Int) (d : Nat) : Int :=
  sumRange (fun x => f x * f (addMod N x d)) N

/-- Cyclic convolution `(f * g)(x) = ∑_{y ∈ ℤ/Nℤ} f(y) g(x - y)` on `ℤ/Nℤ`. -/
def convZ (N : Nat) (f g : Nat → Int) (x : Nat) : Int :=
  sumRange (fun y => f y * g (subMod N x y)) N

/-- Base-`N` `m`-tuple difference product `f(x) · ∏_{j=1}^m f(x + δ_j)`. -/
def diffTupleProd (N : Nat) (f : Nat → Int) (x : Nat) : Nat → Nat → Int
  | 0, _ => f x
  | m + 1, idx => diffTupleProd N f x m (idx / N) * f (addMod N x (idx % N))

private theorem int_pow_two (z : Int) : z ^ 2 = z * z := by
  simp [Int.pow_succ]

private theorem int_mul_self_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -z := by omega
    have hnn := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at hnn

private theorem sumRange_mul_split (G : Nat → Int) (a b : Nat) (_hb : 0 < b) :
    sumRange G (a * b) = sumRange (fun q => sumRange (fun r => G (q * b + r)) b) a := by
  rw [← sumRange_prod]
  apply sumRange_congr; intro p _
  have h := Nat.div_add_mod p b
  rw [Nat.mul_comm b (p / b)] at h
  rw [h]

/-- Exact Kelley–Meka Physical-Space Sum-of-Squares Identity (ALL `m : Nat`, even & odd `m + 1`!):
    `∑_{d ∈ ℤ/Nℤ} (autoCorrZ N f d)^(m + 1) = ∑_{Δ ∈ (ℤ/Nℤ)^m} (∑_{x ∈ ℤ/Nℤ} f(x) ∏_{j=1}^m f(x + Δ_j))²`. -/
theorem kelley_meka_spectral_sos_identity (N : Nat) (hN : 0 < N) (f : Nat → Int) (m : Nat) :
    sumRange (fun d => (autoCorrZ N f d) ^ (m + 1)) N =
    sumRange (fun idx => (sumRange (fun x => diffTupleProd N f x m idx) N) ^ 2) (N ^ m) := by
  -- Step 1: For EVERY fixed `d < N`, `∑_{idx < N^m} ∑_{x < N} P(x, idx) P(x+d, idx) = (autoCorrZ N f d)^(m+1)`!
  have hfiber : ∀ (k d : Nat), d < N →
      sumRange (fun idx => sumRange (fun x => diffTupleProd N f x k idx * diffTupleProd N f (addMod N x d) k idx) N) (N ^ k) =
      (autoCorrZ N f d) ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro d _
        simp only [Nat.pow_zero, sumRange, Int.zero_add, diffTupleProd, Int.pow_succ, Int.pow_zero, Int.one_mul]
        rfl
    | succ r ih =>
        intro d hd
        rw [Nat.pow_succ, sumRange_mul_split _ (N ^ r) N hN]
        have hstep : ∀ q, q < N ^ r →
            sumRange (fun δ => sumRange (fun x =>
              (diffTupleProd N f x r q * f (addMod N x δ)) *
              (diffTupleProd N f (addMod N x d) r q * f (addMod N (addMod N x d) δ))) N) N =
            sumRange (fun x => diffTupleProd N f x r q * diffTupleProd N f (addMod N x d) r q) N *
            autoCorrZ N f d := by
          intro q _
          rw [sumRange_swap, ← sumRange_mul_right]
          apply sumRange_congr; intro x _
          have hpull : sumRange (fun δ => (diffTupleProd N f x r q * f (addMod N x δ)) *
              (diffTupleProd N f (addMod N x d) r q * f (addMod N (addMod N x d) δ))) N =
              sumRange (fun δ => (diffTupleProd N f x r q * diffTupleProd N f (addMod N x d) r q) *
                (f (addMod N x δ) * f (addMod N (addMod N x δ) d))) N :=
            sumRange_congr (fun δ _ => by
              have hcomm : addMod N (addMod N x d) δ = addMod N (addMod N x δ) d := by
                rw [addMod_assoc, addMod_comm N d δ, ← addMod_assoc]
              rw [hcomm]; ac_rfl)
          rw [hpull, sumRange_mul_left]; congr 1
          unfold autoCorrZ
          have hsh := sumRange_addMod_shift hN x (fun u => f u * f (addMod N u d))
          rw [← hsh]
          exact sumRange_congr (fun δ _ => by rw [addMod_comm N δ x])
        have hcongr : sumRange (fun q => sumRange (fun δ =>
            sumRange (fun x => diffTupleProd N f x (r + 1) (q * N + δ) *
              diffTupleProd N f (addMod N x d) (r + 1) (q * N + δ)) N) N) (N ^ r) =
            sumRange (fun q => sumRange (fun x => diffTupleProd N f x r q * diffTupleProd N f (addMod N x d) r q) N *
              autoCorrZ N f d) (N ^ r) := by
          apply sumRange_congr; intro q hq
          rw [← hstep q hq]
          apply sumRange_congr; intro δ hδ
          have hd1 : (q * N + δ) / N = q := by
            rw [Nat.mul_comm q N, Nat.mul_add_div hN, Nat.div_eq_of_lt hδ, Nat.add_zero]
          have hm1 : (q * N + δ) % N = δ := by
            rw [Nat.mul_comm q N, Nat.mul_add_mod, Nat.mod_eq_of_lt hδ]
          simp only [diffTupleProd, hd1, hm1]
        rw [hcongr, sumRange_mul_right, ih d hd]; exact (Int.pow_succ (autoCorrZ N f d) (r + 1)).symm
  -- Step 2: Expand RHS squares and reindex `y = addMod N x d`!
  symm
  calc sumRange (fun idx => (sumRange (fun x => diffTupleProd N f x m idx) N) ^ 2) (N ^ m)
      = sumRange (fun idx => sumRange (fun x => sumRange (fun y =>
          diffTupleProd N f x m idx * diffTupleProd N f y m idx) N) N) (N ^ m) := by
        apply sumRange_congr; intro idx _
        rw [int_pow_two, ← sumRange_mul_right]
        exact sumRange_congr (fun x _ => (sumRange_mul_left _ _ _).symm)
    _ = sumRange (fun idx => sumRange (fun x => sumRange (fun d =>
          diffTupleProd N f x m idx * diffTupleProd N f (addMod N x d) m idx) N) N) (N ^ m) := by
        apply sumRange_congr; intro idx _; apply sumRange_congr; intro x _
        have hsh := sumRange_addMod_shift hN x (fun y => diffTupleProd N f x m idx * diffTupleProd N f y m idx)
        rw [← hsh]
        exact sumRange_congr (fun d _ => by rw [addMod_comm N d x])
    _ = sumRange (fun idx => sumRange (fun d => sumRange (fun x =>
          diffTupleProd N f x m idx * diffTupleProd N f (addMod N x d) m idx) N) N) (N ^ m) := by
        apply sumRange_congr; intro idx _; exact sumRange_swap _ N N
    _ = sumRange (fun d => sumRange (fun idx => sumRange (fun x =>
          diffTupleProd N f x m idx * diffTupleProd N f (addMod N x d) m idx) N) (N ^ m)) N :=
        sumRange_swap _ (N ^ m) N
    _ = sumRange (fun d => (autoCorrZ N f d) ^ (m + 1)) N :=
        sumRange_congr (fun d hd => hfiber m d hd)

/-- **Physical-Space Kelley–Meka Spectral Positivity Theorem (`kelley_meka_spectral_positivity_zmod`):**
    For EVERY `N > 0`, EVERY `f : Nat → Int`, and EVERY `k ≥ 1` (BOTH even AND odd `k`!):
      `0 ≤ ∑_{d ∈ ℤ/Nℤ} (autoCorrZ N f d) ^ k`. -/
theorem kelley_meka_spectral_positivity_zmod (N : Nat) (hN : 0 < N) (f : Nat → Int)
    (k : Nat) (hk : 1 ≤ k) :
    0 ≤ sumRange (fun d => (autoCorrZ N f d) ^ k) N := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [kelley_meka_spectral_sos_identity N hN f m]
  apply sumRange_nonneg; intro idx _
  rw [int_pow_two]
  exact int_mul_self_nonneg _

/-- Exact pure-`Int` Cauchy–Schwarz inequality on `[0, N)`. -/
theorem int_cauchy_schwarz (a b : Nat → Int) (N : Nat) :
    (sumRange (fun i => a i * b i) N) ^ 2 ≤
    sumRange (fun i => (a i) ^ 2) N * sumRange (fun i => (b i) ^ 2) N := by
  let A := sumRange (fun i => (a i) ^ 2) N
  let B := sumRange (fun i => (b i) ^ 2) N
  let C := sumRange (fun i => a i * b i) N
  have hnonneg : 0 ≤ sumRange (fun i => sumRange (fun j => (a i * b j - a j * b i) ^ 2) N) N :=
    sumRange_nonneg (fun i _ => sumRange_nonneg (fun j _ => by rw [int_pow_two]; exact int_mul_self_nonneg _))
  have hid : sumRange (fun i => sumRange (fun j => (a i * b j - a j * b i) ^ 2) N) N =
             2 * (A * B - C ^ 2) := by
    have hexp : ∀ i j, (a i * b j - a j * b i) ^ 2 =
        (a i) ^ 2 * (b j) ^ 2 + (a j) ^ 2 * (b i) ^ 2 - 2 * ((a i * b i) * (a j * b j)) := by
      intro i j
      simp only [int_pow_two, Int.sub_mul, Int.mul_sub]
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
        _ = 2 * C ^ 2 := by rw [sumRange_mul_right, int_pow_two]
    rw [h1, s1, s2, s3]; omega
  change C ^ 2 ≤ A * B; omega

/-- Pure-`Int` Kelley–Meka Sifting / `L^2` Autocorrelation Energy Bound (`kelley_meka_sifting_zmod`):
    For ANY `N > 0`, ANY sets `A, B ⊆ ℤ/Nℤ` and ANY function `f : ℤ/Nℤ → ℤ`:
      `(∑_{x ∈ A} (1_B * f)(x))² ≤ |A| · ∑_{x ∈ ℤ/Nℤ} ((1_B * f)(x))²`,
    AND for `B = A`, `∑_{x} (1_A * 1_A)(x)² = ∑_{d} (autoCorrZ N 1_A d)²` (additive energy identity)! -/
theorem kelley_meka_sifting_zmod (N : Nat) (hN : 0 < N) (A B : Nat → Bool) (f : Nat → Int) :
    let indA : Nat → Int := fun x => if A x then 1 else 0
    let indB : Nat → Int := fun x => if B x then 1 else 0
    (sumRange (fun x => indA x * convZ N indB f x) N) ^ 2 ≤
    (countRange A N : Int) * sumRange (fun x => (convZ N indB f x) ^ 2) N ∧
    sumRange (fun x => (convZ N indA indA x) ^ 2) N =
    sumRange (fun d => (autoCorrZ N indA d) ^ 2) N := by
  intro indA indB
  constructor
  · have hcs := int_cauchy_schwarz indA (convZ N indB f) N
    have hsq : sumRange (fun x => (indA x) ^ 2) N = (countRange A N : Int) := by
      rw [countRange_eq_sumRangeNat, ← sumRange_ofNat]
      apply sumRange_congr; intro x _; simp only [indA]; cases A x <;> simp
    rwa [hsq] at hcs
  · -- Additive energy `∑_x (1_A * 1_A)(x)² = ∑_d (1_A * 1̃_A)(d)²`!
    -- Both equal `∑_{a1, a2, b1} indA a1 * indA a2 * indA b1 * indA (a1 + a2 - b1)`!
    have hL : sumRange (fun x => (convZ N indA indA x) ^ 2) N =
        sumRange (fun x => sumRange (fun y => sumRange (fun z =>
          indA y * indA (subMod N x y) * (indA z * indA (subMod N x z))) N) N) N := by
      apply sumRange_congr; intro x _
      rw [int_pow_two]; unfold convZ
      rw [← sumRange_mul_right]
      exact sumRange_congr (fun y _ => (sumRange_mul_left _ _ _).symm)
    have hR : sumRange (fun d => (autoCorrZ N indA d) ^ 2) N =
        sumRange (fun d => sumRange (fun y => sumRange (fun u =>
          indA y * indA (addMod N y d) * (indA u * indA (addMod N u d))) N) N) N := by
      apply sumRange_congr; intro d _
      rw [int_pow_two]; unfold autoCorrZ
      rw [← sumRange_mul_right]
      exact sumRange_congr (fun y _ => (sumRange_mul_left _ _ _).symm)
    rw [hL, hR]
    -- Reindex `hL`: swap `x, y`, then for fixed `y, z` reindex `x ↦ u = subMod N x z` (`x = addMod N u z`),
    -- and set `d = subMod N y z` (`y = addMod N z d`, `subMod N x y = subMod N (addMod N u z) (addMod N d z) = subMod N u d`)!
    -- Even cleaner: swap `x` inside `(y, z)`, let `u = subMod N x y`, then `x = addMod N y u`, `subMod N x z = subMod N (addMod N y u) z`!
    -- And in `hR`, swap `d` inside `(y, u)`, let `w = addMod N y d` (`d = subMod N w y`), then `addMod N u d = addMod N u (subMod N w y)`!
    rw [sumRange_swap]
    have hL2 : sumRange (fun y => sumRange (fun x => sumRange (fun z =>
        indA y * indA (subMod N x y) * (indA z * indA (subMod N x z))) N) N) N =
        sumRange (fun y => sumRange (fun z => sumRange (fun x =>
          indA y * indA (subMod N x y) * (indA z * indA (subMod N x z))) N) N) N :=
      sumRange_congr (fun y _ => sumRange_swap _ N N)
    rw [hL2]
    -- In `hR`, swap `d` with `y`, then `d` with `u`, then reindex `u ↦ z = addMod N u d` (so `u = subMod N z d`),
    -- and reindex `d ↦ x = addMod N y z_shift`!
    -- Wait: directly pair `(y, z, x)` in `hL` with `(y, d = subMod N z y, u = subMod N x z)`!
    -- Check: if `d = subMod N z y` and `u = subMod N x z`, then:
    -- `addMod N y d = z`, and `addMod N u d = addMod N (subMod N x z) (subMod N z y) = subMod N x y`!!
    -- CHECK THAT: `u + d = (x - z) + (z - y) = x - y mod N`!!
    -- SO `{y, addMod N y d, u, addMod N u d} = {y, z, subMod N x z, subMod N x y}` IDENTICALLY!!
    have hident : ∀ y z x, y < N → z < N → x < N →
        addMod N y (subMod N z y) = z ∧
        addMod N (subMod N x z) (subMod N z y) = subMod N x y := by
      intro y z x _ hz hx
      constructor
      · rw [addMod_comm]; exact addMod_subMod_cancel hN hz
      · have h1 : (addMod N (subMod N x z) (subMod N z y) + y) % N = x % N := by
          have hc1 : addMod N (subMod N z y) y = z := addMod_subMod_cancel hN hz
          have hc2 : addMod N (subMod N x z) z = x := addMod_subMod_cancel hN hx
          calc (addMod N (subMod N x z) (subMod N z y) + y) % N
              = addMod N (addMod N (subMod N x z) (subMod N z y)) y := rfl
            _ = addMod N (subMod N x z) (addMod N (subMod N z y) y) := addMod_assoc N _ _ _
            _ = addMod N (subMod N x z) z := by rw [hc1]
            _ = x := hc2
            _ = x % N := (Nat.mod_eq_of_lt hx).symm
        have h2 : (subMod N x y + y) % N = x % N := by
          have hc := addMod_subMod_cancel hN hx (y := y)
          unfold addMod at hc; rw [hc, Nat.mod_eq_of_lt hx]
        have heq := mod_eq_of_add_mod_eq hN (h1.trans h2.symm)
        rwa [Nat.mod_eq_of_lt (addMod_lt hN _ _), Nat.mod_eq_of_lt (subMod_lt hN _ _)] at heq
    rw [sumRange_swap (fun d y => sumRange (fun u => indA y * indA (addMod N y d) * (indA u * indA (addMod N u d))) N)]
    apply sumRange_congr; intro y hy
    -- Match `∑_z ∑_x` with `∑_d ∑_u` via `z ↦ d = subMod N z y` and `x ↦ u = subMod N x z`!
    exact sumRange_eq_of_bij _ _ (fun z => subMod N z y) (fun d => addMod N d y)
      (fun _ _ => subMod_lt hN _ _) (fun _ _ => addMod_lt hN _ _)
      (fun z hz => addMod_subMod_cancel hN hz) (fun d hd => subMod_addMod_cancel hN hd)
      (fun z hz =>
        sumRange_eq_of_bij _ _ (fun x => subMod N x z) (fun u => addMod N u z)
          (fun _ _ => subMod_lt hN _ _) (fun _ _ => addMod_lt hN _ _)
          (fun x hx => addMod_subMod_cancel hN hx) (fun u hu => subMod_addMod_cancel hN hu)
          (fun x hx => by
            obtain ⟨h1, h2⟩ := hident y z x hy hz hx
            rw [h1, h2]; ac_rfl))

/-! ### All-Group Croot–Sisask (2010) `L^{2p}` Almost-Periodicity on `ℤ/Nℤ` -/

/-- Finite product over `[0, n)` in `Int`. -/
def prodRangeInt (f : Nat → Int) : Nat → Int
  | 0 => 1
  | n + 1 => prodRangeInt f n * f n

theorem prodRangeInt_congr {f g : Nat → Int} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : prodRangeInt f n = prodRangeInt g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [prodRangeInt]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem prodRangeInt_eq_zero_of_mem {f : Nat → Int} {n j : Nat} (hj : j < n) (hz : f j = 0) :
    prodRangeInt f n = 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
      simp only [prodRangeInt]
      by_cases heq : j = k
      · subst heq; rw [hz, Int.mul_zero]
      · rw [ih (by omega), Int.zero_mul]

theorem prodRangeInt_one (n : Nat) : prodRangeInt (fun _ => (1 : Int)) n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [prodRangeInt, ih]

theorem prodRangeInt_abs_le {f : Nat → Int} {n M : Nat}
    (h : ∀ i, i < n → Int.natAbs (f i) ≤ M) :
    Int.natAbs (prodRangeInt f n) ≤ M ^ n := by
  induction n with
  | zero => simp [prodRangeInt]
  | succ k ih =>
      simp only [prodRangeInt, Int.natAbs_mul, Nat.pow_succ]
      exact Nat.mul_le_mul (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

/-- `j`-th base-`m` digit of `code`. -/
def digitBase (m code j : Nat) : Nat := (code / m ^ j) % m

theorem digitBase_lt {m : Nat} (hm : 0 < m) (code j : Nat) : digitBase m code j < m :=
  Nat.mod_lt _ hm

private theorem digitBase_top {m r hi lo : Nat} (hm : 0 < m) (hhi : hi < m) (hlo : lo < m ^ r) :
    digitBase m (hi * m ^ r + lo) r = hi := by
  unfold digitBase
  rw [Nat.mul_comm hi (m ^ r), Nat.mul_add_div (Nat.pow_pos hm),
      Nat.div_eq_of_lt hlo, Nat.add_zero, Nat.mod_eq_of_lt hhi]

private theorem digitBase_low {m r hi lo pos : Nat} (hm : 0 < m) (hpos : pos < r) :
    digitBase m (hi * m ^ r + lo) pos = digitBase m lo pos := by
  unfold digitBase
  have hpow : m ^ r = m ^ pos * m ^ (r - pos) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpow2 : m ^ (r - pos) = m * m ^ (r - pos - 1) := by
    calc m ^ (r - pos) = m ^ ((r - pos - 1) + 1) := by congr 1; omega
      _ = m * m ^ (r - pos - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hdiv : (hi * m ^ r + lo) / m ^ pos = hi * m ^ (r - pos - 1) * m + lo / m ^ pos := by
    have h1 : hi * m ^ r = m ^ pos * (hi * m ^ (r - pos - 1) * m) := by
      rw [hpow, hpow2]; ac_rfl
    rw [h1, Nat.mul_add_div (Nat.pow_pos hm)]
  rw [hdiv, Nat.mul_add_mod_self_right]

/-- Exact expansion of `(∑_{i < k} g i)^r` into a sum over `k^r` base-`k` tuples. -/
theorem sumRange_pow_eq_tuple_sum (g : Nat → Int) (k r : Nat) (hk : 0 < k) :
    (sumRange g k) ^ r =
    sumRange (fun t => prodRangeInt (fun pos => g (digitBase k t pos)) r) (k ^ r) := by
  induction r with
  | zero => simp [sumRange, prodRangeInt]
  | succ r ih =>
      have hpow : k ^ (r + 1) = k * k ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, sumRange_mul_split _ k (k ^ r) (Nat.pow_pos hk)]
      have hcongr : sumRange (fun hi => sumRange (fun lo =>
          prodRangeInt (fun pos => g (digitBase k (hi * k ^ r + lo) pos)) (r + 1)) (k ^ r)) k =
          sumRange (fun hi => sumRange (fun lo =>
            prodRangeInt (fun pos => g (digitBase k lo pos)) r * g hi) (k ^ r)) k := by
        apply sumRange_congr; intro hi hhi
        apply sumRange_congr; intro lo hlo
        simp only [prodRangeInt]
        rw [digitBase_top hk hhi hlo]
        congr 1
        exact prodRangeInt_congr (fun pos hpos => by rw [digitBase_low hk hpos])
      rw [hcongr]
      have hpull : sumRange (fun hi => sumRange (fun lo =>
          prodRangeInt (fun pos => g (digitBase k lo pos)) r * g hi) (k ^ r)) k =
          sumRange (fun hi => (sumRange g k) ^ r * g hi) k := by
        apply sumRange_congr; intro hi _
        rw [sumRange_mul_right, ih]
      rw [hpull, sumRange_mul_left, Int.pow_succ]

/-- Factorization of `∑_{code < m^k} ∏_{j < k} F j (digitBase m code j) = ∏_{j < k} ∑_{i < m} F j i`. -/
theorem sum_prod_digitBase_eq_prod_sum (F : Nat → Nat → Int) (m k : Nat) (hm : 0 < m) :
    sumRange (fun code => prodRangeInt (fun j => F j (digitBase m code j)) k) (m ^ k) =
    prodRangeInt (fun j => sumRange (fun i => F j i) m) k := by
  induction k with
  | zero => simp [sumRange, prodRangeInt]
  | succ k ih =>
      have hpow : m ^ (k + 1) = m * m ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, sumRange_mul_split _ m (m ^ k) (Nat.pow_pos hm)]
      have hcongr : sumRange (fun hi => sumRange (fun lo =>
          prodRangeInt (fun j => F j (digitBase m (hi * m ^ k + lo) j)) (k + 1)) (m ^ k)) m =
          sumRange (fun hi => sumRange (fun lo =>
            prodRangeInt (fun j => F j (digitBase m lo j)) k * F k hi) (m ^ k)) m := by
        apply sumRange_congr; intro hi hhi
        apply sumRange_congr; intro lo hlo
        simp only [prodRangeInt]
        rw [digitBase_top hm hhi hlo]
        congr 1
        exact prodRangeInt_congr (fun j hj => by rw [digitBase_low hm hj])
      rw [hcongr]
      have hpull : sumRange (fun hi => sumRange (fun lo =>
          prodRangeInt (fun j => F j (digitBase m lo j)) k * F k hi) (m ^ k)) m =
          sumRange (fun hi => prodRangeInt (fun j => sumRange (fun i => F j i) m) k * F k hi) m := by
        apply sumRange_congr; intro hi _
        rw [sumRange_mul_right, ih]
      rw [hpull, sumRange_mul_left]; rfl

/-- Regrouping a product `∏_{pos < r} v (idx pos)` by coordinate multiplicity `mult j`. -/
theorem prodRangeInt_regroup_by_val (idx : Nat → Nat) (v : Nat → Int) (k r : Nat)
    (hidx : ∀ pos, pos < r → idx pos < k) :
    prodRangeInt (fun pos => v (idx pos)) r =
    prodRangeInt (fun j => (v j) ^ (countRange (fun pos => decide (idx pos = j)) r)) k := by
  induction r with
  | zero =>
      simp only [prodRangeInt, countRange, Int.pow_zero]
      exact (prodRangeInt_one k).symm
  | succ r ih =>
      simp only [prodRangeInt]
      rw [ih (fun pos hpos => hidx pos (Nat.lt_succ_of_lt hpos))]
      have htop : idx r < k := hidx r (Nat.lt_succ_self r)
      have hstep : ∀ n, (idx r < n →
          prodRangeInt (fun j => (v j) ^ (countRange (fun pos => decide (idx pos = j)) (r + 1))) n =
          prodRangeInt (fun j => (v j) ^ (countRange (fun pos => decide (idx pos = j)) r)) n * v (idx r)) ∧
          (n ≤ idx r →
          prodRangeInt (fun j => (v j) ^ (countRange (fun pos => decide (idx pos = j)) (r + 1))) n =
          prodRangeInt (fun j => (v j) ^ (countRange (fun pos => decide (idx pos = j)) r)) n) := by
        intro n; induction n with
        | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
        | succ s ihs =>
            constructor
            · intro hlt
              change prodRangeInt (fun j => (v j) ^ (countRange (fun pos => decide (idx pos = j)) (r + 1))) s *
                  (v s) ^ (countRange (fun pos => decide (idx pos = s)) r + if decide (idx r = s) = true then 1 else 0) =
                prodRangeInt (fun j => (v j) ^ (countRange (fun pos => decide (idx pos = j)) r)) s *
                  (v s) ^ (countRange (fun pos => decide (idx pos = s)) r) * v (idx r)
              by_cases heq : idx r = s
              · rw [ihs.2 (by omega)]
                simp only [heq, decide_true, ↓reduceIte, Int.pow_succ]; ac_rfl
              · rw [ihs.1 (by omega)]
                simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; ac_rfl
            · intro hle
              change prodRangeInt (fun j => (v j) ^ (countRange (fun pos => decide (idx pos = j)) (r + 1))) s *
                  (v s) ^ (countRange (fun pos => decide (idx pos = s)) r + if decide (idx r = s) = true then 1 else 0) =
                prodRangeInt (fun j => (v j) ^ (countRange (fun pos => decide (idx pos = j)) r)) s *
                  (v s) ^ (countRange (fun pos => decide (idx pos = s)) r)
              have hne : idx r ≠ s := by omega
              rw [ihs.2 (by omega)]
              simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ((hstep k).1 htop).symm

/-- Universal injection counting lemma: if `enc : {t < M : P t} → [0, B)` is injective,
    then `countRange P M ≤ B`. -/
private theorem countRange_le_of_inj {M B : Nat} (P : Nat → Bool) (enc : Nat → Nat)
    (hlt : ∀ t, t < M → P t = true → enc t < B)
    (hinj : ∀ t1 t2, t1 < M → t2 < M → P t1 = true → P t2 = true → enc t1 = enc t2 → t1 = t2) :
    countRange P M ≤ B := by
  have hpart : countRange P M =
      sumRangeNat (fun b => countRange (fun t => P t && decide (enc t = b)) M) B := by
    rw [countRange_eq_sumRangeNat]
    have h1 : sumRangeNat (fun t => if P t = true then 1 else 0) M =
              sumRangeNat (fun t => sumRangeNat (fun b => if (P t && decide (enc t = b)) = true then 1 else 0) B) M := by
      apply sumRangeNat_congr; intro t ht
      cases hPt : P t
      · simp [sumRangeNat_zero]
      · simp only [Bool.true_and, ↓reduceIte]
        have hlt_b := hlt t ht hPt
        have hdel : ∀ n, (enc t < n → sumRangeNat (fun b => if decide (enc t = b) = true then 1 else 0) n = 1) ∧
                         (n ≤ enc t → sumRangeNat (fun b => if decide (enc t = b) = true then 1 else 0) n = 0) := by
          intro n; induction n with
          | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
          | succ r ih =>
              constructor
              · intro h
                simp only [sumRangeNat]
                by_cases heq : enc t = r
                · rw [ih.2 (by omega)]; simp [heq]
                · rw [ih.1 (by omega)]; simp [heq]
              · intro h
                simp only [sumRangeNat]
                have hne : enc t ≠ r := by omega
                rw [ih.2 (by omega)]; simp [hne]
        exact ((hdel B).1 hlt_b).symm
    rw [h1, sumRangeNat_swap]
    exact sumRangeNat_congr (fun b _ => (countRange_eq_sumRangeNat _ M).symm)
  rw [hpart]
  have hle : sumRangeNat (fun b => countRange (fun t => P t && decide (enc t = b)) M) B ≤
             sumRangeNat (fun _ => 1) B := by
    apply sumRangeNat_le; intro b _
    have hle1 : ∀ n, n ≤ M → countRange (fun t => P t && decide (enc t = b)) n ≤ 1 := by
      intro n hn
      apply Classical.byContradiction; intro hgt
      have hex : ∀ m, m ≤ M → 2 ≤ countRange (fun t => P t && decide (enc t = b)) m →
          ∃ t1 t2, t1 < t2 ∧ t2 < m ∧ (P t1 && decide (enc t1 = b)) = true ∧
            (P t2 && decide (enc t2 = b)) = true := by
        intro m; induction m with
        | zero => intro _ h; simp [countRange] at h
        | succ r ih =>
            intro hr h2
            simp only [countRange] at h2
            cases hPr : (P r && decide (enc r = b)) with
            | false =>
                simp only [hPr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h2
                obtain ⟨t1, t2, h12, ht2, hp1, hp2⟩ := ih (by omega) h2
                exact ⟨t1, t2, h12, by omega, hp1, hp2⟩
            | true =>
                simp only [hPr, ↓reduceIte] at h2
                have hpos : 0 < countRange (fun t => P t && decide (enc t = b)) r := by omega
                obtain ⟨t1, ht1, hp1⟩ := countRange_pos_iff.mp hpos
                exact ⟨t1, r, ht1, Nat.lt_succ_self r, hp1, hPr⟩
      obtain ⟨t1, t2, h12, ht2, hp1, hp2⟩ := hex n hn (by omega)
      have hP1 := ((Bool.and_eq_true _ _).mp hp1).1
      have he1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hp1).2
      have hP2 := ((Bool.and_eq_true _ _).mp hp2).1
      have he2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hp2).2
      have heq := hinj t1 t2 (by omega) (by omega) hP1 hP2 (he1.trans he2.symm)
      omega
    exact hle1 M (Nat.le_refl M)
  simpa [sumRangeNat_const] using hle

private theorem digitEqCode (m : Nat) : ∀ r t1 t2,
    t1 < m ^ r → t2 < m ^ r →
    (∀ pos, pos < r → digitBase m t1 pos = digitBase m t2 pos) → t1 = t2
  | 0, t1, t2, h1, h2, _ => by simp at h1 h2; omega
  | r + 1, t1, t2, h1, h2, hall => by
      have hm : 0 < m := by
        by_cases h0 : m = 0
        · subst h0; simp at h1
        · omega
      have hpow : m ^ (r + 1) = m * m ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      have hq1 : t1 / m ^ r < m := by
        rw [hpow, Nat.mul_comm] at h1; exact Nat.div_lt_of_lt_mul h1
      have hq2 : t2 / m ^ r < m := by
        rw [hpow, Nat.mul_comm] at h2; exact Nat.div_lt_of_lt_mul h2
      have htop : t1 / m ^ r = t2 / m ^ r := by
        have ht := hall r (Nat.lt_succ_self r)
        unfold digitBase at ht
        rwa [Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq2] at ht
      have hrem : t1 % m ^ r = t2 % m ^ r := by
        apply digitEqCode m r (t1 % m ^ r) (t2 % m ^ r)
          (Nat.mod_lt _ (Nat.pow_pos hm)) (Nat.mod_lt _ (Nat.pow_pos hm))
        intro pos hpos
        have hd1 : t1 = (t1 / m ^ r) * m ^ r + t1 % m ^ r := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod t1 (m ^ r)).symm
        have hd2 : t2 = (t2 / m ^ r) * m ^ r + t2 % m ^ r := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod t2 (m ^ r)).symm
        have hl1 : digitBase m t1 pos = digitBase m (t1 % m ^ r) pos := by
          calc digitBase m t1 pos = digitBase m ((t1 / m ^ r) * m ^ r + t1 % m ^ r) pos := by rw [← hd1]
            _ = digitBase m (t1 % m ^ r) pos := digitBase_low hm hpos
        have hl2 : digitBase m t2 pos = digitBase m (t2 % m ^ r) pos := by
          calc digitBase m t2 pos = digitBase m ((t2 / m ^ r) * m ^ r + t2 % m ^ r) pos := by rw [← hd2]
            _ = digitBase m (t2 % m ^ r) pos := digitBase_low hm hpos
        rw [← hl1, ← hl2]; exact hall pos (Nat.lt_succ_of_lt hpos)
      have e1 := Nat.div_add_mod t1 (m ^ r)
      have e2 := Nat.div_add_mod t2 (m ^ r)
      rw [htop, hrem] at e1; omega

private def findIdx (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if y == x then 0 else findIdx x ys + 1

private theorem findIdx_getD {x : Nat} {L : List Nat} (hx : x ∈ L) :
    findIdx x L < L.length ∧ L.getD (findIdx x L) 0 = x := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
      simp only [findIdx, List.length_cons]
      by_cases heq : y = x
      · subst heq; simp
      · have hne : (y == x) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hx with rfl | htail
        · exact (heq rfl).elim
        · obtain ⟨h1, h2⟩ := ih htail
          exact ⟨by omega, h2⟩

private def filterRange (P : Nat → Bool) : Nat → List Nat
  | 0 => []
  | n + 1 => if P n then n :: filterRange P n else filterRange P n

private theorem filterRange_length (P : Nat → Bool) (n : Nat) :
    (filterRange P n).length = countRange P n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [filterRange, countRange]
      cases P k <;> simp [ih] <;> omega

private theorem filterRange_mem_iff (P : Nat → Bool) (n x : Nat) :
    x ∈ filterRange P n ↔ x < n ∧ P x = true := by
  induction n with
  | zero => simp [filterRange]
  | succ k ih =>
      simp only [filterRange]
      cases hPk : P k with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ih]
          constructor
          · rintro ⟨hx, hPx⟩; exact ⟨Nat.lt_succ_of_lt hx, hPx⟩
          · rintro ⟨hx, hPx⟩
            have hne : x ≠ k := by intro heq; subst heq; rw [hPk] at hPx; cases hPx
            exact ⟨by omega, hPx⟩
      | true =>
          simp only [↓reduceIte, List.mem_cons, ih]
          constructor
          · rintro (rfl | ⟨hx, hPx⟩)
            · exact ⟨Nat.lt_succ_self x, hPk⟩
            · exact ⟨Nat.lt_succ_of_lt hx, hPx⟩
          · rintro ⟨hx, hPx⟩
            by_cases heq : x = k
            · exact Or.inl heq
            · exact Or.inr ⟨by omega, hPx⟩

private theorem filterRange_nodup_getD (P : Nat → Bool) (n : Nat) :
    ∀ i j, i < (filterRange P n).length → j < (filterRange P n).length →
      (filterRange P n).getD i 0 = (filterRange P n).getD j 0 → i = j := by
  induction n with
  | zero => intro i _ hi; simp [filterRange] at hi
  | succ k ih =>
      simp only [filterRange]
      cases hPk : P k with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      | true =>
          simp only [↓reduceIte]
          intro i j hi hj heq
          cases i with
          | zero =>
              cases j with
              | zero => rfl
              | succ j' =>
                  simp only [List.length_cons] at hj
                  have hget : (k :: filterRange P k).getD 0 0 = k := rfl
                  have hget2 : (k :: filterRange P k).getD (j' + 1) 0 = (filterRange P k).getD j' 0 := rfl
                  rw [hget, hget2] at heq
                  have hmem : (filterRange P k).getD j' 0 ∈ filterRange P k := by
                    have hgen : ∀ (L : List Nat) (idx : Nat), idx < L.length → L.getD idx 0 ∈ L := by
                      intro L; induction L with
                      | nil => intro _ h; simp at h
                      | cons a as ihl =>
                          intro idx hidx; cases idx with
                          | zero => exact List.mem_cons_self ..
                          | succ r => exact List.mem_cons_of_mem a (ihl r (by simp at hidx; omega))
                    exact hgen (filterRange P k) j' (by omega)
                  have hlt := ((filterRange_mem_iff P k _).mp hmem).1
                  omega
          | succ i' =>
              cases j with
              | zero =>
                  simp only [List.length_cons] at hi
                  have hget : (k :: filterRange P k).getD 0 0 = k := rfl
                  have hget1 : (k :: filterRange P k).getD (i' + 1) 0 = (filterRange P k).getD i' 0 := rfl
                  rw [hget, hget1] at heq
                  have hmem : (filterRange P k).getD i' 0 ∈ filterRange P k := by
                    have hgen : ∀ (L : List Nat) (idx : Nat), idx < L.length → L.getD idx 0 ∈ L := by
                      intro L; induction L with
                      | nil => intro _ h; simp at h
                      | cons a as ihl =>
                          intro idx hidx; cases idx with
                          | zero => exact List.mem_cons_self ..
                          | succ r => exact List.mem_cons_of_mem a (ihl r (by simp at hidx; omega))
                    exact hgen (filterRange P k) i' (by omega)
                  have hlt := ((filterRange_mem_iff P k _).mp hmem).1
                  omega
              | succ j' =>
                  simp only [List.length_cons] at hi hj
                  have h1 : (k :: filterRange P k).getD (i' + 1) 0 = (filterRange P k).getD i' 0 := rfl
                  have h2 : (k :: filterRange P k).getD (j' + 1) 0 = (filterRange P k).getD j' 0 := rfl
                  rw [h1, h2] at heq
                  exact congrArg Nat.succ (ih i' j' (by omega) (by omega) heq)

private theorem list_getD_mem {L : List Nat} {i : Nat} (hi : i < L.length) :
    L.getD i 0 ∈ L := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a as ih =>
      cases i with
      | zero => exact List.mem_cons_self ..
      | succ r => exact List.mem_cons_of_mem a (ih (by simp at hi; omega))

private theorem sumRange_filterRange (P : Nat → Bool) (n : Nat) (f : Nat → Int) :
    sumRange (fun i => f ((filterRange P n).getD i 0)) (countRange P n) =
    sumRange (fun x => if P x then f x else 0) n := by
  induction n with
  | zero => simp [countRange, sumRange]
  | succ k ih =>
      simp only [filterRange, countRange]
      cases hPk : P k with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, sumRange, hPk, Int.add_zero]
          exact ih
      | true =>
          simp only [↓reduceIte]
          have hcons : ∀ m, sumRange (fun i => f ((k :: filterRange P k).getD i 0)) (m + 1) =
              f k + sumRange (fun i => f ((filterRange P k).getD i 0)) m := by
            intro m; induction m with
            | zero => simp [sumRange]
            | succ r ihr =>
                change sumRange (fun i => f ((k :: filterRange P k).getD i 0)) (r + 1) +
                    f ((k :: filterRange P k).getD (r + 1) 0) =
                  f k + (sumRange (fun i => f ((filterRange P k).getD i 0)) r +
                    f ((filterRange P k).getD r 0))
                rw [ihr]
                have hget : (k :: filterRange P k).getD (r + 1) 0 = (filterRange P k).getD r 0 := rfl
                rw [hget]; omega
          rw [hcons (countRange P k), ih]
          simp only [sumRange, hPk, ↓reduceIte]; omega

/-- Non-singleton tuple count: at most `k ^ p * p ^ (2 * p)` tuples in `[0, k)^(2*p)` have
    every appearing value occurring at least twice. -/
theorem count_non_singleton_tuples_le (k p : Nat) (hk : 0 < k) (hp : 0 < p) :
    let mult : Nat → Nat → Nat := fun t j => countRange (fun pos => decide (digitBase k t pos = j)) (2 * p)
    let isNonSing : Nat → Bool := fun t => (List.range k).all (fun j => decide (mult t j ≠ 1))
    countRange isNonSing (k ^ (2 * p)) ≤ k ^ p * p ^ (2 * p) := by
  intro mult isNonSing
  let valsList : Nat → List Nat := fun t =>
    let S := filterRange (fun j => decide (0 < mult t j)) k
    S ++ List.replicate (p - S.length) 0
  let slotsList : Nat → List Nat := fun t =>
    (List.range (2 * p)).map (fun pos => findIdx (digitBase k t pos) (valsList t))
  let enc : Nat → Nat := fun t =>
    encodeTuple k (valsList t) * p ^ (2 * p) + encodeTuple p (slotsList t)
  have hS_le_p : ∀ t, isNonSing t = true →
      (filterRange (fun j => decide (0 < mult t j)) k).length ≤ p := by
    intro t hns
    rw [filterRange_length]
    have hns' : ∀ j, j < k → mult t j ≠ 1 := by
      intro j hj
      have hall := List.all_eq_true.mp hns j (List.mem_range.mpr hj)
      exact of_decide_eq_true hall
    have hsum_mult : sumRangeNat (fun j => mult t j) k = 2 * p := by
      have h1 : sumRangeNat (fun j => mult t j) k =
                sumRangeNat (fun pos => sumRangeNat (fun j => if decide (digitBase k t pos = j) = true then 1 else 0) k) (2 * p) := by
        rw [sumRangeNat_swap]
        exact sumRangeNat_congr (fun j _ => countRange_eq_sumRangeNat _ (2 * p))
      rw [h1]
      have h2 : sumRangeNat (fun pos => sumRangeNat (fun j => if decide (digitBase k t pos = j) = true then 1 else 0) k) (2 * p) =
                sumRangeNat (fun _ => 1) (2 * p) := by
        apply sumRangeNat_congr; intro pos _
        have hlt : digitBase k t pos < k := digitBase_lt hk t pos
        have hdel : ∀ n, (digitBase k t pos < n → sumRangeNat (fun j => if decide (digitBase k t pos = j) = true then 1 else 0) n = 1) ∧
                         (n ≤ digitBase k t pos → sumRangeNat (fun j => if decide (digitBase k t pos = j) = true then 1 else 0) n = 0) := by
          intro n; induction n with
          | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
          | succ r ih =>
              constructor
              · intro h; simp only [sumRangeNat]
                by_cases heq : digitBase k t pos = r
                · rw [ih.2 (by omega)]; simp [heq]
                · rw [ih.1 (by omega)]; simp [heq]
              · intro h; simp only [sumRangeNat]
                have hne : digitBase k t pos ≠ r := by omega
                rw [ih.2 (by omega)]; simp [hne]
        exact (hdel k).1 hlt
      rw [h2, sumRangeNat_const, Nat.mul_one]
    have h2ge : 2 * countRange (fun j => decide (0 < mult t j)) k ≤ sumRangeNat (fun j => mult t j) k := by
      rw [countRange_eq_sumRangeNat, ← sumRangeNat_mul_left]
      apply sumRangeNat_le; intro j hj
      by_cases hpos : 0 < mult t j
      · have hne1 := hns' j hj
        simp only [hpos, decide_true, ↓reduceIte, Nat.mul_one]; omega
      · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]; omega
    omega
  have hvals_len : ∀ t, isNonSing t = true → (valsList t).length = p := by
    intro t hns
    have hle := hS_le_p t hns
    simp only [valsList, List.length_append, List.length_replicate]; omega
  have hvals_lt : ∀ t, isNonSing t = true → ∀ c ∈ valsList t, c < k := by
    intro t _ c hc
    rcases List.mem_append.mp hc with hS | hrep
    · exact ((filterRange_mem_iff _ k c).mp hS).1
    · have := List.eq_of_mem_replicate hrep; subst this; exact hk
  have hdig_mem_vals : ∀ t pos, pos < 2 * p → digitBase k t pos ∈ valsList t := by
    intro t pos hpos
    apply List.mem_append_left
    rw [filterRange_mem_iff]
    refine ⟨digitBase_lt hk t pos, decide_eq_true ?_⟩
    exact countRange_pos_iff.mpr ⟨pos, hpos, decide_eq_true rfl⟩
  have hslots_lt : ∀ t, isNonSing t = true → ∀ c ∈ slotsList t, c < p := by
    intro t hns c hc
    obtain ⟨pos, hpos, rfl⟩ := List.mem_map.mp hc
    have hpos' : pos < 2 * p := List.mem_range.mp hpos
    have hf := (findIdx_getD (hdig_mem_vals t pos hpos')).1
    rwa [hvals_len t hns] at hf
  apply countRange_le_of_inj isNonSing enc
  · intro t _ hns
    have hv : encodeTuple k (valsList t) < k ^ p := by
      rw [← hvals_len t hns]; exact encodeTuple_lt hk _ (hvals_lt t hns)
    have hs : encodeTuple p (slotsList t) < p ^ (2 * p) := by
      have hlen : (slotsList t).length = 2 * p := by simp [slotsList]
      rw [← hlen]; exact encodeTuple_lt hp _ (hslots_lt t hns)
    have hm : (encodeTuple k (valsList t) + 1) * p ^ (2 * p) ≤ k ^ p * p ^ (2 * p) :=
      Nat.mul_le_mul_right _ hv
    rw [Nat.add_mul, Nat.one_mul] at hm; dsimp only [enc]; omega
  · intro t1 t2 ht1 ht2 hns1 hns2 henc
    have hs1 : encodeTuple p (slotsList t1) < p ^ (2 * p) := by
      have hlen : (slotsList t1).length = 2 * p := by simp [slotsList]
      rw [← hlen]; exact encodeTuple_lt hp _ (hslots_lt t1 hns1)
    have hs2 : encodeTuple p (slotsList t2) < p ^ (2 * p) := by
      have hlen : (slotsList t2).length = 2 * p := by simp [slotsList]
      rw [← hlen]; exact encodeTuple_lt hp _ (hslots_lt t2 hns2)
    have hv_eq : encodeTuple k (valsList t1) = encodeTuple k (valsList t2) := by
      have hd := congrArg (· / p ^ (2 * p)) henc
      simp only [enc] at hd
      rw [Nat.mul_comm _ (p ^ (2 * p)), Nat.mul_add_div (Nat.pow_pos hp), Nat.div_eq_of_lt hs1, Nat.add_zero,
          Nat.mul_comm _ (p ^ (2 * p)), Nat.mul_add_div (Nat.pow_pos hp), Nat.div_eq_of_lt hs2, Nat.add_zero] at hd
      exact hd
    have hs_eq : encodeTuple p (slotsList t1) = encodeTuple p (slotsList t2) := by
      have hm := congrArg (· % p ^ (2 * p)) henc
      simp only [enc] at hm
      rw [Nat.mul_comm _ (p ^ (2 * p)), Nat.mul_add_mod, Nat.mod_eq_of_lt hs1,
          Nat.mul_comm _ (p ^ (2 * p)), Nat.mul_add_mod, Nat.mod_eq_of_lt hs2] at hm
      exact hm
    have hvals_eq : valsList t1 = valsList t2 :=
      encodeTuple_inj hk ((hvals_len t1 hns1).trans (hvals_len t2 hns2).symm)
        (hvals_lt t1 hns1) (hvals_lt t2 hns2) hv_eq
    have hslots_eq : slotsList t1 = slotsList t2 :=
      encodeTuple_inj hp (by simp [slotsList])
        (hslots_lt t1 hns1) (hslots_lt t2 hns2) hs_eq
    apply digitEqCode k (2 * p) t1 t2 ht1 ht2
    intro pos hpos
    have hslot_pos : findIdx (digitBase k t1 pos) (valsList t1) = findIdx (digitBase k t2 pos) (valsList t2) := by
      have hmap : ∀ (L : List Nat), L.map (fun q => findIdx (digitBase k t1 q) (valsList t1)) =
          L.map (fun q => findIdx (digitBase k t2 q) (valsList t2)) →
          ∀ q ∈ L, findIdx (digitBase k t1 q) (valsList t1) = findIdx (digitBase k t2 q) (valsList t2) := by
        intro L; induction L with
        | nil => intro _ _ h; cases h
        | cons a as ih =>
            intro h q hq; simp only [List.map_cons, List.cons.injEq] at h
            rcases List.mem_cons.mp hq with rfl | htail
            · exact h.1
            · exact ih h.2 q htail
      exact hmap (List.range (2 * p)) hslots_eq pos (List.mem_range.mpr hpos)
    have hg1 := (findIdx_getD (hdig_mem_vals t1 pos hpos)).2
    have hg2 := (findIdx_getD (hdig_mem_vals t2 pos hpos)).2
    rw [← hg1, ← hg2, hslot_pos, hvals_eq]

/-- **Pure-`Int` Mean-Zero I.I.D. `2p`-th Moment Bound (`iid_mean_zero_even_moment_bound`):**
    If `sumRange D m = 0` and `|D i| ≤ M` for all `i < m`, then for EVERY `k ≥ 1, p ≥ 1`:
      `∑_{code < m^k} (∑_{j < k} D (digitBase m code j)) ^ (2 * p) ≤ m^k * k^p * p^(2*p) * M^(2*p)`. -/
theorem iid_mean_zero_even_moment_bound (m k p M : Nat)
    (hm : 0 < m) (hk : 0 < k) (hp : 0 < p) (D : Nat → Int)
    (hmean : sumRange D m = 0) (hbd : ∀ i, i < m → Int.natAbs (D i) ≤ M) :
    sumRange (fun code => (sumRange (fun j => D (digitBase m code j)) k) ^ (2 * p)) (m ^ k) ≤
    (m ^ k : Int) * (k ^ p : Int) * (p ^ (2 * p) : Int) * (M : Int) ^ (2 * p) := by
  let mult : Nat → Nat → Nat := fun t j => countRange (fun pos => decide (digitBase k t pos = j)) (2 * p)
  let isNonSing : Nat → Bool := fun t => (List.range k).all (fun j => decide (mult t j ≠ 1))
  have hexp : sumRange (fun code => (sumRange (fun j => D (digitBase m code j)) k) ^ (2 * p)) (m ^ k) =
      sumRange (fun t =>
        sumRange (fun code => prodRangeInt (fun pos => D (digitBase m code (digitBase k t pos))) (2 * p)) (m ^ k))
        (k ^ (2 * p)) := by
    rw [sumRange_swap]
    exact sumRange_congr (fun code _ => sumRange_pow_eq_tuple_sum (fun j => D (digitBase m code j)) k (2 * p) hk)
  rw [hexp]
  have hterm : ∀ t, t < k ^ (2 * p) →
      sumRange (fun code => prodRangeInt (fun pos => D (digitBase m code (digitBase k t pos))) (2 * p)) (m ^ k) ≤
      (if isNonSing t then (m ^ k : Int) * (M : Int) ^ (2 * p) else 0) := by
    intro t _
    cases hns : isNonSing t with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hex1 : ∃ j0, j0 < k ∧ mult t j0 = 1 := by
          apply Classical.byContradiction; intro hno
          have hall : isNonSing t = true :=
            List.all_eq_true.mpr (fun j hj => decide_eq_true (fun h1 => hno ⟨j, List.mem_range.mp hj, h1⟩))
          rw [hall] at hns; cases hns
        obtain ⟨j0, hj0, hmult1⟩ := hex1
        have hreg : sumRange (fun code => prodRangeInt (fun pos => D (digitBase m code (digitBase k t pos))) (2 * p)) (m ^ k) =
            sumRange (fun code => prodRangeInt (fun j => (D (digitBase m code j)) ^ (mult t j)) k) (m ^ k) :=
          sumRange_congr (fun code _ =>
            prodRangeInt_regroup_by_val (fun pos => digitBase k t pos) (fun j => D (digitBase m code j)) k (2 * p)
              (fun pos _ => digitBase_lt hk t pos))
        rw [hreg, sum_prod_digitBase_eq_prod_sum (fun j i => (D i) ^ (mult t j)) m k hm]
        have hz : prodRangeInt (fun j => sumRange (fun i => (D i) ^ (mult t j)) m) k = 0 :=
          prodRangeInt_eq_zero_of_mem hj0 (by rw [hmult1]; simpa [Int.pow_one] using hmean)
        omega
    | true =>
        simp only [↓reduceIte]
        have hpt : ∀ code, code < m ^ k →
            prodRangeInt (fun pos => D (digitBase m code (digitBase k t pos))) (2 * p) ≤ (M : Int) ^ (2 * p) := by
          intro code _
          have habs := prodRangeInt_abs_le (n := 2 * p) (M := M)
            (f := fun pos => D (digitBase m code (digitBase k t pos)))
            (fun pos _ => hbd _ (digitBase_lt hm code _))
          have hle1 : prodRangeInt (fun pos => D (digitBase m code (digitBase k t pos))) (2 * p) ≤
                      (Int.natAbs (prodRangeInt (fun pos => D (digitBase m code (digitBase k t pos))) (2 * p)) : Int) :=
            Int.le_natAbs
          have hle2 : (Int.natAbs (prodRangeInt (fun pos => D (digitBase m code (digitBase k t pos))) (2 * p)) : Int) ≤
                      ((M ^ (2 * p) : Nat) : Int) := Int.ofNat_le.mpr habs
          rw [Int.natCast_pow] at hle2
          exact Int.le_trans hle1 hle2
        have hsum := sumRange_le hpt
        rwa [sumRange_const] at hsum
  have h1 := sumRange_le hterm
  have h2 : sumRange (fun t => if isNonSing t then (m ^ k : Int) * (M : Int) ^ (2 * p) else 0) (k ^ (2 * p)) =
            (countRange isNonSing (k ^ (2 * p)) : Int) * ((m ^ k : Int) * (M : Int) ^ (2 * p)) := by
    rw [countRange_eq_sumRangeNat, ← sumRange_ofNat, ← sumRange_mul_right]
    apply sumRange_congr; intro t _; cases isNonSing t <;> simp
  rw [h2] at h1
  have hcnt := count_non_singleton_tuples_le k p hk hp
  have hcnt_int : (countRange isNonSing (k ^ (2 * p)) : Int) ≤ (k ^ p : Int) * (p ^ (2 * p) : Int) := by
    have := Int.ofNat_le.mpr hcnt; rwa [Int.natCast_mul] at this
  have hnn : (0 : Int) ≤ (m ^ k : Int) * (M : Int) ^ (2 * p) := by
    have : (0 : Int) ≤ ((M ^ (2 * p) : Nat) : Int) := Int.natCast_nonneg _
    rw [Int.natCast_pow] at this
    exact Int.mul_nonneg (Int.natCast_nonneg _) this
  have hmul := Int.mul_le_mul_of_nonneg_right hcnt_int hnn
  have heq : (k ^ p : Int) * (p ^ (2 * p) : Int) * ((m ^ k : Int) * (M : Int) ^ (2 * p)) =
             (m ^ k : Int) * (k ^ p : Int) * (p ^ (2 * p) : Int) * (M : Int) ^ (2 * p) := by ac_rfl
  rw [heq] at hmul
  exact Int.le_trans h1 hmul

/-- Indicator of cyclic sumset `A + S` on `ℤ/Nℤ`. -/
def addSumsetMod (N : Nat) (A S : Nat → Bool) (x : Nat) : Bool :=
  (List.range N).any (fun a => A a && S (subMod N x a))

theorem addSumsetMod_mem {N a s : Nat} (hN : 0 < N) {A S : Nat → Bool}
    (ha : a < N) (hs : s < N) (hA : A a = true) (hS : S s = true) :
    addSumsetMod N A S (addMod N a s) = true := by
  unfold addSumsetMod
  rw [List.any_eq_true]
  refine ⟨a, List.mem_range.mpr ha, ?_⟩
  have hsub : subMod N (addMod N a s) a = s := by
    rw [addMod_comm]; exact subMod_addMod_cancel hN hs
  rw [hsub, hA, hS]; rfl

private theorem int_even_pow_nonneg (u : Int) (p : Nat) : 0 ≤ u ^ (2 * p) := by
  have hsq : u ^ (2 * p) = (u ^ p) ^ 2 := by
    rw [← Int.pow_mul, Nat.mul_comm p 2]
  rw [hsq, int_pow_two]
  exact int_mul_self_nonneg _

private theorem int_sub_even_pow_le (u v : Int) (p : Nat) :
    (u - v) ^ (2 * p) ≤ (2 ^ (2 * p) : Int) * (u ^ (2 * p) + v ^ (2 * p)) := by
  have h1 : Int.natAbs (u - v) ≤ 2 * max (Int.natAbs u) (Int.natAbs v) := by omega
  have hpow : (Int.natAbs (u - v)) ^ (2 * p) ≤ (2 * max (Int.natAbs u) (Int.natAbs v)) ^ (2 * p) :=
    Nat.pow_le_pow_left h1 (2 * p)
  rw [Nat.mul_pow] at hpow
  have hmax : (max (Int.natAbs u) (Int.natAbs v)) ^ (2 * p) ≤ (Int.natAbs u) ^ (2 * p) + (Int.natAbs v) ^ (2 * p) := by
    by_cases hle : Int.natAbs u ≤ Int.natAbs v
    · rw [Nat.max_eq_right hle]; omega
    · rw [Nat.max_eq_left (by omega)]; omega
  have htot : (Int.natAbs (u - v)) ^ (2 * p) ≤ 2 ^ (2 * p) * ((Int.natAbs u) ^ (2 * p) + (Int.natAbs v) ^ (2 * p)) :=
    Nat.le_trans hpow (Nat.mul_le_mul_left _ hmax)
  have heven : ∀ z : Int, ((Int.natAbs z ^ (2 * p) : Nat) : Int) = z ^ (2 * p) := by
    intro z
    have hsq : z ^ (2 * p) = (z * z) ^ p := by rw [← int_pow_two, ← Int.pow_mul]
    have hnsq : (Int.natAbs z) ^ (2 * p) = (Int.natAbs z * Int.natAbs z) ^ p := by
      rw [← Nat.pow_two, ← Nat.pow_mul]
    rw [hsq, hnsq, Int.natCast_pow, Int.natCast_mul, Int.natAbs_mul_self']
  have hint := Int.ofNat_le.mpr htot
  rw [Int.natCast_mul, Int.natCast_add, heven (u - v), heven u, heven v] at hint
  exact hint

/-- **All-Group Croot–Sisask (2010) `L^{2p}` Almost-Periodicity Theorem on `ℤ/Nℤ` (`croot_sisask_l2p_zmod`):**
    For EVERY `N > 0`, EVERY nonempty `A, S ⊆ ℤ/Nℤ`, EVERY `B ⊆ ℤ/Nℤ`, and EVERY `p ≥ 1, k ≥ 1`:
    There exists a subset `T ⊆ S` of large relative density
      `2 * |A + S|^k * |T| ≥ |A|^k * |S|`
    such that EVERY difference `t₁ - t₂` (`t₁, t₂ ∈ T`) is an `L^{2p}` almost-period of `1_A * 1_B`:
      `∑_{x ∈ ℤ/Nℤ} (k · (1_A * 1_B)(x + t₁ - t₂) - k · (1_A * 1_B)(x))^(2p)`
        `≤ 2^(2p + 2) · N · k^p · p^(2p) · |A|^(2p)`.
    Zero Mathlib, zero `Real`, zero `MeasureTheory`, valid for ALL `N, p, k`! -/
theorem croot_sisask_l2p_zmod (N : Nat) (hN : 0 < N)
    (A B S : Nat → Bool) (hA : 0 < countRange A N) (hS : 0 < countRange S N)
    (p k : Nat) (hp : 0 < p) (hk : 0 < k) :
    let AS := addSumsetMod N A S
    ∃ T : Nat → Bool,
      (∀ t, t < N → T t = true → S t = true) ∧
      (countRange A N) ^ k * countRange S N ≤ 2 * (countRange AS N) ^ k * countRange T N ∧
      ∀ t1 t2, t1 < N → t2 < N → T t1 = true → T t2 = true →
        sumRange (fun x =>
          ((k : Int) * (convBool N A B (addMod N x (subMod N t1 t2)) : Int) -
           (k : Int) * (convBool N A B x : Int)) ^ (2 * p)) N ≤
        (2 ^ (2 * p + 2) : Int) * (N : Int) * (k ^ p : Int) * (p ^ (2 * p) : Int) *
          ((countRange A N : Int) ^ (2 * p)) := by
  intro AS
  let m := countRange A N
  let As := filterRange A N
  have hAs_len : As.length = m := filterRange_length A N
  have hAs_mem : ∀ i, i < m → As.getD i 0 < N ∧ A (As.getD i 0) = true := by
    intro i hi
    have hmem : As.getD i 0 ∈ As := list_getD_mem (by rw [hAs_len]; exact hi)
    exact (filterRange_mem_iff A N _).mp hmem
  have hAS_pos : 0 < countRange AS N := by
    obtain ⟨a0, ha0, hAa0⟩ := countRange_pos_iff.mp hA
    obtain ⟨s0, hs0, hSs0⟩ := countRange_pos_iff.mp hS
    exact countRange_pos_iff.mpr ⟨addMod N a0 s0, addMod_lt hN _ _, addSumsetMod_mem hN ha0 hs0 hAa0 hSs0⟩
  let M_AS := countRange AS N
  let ASs := filterRange AS N
  have hASs_len : ASs.length = M_AS := filterRange_length AS N
  have hsub_invol : ∀ x y, x < N → y < N → subMod N x (subMod N x y) = y := by
    intro x y hx hy
    have h1 : (subMod N x (subMod N x y) + subMod N x y) % N = x % N := by
      have hc := addMod_subMod_cancel hN hx (y := subMod N x y)
      unfold addMod at hc; rw [hc, Nat.mod_eq_of_lt hx]
    have h2 : (y + subMod N x y) % N = x % N := by
      have hc := addMod_subMod_cancel hN hx (y := y)
      unfold addMod at hc; rw [Nat.add_comm, hc, Nat.mod_eq_of_lt hx]
    have heq := mod_eq_of_add_mod_eq hN (h1.trans h2.symm)
    rwa [Nat.mod_eq_of_lt (subMod_lt hN _ _), Nat.mod_eq_of_lt hy] at heq
  -- Helper: `convBool N A B x = ∑_{a < N} [A a ∧ B (subMod N x a)]`
  have hconv_comm : ∀ x, x < N →
      convBool N A B x = countRange (fun a => A a && B (subMod N x a)) N := by
    intro x hx
    unfold convBool
    rw [countRange_eq_sumRangeNat, countRange_eq_sumRangeNat]
    exact sumRangeNat_eq_of_bij _ _ (fun y => subMod N x y) (fun a => subMod N x a)
      (fun _ _ => subMod_lt hN _ _) (fun _ _ => subMod_lt hN _ _)
      (fun y hy => hsub_invol x y hx hy) (fun a ha => hsub_invol x a hx ha)
      (fun y hy => by
        rw [hsub_invol x y hx hy]
        cases B y <;> cases A (subMod N x y) <;> rfl)
  -- Step 1: Mean-zero centered indicator `D x i` and empirical `L^{2p}` error `err code`
  let D : Nat → Nat → Int := fun x i =>
    (m : Int) * (if B (subMod N x (As.getD i 0)) then 1 else 0) - (convBool N A B x : Int)
  have hD_mean : ∀ x, x < N → sumRange (D x) m = 0 := by
    intro x hx
    have h1 : sumRange (D x) m =
        (m : Int) * sumRange (fun i => if B (subMod N x (As.getD i 0)) then 1 else 0) m -
        (m : Int) * (convBool N A B x : Int) := by
      simp only [D, sumRange_sub, sumRange_mul_left, sumRange_const]
    have h2 : sumRange (fun i => if B (subMod N x (As.getD i 0)) then 1 else 0) m = (convBool N A B x : Int) := by
      rw [sumRange_filterRange A N (fun a => if B (subMod N x a) then (1 : Int) else 0),
          hconv_comm x hx, countRange_eq_sumRangeNat, ← sumRange_ofNat]
      apply sumRange_congr; intro a _; cases A a <;> cases B (subMod N x a) <;> rfl
    rw [h1, h2]; omega
  have hD_bd : ∀ x i, x < N → i < m → Int.natAbs (D x i) ≤ m := by
    intro x i hx _
    have hle : convBool N A B x ≤ m := by
      rw [hconv_comm x hx]
      exact countRange_mono (fun a _ ha => ((Bool.and_eq_true _ _).mp ha).1)
    simp only [D]
    cases B (subMod N x (As.getD i 0)) <;> simp <;> omega
  let err : Nat → Int := fun code =>
    sumRange (fun x => (sumRange (fun j => D x (digitBase m code j)) k) ^ (2 * p)) N
  let E_avg : Int := (N : Int) * (k ^ p : Int) * (p ^ (2 * p) : Int) * ((m : Int) ^ (2 * p))
  have hE_nn : 0 ≤ E_avg := by
    have hp1 : (0 : Int) ≤ ((m ^ (2 * p) : Nat) : Int) := Int.natCast_nonneg _
    rw [Int.natCast_pow] at hp1
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)) hp1
  have herr_nn : ∀ code, 0 ≤ err code := fun code =>
    sumRange_nonneg (fun x _ => int_even_pow_nonneg _ p)
  have hsum_err : sumRange err (m ^ k) ≤ (m ^ k : Int) * E_avg := by
    simp only [err]
    rw [sumRange_swap]
    have hpt : ∀ x, x < N →
        sumRange (fun code => (sumRange (fun j => D x (digitBase m code j)) k) ^ (2 * p)) (m ^ k) ≤
        (m ^ k : Int) * (k ^ p : Int) * (p ^ (2 * p) : Int) * (m : Int) ^ (2 * p) :=
      fun x hx => iid_mean_zero_even_moment_bound m k p m hA hk hp (D x) (hD_mean x hx) (fun i hi => hD_bd x i hx hi)
    have hle := sumRange_le hpt
    rw [sumRange_const] at hle
    have heq : (N : Int) * ((m ^ k : Int) * (k ^ p : Int) * (p ^ (2 * p) : Int) * (m : Int) ^ (2 * p)) =
               (m ^ k : Int) * E_avg := by simp only [E_avg]; ac_rfl
    rwa [heq] at hle
  -- Step 2: Markov on `Good code ↔ err code ≤ 2 * E_avg` gives `m ^ k ≤ 2 * |Good|`
  let Good : Nat → Bool := fun code => decide (err code ≤ 2 * E_avg)
  have hGood_half : m ^ k ≤ 2 * countRange Good (m ^ k) := by
    have hbad : ((m ^ k - countRange Good (m ^ k) : Nat) : Int) * (2 * E_avg + 1) ≤ sumRange err (m ^ k) := by
      have hcnt_bad : countRange (fun code => !Good code) (m ^ k) = m ^ k - countRange Good (m ^ k) := by
        have hsp : ∀ n, countRange Good n + countRange (fun code => !Good code) n = n := by
          intro n; induction n with
          | zero => simp [countRange]
          | succ r ih =>
              simp only [countRange]
              by_cases hG : Good r = true
              · simp only [hG, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega
              · have hGf : Good r = false := by
                  cases h0 : Good r with
                  | false => rfl
                  | true => exact (hG h0).elim
                simp only [hGf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; omega
        have := hsp (m ^ k); omega
      rw [← hcnt_bad, countRange_eq_sumRangeNat, ← sumRange_ofNat, ← sumRange_mul_right]
      apply sumRange_le; intro code _
      cases hG : Good code with
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Int.natCast_zero, Int.zero_mul]
          exact herr_nn code
      | false =>
          simp only [Bool.not_false, ↓reduceIte, Int.natCast_one, Int.one_mul]
          have hnot : ¬(err code ≤ 2 * E_avg) := of_decide_eq_false hG
          omega
    have hle_good : countRange Good (m ^ k) ≤ m ^ k := countRange_le Good (m ^ k)
    have hsub_int : ((m ^ k - countRange Good (m ^ k) : Nat) : Int) = (m ^ k : Int) - (countRange Good (m ^ k) : Int) :=
      Int.natCast_sub hle_good
    rw [hsub_int] at hbad
    have hcomb : ((m ^ k : Int) - (countRange Good (m ^ k) : Int)) * (2 * E_avg + 1) ≤ (m ^ k : Int) * E_avg :=
      Int.le_trans hbad hsum_err
    have hE_ge : (0 : Int) ≤ E_avg := hE_nn
    have h2 : (m ^ k : Int) * (2 * E_avg + 1) - (countRange Good (m ^ k) : Int) * (2 * E_avg + 1) ≤ (m ^ k : Int) * E_avg := by
      rwa [Int.sub_mul] at hcomb
    -- Rearrange: `((m^k) - 2*|Good|) * E_avg + (m^k - |Good|) ≤ 0`! Wait:
    -- `m^k * (2E+1) - |Good|*(2E+1) ≤ m^k * E` => `m^k * (E + 1) ≤ |Good| * (2E + 1) ≤ 2 * |Good| * (E + 1)`!
    have h3 : (m ^ k : Int) * (E_avg + 1) ≤ (2 * (countRange Good (m ^ k) : Int)) * (E_avg + 1) := by
      have e1 : (m ^ k : Int) * (2 * E_avg + 1) = (m ^ k : Int) * E_avg + (m ^ k : Int) * (E_avg + 1) := by
        rw [Int.mul_add, Int.mul_add, Int.mul_one]
        have : (m ^ k : Int) * (2 * E_avg) = 2 * ((m ^ k : Int) * E_avg) := by ac_rfl
        omega
      have e2 : (countRange Good (m ^ k) : Int) * (2 * E_avg + 1) ≤ (2 * (countRange Good (m ^ k) : Int)) * (E_avg + 1) := by
        have hnn_g : (0 : Int) ≤ (countRange Good (m ^ k) : Int) := Int.natCast_nonneg _
        have : (2 * (countRange Good (m ^ k) : Int)) * (E_avg + 1) = (countRange Good (m ^ k) : Int) * (2 * E_avg + 2) := by
          rw [Int.mul_add, Int.mul_add, Int.mul_one]
          have a1 : 2 * (countRange Good (m ^ k) : Int) * E_avg = (countRange Good (m ^ k) : Int) * (2 * E_avg) := by ac_rfl
          have a2 : (countRange Good (m ^ k) : Int) * 2 = 2 * (countRange Good (m ^ k) : Int) := Int.mul_comm _ _
          omega
        rw [this]
        exact Int.mul_le_mul_of_nonneg_left (by omega) hnn_g
      omega
    have h4 : (m ^ k : Int) ≤ 2 * (countRange Good (m ^ k) : Int) :=
      Int.le_of_mul_le_mul_right h3 (by omega : (0 : Int) < E_avg + 1)
    omega
  -- Step 3: Shift-tuple pigeonhole in `(A + S)^k`!
  let shiftTuple : Nat → Nat → List Nat := fun s code =>
    (List.range k).map (fun j => findIdx (addMod N (As.getD (digitBase m code j) 0) s) ASs)
  let shiftCode : Nat → Nat → Nat := fun s code => encodeTuple M_AS (shiftTuple s code)
  have hshift_lt : ∀ s code, s < N → S s = true → code < m ^ k → shiftCode s code < M_AS ^ k := by
    intro s code hs hSs _
    have hlen : (shiftTuple s code).length = k := by simp [shiftTuple]
    rw [← hlen]
    apply encodeTuple_lt hAS_pos
    intro c hc
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    have hAj := hAs_mem (digitBase m code j) (digitBase_lt hA code j)
    have hmem : addMod N (As.getD (digitBase m code j) 0) s ∈ ASs :=
      (filterRange_mem_iff AS N _).mpr ⟨addMod_lt hN _ _, addSumsetMod_mem hN hAj.1 hs hAj.2 hSs⟩
    have hf := (findIdx_getD hmem).1
    rwa [hASs_len] at hf
  have hshift_inj : ∀ s c1 c2, s < N → S s = true → c1 < m ^ k → c2 < m ^ k →
      shiftCode s c1 = shiftCode s c2 → c1 = c2 := by
    intro s c1 c2 hs hSs hc1 hc2 heq
    have hlt_list : ∀ c, ∀ x ∈ shiftTuple s c, x < M_AS := by
      intro c x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      have hAj := hAs_mem (digitBase m c j) (digitBase_lt hA c j)
      have hmem : addMod N (As.getD (digitBase m c j) 0) s ∈ ASs :=
        (filterRange_mem_iff AS N _).mpr ⟨addMod_lt hN _ _, addSumsetMod_mem hN hAj.1 hs hAj.2 hSs⟩
      have hf := (findIdx_getD hmem).1; rwa [hASs_len] at hf
    have htup : shiftTuple s c1 = shiftTuple s c2 :=
      encodeTuple_inj hAS_pos (by simp [shiftTuple]) (hlt_list c1) (hlt_list c2) heq
    apply digitEqCode m k c1 c2 hc1 hc2
    intro j hj
    have hidx_eq : findIdx (addMod N (As.getD (digitBase m c1 j) 0) s) ASs =
                   findIdx (addMod N (As.getD (digitBase m c2 j) 0) s) ASs := by
      have hmap : ∀ (L : List Nat),
          L.map (fun r => findIdx (addMod N (As.getD (digitBase m c1 r) 0) s) ASs) =
          L.map (fun r => findIdx (addMod N (As.getD (digitBase m c2 r) 0) s) ASs) →
          ∀ r ∈ L, findIdx (addMod N (As.getD (digitBase m c1 r) 0) s) ASs =
                   findIdx (addMod N (As.getD (digitBase m c2 r) 0) s) ASs := by
        intro L; induction L with
        | nil => intro _ _ h; cases h
        | cons a as ih =>
            intro h r hr; simp only [List.map_cons, List.cons.injEq] at h
            rcases List.mem_cons.mp hr with rfl | htail
            · exact h.1
            · exact ih h.2 r htail
      exact hmap (List.range k) htup j (List.mem_range.mpr hj)
    have hA1 := hAs_mem (digitBase m c1 j) (digitBase_lt hA c1 j)
    have hA2 := hAs_mem (digitBase m c2 j) (digitBase_lt hA c2 j)
    have hm1 : addMod N (As.getD (digitBase m c1 j) 0) s ∈ ASs :=
      (filterRange_mem_iff AS N _).mpr ⟨addMod_lt hN _ _, addSumsetMod_mem hN hA1.1 hs hA1.2 hSs⟩
    have hm2 : addMod N (As.getD (digitBase m c2 j) 0) s ∈ ASs :=
      (filterRange_mem_iff AS N _).mpr ⟨addMod_lt hN _ _, addSumsetMod_mem hN hA2.1 hs hA2.2 hSs⟩
    have hadd_eq : addMod N (As.getD (digitBase m c1 j) 0) s = addMod N (As.getD (digitBase m c2 j) 0) s := by
      rw [← (findIdx_getD hm1).2, ← (findIdx_getD hm2).2, hidx_eq]
    have ha_eq : As.getD (digitBase m c1 j) 0 = As.getD (digitBase m c2 j) 0 := by
      have := congrArg (fun u => subMod N u s) hadd_eq
      rwa [subMod_addMod_cancel hN hA1.1, subMod_addMod_cancel hN hA2.1] at this
    exact filterRange_nodup_getD A N (digitBase m c1 j) (digitBase m c2 j)
      (by rw [hAs_len]; exact digitBase_lt hA c1 j)
      (by rw [hAs_len]; exact digitBase_lt hA c2 j) ha_eq
  -- Count valid `(s, w)` pairs and pick heavy `w0 < M_AS ^ k`!
  let hit : Nat → Nat → Bool := fun s w =>
    S s && (List.range (m ^ k)).any (fun code => Good code && decide (shiftCode s code = w))
  have hhit_ge : ∀ s, s < N → S s = true →
      countRange Good (m ^ k) ≤ countRange (fun w => hit s w) (M_AS ^ k) := by
    intro s hs hSs
    have h1 : countRange Good (m ^ k) =
        sumRangeNat (fun w => countRange (fun code => Good code && decide (shiftCode s code = w)) (m ^ k)) (M_AS ^ k) := by
      rw [countRange_eq_sumRangeNat]
      have h2 : sumRangeNat (fun code => if Good code = true then 1 else 0) (m ^ k) =
                sumRangeNat (fun code => sumRangeNat (fun w => if (Good code && decide (shiftCode s code = w)) = true then 1 else 0) (M_AS ^ k)) (m ^ k) := by
        apply sumRangeNat_congr; intro code hcode
        cases hG : Good code
        · simp [sumRangeNat_zero]
        · simp only [Bool.true_and, ↓reduceIte]
          have hlt := hshift_lt s code hs hSs hcode
          have hdel : ∀ n, (shiftCode s code < n → sumRangeNat (fun w => if decide (shiftCode s code = w) = true then 1 else 0) n = 1) ∧
                           (n ≤ shiftCode s code → sumRangeNat (fun w => if decide (shiftCode s code = w) = true then 1 else 0) n = 0) := by
            intro n; induction n with
            | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
            | succ r ih =>
                constructor
                · intro h; simp only [sumRangeNat]
                  by_cases heq : shiftCode s code = r
                  · rw [ih.2 (by omega)]; simp [heq]
                  · rw [ih.1 (by omega)]; simp [heq]
                · intro h; simp only [sumRangeNat]
                  have hne : shiftCode s code ≠ r := by omega
                  rw [ih.2 (by omega)]; simp [hne]
          exact ((hdel (M_AS ^ k)).1 hlt).symm
      rw [h2, sumRangeNat_swap]
      exact sumRangeNat_congr (fun w _ => (countRange_eq_sumRangeNat _ (m ^ k)).symm)
    rw [h1, countRange_eq_sumRangeNat]
    apply sumRangeNat_le; intro w _
    by_cases hpos : 0 < countRange (fun code => Good code && decide (shiftCode s code = w)) (m ^ k)
    · obtain ⟨c0, hc0, hp0⟩ := countRange_pos_iff.mp hpos
      have hhitw : hit s w = true := by
        simp only [hit, hSs, Bool.true_and, List.any_eq_true]
        exact ⟨c0, List.mem_range.mpr hc0, hp0⟩
      simp only [hhitw, ↓reduceIte]
      -- At most 1 code maps to `w` by `hshift_inj`!
      have hle1 : countRange (fun code => Good code && decide (shiftCode s code = w)) (m ^ k) ≤ 1 := by
        apply countRange_le_of_inj (B := 1) (fun code => Good code && decide (shiftCode s code = w)) (fun _ => 0)
        · intro _ _ _; omega
        · intro c1 c2 hc1 hc2 h1' h2' _
          have he1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp h1').2
          have he2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp h2').2
          exact hshift_inj s c1 c2 hs hSs hc1 hc2 (he1.trans he2.symm)
      exact hle1
    · omega
  have htot_hit : countRange S N * countRange Good (m ^ k) ≤
      sumRangeNat (fun w => countRange (fun s => hit s w) N) (M_AS ^ k) := by
    have h1 : countRange S N * countRange Good (m ^ k) ≤
              sumRangeNat (fun s => countRange (fun w => hit s w) (M_AS ^ k)) N := by
      rw [countRange_eq_sumRangeNat, ← sumRangeNat_mul_right]
      apply sumRangeNat_le; intro s hs
      cases hSs : S s
      · simp
      · simp only [↓reduceIte, Nat.one_mul]; exact hhit_ge s hs hSs
    have hswap : sumRangeNat (fun s => countRange (fun w => hit s w) (M_AS ^ k)) N =
                 sumRangeNat (fun w => countRange (fun s => hit s w) N) (M_AS ^ k) := by
      calc sumRangeNat (fun s => countRange (fun w => hit s w) (M_AS ^ k)) N
          = sumRangeNat (fun s => sumRangeNat (fun w => if hit s w then 1 else 0) (M_AS ^ k)) N :=
            sumRangeNat_congr (fun s _ => countRange_eq_sumRangeNat _ _)
        _ = sumRangeNat (fun w => sumRangeNat (fun s => if hit s w then 1 else 0) N) (M_AS ^ k) :=
            sumRangeNat_swap _ N (M_AS ^ k)
        _ = sumRangeNat (fun w => countRange (fun s => hit s w) N) (M_AS ^ k) :=
            sumRangeNat_congr (fun w _ => (countRange_eq_sumRangeNat _ _).symm)
    rwa [← hswap]
  -- Pick `w0 < M_AS ^ k` attaining at least the average `countRange S N * countRange Good (m^k) / M_AS^k`!
  have hex_w0 : ∃ w0, w0 < M_AS ^ k ∧
      countRange S N * countRange Good (m ^ k) ≤ M_AS ^ k * countRange (fun s => hit s w0) N := by
    apply Classical.byContradiction; intro hno
    have hall : ∀ w, w < M_AS ^ k → M_AS ^ k * countRange (fun s => hit s w) N + 1 ≤ countRange S N * countRange Good (m ^ k) := by
      intro w hw
      have hlt : M_AS ^ k * countRange (fun s => hit s w) N < countRange S N * countRange Good (m ^ k) :=
        Nat.lt_of_not_ge (fun hge => hno ⟨w, hw, hge⟩)
      omega
    have hsum := sumRangeNat_le hall
    rw [sumRangeNat_add, sumRangeNat_mul_left, sumRangeNat_const, sumRangeNat_const, Nat.mul_one] at hsum
    have hpos : 0 < M_AS ^ k := Nat.pow_pos hAS_pos
    have hmul := Nat.mul_le_mul_left (M_AS ^ k) htot_hit
    omega
  obtain ⟨w0, _, hw0⟩ := hex_w0
  let T : Nat → Bool := fun s => hit s w0
  refine ⟨T, ?_, ?_, ?_⟩
  · intro t _ hTt
    exact ((Bool.and_eq_true _ _).mp hTt).1
  · have hmul1 := Nat.mul_le_mul_left 2 hw0
    have hmul2 := Nat.mul_le_mul_right (countRange S N) hGood_half
    have e1 : 2 * (countRange S N * countRange Good (m ^ k)) = 2 * countRange Good (m ^ k) * countRange S N := by ac_rfl
    have e2 : 2 * (M_AS ^ k * countRange T N) = 2 * M_AS ^ k * countRange T N := by ac_rfl
    change 2 * (countRange S N * countRange Good (m ^ k)) ≤ 2 * (M_AS ^ k * countRange T N) at hmul1
    change m ^ k * countRange S N ≤ 2 * M_AS ^ k * countRange T N
    omega
  · -- Step 4: Triangle inequality on `L^{2p}` for any `t1, t2 ∈ T`!
    intro t1 t2 ht1 ht2 hT1 hT2
    have hS1 : S t1 = true := ((Bool.and_eq_true _ _).mp hT1).1
    have hS2 : S t2 = true := ((Bool.and_eq_true _ _).mp hT2).1
    have hex1 := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp hT1).2
    have hex2 := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp hT2).2
    obtain ⟨c1, hc1_mem, hc1_good_eq⟩ := hex1
    obtain ⟨c2, hc2_mem, hc2_good_eq⟩ := hex2
    have hc1 : c1 < m ^ k := List.mem_range.mp hc1_mem
    have hc2 : c2 < m ^ k := List.mem_range.mp hc2_mem
    have hG1 : err c1 ≤ 2 * E_avg := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc1_good_eq).1
    have hG2 : err c2 ≤ 2 * E_avg := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc2_good_eq).1
    have hsc1 : shiftCode t1 c1 = w0 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc1_good_eq).2
    have hsc2 : shiftCode t2 c2 = w0 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc2_good_eq).2
    -- From `shiftCode t1 c1 = shiftCode t2 c2`, deduce `a_{1,j} + t1 = a_{2,j} + t2 (mod N)` for all `j < k`!
    have hshift_eq : ∀ j, j < k →
        addMod N (As.getD (digitBase m c1 j) 0) t1 = addMod N (As.getD (digitBase m c2 j) 0) t2 := by
      have hlt_l : ∀ s c, s < N → S s = true → ∀ x ∈ shiftTuple s c, x < M_AS := by
        intro s c hs hSs x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        have hAj := hAs_mem (digitBase m c j) (digitBase_lt hA c j)
        have hmem : addMod N (As.getD (digitBase m c j) 0) s ∈ ASs :=
          (filterRange_mem_iff AS N _).mpr ⟨addMod_lt hN _ _, addSumsetMod_mem hN hAj.1 hs hAj.2 hSs⟩
        have hf := (findIdx_getD hmem).1; rwa [hASs_len] at hf
      have htup : shiftTuple t1 c1 = shiftTuple t2 c2 :=
        encodeTuple_inj hAS_pos (by simp [shiftTuple]) (hlt_l t1 c1 ht1 hS1) (hlt_l t2 c2 ht2 hS2) (hsc1.trans hsc2.symm)
      intro j hj
      have hidx_eq : findIdx (addMod N (As.getD (digitBase m c1 j) 0) t1) ASs =
                     findIdx (addMod N (As.getD (digitBase m c2 j) 0) t2) ASs := by
        have hmap : ∀ (L : List Nat),
            L.map (fun r => findIdx (addMod N (As.getD (digitBase m c1 r) 0) t1) ASs) =
            L.map (fun r => findIdx (addMod N (As.getD (digitBase m c2 r) 0) t2) ASs) →
            ∀ r ∈ L, findIdx (addMod N (As.getD (digitBase m c1 r) 0) t1) ASs =
                     findIdx (addMod N (As.getD (digitBase m c2 r) 0) t2) ASs := by
          intro L; induction L with
          | nil => intro _ _ h; cases h
          | cons a as ih =>
              intro h r hr; simp only [List.map_cons, List.cons.injEq] at h
              rcases List.mem_cons.mp hr with rfl | htail
              · exact h.1
              · exact ih h.2 r htail
        exact hmap (List.range k) htup j (List.mem_range.mpr hj)
      have hA1 := hAs_mem (digitBase m c1 j) (digitBase_lt hA c1 j)
      have hA2 := hAs_mem (digitBase m c2 j) (digitBase_lt hA c2 j)
      have hm1 : addMod N (As.getD (digitBase m c1 j) 0) t1 ∈ ASs :=
        (filterRange_mem_iff AS N _).mpr ⟨addMod_lt hN _ _, addSumsetMod_mem hN hA1.1 ht1 hA1.2 hS1⟩
      have hm2 : addMod N (As.getD (digitBase m c2 j) 0) t2 ∈ ASs :=
        (filterRange_mem_iff AS N _).mpr ⟨addMod_lt hN _ _, addSumsetMod_mem hN hA2.1 ht2 hA2.2 hS2⟩
      rw [← (findIdx_getD hm1).2, ← (findIdx_getD hm2).2, hidx_eq]
    -- Cancellation of the empirical sum at `x - t1` vs `x - t2`!
    have hdiff_id : ∀ x, x < N →
        (k : Int) * (convBool N A B (subMod N x t2) : Int) - (k : Int) * (convBool N A B (subMod N x t1) : Int) =
        sumRange (fun j => D (subMod N x t1) (digitBase m c1 j)) k -
        sumRange (fun j => D (subMod N x t2) (digitBase m c2 j)) k := by
      intro x _
      have hemp : sumRange (fun j => (m : Int) * (if B (subMod N (subMod N x t1) (As.getD (digitBase m c1 j) 0)) then 1 else 0)) k =
                  sumRange (fun j => (m : Int) * (if B (subMod N (subMod N x t2) (As.getD (digitBase m c2 j) 0)) then 1 else 0)) k := by
        apply sumRange_congr; intro j hj
        rw [subMod_subMod_eq hN, subMod_subMod_eq hN, addMod_comm N t1, addMod_comm N t2, hshift_eq j hj]
      simp only [D, sumRange_sub, sumRange_const]
      rw [hemp]; omega
    -- Reindex `x ↦ addMod N x t1` to match `addMod N x (subMod N t1 t2)`!
    have hshift_reidx : ∀ x, x < N →
        subMod N (addMod N x t1) t2 = addMod N x (subMod N t1 t2) := by
      intro x hx
      have h1 : (subMod N (addMod N x t1) t2 + t2) % N = (x + t1) % N := by
        have hc := addMod_subMod_cancel hN (addMod_lt hN x t1) (y := t2)
        unfold addMod at hc ⊢; exact hc
      have h2 : (addMod N x (subMod N t1 t2) + t2) % N = (x + t1) % N := by
        have hc := addMod_subMod_cancel hN ht1 (y := t2)
        calc (addMod N x (subMod N t1 t2) + t2) % N
            = addMod N (addMod N x (subMod N t1 t2)) t2 := rfl
          _ = addMod N x (addMod N (subMod N t1 t2) t2) := addMod_assoc N _ _ _
          _ = addMod N x t1 := by rw [hc]
          _ = (x + t1) % N := rfl
      have heq := mod_eq_of_add_mod_eq hN (h1.trans h2.symm)
      rwa [Nat.mod_eq_of_lt (subMod_lt hN _ _), Nat.mod_eq_of_lt (addMod_lt hN _ _)] at heq
    calc sumRange (fun x => ((k : Int) * (convBool N A B (addMod N x (subMod N t1 t2)) : Int) -
            (k : Int) * (convBool N A B x : Int)) ^ (2 * p)) N
        = sumRange (fun x => ((k : Int) * (convBool N A B (subMod N (addMod N x t1) t2) : Int) -
            (k : Int) * (convBool N A B (subMod N (addMod N x t1) t1) : Int)) ^ (2 * p)) N := by
          apply sumRange_congr; intro x hx
          rw [hshift_reidx x hx, subMod_addMod_cancel hN hx]
      _ = sumRange (fun x => ((k : Int) * (convBool N A B (subMod N x t2) : Int) -
            (k : Int) * (convBool N A B (subMod N x t1) : Int)) ^ (2 * p)) N :=
          sumRange_addMod_shift hN t1 (fun x => ((k : Int) * (convBool N A B (subMod N x t2) : Int) -
            (k : Int) * (convBool N A B (subMod N x t1) : Int)) ^ (2 * p))
      _ = sumRange (fun x => (sumRange (fun j => D (subMod N x t1) (digitBase m c1 j)) k -
            sumRange (fun j => D (subMod N x t2) (digitBase m c2 j)) k) ^ (2 * p)) N :=
          sumRange_congr (fun x hx => by rw [hdiff_id x hx])
      _ ≤ sumRange (fun x => (2 ^ (2 * p) : Int) *
            ((sumRange (fun j => D (subMod N x t1) (digitBase m c1 j)) k) ^ (2 * p) +
             (sumRange (fun j => D (subMod N x t2) (digitBase m c2 j)) k) ^ (2 * p))) N :=
          sumRange_le (fun x _ => int_sub_even_pow_le _ _ p)
      _ = (2 ^ (2 * p) : Int) * (err c1 + err c2) := by
          rw [sumRange_mul_left, sumRange_add]
          congr 1; congr 1
          · exact sumRange_subMod_shift hN t1 (fun x => (sumRange (fun j => D x (digitBase m c1 j)) k) ^ (2 * p))
          · exact sumRange_subMod_shift hN t2 (fun x => (sumRange (fun j => D x (digitBase m c2 j)) k) ^ (2 * p))
      _ ≤ (2 ^ (2 * p) : Int) * (4 * E_avg) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by
            have h0 : (0 : Int) ≤ ((2 ^ (2 * p) : Nat) : Int) := Int.natCast_nonneg _
            rwa [Int.natCast_pow] at h0)
      _ = (2 ^ (2 * p + 2) : Int) * (N : Int) * (k ^ p : Int) * (p ^ (2 * p) : Int) * ((m : Int) ^ (2 * p)) := by
          have hpow : (2 : Int) ^ (2 * p + 2) = (2 : Int) ^ (2 * p) * 4 := by
            rw [Int.pow_add]; rfl
          simp only [E_avg]
          rw [hpow]; ac_rfl

end PFRFrontier

