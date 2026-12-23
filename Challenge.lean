import PFRFrontier.Core
import PFRFrontier.PFR_F2
import PFRFrontier.RegularBohrAndKelleyMeka
import PFRFrontier.KrachunPaleyChains
import PFRFrontier.SkewCornersAndSA4AP

/-!
# Palomar Challenge Specification (`Challenge.lean`)

Statement-only `Prop` specifications for all 14 Palomar targets across the four pillars of
`erdos-142-pfr-bohr-skew-corners-and-paley-chains`.
Zero `sorry`, zero `axiom`. `Solution.lean` independently discharges every specification
and `VerifyAxioms.lean` audits `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.
-/

namespace Challenge

open PFRFrontier

/-- Target 1 (Pillar 1): Unconditional Polynomial Freiman–Ruzsa Theorem (Marton's Conjecture)
    over `𝔽₂ⁿ` (`|A ⊕ A| ≤ K |A| → ∃ H ≤ 𝔽₂ⁿ, |H| ≤ |A| ∧ ∃ T, |T| ≤ 2 K³² ∧ A ⊆ T ⊕ H`). -/
def PFR_F2_Unconditional : Prop :=
  ∀ (n K : Nat) (A : Nat → Bool),
    0 < countRange A (2 ^ n) →
    countRange (xorSumset n A A) (2 ^ n) ≤ K * countRange A (2 ^ n) →
    ∃ (H : Nat → Bool),
      IsSubgroupF2 n H ∧
      countRange H (2 ^ n) ≤ countRange A (2 ^ n) ∧
      ∃ (T : Nat → Bool),
        countRange T (2 ^ n) ≤ 2 * K ^ 32 ∧
        ∀ a, a < 2 ^ n → A a = true →
          ∃ t h, t < 2 ^ n ∧ h < 2 ^ n ∧ T t = true ∧ H h = true ∧ a = t ^^^ h

/-- Target 2 (Pillar 2A): Bourgain's (1999) Regular Bohr Set Existence, Pigeonhole Lower Bound,
    Doubling, and Pure-`Nat` Vitali Covering on `ℤ/Nℤ`. -/
def BourgainRegularBohrExistence : Prop :=
  (∀ (N : Nat), 0 < N → ∀ (freqs : List Nat) (rad m : Nat),
    0 < m → N ≤ m * (rad + 1) → N ≤ m ^ freqs.length * bohrCard N freqs rad) ∧
  (∀ (N : Nat), 0 < N → ∀ (freqs : List Nat) (rad : Nat),
    bohrCard N freqs (2 * rad) ≤ 4 ^ freqs.length * bohrCard N freqs rad) ∧
  (∀ (N : Nat), 0 < N → ∀ (freqs : List Nat) (R : Nat),
    8 ≤ R → ∃ t, IsRegularBohr N freqs R t)

/-- Target 3 (Pillar 2B): Regular Bohr Convolution Smoothing & 3-AP Density Transfer on `ℤ/Nℤ`. -/
def RegularBohrConvolutionSmoothingAnd3APTransfer : Prop :=
  (∀ (N : Nat), 0 < N → ∀ (freqs : List Nat) (R t h : Nat),
    IsRegularBohr N freqs R t → 100 * (freqs.length + 1) * h ≤ R →
    let B  := BohrSet N freqs t
    let B' := BohrSet N freqs h
    R * sumRangeNat (fun x =>
      Int.natAbs ((convBool N B B' x : Int) - (bohrCard N freqs h : Int) * (if B x then 1 else 0))) N ≤
    400 * (freqs.length + 1) * h * bohrCard N freqs t * bohrCard N freqs h) ∧
  (∀ (N : Nat), 0 < N → ∀ (freqs : List Nat) (t h : Nat) (A : Nat → Bool),
    let B  := BohrSet N freqs t
    let B' := BohrSet N freqs h
    sumRangeNat (fun x => if B x then
      sumRangeNat (fun y => if B' y then
        countRange (fun d => B' (addMod N y d) && B' (addMod N y (2 * d)) &&
          A (addMod N x y) && A (addMod N (addMod N x y) d) && A (addMod N (addMod N x y) (2 * d))) N
      else 0) N else 0) N ≤
    bohrCard N freqs h * threeAPCountZ N A)

/-- Target 4 (Pillar 2C): Physical-Space Kelley–Meka (2023) Spectral Positivity (ALL `k ≥ 1`,
    even and odd!) via Exact Sum-of-Squares Identity + `L²` Sifting on `ℤ/Nℤ`. -/
def KelleyMekaSpectralPositivityAndSifting : Prop :=
  (∀ (N : Nat), 0 < N → ∀ (f : Nat → Int) (m : Nat),
    sumRange (fun d => (autoCorrZ N f d) ^ (m + 1)) N =
    sumRange (fun idx => (sumRange (fun x => diffTupleProd N f x m idx) N) ^ 2) (N ^ m)) ∧
  (∀ (N : Nat), 0 < N → ∀ (f : Nat → Int) (k : Nat), 1 ≤ k →
    0 ≤ sumRange (fun d => (autoCorrZ N f d) ^ k) N) ∧
  (∀ (N : Nat), 0 < N → ∀ (A B : Nat → Bool) (f : Nat → Int),
    let indA : Nat → Int := fun x => if A x then 1 else 0
    let indB : Nat → Int := fun x => if B x then 1 else 0
    (sumRange (fun x => indA x * convZ N indB f x) N) ^ 2 ≤
      (countRange A N : Int) * sumRange (fun x => (convZ N indB f x) ^ 2) N ∧
    sumRange (fun x => (convZ N indA indA x) ^ 2) N =
      sumRange (fun d => (autoCorrZ N indA d) ^ 2) N)

/-- Target 5 (Pillar 2D): All-Group Croot–Sisask (2010) `L^{2p}` Almost-Periodicity on `ℤ/Nℤ`. -/
def CrootSisaskAlmostPeriodicityZMod : Prop :=
  ∀ (N : Nat), 0 < N → ∀ (A B S : Nat → Bool),
    0 < countRange A N → 0 < countRange S N →
    ∀ (p k : Nat), 0 < p → 0 < k →
    let AS := addSumsetMod N A S
    ∃ T : Nat → Bool,
      (∀ t, t < N → T t = true → S t = true) ∧
      (countRange A N) ^ k * countRange S N ≤ 2 * (countRange AS N) ^ k * countRange T N ∧
      ∀ t1 t2, t1 < N → t2 < N → T t1 = true → T t2 = true →
        sumRange (fun x =>
          ((k : Int) * (convBool N A B (addMod N x (subMod N t1 t2)) : Int) -
           (k : Int) * (convBool N A B x : Int)) ^ (2 * p)) N ≤
        (2 ^ (2 * p + 2) : Int) * (N : Int) * (k ^ p : Int) * (p ^ (2 * p) : Int) *
          ((countRange A N : Int) ^ (2 * p))

/-- Target 6 (Pillar 3A): Paley Tournament Anti-Symmetry (`p ≡ 3 mod 4`) and
    Krachun `p`-adic Ranked-Block Lemma + Exact Block Cardinality. -/
def PaleyAntisymmetryAndPadicRankedBlock : Prop :=
  (∀ (p a : Nat), IsPrimeNat p → p % 4 = 3 → a % p ≠ 0 →
    ¬((∃ x, x * x % p = a % p) ∧ (∃ y, y * y % p = (p - a % p) % p))) ∧
  (∀ (p : Nat) (C : List Nat), IsPrimeNat p → IsPaleyChain p C → ∀ (e : Nat),
    (∀ x y s, inPadicBlock p C e x = true → inPadicBlock p C e y = true →
      (x + s * s) % p ^ (2 * e) = y % p ^ (2 * e) → x ≠ y →
      padicRank p C e y < padicRank p C e x) ∧
    countRange (inPadicBlock p C e) (p ^ (2 * e)) = (C.length * p) ^ e)

/-- Target 7 (Pillar 3B): Universal `k`-Prime CRT + Archimedean Gluing (Zero Pigeonhole Loss). -/
def KrachunMultiPrimeCRTGluing : Prop :=
  ∀ (cs : List PrimeBlockCfg), ValidCfgs cs →
    let M := cfgsMod cs
    let N := M * cfgsRankBound cs
    let A : Nat → Bool := fun z => cfgsInCRT cs (z % M) && decide (z / M = cfgsTotalRank cs (z % M))
    SquareDiffFree N A ∧ countRange A N = cfgsCard cs

/-- Target 8 (Pillar 3C): Dmitry Krachun's (Aug 2026) Infinite-Family Breakthrough Breaking
    Ruzsa's 42-Year-Old `3/4` Furstenberg–Sárközy Barrier (`N^752 < |A|^1000` and `N^3 < |A|^4`). -/
def KrachunBreaksRuzsaThreeQuarters : Prop :=
  ∀ (K : Nat),
    ∃ (N : Nat) (A : Nat → Bool),
      K ≤ N ∧
      SquareDiffFree N A ∧
      N ^ 752 < (countRange A N) ^ 1000 ∧
      N ^ 3 < (countRange A N) ^ 4

/-- Target 9 (Pillar 4A): Unconditional All-`n` Skew-Corner Potential & Walsh Bound on `𝔽₂ⁿ`
    (`(n + 1) |S|² ≤ 16 |B| 2^{3n} ≤ 16 · 16ⁿ`, sharper than `12 · 4ⁿ / √n`). -/
def SkewCornerF2PotentialAndWalshBound : Prop :=
  ∀ (n : Nat) (S : Nat → Nat → Bool),
    IsSkewCornerFreeF2 n S →
    (n + 1) * (skewCardF2 n S) ^ 2 ≤ 16 * countRange (skewProjF2 n S) (2 ^ n) * 2 ^ (3 * n) ∧
    (n + 1) * (skewCardF2 n S) ^ 2 ≤ 16 * 16 ^ n ∧
    n * (skewCardF2 n S) ^ 2 ≤ 144 * 16 ^ n

/-- Target 10 (Pillar 4A): Two Infinite Skew-Corner-Free Lower-Bound Families
    (`|S| = (n + 1) 2^{n - 1}` on `𝔽₂ⁿ` for all `n ≥ 1`, `|S| = 3m` on `ℤ/2mℤ` for all `m ≥ 3`). -/
def SkewCornerInfiniteLowerFamilies : Prop :=
  (∀ (n : Nat), 1 ≤ n →
    ∃ S : Nat → Nat → Bool, IsSkewCornerFreeF2 n S ∧ skewCardF2 n S = (n + 1) * 2 ^ (n - 1)) ∧
  (∀ (m : Nat), 3 ≤ m →
    ∃ S : Nat → Nat → Bool, IsSkewCornerFreeZ (2 * m) S ∧ skewCardZ (2 * m) S = 3 * m)

/-- Target 11 (Pillar 4A): Pure-Kernel Exact Skew-Corner Determinations, Non-Isomorphic Group
    Splittings (`4 < 6`, `12 < 16`), Classical Corner Separation (`5 < 12`), Phase Dip (`9 > 7 < 12`),
    and First Prime Anomaly `sc(ℤ/11ℤ) = 15 > 11`. -/
def SkewCornerExactSplittingDipAndPrime11 : Prop :=
  ((∀ S, IsSkewCornerFreeZ 4 S → skewCardZ 4 S ≤ 4) ∧ (∃ S, IsSkewCornerFreeZ 4 S ∧ skewCardZ 4 S = 4)) ∧
  ((∀ S, IsSkewCornerFreeF2 2 S → skewCardF2 2 S ≤ 6) ∧ (∃ S, IsSkewCornerFreeF2 2 S ∧ skewCardF2 2 S = 6)) ∧
  ((∀ S, IsSkewCornerFreeZ 5 S → skewCardZ 5 S ≤ 5) ∧ (∃ C, IsClassicalCornerFreeZ 5 C ∧ skewCardZ 5 C = 12)) ∧
  ((∀ S, IsSkewCornerFreeZ 6 S → skewCardZ 6 S ≤ 9) ∧ (∃ S, IsSkewCornerFreeZ 6 S ∧ skewCardZ 6 S = 9)) ∧
  ((∀ S, IsSkewCornerFreeZ 7 S → skewCardZ 7 S ≤ 7) ∧ (∃ S, IsSkewCornerFreeZ 7 S ∧ skewCardZ 7 S = 7)) ∧
  ((∀ S, IsSkewCornerFreeZ 8 S → skewCardZ 8 S ≤ 12) ∧ (∃ S, IsSkewCornerFreeZ 8 S ∧ skewCardZ 8 S = 12)) ∧
  ((∀ S, IsSkewCornerFreeF2 3 S → skewCardF2 3 S ≤ 16) ∧ (∃ S, IsSkewCornerFreeF2 3 S ∧ skewCardF2 3 S = 16)) ∧
  ((∀ S, IsSkewCornerFreeZ 11 S → skewCardZ 11 S ≤ 15) ∧ (∃ S, IsSkewCornerFreeZ 11 S ∧ skewCardZ 11 S = 15))

/-- Target 12 (Pillar 4B): Universal All-`p ≥ 3`, All-`n ≥ 1` Analytic `SA_R2` Dual on `(ℤ/pℤ)ⁿ`
    Strictly Improving Round-1 `LP₁`, plus `𝔽₅ⁿ` `9/13 < 3/4` Corollary. -/
def SAR2UniversalFpnStrictImprovement : Prop :=
  (∀ {p n : Nat} {D : Int} {y : Nat → Int} {z : Nat → Nat → Int},
    IsSAR2_Fpn p n D y z →
    ((p : Int) ^ 2 - 3 * (p : Int) + 3) * sumRange y (p ^ n) ≤
      (((p : Int) - 2) ^ 2) * ((p ^ n : Nat) : Int) * D ∧
    (((p : Int) - 2) ^ 2) * ((p : Int) - 1) < ((p : Int) - 2) * ((p : Int) ^ 2 - 3 * (p : Int) + 3)) ∧
  (∀ {n : Nat} {D : Int} {y : Nat → Int} {z : Nat → Nat → Int},
    IsSAR2_Fpn 5 n D y z → 13 * sumRange y (5 ^ n) ≤ 9 * ((5 ^ n : Nat) : Int) * D)

/-- Target 13 (Pillar 4B): Exact Integer `SA_R2` Duals for 4-AP-Free Sets on `[7], [11], [12], [13]`. -/
def SAR2Exact4APDuals7To13 : Prop :=
  (∀ {D : Int} {y : Nat → Int} {z : Nat → Nat → Int}, IsSAR2_4AP 7 D y z → sumRange y 7 ≤ 5 * D) ∧
  (∀ {D : Int} {y : Nat → Int} {z : Nat → Nat → Int}, IsSAR2_4AP 11 D y z → sumRange y 11 ≤ 8 * D) ∧
  (∀ {D : Int} {y : Nat → Int} {z : Nat → Nat → Int}, IsSAR2_4AP 12 D y z → 7 * sumRange y 12 ≤ 60 * D) ∧
  (∀ {D : Int} {y : Nat → Int} {z : Nat → Nat → Int}, IsSAR2_4AP 13 D y z → sumRange y 13 ≤ 9 * D)

/-- Target 14 (Pillar 4B): All-`N` Subadditive 4-AP `SA_R2` Density Bounds
    (`7 ∑ y ≤ (5N + 12) D` and `13 ∑ y ≤ (9N + 48) D`, beating `3/4` asymptotically). -/
def SAR2AllN4APSubadditivity : Prop :=
  ∀ {N : Nat} {D : Int} {y : Nat → Int} {z : Nat → Nat → Int},
    IsSAR2_4AP N D y z →
    7 * sumRange y N ≤ (5 * (N : Int) + 12) * D ∧
    13 * sumRange y N ≤ (9 * (N : Int) + 48) * D

end Challenge
