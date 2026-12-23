import PFRFrontier.Core
import PFRFrontier.EntropyCore
import PFRFrontier.RuzsaDistanceAndFibring
import PFRFrontier.SubgroupAndCovering
import PFRFrontier.ConditionalRuzsaAndBSG
import PFRFrontier.PFR_F2
import PFRFrontier.RegularBohrAndKelleyMeka
import PFRFrontier.KrachunPaleyChains
import PFRFrontier.SkewCornersAndSA4AP
import PFRFrontier.NonVacuityAndControls

/-!
# PFRFrontier: Umbrella Module

Zero-Mathlib Lean `v4.36.0` formalization (`autoImplicit = false`, `warningAsError = true`,
zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms) of four sovereign pillars
in additive combinatorics relevant to Erdős Problem #142:

1. **Pillar 1 (`PFRFrontier.PFR_F2`):** Unconditional zero-Mathlib proof of the Gowers–Green–
   Manners–Tao Polynomial Freiman–Ruzsa Theorem (Marton's Conjecture) over `𝔽₂ⁿ` via a
   cleared-denominator integer `τ`-functional, finite `Nat` descent potential, double Marton
   fibring, and 3-way cyclic entropic BSG (`pfr_f2_unconditional`: `|T| ≤ 2 K³²`).
2. **Pillar 2 (`PFRFrontier.RegularBohrAndKelleyMeka`):** Bourgain's (1999) Regular Bohr Sets
   (pigeonhole lower bound, doubling, pure-`Nat` Vitali covering, existence, convolution
   smoothing, shift & 3-AP density transfer), physical-space Kelley–Meka (2023) spectral
   positivity for ALL `k ≥ 1` (even and odd!) + `L²` sifting, and all-group Croot–Sisask (2010)
   `L^{2p}` almost-periodicity on `ℤ/Nℤ`.
3. **Pillar 3 (`PFRFrontier.KrachunPaleyChains`):** World-first zero-Mathlib formalization of
   Dmitry Krachun's (Aug 2026, `arXiv:2608.01325`) breakthrough breaking Ruzsa's 42-year-old
   `3/4` Furstenberg–Sárközy barrier: Bézout/Euclid/FLT, Paley tournament anti-symmetry,
   `p`-adic ranked-block lemma, universal `k`-prime CRT + Archimedean gluing, certification of
   all 10 Krachun Paley chains, and the infinite-family theorem `N^752 < |A|^1000` & `N^3 < |A|^4`.
4. **Pillar 4 (`PFRFrontier.SkewCornersAndSA4AP`):**
   - *Part A (Skew-Corner Theory):* Walsh–Fourier square-root-free potential bound
     `(n + 1) |S|² ≤ 16 |B| 2^{3n} ≤ 16 · 16ⁿ`, two infinite lower-bound families (`𝔽₂ⁿ` and
     `ℤ/2mℤ`), Cayley clique-translate bounds, exact pure-kernel determinations for `ℤ/4ℤ`, `𝔽₂²`,
     `ℤ/5ℤ` (+ classical corner separation `5 < 12`), `ℤ/6ℤ, ℤ/7ℤ, ℤ/8ℤ` (phase dip `9 > 7 < 12`),
     `𝔽₂³` (order-8 splitting `12 < 16`), and `ℤ/11ℤ` (`15 > 11`, first prime breaking `sc = p`).
   - *Part B (4-AP Sherali–Adams Round-2 Dual Bridge):* Universal all-`p ≥ 3`, all-`n ≥ 1`
     analytic `SA_R2` dual on `(ℤ/pℤ)ⁿ` strictly improving Round-1 `LP₁` (`9/13 < 3/4` on `𝔽₅ⁿ`),
     exact integer `SA_R2` duals on `[7], [11], [12], [13]`, and all-`N` subadditivity
     (`7 ∑ y ≤ (5N + 12) D` and `13 ∑ y ≤ (9N + 48) D`).
5. **Non-Vacuity & Negative Controls (`PFRFrontier.NonVacuityAndControls`):** Eight machine-checked
   witnesses and adversarial sensitivity controls across all four pillars.
-/
