# Zero-Mathlib Lean 4 Formalization of PFR over $\mathbb{F}_2^n$, Bourgain Regular Bohr Sets & Kelley–Meka Spectral Positivity, Krachun's Multi-Prime Paley Chains Beyond $3/4$, Skew-Corner Extremals, and 4-AP Sherali–Adams Round-2 Duals

**Archive ID:** `0TH-2026-100` (Results `R327–R330`)
**Author:** Alexander Stephen Donahue ([ORCID `0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))
**Affiliation:** Independent Researcher, Spokane, Washington, USA
**Toolchain:** `leanprover/lean4:v4.36.0` · **Zero Mathlib** · `autoImplicit = false` · `warningAsError = true`
**Status:** **Not peer reviewed.** **Erdős Problem #142 (`$10,000`) remains OPEN WORLDWIDE.**

---

## Executive Summary

This repository delivers a standalone, **zero-Mathlib** Lean `v4.36.0` formalization (**14 files, 20,578 lines, 594 declarations**, **64 axiom-audited declarations**, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**, independently re-verified via `lake env leanchecker --fresh`) together with an AMS-LaTeX monograph (`paper/main.tex`) and an AST-audited zero-float Python verification oracle (`scripts/verify_pfr_frontier.py`, **83 exact integer checks + live Lean tamper test**), spanning four sovereign pillars:

1. **Pillar 1 (`R327` · `PFRFrontier/PFR_F2.lean` + 5 foundation modules — 11,953 lines):**
   Unconditional zero-Mathlib proof of the Gowers–Green–Manners–Tao **Polynomial Freiman–Ruzsa Theorem (Marton's Conjecture)** over $\mathbb{F}_2^n$ (`pfr_f2_unconditional`): every nonempty $A \subseteq \mathbb{F}_2^n$ with $|A \oplus A| \le K |A|$ is covered by at most $2 K^{32}$ translates of a subgroup $H \le \mathbb{F}_2^n$ with $|H| \le |A|$ — proved via a cleared-denominator integer $\tau$-functional ($\eta = 1/25$), well-founded `Nat` descent potential (zero compactness / zero `Real`), double Marton fibring, and 3-way cyclic entropic BSG.
2. **Pillar 2 (`R328` · `PFRFrontier/RegularBohrAndKelleyMeka.lean` — 3,092 lines):**
   **Bourgain's (1999) Regular Bohr Sets** on $\mathbb{Z}/N\mathbb{Z}$ (`bohr_pigeonhole_lower_bound`, `bohr_doubling_bound`, pure-`Nat` Vitali `vitali_covering_bound`, `bourgain_regular_bohr_exists`, `regular_bohr_convolution_smoothing`, `regular_bohr_shift_density_transfer`, `regular_bohr_3ap_density_transfer`); **physical-space Kelley–Meka (2023) Spectral Positivity** for **ALL even and odd $k \ge 1$** via an exact sum-of-squares identity (`kelley_meka_spectral_sos_identity`, `kelley_meka_spectral_positivity_zmod`, `kelley_meka_sifting_zmod`, 100% choice-free `[propext, Quot.sound]`); and **All-Group Croot–Sisask (2010) $L^{2p}$ Almost-Periodicity** on arbitrary cyclic groups $\mathbb{Z}/N\mathbb{Z}$ (`croot_sisask_l2p_zmod`).
3. **Pillar 3 (`R329` · `PFRFrontier/KrachunPaleyChains.lean` — 1,623 lines):**
   **World-first zero-Mathlib formalization** of Dmitry Krachun's (Aug 2026, `arXiv:2608.01325`) breakthrough breaking Imre Ruzsa's 42-year-old $3/4$ Furstenberg–Sárközy barrier: Bézout/Euclid/Fermat's Little Theorem, Paley tournament anti-symmetry ($p \equiv 3 \bmod 4$), $p$-adic ranked-block lemma (`padic_ranked_block_lemma`, `padic_block_card`), universal $k$-prime CRT + Archimedean gluing with zero pigeonhole loss (`krachun_glued_set_square_diff_free`), pure-kernel certification of all 10 Krachun Paley chains (`krachunCfgs_valid`), and the pure-`Nat` infinite-family theorem `krachun_breaks_ruzsa_three_quarters_infinitely_often` ($\forall K,\ \exists N \ge K,\ \exists A \subseteq [0, N)$ square-difference-free with $N^{752} < |A|^{1000}$ and $N^3 < |A|^4$).
4. **Pillar 4 (`R330` · `PFRFrontier/SkewCornersAndSA4AP.lean` — 3,304 lines):**
   - *Part A (Skew-Corner Theory):* Square-root-free Walsh–Fourier potential bound `(n + 1) |S|^2 ≤ 16 |B| 2^{3n} ≤ 16 · 16^n` (`skew_corner_f2_potential_bound`, `skew_corner_f2_walsh_bound`); two infinite lower families (`skew_corner_f2_lower_family`, `skew_corner_z2m_lower_family`); universal Cayley clique-translate bounds; and pure-kernel exact values (`0 native_decide`) across 8 groups establishing non-isomorphic group splittings (`sc(ℤ/4ℤ) = 4 < 6 = sc(𝔽₂²)` and `sc(ℤ/8ℤ) = 12 < 16 = sc(𝔽₂³)`), classical corner separation (`5 < 12 ≤ cor(ℤ/5ℤ)`), phase dip (`sc(ℤ/6ℤ) = 9 > 7 = sc(ℤ/7ℤ) < 12 = sc(ℤ/8ℤ)`), and first prime breaking `sc(ℤ/pℤ) = p` (`sc(ℤ/11ℤ) = 15 > 11`).
   - *Part B (4-AP Sherali–Adams Round-2 Dual Bridge):* Universal all-$p \ge 3$, all-$n \ge 1$ analytic `SA_R2` dual on $(\mathbb{Z}/p\mathbb{Z})^n$ strictly improving Round-1 `LP_1` (`sa_r2_fpn_strict_improvement`; `sa_r2_f5n_beats_three_quarters`: $9/13 < 3/4$ on $\mathbb{F}_5^n$); exact integer `SA_R2` duals on `[7]` ($\le 5D$), `[11]` ($\le 8D$), `[12]` ($7\sum y \le 60D$), `[13]` ($\le 9D$); and choice-free all-$N$ subadditivity (`sa_r2_4ap_all_N_subadditive`: $7\sum y \le (5N+12)D$ and $13\sum y \le (9N+48)D$).

---

## Independent Verification & Reproduction

```bash
lake build PFRFrontier Challenge Solution
lake env lean VerifyAxioms.lean
diff -u audit_artifacts/verify_axioms_output.txt <(lake env lean VerifyAxioms.lean)
lake env leanchecker --fresh PFRFrontier
lake env leanchecker --fresh Solution
python3 scripts/verify_pfr_frontier.py --tamper-test
sha256sum -c CHECKSUMS.sha256
```

## Axiom Audit Summary (`audit_artifacts/verify_axioms_output.txt`)

All **64** audited declarations (`42` headline theorems across Pillars 1–4, `8` non-vacuity/negative controls in `PFRFrontier/NonVacuityAndControls.lean`, and `14` Palomar `Solution` discharges matching `Challenge.lean` and `comparator.json`) depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`, with **17 declarations 100% choice-free** (`[propext, Quot.sound]`). Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms.

## Licenses & AI-Assistance Disclosure

- **Code (`PFRFrontier/`, `*.lean`, `scripts/`, `.github/`):** Apache License 2.0 (`LICENSE`).
- **Manuscript, PDF, and Documentation (`paper/`, `dist/`, `*.md`):** CC-BY-4.0 (`LICENSE-DOCS`).
- **AI Disclosure:** Large language model tooling (Antigravity / Gemini) assisted with Lean 4 tactic engineering, LaTeX typesetting, and verification-script drafting under direct human authorship, mathematical review, and kernel verification by Alexander Stephen Donahue.
