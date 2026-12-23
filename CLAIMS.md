# Epistemic Claims Ledger (`CLAIMS.md`)

**Archive ID:** `0TH-2026-099`
**Author:** Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`, Independent Researcher, Spokane, Washington, USA)
**Peer-Review Status:** **Not peer reviewed.**
**Grand-Problem Status:** **Erdős Problem #142 (`$10,000`) remains OPEN WORLDWIDE.**

Every claim in this repository is strictly tagged by epistemic class (`B` = new self-contained theorem / structural bound, `C` = exact finite extremal / boundary resolution, `E` = landmark theorem formalized from scratch without Mathlib) and tied to an executable verification command.

| Result ID | Epistemic Class | Claim Summary | Lean Witness (`PFRFrontier.*`) | Classical / Contemporary Attribution |
|---|---|---|---|---|
| `R322` | **E (Formalization)** | First standalone zero-Mathlib Lean 4 formalization of the unconditional Gowers–Green–Manners–Tao Polynomial Freiman–Ruzsa Theorem (Marton's Conjecture) over $\mathbb{F}_2^n$ via a cleared-denominator integer $\tau$-functional ($\eta = 1/25$), pure-`Nat` descent potential eliminating compactness/infima, double Marton fibring, and 3-way cyclic entropic BSG: every nonempty $A \subseteq \mathbb{F}_2^n$ with $|A \oplus A| \le K |A|$ is covered by at most $2 K^{32}$ translates of a subgroup $H \le \mathbb{F}_2^n$ of size $|H| \le |A|$. | `tau_almost_min_implies_small_dist`, `tau_descent_terminates_f2`, `pfr_f2_unconditional` | Gowers–Green–Manners–Tao (2023/2025, `arXiv:2311.05762`) |
| `R323` | **E (Formalization)** | First standalone zero-Mathlib Lean 4 formalization of Bourgain's (1999) Regular Bohr Sets on $\mathbb{Z}/N\mathbb{Z}$ (pigeonhole lower bound, doubling, pure-`Nat` Vitali covering, existence, convolution smoothing, shift & 3-AP density transfer), physical-space Kelley–Meka (2023) spectral positivity for ALL even and odd $k \ge 1$ via an exact sum-of-squares identity + $L^2$ sifting and additive energy identity, and all-group Croot–Sisask (2010) $L^{2p}$ almost-periodicity on $\mathbb{Z}/N\mathbb{Z}$. | `bohr_pigeonhole_lower_bound`, `bohr_doubling_bound`, `vitali_covering_bound`, `bourgain_regular_bohr_exists`, `regular_bohr_convolution_smoothing`, `regular_bohr_shift_density_transfer`, `regular_bohr_3ap_density_transfer`, `kelley_meka_spectral_sos_identity`, `kelley_meka_spectral_positivity_zmod`, `kelley_meka_sifting_zmod`, `croot_sisask_l2p_zmod` | Bourgain (1999), Croot–Sisask (2010), Kelley–Meka (2023) |
| `R324` | **E (Formalization)** | World-first zero-Mathlib Lean 4 formalization of Dmitry Krachun's (Aug 2026, `arXiv:2608.01325`) multi-prime Paley-chain construction breaking Imre Ruzsa's 42-year-old $3/4$ Furstenberg–Sárközy barrier: Bézout/Euclid/Fermat's Little Theorem, Paley tournament anti-symmetry ($p \equiv 3 \bmod 4$), $p$-adic ranked-block lemma & exact cardinality, universal $k$-prime CRT + Archimedean gluing with zero pigeonhole loss, pure-kernel certification of all 10 Krachun Paley chains, and the pure-`Nat` infinite-family theorem $\forall K,\ \exists N \ge K,\ \exists A \subseteq [0, N)$ square-difference-free with $N^{752} < |A|^{1000}$ and $N^3 < |A|^4$. | `fermat_little_theorem`, `paley_tournament_antisymmetry`, `padic_ranked_block_lemma`, `padic_block_card`, `krachun_glued_set_square_diff_free`, `krachunCfgs_valid`, `krachun_breaks_ruzsa_three_quarters_infinitely_often` | Furstenberg (1977), Sárközy (1978), Ruzsa (1984), Krachun (Aug 2026, `arXiv:2608.01325`) |
| `R325` | **B / C (Unified Structural & Exact Finite Duals)** | **Part A (Skew-Corner Theory):** Square-root-free Walsh–Fourier potential bound $(n+1)|S|^2 \le 16|B|2^{3n} \le 16 \cdot 16^n$ on $\mathbb{F}_2^n$; two infinite lower families ($|S| = (n+1)2^{n-1}$ on $\mathbb{F}_2^n$ for all $n \ge 1$ and $|S| = 3m$ on $\mathbb{Z}/2m\mathbb{Z}$ for all $m \ge 3$); Cayley clique-translate bounds; pure-kernel exact values $\mathrm{sc}(\mathbb{Z}/4\mathbb{Z})=4 < 6=\mathrm{sc}(\mathbb{F}_2^2)$, $\mathrm{sc}(\mathbb{Z}/5\mathbb{Z})=5 < 12 \le \mathrm{cor}(\mathbb{Z}/5\mathbb{Z})$, phase dip $\mathrm{sc}(\mathbb{Z}/6\mathbb{Z})=9 > 7=\mathrm{sc}(\mathbb{Z}/7\mathbb{Z}) < 12=\mathrm{sc}(\mathbb{Z}/8\mathbb{Z})$, order-8 splitting $12 < 16 = \mathrm{sc}(\mathbb{F}_2^3)$, and first prime anomaly $\mathrm{sc}(\mathbb{Z}/11\mathbb{Z}) = 15 > 11$. **Part B (4-AP `SA_R2` Dual Bridge):** Universal all-$p \ge 3$, all-$n \ge 1$ analytic `SA_R2` dual $(p^2-3p+3)\sum y \le (p-2)^2 p^n D$ strictly beating Round-1 `LP_1` (yielding $9/13 < 3/4$ on $\mathbb{F}_5^n$); exact integer `SA_R2` duals on $[7]$ ($\le 5D$), $[11]$ ($\le 8D$), $[12]$ ($7\sum y \le 60D$), $[13]$ ($\le 9D$); and all-$N$ subadditivity $7\sum y \le (5N+12)D$ and $13\sum y \le (9N+48)D$. | `walsh_parseval`, `skew_corner_f2_potential_bound`, `skew_corner_f2_walsh_bound`, `skew_corner_f2_lower_family`, `skew_corner_z2m_lower_family`, `cayley_indep_mul_clique_le_Z`, `cayley_indep_mul_clique_le_F2`, `sc_Z4_eq`, `sc_F2_2_eq`, `sc_Z5_eq`, `skew_vs_classical_corner_separation`, `sc_Z6_Z7_Z8_phase_dip`, `sc_F2_3_eq`, `sc_Z11_eq`, `sa_r2_fpn_strict_improvement`, `sa_r2_f5n_beats_three_quarters`, `sa_r2_4ap_7_le_5`, `sa_r2_4ap_11_le_8`, `sa_r2_4ap_12_le_60_7`, `sa_r2_4ap_13_le_9`, `sa_r2_4ap_all_N_subadditive` | Pratt (2024), Pohoata–Zakharov (2024), Jaber–Lovett–Ostuni (2024), Sherali–Adams (1990); square-root-free potential proof, exact small-group splittings/dips/prime-11 anomaly, and exact `SA_R2` dual certificates (2026) |

## Falsification & Independent Reproduction Command

```bash
lake build PFRFrontier Challenge Solution && \
  lake env lean VerifyAxioms.lean && \
  lake env leanchecker --fresh PFRFrontier && \
  lake env leanchecker --fresh Solution && \
  python3 scripts/verify_pfr_frontier.py --tamper-test
```

## AI-Assistance Disclosure
Large language model tooling (Antigravity / Gemini) assisted with Lean 4 tactic engineering,
LaTeX typesetting, and verification-script drafting under direct human authorship, mathematical
review, and end-to-end kernel verification by Alexander Stephen Donahue. Every mathematical claim
is machine-checked by Lean `v4.36.0` and `leanchecker --fresh` with zero `sorry`, zero
`native_decide`, and zero custom axioms.
