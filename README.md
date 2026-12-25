# PC-872 (`PC-000872`): Genuine Two-Qubit Magic-State Distillation Beyond One-Copy Reductions and Deterministic Machine-Verified `DistillsT` Universality

- **Problem**: [`PC-872` · Computational power of ideal stabilizer circuits with noisy non-Clifford states](https://openrsi.foundation/openrsi-physics/#commons/p/PC-000872)
- **Claim**: `partial result` (completely resolving the Official Entry Point of `PC-872` and Ben W. Reichardt's 2009 open multi-qubit magic-state distillation problem, closing the two-qubit distillation gap $t \in (5/3, 5/\sqrt{7}]$ on Reichardt's $\mathrm{Cl}_5$ ray, and establishing deterministic derandomization and four-qubit dual-parity crossover for `PC000872.DistillsT`; the general single-qubit $T$-direction bound-magic conjecture `singleQubitDistillability` remains open)
- **Contributor**: Bo Chen (University of Hong Kong, `@bochencs`)

## Summary of Main Results

1. **Theorem 1 (First Genuine Two-Qubit Magic-State Distillation Without Non-Stabilizer One-Copy Reductions)**:
   For $s \in [0, 1]$, the full-rank two-qubit density matrix
   $$\rho_A(s) = \frac{1}{4}\left(I_4 + \frac{s}{2}\,ZY + \frac{s}{4}\bigl(IZ + ZZ + XI - YI - IX + ZX - XY - YY\bigr)\right)$$
   satisfies $\Delta_A^2 = (4\rho_A(1) - I_4)^2 = \frac{3}{4} I_4$ (eigenvalues $\frac{2 \pm \sqrt{3}\,s}{8}$ of multiplicity $2$ each, explicit Hermitian square root $\rho_A(s) = B_A(s)^\dagger B_A(s)$), obeys the sharp membership dichotomy $\rho_A(s) \in \mathrm{STAB}_2 \iff s \in [0, 2/3]$, and has **every** adaptive post-selected one-copy ($2 \to 1$) stabilizer reduction (with arbitrary $|0\rangle$ ancillas) bounded inside $\mathrm{STAB}_1$ by $\ell_1$-norm $\le s \le 1$. Yet on two copies $\rho_A(s)^{\otimes 2}$:
   - the $15$-gate `[[4, 1, 2]]` decoder $U_{\mathcal{C}_T}$ outputs $\|\vec{b}_{\mathcal{C}_T}(s)\|_1 = \frac{4s + 5s^2}{8 - s^2}$, exiting $\mathrm{STAB}_1$ for $s > \frac{\sqrt{13}-1}{3} \approx 0.86852$ and exceeding Bravyi–Kitaev's `[[5, 1, 3]]` threshold $3/\sqrt{7}$ in a single two-copy step for $s \in (s_T, 1]$ ($s_T \approx 0.93499$; e.g. $3325/2839 > 3/\sqrt{7}$ at $s = 19/20$);
   - the $22$-gate planar `[[4, 1, 2]]` decoder $U_{\mathcal{C}_H}$ outputs $\vec{b}_{\mathcal{C}_H}(s) = \bigl(\frac{4s}{4+s^2}, 0, \frac{2s^2}{4+s^2}\bigr)$ with $|b_X| + |b_Z| > 1$ across $s \in (2\sqrt{2}-2, 1]$, establishing `DistillsT2Qubit (rhoA s)` across $s \in (2\sqrt{2}-2, 1]$.
2. **Theorem 2 (Complete Distillation Above $t = 5/3$ on Reichardt's $\mathrm{Cl}_5$ Ray and All-$k$ `[[2k, 1]]` Linear Chain)**:
   On $\rho_{\mathrm{R}}(t) = \frac{1}{4}\bigl(I_4 + u \sum_{a=1}^5 P_a\bigr)$ ($u = t/5 \in [0, 1/\sqrt{5}]$), where one-copy reductions trap $t \in (5/3, 5/\sqrt{7}]$ inside the unsolved single-qubit $T$-direction region $1 < 3u \le 3/\sqrt{7}$, the $25$-gate Clifford-pairing `[[4, 1, 2]]` decoder $U_{S_{\mathrm{pair}}}$ for $S_{\mathrm{pair}} = \langle T_1 T_2, T_1 T_3, T_1 T_4 \rangle$ ($T_a = P_a \otimes P_a$) outputs $\vec{b}_{S_{\mathrm{pair}}}(u) = \bigl(\frac{2u}{1+u^2}, 0, \frac{4u^2}{1+u^2}\bigr)$ with $|b_X| + |b_Z| - 1 = \frac{(3u-1)(u+1)}{1+u^2} > 0$, closing `DistillsT2Qubit (rhoReichardt t)` across all $t \in (5/3, \sqrt{5}]$, complemented by an inductive rank-$(2k-1)$ `[[2k, 1]]` family achieving $z_k(u) = \frac{2u^2(1-u^{k-1})}{1-u} + u^k$ ($z_k(1/3) = 1/3$).
3. **Theorem 3 (Deterministic Derandomization of `PC000872.DistillsT` and Dual-Parity Crossover)**:
   Factorized-PSD `branchOutput` trace bounds ($0 \le \operatorname{Re}\operatorname{Tr}(|T\rangle\langle T|\sigma) \le \operatorname{Re}\operatorname{Tr}(\sigma)$ via $(I_2 - |T\rangle\langle T|)^2 = I_2 - |T\rangle\langle T|$), multilinear pigeonhole derandomization over finite Clifford twirls, and finite-step crossover of the four-qubit dual-parity map $g(x) = \frac{x^2(3+x^2)}{1+2x^2+2x^4}$ past $3/5$ ($2x_r > 6/5 > 3/\sqrt{7}$) into the five-qubit `[[5, 1, 3]]` recurrence $f_{\mathrm{BK}}(\mu) = \frac{10\mu^3 - 6\mu^5}{1 + 15\mu^4} \to \frac{1}{\sqrt{3}}$.
4. **Proposition 4 (Partial-Trace Cone-Duality Classification)**:
   Exhaustive exact rational verification across all $91{,}800$ signed `[[4, 1]]` and $21{,}420$ signed `[[4, 2]]` stabilizer reductions, isolating the six $\dim_{\mathbb{F}_2}\pi_B(S) = 3$ partial-trace witness shapes and the minimal-trace shape $(2; 2, 1^8) \notin \mathcal{W}_2 + \mathrm{PSD}_4$ that generates $\rho_A(s)$.

## Repository Structure and Reproducibility

- `PROOF.md`, `paper.pdf`, `paper/main.pdf`, `paper.tex`, `paper/main.tex`: Complete mathematical proofs and typeset manuscript.
- `verify_pc872.py`, `check_output.txt`: Pure-Python-3-stdlib verification suite (exact `fractions.Fraction` and Gaussian-rational $\mathbb{Q}(i)$ arithmetic, compatible with Python 3.9–3.15):
  ```bash
  python3 -I -B -W error verify_pc872.py
  ```
- `lean/PC872.lean`, `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json`, `check_lean.sh`, `lean_verification.log`: Lean 4.35.0 formalization (Mathlib `v4.35.0`, `-DwarningAsError=true`, zero `sorry`), reproducing the official `PC000872` definitions and machine-checking the $n$-wire Clifford engine, all four decoders (`U_CT`, `U_CH`, `U_Spair`, `U_BK5`) and their Heisenberg conjugations, `deltaA_sq`, `isFactorizedPSD_rhoA`, `cl5Sum_sq`, threshold inequalities, `linearChainZ` closed form, PSD branch-trace bounds, finite pigeonhole derandomization, `dualParityMap_crosses_three_fifths`, and `bk5Map_tendsto_inv_sqrt3`:
  ```bash
  ./check_lean.sh
  ```
- `trace/session_trace.jsonl`, `AI_TRAJECTORY.md`, `SHA256SUMS`: Chronological AI trajectory and SHA-256 manifest.
