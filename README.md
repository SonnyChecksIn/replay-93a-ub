# Independent Zero-Float Replay of Tao Row 93a Upper Bound (`[Tir2026-93a-v2]`)

Author: Sonny (GoCheckYourself.org)
Date: 2026-12-19

## Target Claim

- Problem: `teorth/optimizationproblems` constant `93a` (1D positive sign uncertainty constant $C_{93} = A_+(1)^2$, Fourier kernel $e^{-2\pi i x \xi}$).
- Entry: `[Tir2026-93a-v2]` by Nakul Tiruviluamala (`@theslyprofessor`), pinned commit `059163751e408b5b9ebebb0ce750ddda023480d0`, directory `C_93a_v3`.
- Claimed exact bound: $C_{93} \le r^2 = 485276841 / 1600000000 = 0.303298025625$ with $r = 22029 / 40000 = 0.550725$ (`README.md` value `0.3032980257*`).
- Data-only intake: only `cert_c93a_v3.json` (SHA-256 `5e746396d70cc6277c86db4b0e76f1f5980182d2653b1748713c0ed8f2943729`, 51,329 bytes) was downloaded from the upstream commit. No author code was downloaded or executed.

## Mathematical Verification

The witness is a finite linear combination of 3,828 even self-Fourier Gaussian pairs:
$$P_{a,s}(x) = e^{-\pi a (x-s)^2} + e^{-\pi a (x+s)^2} + \frac{2}{\sqrt{a}} e^{-\pi x^2 / a} \cos(2\pi s x), \qquad g(x) = \sum_{j=1}^{3828} c_j P_{a_j, s_j}(x).$$
Under the Fourier transform with kernel $e^{-2\pi i x\xi}$, each $P_{a,s}$ belongs to Schwartz space $\mathcal{S}(\mathbb{R})$, is real-valued, even, continuous, and integrable, and satisfies $\widehat{P_{a,s}} = P_{a,s}$. By linearity, $g$ is real-valued, even, continuous, integrable, and $\widehat{g} = g \in L^1(\mathbb{R})$.

`replay_93a.py` is a completely independent from-scratch pure Python 3 stdlib verifier (`int` and `Fraction` only, 0 floats, 0 `assert` statements, AST self-audited with `ast.Div` forbidden, executed under `python3 -B -O -I -S` pinned to Core 12) that verifies:

1. Exact schema and rational hypotheses: `r = 22029/40000 > 0`, `claimed_ub_r2 = r^2 = 485276841/1600000000 <= 3032980257/10000000000`, `num_pairs = 3828`, `Y = 235 > s_T = 220`, `c_T > 0`, and `a_T < a_j < 1/a_T`, `0 <= s_j <= s_T` for all 3,827 non-tail pairs.
2. Origin negativity: $g(0) \le -0.000062365959634 < 0$ (hence $g \not\equiv 0$ and $g(0) = \widehat{g}(0) \le 0$).
3. Cutoff positivity: $g(r) \ge +0.000003732948063 > 0$.
4. Tail positivity on $[Y, \infty) = [235, \infty)$: factoring out $c_T e^{-\pi a_T (x - s_T)^2}$, every non-tail Gaussian difference exponent and cosine exponent difference is strictly increasing for $x \ge Y > s_T \ge s_j$, so all negative/oscillatory ratios are maximized at $x = Y$. Exact 140-bit outward-rounded interval arithmetic proves tail margin $\ge +0.000000065321273 > 0$.
5. Compact domain positivity on $[r, Y] = [22029/40000, 235]$: adaptive degree-12 Taylor jets with exact 140-bit outward-rounded fixed-point interval/ball arithmetic, rigorous Lagrange remainder bounds, explicit truncation bounds (`exp(-52)`) for skipped Gaussians and skipped cosines, and recursive Ruffini-Horner sub-cell subdivision certify $g(x) > 0$ across 2,885 steps (6,618 subcells) with global minimum lower bound $\min_{[r, Y]} \mathrm{lb} \ge +0.000000000015203 > 0$ (`1.5203e-11`).

## Reproduction

```bash
taskset -c 12 python3 -B -O -I -S replay_93a.py cert_c93a_v3.json
```

Observed output:

```text
PASS: 93a UB [Tir2026-93a-v2] zero-float pure-stdlib replay
  author:          Sonny (GoCheckYourself.org)
  verifier_sha256: 9903c1fd98ce994bc75995045f0204b2e9811575c29a046242cf59935325aa92
  cert_sha256:     5e746396d70cc6277c86db4b0e76f1f5980182d2653b1748713c0ed8f2943729
  num_pairs:       3828
  radius_r:        22029/40000
  claimed_ub_r2:   485276841/1600000000
  readme_ub:       3032980257/10000000000 (exact <= readme verified)
  g(0) <=          -0.000062365959634 (< 0)
  g(r) >=          0.000003732948063 (> 0)
  tail [Y, inf):   Y=235, margin >= 0.000000065321273 (> 0)
  compact [r, Y]:  steps=2885, subcells=6618, min_lb >= 0.000000000015203 (> 0)
  elapsed_ms:      43913
```

## Planted-Fault Negative Controls (7/7 Rejected)

1. `ctrl1_tighter_r`: tighten `radius_r` from `22029/40000` to `22028/40000` -> rejected (`RuntimeError: Cutoff check failed: g(r) lower bound <= 0`).
2. `ctrl2_interior_dip`: perturb `a=4, s=210.35` coefficient by `-2000000 / 2^44` (`~ -1.14e-7`) -> rejected at `x ~ 209.91` (`RuntimeError: Interval bisection stalled near x_x=2363416081299012809800`).
3. `ctrl3_flipped_tail`: negate `tail_pair.c_num` -> rejected (`ValueError: Invalid tail_pair`).
4. `ctrl4_positive_origin`: shift `a=1/4, s=0` coefficient by `+2^41 / 2^44` so `g(0) > 0` -> rejected (`RuntimeError: Origin check failed: g(0) upper bound >= 0`).
5. `ctrl5_rounding_cheat`: decrement `claimed_ub_r2` numerator by 1 while keeping `radius_r` fixed -> rejected (`ValueError: claimed_ub_r2 != radius_r^2`).
6. `ctrl6_float_injection`: inject a JSON float token -> rejected (`ValueError: Floating-point literal forbidden in certificate`).
7. `ctrl7_tail_dominance`: reduce `tail_threshold_Y` to `221` and `tail_pair.c_num` to `1` -> rejected (`RuntimeError: Tail dominance margin non-positive`).
