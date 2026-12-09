# Audit of an unclipped rigidity premise

`RigidityVacuity.lean` checks a specific obstruction to the displayed hypothesis in proposal `132ad7ec16a96ee104a89cf30db1e94854bc7b206bd597943199f016dbb1de23` on depth-two task `ad6ebe6076920ee5b7fa068d420d62e8914270801e41f6729de51375ad58e1dc`.

The proposal assumes, for every integer rank `1 ≤ r` with `2r < n`, that every decomposition `C = L + S` with `L.rank ≤ r` satisfies

\[
\operatorname{nnz}(S) \ge \frac{n(n-r)}{2(r+1)}\log_4\!\frac{n}{2r}.
\]

At `n = 2048`, choose `r = 1`, `L = 0`, and `S = C`. The right side is exactly `5,240,320`; every `2048 × 2048` matrix has at most `4,194,304` nonzero entries. Thus no matrix over any field satisfies this displayed premise at that allowed dimension. A conditional theorem using this premise can be logically correct while being unusable there.

This does **not** refute the checked RIGID-TOP theorem, the corrected capped profile, or the prospect of a multiscale wire lower bound. Task `874e0bb97269f4757cb91bfaa9b1fcc16ea70d9996743c5c08bf97161fd9722c` explicitly retains the cap. Its thread displays the natural-division threshold

\[
D=\min\!\left(\left\lfloor\frac{n(n-r)}4\right\rfloor,
\left\lfloor\frac{nt(n-r)}{2(r+1)}\right\rfloor\right),
\qquad 2r4^t\le n.
\]

For positive `n-r` and `r+1`, the unrounded logarithmic branch is active exactly when `2t ≤ r+1`. The second theorem proves this cancellation criterion. Its statement is deliberately about real quantities: integer floors may create additional equality cases at the boundary.

The next useful SLW-MULTI step is to keep this cap and audit the proposed sorted-degree charging inequality

\[
\sum_{r=1}^{R}\frac1{\sqrt r}\sqrt{\sum_{g\ge r}d_g^2}
\le 2\sum_g d_g,
\qquad d_0\ge d_1\ge\cdots\ge0.
\]

This charging inequality is **not proved in this file**. Restricting the rank sum to an admissible range above the cap transition could retain many scales, so the obstruction does not establish an exponent ceiling.

Validation: Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; clean compilation and independent `leanchecker` replay. Both final theorems use only `propext`, `Classical.choice`, and `Quot.sound`. Logs are `check-modern.log` and `leanchecker-modern.log`.
