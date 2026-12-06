#!/usr/bin/env python3
"""
Generate publication-grade Computer Modern 3-panel figure for Cycle 43 (ARR-2026-12NAJK3WHW9HJVBS).
"""
import math
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.0,
    "axes.labelsize": 9.5,
    "legend.fontsize": 7.6,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.8,
})

fig, axes = plt.subplots(1, 3, figsize=(13.4, 4.2), dpi=300)
plt.subplots_adjust(left=0.055, right=0.985, top=0.88, bottom=0.14, wspace=0.28)

# ----------------------------------------------------------------------------
# Panel (a): Theorem 1 Universal Omega(q^{-3/2}) Non-Line Cliff (d >= 2)
# ----------------------------------------------------------------------------
ax = axes[0]
q_pp = np.array([3, 4, 5, 7, 8, 9, 11, 13, 16, 25, 49, 64, 101, 256, 521, 997], dtype=float)
# Exact monotone all-d>=2 cliff values (with exact F_3 Proposition 1 at q=3: 5/39)
cliff_vals = []
for q_f in q_pp:
    q = int(q_f)
    if q == 3:
        cliff_vals.append(5.0 / 39.0)
        continue
    ceil = 1.0 - 1.0 / q
    r1 = (q * q - 1) / (q ** 3 - 1)
    fac = (q ** 3) / (q ** 3 - 1)
    g_leq = (q - 1) * (q * q - 1) / (q * (q ** 3 - 1))
    g_high = (q - 1) / (q * (q + 1) * (math.sqrt(q) + 1))
    g_m1, g_m2, g_m3 = 1e9, 1e9, 1e9
    for u in range(1, int(math.sqrt(q)) + 2):
        if (u - 1) ** 2 >= q:
            continue
        if u + 2 <= q:
            g_m1 = min(g_m1, (q * q - q * u - 1) / (q * (q * q + q + 1)))
        if u + 1 <= q:
            r2 = min(q, math.ceil(math.sqrt(q))) if 2 * u <= math.sqrt(q) else max(2, u)
            ub2 = ((u + 1) * (1 - r2 * r1 + r2 * (r2 - 1) / (2 * q * q)) + (q - 1) * fac * (q - 1) * (q - u) / (q * q)) / q
            g_m2 = min(g_m2, ceil - ub2)
        if u >= 2:
            r3 = min(q, u + 1 if 2 * u >= math.sqrt(q) else math.ceil(2 * math.sqrt(q)))
            ub3 = ((q + u) * (1 - r3 * r1 + r3 * (r3 - 1) / (2 * q * q))) / q
            g_m3 = min(g_m3, ceil - ub3)
    cliff_vals.append(min(g_leq, g_high, g_m1, g_m2, g_m3))
cliff_vals = np.array(cliff_vals)
q_cont = np.logspace(np.log10(3.0), np.log10(1050.0), 300)
baer_asymp = (q_cont - 1.0) / (q_cont * (q_cont + 1.0) * (np.sqrt(q_cont) + 1.0))

ax.loglog(q_cont, 1.0 / (q_cont ** 1.5), color="#7f8c8d", linestyle=":", linewidth=1.1, label=r"Baer scale $q^{-3/2}$")
ax.loglog(q_cont, baer_asymp, color="#1f4e79", linestyle="-", linewidth=1.3, alpha=0.8,
          label=r"$\frac{q-1}{q(q+1)(\sqrt{q}+1)}$")
ax.loglog(q_pp, cliff_vals, color="#d35400", linestyle="None", marker="o", markersize=4.2,
          label=r"Thm. 1 all-$d \geq 2$ cliff")
ax.loglog(q_cont, 1.0 / (6.0 * (q_cont ** 1.5)), color="#2e7d32", linestyle="--", linewidth=1.2,
          label=r"Universal $\frac{1}{6 q\sqrt{q}}$ ($q \geq 3$)")
ax.loglog(q_cont, 1.0 / (q_cont ** 2), color="#8e44ad", linestyle="-.", linewidth=1.1,
          label=r"Subspace gap $q^{-2}$")
ax.set_title(r"(a) Universal Non-Line Cliff ($d \geq 2$)")
ax.set_xlabel(r"Prime power $q$")
ax.set_ylabel(r"Hyperplane drop below $1 - 1/q$")
ax.set_xlim(2.6, 1200)
ax.set_ylim(8e-7, 0.35)
ax.grid(True, which="both", linestyle=":", alpha=0.4)
ax.legend(loc="lower left", frameon=True, framealpha=0.92, edgecolor="#cccccc")

# ----------------------------------------------------------------------------
# Panel (b): Theorem 2 Exact Local L^1 Subspace Stability Profile
# ----------------------------------------------------------------------------
ax = axes[1]
deltas = np.linspace(0.0, 2.0, 400)
colors_b = {3: "#c0392b", 4: "#d35400", 5: "#1f4e79", 9: "#2e7d32", 25: "#8e44ad"}
for q_b in [3, 4, 5, 9, 25]:
    cq = math.prod(1.0 - q_b ** (-i) for i in range(1, 50))
    y = -(2.0 * cq - 1.0) * deltas + 0.5 * (deltas ** 2)
    rad = 2.0 * (2.0 * cq - 1.0)
    mask = deltas <= min(2.0, rad + 0.12)
    ax.plot(deltas[mask], y[mask], color=colors_b[q_b], linewidth=1.6,
            label=rf"$q={q_b}$ (radius $r={rad:.2f}$)")
    ax.plot([rad], [0.0], color=colors_b[q_b], marker="o", markersize=4.2)

ax.axhline(0.0, color="#333333", linestyle="--", linewidth=1.0)
ax.fill_between(deltas, -0.52, 0.0, color="#2e7d32", alpha=0.06)
ax.set_title(r"(b) Local $L^1$ Subspace Stability (Thm. 2)")
ax.set_xlabel(r"Normalized symmetric difference $\Delta_1 = |A \triangle C^*| / |C^*|$")
ax.set_ylabel(r"Guaranteed excess $\lambda^*_q(d, 1, A) - c_q(d, 0)$")
ax.set_xlim(0.0, 1.95)
ax.set_ylim(-0.48, 0.08)
ax.grid(True, linestyle=":", alpha=0.4)
ax.legend(loc="lower left", frameon=True, framealpha=0.92, edgecolor="#cccccc")

# ----------------------------------------------------------------------------
# Panel (c): Theorem 5 Improved Sturm/Bernstein Breaks & Universal Theta(q^{-2})
# ----------------------------------------------------------------------------
ax = axes[2]
qs_c = np.array([4, 5, 7, 8, 9, 11, 13], dtype=float)
ceils = 1.0 - 1.0 / qs_c
cq_inf = np.array([math.prod(1.0 - q ** (-i) for i in range(1, 50)) for q in qs_c])
c42_qs = np.array([4, 5, 7, 8, 9], dtype=float)
c42_breaks = (1.0 - 1.0 / c42_qs) - np.array([2311/3125, 79443/100000, 21397/25000, 2732/3125, 5551/6250])
c43_inf_breaks = ceils - np.array([73247/100000, 4937/6250, 42677/50000, 43631/50000, 3549/4000, 45411/50000, 2883/3125])
c43_d2_breaks = ceils - np.array([74699/100000, 79773/100000, 85629/100000, 43723/50000, 44427/50000, 22723/25000, 92299/100000])

q_dense = np.linspace(3.8, 13.5, 200)
ax.semilogy(qs_c, ceils - cq_inf, color="#2e7d32", marker="s", markersize=4.3, linewidth=1.5,
            label=r"Full gap $(1 - 1/q) - c_q(\infty, 0)$")
ax.semilogy(qs_c, c43_inf_breaks, color="#1f4e79", marker="o", markersize=4.6, linewidth=1.7,
            label="Thm. 5(b) asymp. ($1.67\\times$–$3.13\\times$)")
ax.semilogy(qs_c, c43_d2_breaks, color="#d35400", marker="^", markersize=4.5, linewidth=1.4,
            label=r"Thm. 5(b) uniform all $d \geq 2$")
ax.semilogy(c42_qs, c42_breaks, color="#7f8c8d", linestyle=":", marker="x", markersize=4.8, linewidth=1.2,
            label=r"Prior [C42] asymp.")
ax.semilogy(q_dense, 1.0 / (8000.0 * q_dense ** 2), color="#c0392b", linestyle="--", linewidth=1.3,
            label=r"Thm. 5(a) universal $\frac{1}{8000 q^2}$")
ax.set_title(r"(c) Optimal $\Theta(q^{-2})$ & Certified Breaks")
ax.set_xlabel(r"Prime power $q$")
ax.set_ylabel(r"Margin strictly below $1 - 1/q$")
ax.set_xticks([4, 5, 7, 8, 9, 11, 13])
ax.set_ylim(2.5e-7, 0.30)
ax.grid(True, which="both", linestyle=":", alpha=0.4)
ax.legend(loc="center left", bbox_to_anchor=(0.01, 0.34), frameon=True, framealpha=0.94, edgecolor="#cccccc")

out_dir = pathlib.Path(__file__).resolve().parent / "figures"
out_dir.mkdir(exist_ok=True)
fig.savefig(out_dir / "fig_exact_large_q.pdf")
fig.savefig(out_dir / "fig_exact_large_q.png", dpi=300)
print("Saved figures/fig_exact_large_q.pdf and .png")
