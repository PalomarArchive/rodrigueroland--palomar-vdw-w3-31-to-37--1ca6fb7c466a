# Palomar Registry Submission — 7 New Off-Diagonal Van der Waerden Bounds `W(3, t)` (`31 ≤ t ≤ 37`)

**Author:** Rodrigue ROLAND — ORCID: [0009-0007-1319-7083](https://orcid.org/0009-0007-1319-7083)

Kernel-checked Lean 4 certificates (`decide +kernel`, zero `sorry`, zero `native_decide`) establishing **seven consecutive new lower bounds** on `W(3, t) = w(2; 3, t)` (OEIS `A171081`, `google-deepmind/formal-conjectures` `Green14`):

| `t` | Previous Best Audited Bound (Dec 2026) | New Bound (`W(3, t) > N` / `≥ N+1`) | Gain | Red Zeros (`0`) / Blue Ones (`1`) |
|---:|---|---|---:|---|
| **31** | `> 953` (`≥ 954`, Marcano Aug 2026 OEIS `A171081`) | **`W(3, 31) > 954` (`≥ 955`)** | **`+1`** | `86` / `868` |
| **32** | `> 1010` (`≥ 1011`, TaSSAT TACAS 2024) | **`W(3, 32) > 1014` (`≥ 1015`)** | **`+4`** | `89` / `925` |
| **33** | `> 1083` (`≥ 1084`, `PALOMAR-2026-12-06-000048`) | **`W(3, 33) > 1088` (`≥ 1089`)** | **`+5`** | `94` / `994` |
| **34** | `> 1144` (`≥ 1145`, TaSSAT TACAS 2024) | **`W(3, 34) > 1150` (`≥ 1151`)** | **`+6`** | `97` / `1053` |
| **35** | `> 1207` (`≥ 1208`, TaSSAT TACAS 2024) | **`W(3, 35) > 1212` (`≥ 1213`)** | **`+5`** | `99` / `1113` |
| **36** | `> 1260` (`≥ 1261`, TaSSAT TACAS 2024) | **`W(3, 36) > 1267` (`≥ 1268`)** | **`+7`** | `100` / `1167` |
| **37** | `> 1340` (`≥ 1341`, TaSSAT TACAS 2024) | **`W(3, 37) > 1341` (`≥ 1342`)** | **`+1`** | `103` / `1238` |

## Files
- `StandaloneKernelCerts.lean`: Zero-dependency pure Lean 4 Init kernel proof (`lean StandaloneKernelCerts.lean` exits `0` in ~8 s).
- `Challenge.lean`, `VdWProofs.lean`, `Solution.lean`, `lakefile.toml`, `lean-toolchain`, `comparator.json`: Full Mathlib `Green14` formalization matching `PALOMAR-2026-12-06-000048`.
