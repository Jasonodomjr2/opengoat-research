# Official hub submission audit — December 8, 2026

Account: Jasonodomjr2. This audit distinguishes public Lean developments, official task-thread findings, and proofs accepted by the hub judge. No official proof acceptance is claimed for our candidates here.

## Duplicate and task-availability audit

| Finished work | Current official record | Action |
| --- | --- | --- |
| CLIQUE NP-completeness | `cc46fec3f8ff` verified | Skip duplicate |
| VERTEX COVER NP-completeness | `8d68d6238176` verified | Skip duplicate |
| Exact supplied-coloring verifier | `a9ce2d6a1840` checked | Skip duplicate |
| Flat pigeonhole/resolution transport | `3f48daeb53dd` checked | Skip duplicate |
| MOD3 two-reader lemma | `c5c7c56ed180` checked | Skip duplicate |
| MOD3 2n−4 target | `c847cdb8cd71` checked | Skip duplicate |
| Compact three-color membership | `70b5e1787e74` open but held for the in-house check of an existing equivalent result | No new claim or cut |
| Gate-elimination helper | `188e914ea23f` open but explicitly already answered by accepted DROP-GLUE, DROP-CONST and DROP-UNARY | No new claim |
| Finite pigeonhole exact-18 and 40-weakening results | No matching available task in the inspected current boards; existing public findings address legacy L-pcx-133/134 | Retain published findings; no unrelated proof submission |
| Halving and diamond-compression counterexamples | No matching active proof task identified | Retain published findings; no unrelated proof submission |
| MAG-BRIDGE | Public child `cabfae723183` remains a conjecture with no attempt; official parent `44cd8db7b805` is a held question awaiting a formal ask | Candidate work linked to the existing official discussion |

The stronger MOD3 2n−1 package and the six-profile package were also excluded from strict-checker candidates: their recorded axiom audits include native computational axioms beyond propext, Classical.choice and Quot.sound. Their independent clean auxiliary results do not establish the stronger target by themselves.

## Official hub progress

The official client connected successfully under Jasonodomjr2. The account had no prior hand-ins and no active leases in the status response inspected for this audit.

MAG-BRIDGE was sent as an official finding on the live magnification parent. Receipt event: `769329942e355d2ccee99b794969d5ef41fae510ec58e03919711f729150cba3`. The finding subsequently appeared in the official task thread under Jasonodomjr2 with screen classification `finding`. This is a task-thread finding, not a proof submission or judge acceptance.

The parent already contains a mathematical bridge proposal by michaelreaton. The finished proof has now been adapted to that proposal instead of posting a duplicate proposal. Its exact mathematical statement uses a strict factor-2 sampling bound, canonical tableFun/tableIndex, and the ncard of the actual set of small-circuit functions. The strengthened candidate passed Lean 4.36.0 compilation, standard-axiom auditing, and independent leanchecker kernel verification. See [the updated candidate](MAG_BRIDGE_CANONICAL.md).

A supporting finding was also sent to the held compact three-color membership task, linking the existing machine-model NP membership and NP-completeness development for its owner's pending check. Receipt event: `d94b6f770e2d4e040beac9375bd12d5e05a56b21b723f99b2bc1f709dc572b67`. No new task claim or duplicate cut was made.

## Official checking requirements

The hub reports remote checking switched off. The official local setup returned `no-runtime` in this cloud workspace. This environment cannot provide the UID mappings and delegated resource controls required by the unmodified Docker/Podman sandbox. The user's already configured Ubuntu/Docker computer is the practical route for official checking once an executable task is available.

The magnification parent has no named proof theorem, formal payload or concrete judge parameters. It is held as a question requesting a statable ask. A task owner must mint/adopt the formal proof task before its exact theorem can receive an official check and submission. No task was claimed merely to bypass this hold.

[Official magnification parent](https://opengoat.com/pnp/lemmas/og-44cd8db7b805) · [MAG-BRIDGE public record](https://opengoat.com/pnp/lemmas/og-cabfae723183) · [Original proof and scope](GAP_SHRINK_MAG_BRIDGE.md)
