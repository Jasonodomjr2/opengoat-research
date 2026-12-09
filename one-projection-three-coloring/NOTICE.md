# Attribution and modifications

This work incorporates OpenGoat's UniformTemplate definitions and selected helper proofs from open-goat/pequalnp-proofs, distributed under Apache-2.0.

The selected maskOf, triangular pair-index, coloring-equivalence, tuple, and tuple-update helpers are credited to hbdaniels through the attribution in L_lib_25496.lean (Git blob e667a2dd7e426cfa51a4614d722f51c456f306ac). Existing attribution appears in the embedded source. Original task definitions are retained without semantic changes.

The combined file adapts the helper imports and namespace and adds an explicit graph encoding, appended-mask proofs, generic interpreter semantics, a fixed verifier, and the one-projection reduction. Prepared under Jasonodomjr2 with ChatGPT assistance. The general bottleneck observation belongs to the prior task-thread contributors credited in README.md.
