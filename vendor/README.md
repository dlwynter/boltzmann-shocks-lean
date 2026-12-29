# Source attribution

The collision geometry and analytic estimates in `OAI/MathematicalPhysics/Boltzmann/` come from [OpenAI, Mathematics](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean), commit `0a7d702ba75db81ba09de7600adeefcd637588c1`. The [Apache 2.0 license](LICENSE-OpenAI.txt) and [upstream Git blob IDs](upstream-blobs.tsv) are included. Of the 95 modules under that path, 94 are unchanged. The local version of `Branching/RedundantParameterSupport.lean` retains the definition of `RedundantPlane.tangentOffset` and the three imports it needs. The file records the modification.

The 21 modules in [TakensFormal](../Shock/Fredholm/TakensFormal) provide the finite-dimensional Sard theorem. They are adapted from Project Navi's `takens-formalization` at commit `d05c1c0b20d916385059c8fbb9fd643bbaff0abf`. The [source note](../Shock/Fredholm/TakensFormal/PROVENANCE.md) and [Apache 2.0 license](../Shock/Fredholm/TakensFormal/LICENSE) accompany those files.

The Lean toolchain and Mathlib revision are pinned in the project root. Lake fetches Mathlib and its dependencies from their upstream repositories.
