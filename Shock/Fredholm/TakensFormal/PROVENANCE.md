# Sard theorem sources

The 21 Lean modules here are from Project Navi, takens-formalization,
revision `d05c1c0b20d916385059c8fbb9fd643bbaff0abf`, licensed under
Apache 2.0. See LICENSE and the attribution in each source. The
SardMoreira files include work of Yury G. Kudryashov and contributors
as recorded upstream.

The source was recovered from the supplied bgk-lean archive by reversing
its bundled `third_party/takens-sard/lean-4.36-compatibility.patch`.
This restores the original Lean 4.34.1 sources. Our modification is
to prefix internal import paths by `Shock.Fredholm.` so these files
are part of the isolated target and included in the transitive audit.
There are no imports from a BGK package or additional Lake dependencies.
