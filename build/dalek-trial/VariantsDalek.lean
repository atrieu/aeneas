module
public import Curve25519Dalek.SubtleModels
public import Curve25519Dalek.Models
public import Curve25519Dalek.Replacements
public import Curve25519Dalek.Tables
public import Aeneas.Deep.Target
public import Aeneas.Deep.Inline
@[expose] public section

/-! # The variants of the deep terms of curve25519-dalek

The deep terms which do not compile as they are, and have a variant which does, with its
denotation theorem; the generators take the variants (`crateDeepTerms`, `variantOf`).

- **The configurations.** The repository translates the crate for four configurations at once:
  {64-bit, 32-bit} × {with precomputed tables, without}. The functions of the public API whose
  body differs between the configurations are dispatchers on `get_target` (`Scalar::add`,
  `Scalar::invert`, `MontgomeryPoint::mul_base`, …: 15 of them). `#deep_targets` gives each, at
  each configuration, the deep term of the call of its branch, with its denotation theorem
  under `target = t` (`Aeneas/Deep/Target.lean`); the generators take the configuration
  (`target := "64bit-tables"`). `MontgomeryPoint::mul_bits_be` is left: generic over an
  iterator, its branches call functions with trait clauses (leaves).
- **The borrow functions.** The `IndexMut` of `Scalar52` and of `Scalar29` is the borrow of an
  element of the array they wrap, returned with its backward function: equal to the primitive,
  by the laws of the monad. Their callers (the loops of `add`, `sub`, `conditional_add_l`,
  `from_bytes`, …) bind that backward function, which the compiler only accepts from a
  primitive. `#deep_inline` gives the callers a variant with the call of the primitive, with its
  denotation theorem (`Aeneas/Deep/Inline.lean`).

- **The replacements.** `square2` of each backend doubles the limbs through an `IterMut`, which
  the IR does not have: `ReplacementsDalek.lean` gives each a replacement, proved equal, which
  the generators take (`#deep_replace`, `Aeneas/Deep/Replace.lean`).

`pipeline.sh` copies this file to `Curve25519Dalek/Variants.lean` in the clone and builds it;
the generators import it (and through it the models, `SubtleModels.lean` and `Models.lean`, and
the replacements, `ReplacementsDalek.lean`). -/

#deep_targets Curve25519Dalek ["64bit-tables", "64bit-notables", "32bit-tables", "32bit-notables"]

#deep_inline Curve25519Dalek
