module
public import Curve25519Dalek.SubtleModels
public import Curve25519Dalek.Models
public import Aeneas.Deep.Target
@[expose] public section

/-! # The configurations of curve25519-dalek

The repository translates the crate for four configurations at once: {64-bit, 32-bit} ×
{with precomputed tables, without}. The functions of the public API whose body differs between
the configurations are dispatchers on `get_target` (`Scalar::add`, `Scalar::invert`,
`MontgomeryPoint::mul_base`, …: 15 of them). `#deep_targets` gives each, at each
configuration, the deep term of the call of its branch, with its denotation theorem under
`target = t` (`Aeneas/Deep/Target.lean`); the generators take the configuration
(`target := "64bit-tables"`). `MontgomeryPoint::mul_bits_be` is left: generic over an iterator,
its branches call functions with trait clauses (leaves).

`pipeline.sh` copies this file to `Curve25519Dalek/Targets.lean` in the clone and builds it;
the generators import it (and through it the models, `SubtleModels.lean` and `Models.lean`). -/

#deep_targets Curve25519Dalek ["64bit-tables", "64bit-notables", "32bit-tables", "32bit-notables"]
