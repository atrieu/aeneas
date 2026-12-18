import Aeneas.Deep.CDriver
import Curve25519Dalek.Variants

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#deep_l "/Users/alix/Documents/work/synthesis/aeneas/build/dalek-trial/l/dalek.l" Curve25519Dalek
  target := "64bit-tables"
  closure := "/Users/alix/Documents/work/synthesis/aeneas/build/dalek-trial/l/dalek.l.closure"
