# Verification on 17 December 2026

Lean 4.31.0 elaborated the 8 proof modules in `MpembaFourState/`. Each compiled module passed a separate `leanchecker --verbose` replay. The import file [`MpembaFourState.lean`](MpembaFourState.lean) was then compiled against those same modules and passed its own replay. The check used prebuilt dependencies with Mathlib at `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`.

[`CheckAxioms.lean`](CheckAxioms.lean) printed the dependencies of 11 selected declarations. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`.

See the [statement guide](SCOPE.md) for the hypotheses and the arguments that remain outside Lean. The [replay instructions](REPLAY.md) give the Lake commands for a fresh checkout.

## SHA-256 of the release inputs

```text
6bb950247b2f4efe052d04d1d4752257232cfe4902d629d72df3875e3f465b7a  CheckAxioms.lean
50e38d4d29f33ab8c2bb1742cf934ada3044ea09c11e46bbaccddecc926a27d6  MpembaFourState.lean
4e7a33bacfbb2b61d0e8f711cc16726c8496a98ff1d60ca74c13756d78426822  MpembaFourState/Interval.lean
652c9bd7bc8956417951b288d4dce2456f0b77bf0580f801a699d07fbbb33dc4  MpembaFourState/IntervalMatrix4.lean
fbdcbc73a465e58b47750612fa47fc41aea096a9fe08d8e50590c182c08db141  MpembaFourState/LinearAlgebra4.lean
20ca6146d1197ca35d8153576179503bc679e21d5f42b66fa44ce9016fa4be5f  MpembaFourState/MarkovChain.lean
18d33550acad53ace052153614b7df074c1b0eca01ef3729c01c31dd28c409ab  MpembaFourState/Mechanism.lean
e941c92a9ec91ad7d780357d8d9b4d1f8c2ba28ca383f1e5f04e103a038c734d  MpembaFourState/Proposition4.lean
4f7c4dd86e6d2e42d20cf6d3d41560a53b1e9e1d50547702f0e3dea2b3ddc4b3  MpembaFourState/Theorem1.lean
adb4bce020d24161221fa915b90737359f19414d15ad8adcd1e7f1161c096313  MpembaFourState/Theorem3.lean
cd73cc72da4b576b2cd56c24c27171b0c6b27f282301b58d6c080804fb011138  lakefile.toml
efac0b94923b2d8b6840cd35be9177ad0fc5ab2332f4f4311c98712cee92fdee  lean-toolchain
```
