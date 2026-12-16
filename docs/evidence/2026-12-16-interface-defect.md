# Interface defects and analytic transfer, 16 December 2026

[Commission and verification record](https://github.com/barriecooper/computational-representation-theory/issues/318) · [Interface mathematics](../mathematics/incidence/interface-defect.md) · [Analytic comparison](../mathematics/eml/jet-matching.md) · [Original prediction](../research/programme.md#from-forest-folds-to-a-transfer-test)

The baseline was merge `1760fd829ee405c63db96d1fd50dc85d5b0ebb65`. Lean 4.36.0. The checkout retained the previous artifacts. `scripts/lean-dev check` took 0.095 s and the incremental baseline `scripts/lean-dev exec lake build` took 1.958 s. No cold setup or cache download ran. New imports were checked against the transitive source imports of the existing cache roots. Targeted module builds overlapped the development window. An intermediate `scripts/lean-dev exec lake build CRT` took 3.845 s before import ordering. Reproduce the aggregate checks with `scripts/lean-dev verify`. The linked Issue and PR record the frozen revision, local and hosted outcomes and timings separately.

| Selected checkpoints | Verification target |
| --- | --- |
| 8feadc1, bf963bc, 484e813 | Exactness, policy comparison and actual polynomial port lifts |
| 466b091, 4f34c90, eeb6cdb, 1c13db9 | Stages, full Jacobian elimination, descent images and naturality |
| d0f26af, d447cab, 9890caf, c369ab1, 75c37d8 | Fixed signals, reflection, failure for the shear and finite group splitting |
| 2d78a3d, 0422b8e, 4ab8c85, 729c225, f6768d7, 32e945e | Germ factorization, substitution, safety, polynomial test and separate versus joint policies |
| 38092b5, 704f395, 81bdbf9 | Ranked calibration, signal extension and optimal shared output |
| b74e4a2, dfdc570, c096138, 0cbe11a, 1c481f3 | Harmonic repair, nested minima, independence and transport loss |

## Interpretation

The algebra uses classical kernel and quotient arguments, finite averaging and orthogonal projection. The computational comparisons identify their objects with the actual diagram Jacobian, permitted signal changes and analytic germ fibres. A marked analytic bank need not have the same response as another bank with the same samples.

Three useful negative checks are the simultaneous three-row failure, the characteristic-two swap and the nonsplit two-coordinate action. The last also predicts a failure for two regular holomorphic components after rescaling the output action by the ratio of derivatives. The proof concerns a specified linear action on increments. Global branch continuation, algorithmic coefficient access, gate-count optimality and Boolean transfer are outside the result.
