# Kernel axiom audit

Lean reported dependencies for 28 distinct declarations in 29 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 5.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `NECRigidity.lemma_8_1_reversing` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.lemma_8_2` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.lemma_8_4_card` | 22 | `Quot.sound`, `propext` |
| `NECRigidity.lemma_8_4_chi` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.lemma_8_4_genus` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.minkowski_mod_three` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.prop_8_3_abelianization` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.prop_8_3_center` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.sec_1_completion` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.sec_9_1_involutions` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.sec_9_1_klein_presentation` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.sec_9_1_presentation` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.sec_9_1_signature` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.sec_9_2_abelianization` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.sec_9_2_exponent` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.sec_9_2_presentation` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.sec_9_3_abelianization` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.sec_9_3_case_1` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.sec_9_3_case_2` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.sec_9_3_presentation` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.thm_A_1_2` | 3, 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.thm_A_3` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.thm_A_3_signatures` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.thm_B_1` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.thm_B_1_klein_bottle` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.thm_B_1_projective_plane` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.thm_B_2` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `NECRigidity.thm_B_3` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
